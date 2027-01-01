module

public import PureVeir.Proof.Mpn.FftWhole
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The functions of the product by three primes together

`fftFnsC`: the 25 functions. `FftFns tot call`: `call` meets the contract of each of them. A linked kernel may take the place of a
function: its contract is the field of the function.

`fftFns_next`: an oracle that passes on what the functions do over `c` meets the contracts, if `c` meets them (one more level of calls),
or if it is `c` itself (the functions of one module; no function calls itself, so the proof goes from the callees to the callers).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {c c' : CallOracle} {tot : Bool}

/-- The functions, callees first. -/
def fftFnsC : List MFunc :=
  [redFn, mulFnF, montFn, shoupFn, topFn, lgFn, bf4Fn, bi4Fn, fwdFn, fwd2Fn, invFn, inv2Fn, rootsFn, dblFn, tableFn, pointFn, scaleFn,
    loadFn, fwdAllFn, invAllFn, facFn, digFn, carryFn, convFn, wholeFn]

/-- The contracts of the functions. -/
structure FftFns (tot : Bool) (call : CallOracle) : Prop where
  scal : Scal tot call
  top : TopSpec tot (call (sym topName))
  lg : LgSpec tot (call (sym lgName))
  bf4 : QuadSpec tot bf4 (call (sym bf4Name))
  bi4 : QuadSpec tot bi4 (call (sym bi4Name))
  fwd : ∀ f, PrimeOk f → FwdSpec tot f (call (sym fwdName))
  fwd2 : ∀ f, PrimeOk f → Fwd2Spec tot f (call (sym fwd2Name))
  inv : ∀ f, PrimeOk f → InvSpec tot f (call (sym invName))
  inv2 : ∀ f, PrimeOk f → Inv2Spec tot f (call (sym inv2Name))
  roots : ∀ f, PrimeOk f → RootsSpec tot f (call (sym rootsName))
  dbl : ∀ f, PrimeOk f → DblSpec tot f (call (sym dblName))
  table : ∀ f, PrimeOk f → TableSpec tot f (call (sym tableName))
  point : ∀ f, PrimeOk f → PointSpec tot f (call (sym pointName))
  scale : ∀ f, PrimeOk f → ScaleSpec tot f (call (sym scaleName))
  load : ∀ f, PrimeOk f → LoadSpec tot f (call (sym loadName))
  fwdAll : ∀ f, PrimeOk f → FwdAllSpec tot f (call (sym fwdAllName))
  invAll : ∀ f, PrimeOk f → InvAllSpec tot f (call (sym invAllName))
  fac : ∀ f, PrimeOk f → FacSpec tot f (call (sym facName))
  dig : DigSpec tot (call (sym digName))
  carry : CarrySpec tot (call (sym carryName))
  conv : ∀ f, PrimeOk f → ConvSpec tot f (call (sym convName))
  whole : WholeSpec tot (call (sym wholeName))

/-! ## A contract passes from one function to another -/

/-- The arguments are pointers and words as `ps` says. -/
def ArgsOf : List MTy → List RuntimeValue → Prop
  | [], [] => True
  | .ptr :: ps, v :: vs => (∃ a, v = argPtr a) ∧ ArgsOf ps vs
  | .i 64 :: ps, v :: vs => (∃ a, v = argWord a) ∧ ArgsOf ps vs
  | _, _ => False

/-- What `f` does on pointers and words, with a word as the result, `g` does. -/
def Sends (tot : Bool) (ps : List MTy) (f g : Ext) : Prop :=
  ∀ (a : Array RuntimeValue) (m : MemoryState) (Q : MemoryState × Array RuntimeValue → Prop), ArgsOf ps a.toList →
    (∀ r, Q r → ∃ v, r.2 = #[argWord v]) → Runs tot (f a m) Q → Runs tot (g a m) Q

theorem argPtr_ex (x : Nat) : ∃ a, argPtr x = argPtr a := ⟨x, rfl⟩
theorem argWord_ex (x : Nat) : ∃ a, argWord x = argWord a := ⟨x, rfl⟩

macro "args_of" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [ArgsOf, argPtr_ex, argWord_ex, and_self, $ls,*])

section
variable {f g : Ext} {p : Prime}

theorem Gives.send {ps : List MTy} {a : Array RuntimeValue} {v : Nat} (hp : Sends tot ps f g) (ha : ArgsOf ps a.toList) (h : Gives tot f a v) :
    Gives tot g a v := fun m hn => hp a m _ ha (fun _ e => ⟨v, by rw [e]⟩) (h m hn)

theorem Fills.send {ps : List MTy} {a : Array RuntimeValue} {m : MemoryState} {rp n : Nat} {Q : List Nat → Prop} (hp : Sends tot ps f g)
    (ha : ArgsOf ps a.toList) (h : Fills tot (f a m) m rp n Q) : Fills tot (g a m) m rp n Q :=
  hp a m _ ha (fun _ e => e.1) h

theorem QuadSpec.send {F : F4} (hp : Sends tot [.ptr, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64] f g) (h : QuadSpec tot F f) :
    QuadSpec tot F g :=
  fun m ap q p w1 w2 w3 as h1 h2 h3 h4 h5 h6 h7 h8 => (h m ap q p w1 w2 w3 as h1 h2 h3 h4 h5 h6 h7 h8).send hp (by args_of [])

theorem FwdSpec.send (hp : Sends tot [.ptr, .ptr, .i 64, .i 64, .i 64, .i 64] f g) (h : FwdSpec tot p f) : FwdSpec tot p g :=
  h.imp fun _ h m ap tp L e n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    (h m ap tp L e n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).send hp (by args_of [])

theorem Fwd2Spec.send (hp : Sends tot [.ptr, .ptr, .i 64, .i 64, .i 64] f g) (h : Fwd2Spec tot p f) : Fwd2Spec tot p g :=
  h.imp fun _ h m ap tp L n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    (h m ap tp L n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).send hp (by args_of [])

theorem InvSpec.send (hp : Sends tot [.ptr, .ptr, .i 64, .i 64, .i 64, .i 64] f g) (h : InvSpec tot p f) : InvSpec tot p g :=
  h.imp fun _ h m ap tp L e n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    (h m ap tp L e n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).send hp (by args_of [])

theorem Inv2Spec.send (hp : Sends tot [.ptr, .ptr, .i 64, .i 64, .i 64] f g) (h : Inv2Spec tot p f) : Inv2Spec tot p g :=
  h.imp fun _ h m ap tp L n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    (h m ap tp L n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).send hp (by args_of [])

theorem RootsSpec.send (hp : Sends tot [.ptr, .i 64, .i 64, .i 64] f g) (h : RootsSpec tot p f) : RootsSpec tot p g :=
  fun m cp h1 h2 h3 => (h m cp h1 h2 h3).send hp (by args_of [])

theorem DblSpec.send (hp : Sends tot [.ptr, .i 64, .i 64, .i 64, .i 64, .i 64] f g) (h : DblSpec tot p f) : DblSpec tot p g :=
  fun m tp n w q t h1 h2 h3 h4 h5 h6 => (h m tp n w q t h1 h2 h3 h4 h5 h6).send hp (by args_of [])

theorem TableSpec.send (hp : Sends tot [.ptr, .i 64, .i 64, .i 64, .ptr] f g) (h : TableSpec tot p f) : TableSpec tot p g :=
  fun m tp cp L h1 h2 h3 h4 h5 h6 => (h m tp cp L h1 h2 h3 h4 h5 h6).send hp (by args_of [])

theorem PointSpec.send (hp : Sends tot [.ptr, .ptr, .i 64, .i 64, .i 64] f g) (h : PointSpec tot p f) : PointSpec tot p g :=
  h.imp fun _ h m ap bp n as bs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    (h m ap bp n as bs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).send hp (by args_of [])

theorem ScaleSpec.send (hp : Sends tot [.ptr, .i 64, .i 64, .i 64, .i 64] f g) (h : ScaleSpec tot p f) : ScaleSpec tot p g :=
  fun m ap n w as h1 h2 h3 h4 h5 => (h m ap n w as h1 h2 h3 h4 h5).send hp (by args_of [])

theorem LoadSpec.send (hp : Sends tot [.ptr, .ptr, .i 64, .i 64] f g) (h : LoadSpec tot p f) : LoadSpec tot p g :=
  h.imp fun _ h m rp up n us h1 h2 h3 h4 h5 h6 => (h m rp up n us h1 h2 h3 h4 h5 h6).send hp (by args_of [])

theorem FwdAllSpec.send (hp : Sends tot [.ptr, .ptr, .i 64, .i 64, .i 64, .i 64, .i 64] f g) (h : FwdAllSpec tot p f) : FwdAllSpec tot p g :=
  fun m ap tp L k n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    (h m ap tp L k n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).send hp (by args_of [])

theorem InvAllSpec.send (hp : Sends tot [.ptr, .ptr, .i 64, .i 64, .i 64, .i 64, .i 64] f g) (h : InvAllSpec tot p f) : InvAllSpec tot p g :=
  fun m ap tp L e k n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    (h m ap tp L e k n i as ts h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12).send hp (by args_of [])

theorem CarrySpec.send (hp : Sends tot [.ptr, .ptr, .ptr, .ptr, .i 64] f g) (h : CarrySpec tot f) : CarrySpec tot g :=
  fun m rp ap bp cp n R1 R2 R3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    (h m rp ap bp cp n R1 R2 R3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12).send hp (by args_of [])

theorem ConvSpec.send (hp : Sends tot [.ptr, .ptr, .ptr, .i 64, .ptr, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64] f g)
    (h : ConvSpec tot p f) : ConvSpec tot p g :=
  fun m sp xp up vp un vn k us vs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
    hp _ m _ (by args_of []) (fun _ e => e.1) (h m sp xp up vp un vn k us vs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18)

theorem WholeSpec.send (hp : Sends tot [.ptr, .ptr, .i 64, .ptr, .i 64, .ptr] f g) (h : WholeSpec tot f) : WholeSpec tot g :=
  fun m rp up vp sp un vn u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    hp _ m _ (by args_of []) (fun _ e => ⟨_, e.1⟩) (h m rp up vp sp un vn u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17)
end

/-! ## The functions together -/

theorem Scal.of_sends {F : Nat} (h1 : Sends tot redFn.params (runFn tot T c F redFn) (c' (sym redName)))
    (h2 : Sends tot mulFnF.params (runFn tot T c F mulFnF) (c' (sym mulNameF)))
    (h3 : Sends tot montFn.params (runFn tot T c F montFn) (c' (sym montName)))
    (h4 : Sends tot shoupFn.params (runFn tot T c F shoupFn) (c' (sym shoupName))) : Scal tot c' :=
  ⟨fun _ _ hx hm => (redFn_spec F hx hm).send h1 (by args_of [redFn]),
    fun x w q p hx hq => (mulFnF_spec F hx hq).send h2 (by args_of [mulFnF]),
    fun f _ _ ha hb hp => (montFn_spec F f ha hb hp).send h3 (by args_of [montFn]),
    fun f _ hp hd => (shoupFn_spec F f hp hd).send h4 (by args_of [shoupFn])⟩

/-- **The functions meet their contracts together**, one level of calls above `c`, or over themselves. -/
theorem fftFns_next {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) {F : Nat} (hor : FftFns tot c ∨ c = c')
    (hz : ZeroT tot (c (sym "pg_limbs_zero")))
    (hs : ∀ fn ∈ fftFnsC, Sends tot fn.params (runFn tot T c F fn) (c' (sym fn.name))) : FftFns tot c' := by
  have scal : Scal tot c' := .of_sends (hs redFn (by simp [fftFnsC])) (hs mulFnF (by simp [fftFnsC])) (hs montFn (by simp [fftFnsC]))
    (hs shoupFn (by simp [fftFnsC]))
  have scal' : Scal tot c := hor.elim (·.scal) fun e => e ▸ scal
  have top : TopSpec tot (c' (sym topName)) := fun i hi => (topFn_spec F hi).send (hs topFn (by simp [fftFnsC])) (by args_of [topFn])
  have top' : TopSpec tot (c (sym topName)) := hor.elim (·.top) fun e => e ▸ top
  have lg : LgSpec tot (c' (sym lgName)) := fun i hi => (lgFn_spec F i hi).send (hs lgFn (by simp [fftFnsC])) (by args_of [lgFn])
  have lg' : LgSpec tot (c (sym lgName)) := hor.elim (·.lg) fun e => e ▸ lg
  have q4 := (bf4Fn_spec hT scal' F).send (hs bf4Fn (by simp [fftFnsC]))
  have q4' : QuadSpec tot bf4 (c (sym bf4Name)) := hor.elim (·.bf4) fun e => e ▸ q4
  have i4 := (bi4Fn_spec hT scal' F).send (hs bi4Fn (by simp [fftFnsC]))
  have i4' : QuadSpec tot bi4 (c (sym bi4Name)) := hor.elim (·.bi4) fun e => e ▸ i4
  have fwd := fun f hf => (fwdFn_spec (f := f) hf hT q4' F).send (hs fwdFn (by simp [fftFnsC]))
  have fwd' : ∀ f, PrimeOk f → FwdSpec tot f (c (sym fwdName)) := hor.elim (·.fwd) fun e => e ▸ fwd
  have fwd2 := fun f hf => (fwd2Fn_spec (f := f) hf hT scal' F).send (hs fwd2Fn (by simp [fftFnsC]))
  have fwd2' : ∀ f, PrimeOk f → Fwd2Spec tot f (c (sym fwd2Name)) := hor.elim (·.fwd2) fun e => e ▸ fwd2
  have inv := fun f hf => (invFn_spec (f := f) hf hT i4' top' F).send (hs invFn (by simp [fftFnsC]))
  have inv' : ∀ f, PrimeOk f → InvSpec tot f (c (sym invName)) := hor.elim (·.inv) fun e => e ▸ inv
  have inv2 := fun f hf => (inv2Fn_spec (f := f) hf hT scal' top' F).send (hs inv2Fn (by simp [fftFnsC]))
  have inv2' : ∀ f, PrimeOk f → Inv2Spec tot f (c (sym inv2Name)) := hor.elim (·.inv2) fun e => e ▸ inv2
  have roots := fun f hf => (rootsFn_spec (f := f) hf scal' F).send (hs rootsFn (by simp [fftFnsC]))
  have roots' : ∀ f, PrimeOk f → RootsSpec tot f (c (sym rootsName)) := hor.elim (·.roots) fun e => e ▸ roots
  have dbl := fun f hf => (dblFn_spec (f := f) hf hT scal' F).send (hs dblFn (by simp [fftFnsC]))
  have dbl' : ∀ f, PrimeOk f → DblSpec tot f (c (sym dblName)) := hor.elim (·.dbl) fun e => e ▸ dbl
  have table := fun f hf => (tableFn_spec (f := f) hf hT scal' (dbl' f hf) F).send (hs tableFn (by simp [fftFnsC]))
  have table' : ∀ f, PrimeOk f → TableSpec tot f (c (sym tableName)) := hor.elim (·.table) fun e => e ▸ table
  have point := fun f hf => (pointFn_spec (f := f) hf hT scal' F).send (hs pointFn (by simp [fftFnsC]))
  have point' : ∀ f, PrimeOk f → PointSpec tot f (c (sym pointName)) := hor.elim (·.point) fun e => e ▸ point
  have scale := fun f hf => (scaleFn_spec (f := f) hf hT scal' F).send (hs scaleFn (by simp [fftFnsC]))
  have scale' : ∀ f, PrimeOk f → ScaleSpec tot f (c (sym scaleName)) := hor.elim (·.scale) fun e => e ▸ scale
  have load := fun f hf => (loadFn_spec (f := f) hf hT scal' F).send (hs loadFn (by simp [fftFnsC]))
  have load' : ∀ f, PrimeOk f → LoadSpec tot f (c (sym loadName)) := hor.elim (·.load) fun e => e ▸ load
  have fwdAll := fun f hf => (fwdAllFn_spec (f := f) hf (fwd' f hf) (fwd2' f hf) F).send (hs fwdAllFn (by simp [fftFnsC]))
  have fwdAll' : ∀ f, PrimeOk f → FwdAllSpec tot f (c (sym fwdAllName)) := hor.elim (·.fwdAll) fun e => e ▸ fwdAll
  have invAll := fun f hf => (invAllFn_spec (f := f) hf (inv' f hf) (inv2' f hf) F).send (hs invAllFn (by simp [fftFnsC]))
  have invAll' : ∀ f, PrimeOk f → InvAllSpec tot f (c (sym invAllName)) := hor.elim (·.invAll) fun e => e ▸ invAll
  have fac : ∀ f, PrimeOk f → FacSpec tot f (c' (sym facName)) := fun f hf k hk =>
    (facFn_spec hf scal' F k hk).send (hs facFn (by simp [fftFnsC])) (by args_of [facFn])
  have fac' : ∀ f, PrimeOk f → FacSpec tot f (c (sym facName)) := hor.elim (·.fac) fun e => e ▸ fac
  have dig : DigSpec tot (c' (sym digName)) := fun x y p t h1 h2 h3 =>
    (digFn_spec scal' F x y p t h1 h2 h3).send (hs digFn (by simp [fftFnsC])) (by args_of [digFn])
  have dig' : DigSpec tot (c (sym digName)) := hor.elim (·.dig) fun e => e ▸ dig
  have carry := (carryFn_spec hT dig' F).send (hs carryFn (by simp [fftFnsC]))
  have carry' : CarrySpec tot (c (sym carryName)) := hor.elim (·.carry) fun e => e ▸ carry
  have conv := fun f hf => (convFn_spec (f := f) hf ⟨scal', hz, roots', table', load', fwdAll', point', invAll', fac', scale'⟩ F).send
    (hs convFn (by simp [fftFnsC]))
  have conv' : ∀ f, PrimeOk f → ConvSpec tot f (c (sym convName)) := hor.elim (·.conv) fun e => e ▸ conv
  have whole := (wholeFn_spec ⟨lg', top', conv', carry'⟩ F).send (hs wholeFn (by simp [fftFnsC]))
  exact ⟨scal, top, lg, q4, i4, fwd, fwd2, inv, inv2, roots, dbl, table, point, scale, load, fwdAll, invAll, fac, dig, carry, conv, whole⟩

/-- Functions that all fail meet the contracts of a run that may fail. -/
theorem fftFns_fail (h : ∀ fn ∈ fftFnsC, ∀ a m, c (sym fn.name) a m = .fail none) : FftFns false c := by
  have k : ∀ fn ∈ fftFnsC, ∀ a m (Q : MemoryState × Array RuntimeValue → Prop), Runs false (c (sym fn.name) a m) Q :=
    fun fn hf a m Q => .inl ⟨_, h fn hf a m⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x m _ _ M _; exact k redFn (by simp [fftFnsC]) _ _ _
  · intro x w q p _ _ M _; exact k mulFnF (by simp [fftFnsC]) _ _ _
  · intro f a b _ _ _ M _; exact k montFn (by simp [fftFnsC]) _ _ _
  · intro f w _ _ M _; exact k shoupFn (by simp [fftFnsC]) _ _ _
  · intro i _ M _; exact k topFn (by simp [fftFnsC]) _ _ _
  · intro i _ M _; exact k lgFn (by simp [fftFnsC]) _ _ _
  · unfold QuadSpec; intros; exact k bf4Fn (by simp [fftFnsC]) _ _ _
  · unfold QuadSpec; intros; exact k bi4Fn (by simp [fftFnsC]) _ _ _
  · intros; refine ⟨fun _ _ _ _ _ => [], ?_⟩; intros; exact k fwdFn (by simp [fftFnsC]) _ _ _
  · intros; refine ⟨fun _ _ _ _ => [], ?_⟩; intros; exact k fwd2Fn (by simp [fftFnsC]) _ _ _
  · intros; refine ⟨fun _ _ _ _ _ => [], ?_⟩; intros; exact k invFn (by simp [fftFnsC]) _ _ _
  · intros; refine ⟨fun _ _ _ _ => [], ?_⟩; intros; exact k inv2Fn (by simp [fftFnsC]) _ _ _
  · unfold RootsSpec; intros; exact k rootsFn (by simp [fftFnsC]) _ _ _
  · unfold DblSpec; intros; exact k dblFn (by simp [fftFnsC]) _ _ _
  · unfold TableSpec; intros; exact k tableFn (by simp [fftFnsC]) _ _ _
  · intros; refine ⟨fun _ _ => [], ?_⟩; intros; exact k pointFn (by simp [fftFnsC]) _ _ _
  · unfold ScaleSpec; intros; exact k scaleFn (by simp [fftFnsC]) _ _ _
  · intros; refine ⟨fun _ => [], ?_⟩; intros; exact k loadFn (by simp [fftFnsC]) _ _ _
  · unfold FwdAllSpec; intros; exact k fwdAllFn (by simp [fftFnsC]) _ _ _
  · unfold InvAllSpec; intros; exact k invAllFn (by simp [fftFnsC]) _ _ _
  · unfold FacSpec Gives; intros; exact k facFn (by simp [fftFnsC]) _ _ _
  · unfold DigSpec Gives; intros; exact k digFn (by simp [fftFnsC]) _ _ _
  · unfold CarrySpec; intros; exact k carryFn (by simp [fftFnsC]) _ _ _
  · unfold ConvSpec; intros; exact k convFn (by simp [fftFnsC]) _ _ _
  · unfold WholeSpec; intros; exact k wholeFn (by simp [fftFnsC]) _ _ _

end PureVeir.Proof.Mpn.Fft
