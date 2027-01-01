module

public import PureVeir.Proof.RcFrontT.Join
public import PureVeir.Proof.RcFrontT.Dec
public import PureVeir.Proof.RcFront.KnotW
public import PureVeir.Proof.Arena.KnotRM
public import PureVeir.Proof.RcMain.KnotP
public import PureVeir.Proof.RcFree.Knot
public import PureVeir.Proof.RcRet.Knot
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The limit of the model's knot

`limK rt T t`: the oracle that answers what the knot of the model's world (`knotR pgAlloc wFree rt`, no reuse of
addresses) answers at some call depth and fuel. It is well defined, because more depth and more fuel keep the outcome
(`knotR_mono`). It runs `pg_inc`, `pg_dec` and the functions of the table (`limK_inc`, `limK_dec`, `limK_tab`), and what it
returns the knot returns at some depth and fuel (`limK_ok`). So the simulation for runs that return, which speaks about
one oracle, gives a run of the knot that returns.

`callSpecCB_of_declJ`: the specification of a declaration with borrowed parameters from its body, for such an oracle.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Bor

open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcMain.Free.Bor (wFree_eq)
open PureVeir.Proof.RcMain (fueled)
open PureVeir.Proof.RcMain.Live.Bor (BorB)
open PureVeir.Proof.RcLink (TOK)
open PureVeir.Proof.Arena (wFree NumB knotR knotR_fix knotR_mono rcGR extR tabR)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof

variable {T : MTy → TypeAttr}

section
variable [NumB]

/-- The knot at the depth and the fuel `N`. -/
noncomputable def chK (rt : CallOracle) (T : MTy → TypeAttr) (t : List (ByteArray × MFunc)) (N : Nat) : CallOracle :=
  knotR pgAlloc wFree rt (fun _ g => g) T N (fueled N t) N

open Classical in
/-- **The limit of the knot.** -/
noncomputable def limK (rt : CallOracle) (T : MTy → TypeAttr) (t : List (ByteArray × MFunc)) : CallOracle :=
  fun s a m => if h : ∃ N, chK rt T t N s a m ≠ .fail none then chK rt T t (Classical.choose h) s a m else .fail none

variable {rt : CallOracle} {t : List (ByteArray × MFunc)}

theorem chK_mono {N N' : Nat} (h : N ≤ N') : OFLe (chK rt T t N) (chK rt T t N') := knotR_mono h h h

theorem limK_of {N : Nat} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    (h : chK rt T t N s a m ≠ .fail none) : limK rt T t s a m = chK rt T t N s a m := by
  classical
  have he : ∃ N, chK rt T t N s a m ≠ .fail none := ⟨N, h⟩
  simp only [limK, he, dite_true]
  rw [((chK_mono (Nat.le_max_left N (Classical.choose he)) s a m).resolve_left h),
    ((chK_mono (Nat.le_max_right N (Classical.choose he)) s a m).resolve_left (Classical.choose_spec he))]

theorem limK_ge {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} (h : limK rt T t s a m ≠ .fail none) :
    ∃ N, ∀ n, N ≤ n → chK rt T t n s a m = limK rt T t s a m := by
  classical
  by_cases he : ∃ N, chK rt T t N s a m ≠ .fail none
  · obtain ⟨N, hN⟩ := he
    exact ⟨N, fun n hn => by rw [limK_of hN]; exact ((chK_mono hn s a m).resolve_left hN).symm⟩
  · exact absurd (by simp only [limK, he, dite_false]) h

theorem limK_stable : Stable (chK rt T t) (limK rt T t) := fun _ _ _ h => limK_ge h

/-- **What the limit returns, the knot returns.** -/
theorem limK_ok {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : limK rt T t s a m = .ok r) : ∃ N, chK rt T t N s a m = .ok r := by
  obtain ⟨N, hN⟩ := limK_ge (rt := rt) (T := T) (t := t) (s := s) (a := a) (m := m) (by rw [h]; simp)
  exact ⟨N, by rw [hN N (Nat.le_refl _), h]⟩

theorem limK_of_ok {N : Nat} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : chK rt T t N s a m = .ok r) : limK rt T t s a m = .ok r := by
  rw [limK_of (by rw [h]; simp), h]

/-- A run of a function with the limit is a run with every knot from some depth on. -/
theorem run_limK {fn : MFunc} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : runFuncCFG T (limK rt T t) 0 fn a m = .ok r) :
    ∃ N, ∀ c F, OFLe (chK rt T t N) c → N ≤ F → PureVeir.Proof.runFuncCFG T c F fn a m = .ok r := by
  obtain ⟨F₀, h0⟩ := runFuncCFG_lim h
  obtain ⟨N, hN⟩ := runFuncCFG_cont limK_stable F₀ fn a m (by rw [h0]; simp)
  refine ⟨max N F₀, fun c F hc hF => ?_⟩
  have h1 := hN (max N F₀) (Nat.le_max_left _ _)
  rw [h0] at h1
  exact (Arena.run_mono hc (Nat.le_trans (Nat.le_max_right N F₀) hF) fn a m).ok_of h1

theorem chK_fix (N : Nat) (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) :
    chK rt T t N s a m = rcGR pgAlloc wFree T N (extR pgAlloc wFree rt (fun _ g => g) T N (fueled N t) N)
      (chK rt T t N) s a m := knotR_fix N s a m

/-! ## The functions of the reference counting -/

theorem sne {a b : String} (h : a ≠ b) : sym a ≠ sym b := fun e => h (sym_inj e)

theorem limK_dec {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : runFuncCFG T (limK rt T t) 0 decFnNLit a m = .ok r) : limK rt T t (sym "pg_dec") a m = .ok r := by
  obtain ⟨N, hN⟩ := run_limK h
  refine limK_of_ok (N := N) ?_
  rw [chK_fix]
  simp only [rcGR, ite_true]
  exact hN _ _ (fun _ _ _ => .inr rfl) (by omega)

theorem limK_inc {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : runFuncCFG T (limK rt T t) 0 incFnLit a m = .ok r) : limK rt T t (sym "pg_inc") a m = .ok r := by
  obtain ⟨N, hN⟩ := run_limK h
  refine limK_of_ok (N := N) ?_
  rw [chK_fix]
  simp only [rcGR, ite_eq_right (sne (show "pg_inc" ≠ "pg_dec" by decide)), ite_true]
  exact hN _ _ (fun _ _ _ => .inr rfl) (by omega)

/-- A symbol that every knot answers alike. -/
theorem limK_const {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {y : Interp (MemoryState × Array RuntimeValue)} (h : ∀ N, chK rt T t (N + 1) s a m = y) : limK rt T t s a m = y := by
  by_cases hy : y = .fail none
  · by_cases hl : limK rt T t s a m = .fail none
    · rw [hl, hy]
    · obtain ⟨N, hN⟩ := limK_ge hl
      rw [← hN (N + 1) (Nat.le_succ N), h]
  · rw [limK_of (N := 1) (by rw [h]; exact hy), h]

theorem limK_free (a : Array RuntimeValue) (m : MemoryState) : limK rt T t (sym "pg_free") a m = wFree a m :=
  limK_const fun N => by
    rw [chK_fix]
    simp only [rcGR, ite_eq_right (sne (show "pg_free" ≠ "pg_dec" by decide)),
      ite_eq_right (sne (show "pg_free" ≠ "pg_inc" by decide)), ite_true]

theorem limK_alloc (a : Array RuntimeValue) (m : MemoryState) : limK rt T t (sym "pg_alloc") a m = pgAlloc a m :=
  limK_const fun N => by
    rw [chK_fix]
    simp only [rcGR, ite_eq_right (sne (show "pg_alloc" ≠ "pg_dec" by decide)),
      ite_eq_right (sne (show "pg_alloc" ≠ "pg_inc" by decide)),
      ite_eq_right (sne (show "pg_alloc" ≠ "pg_free" by decide)), ite_true]

theorem chK_ext {s : ByteArray} (N : Nat) (h1 : s ≠ sym "pg_inc") (h2 : s ≠ sym "pg_dec") (h3 : s ≠ sym "pg_free")
    (h4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue) (m : MemoryState) :
    chK rt T t N s a m = extR pgAlloc wFree rt (fun _ g => g) T N (fueled N t) N s a m := by
  rw [chK_fix]
  simp only [rcGR, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- A symbol that is not in the table is answered by the runtime. -/
theorem limK_rt {s : ByteArray} (h1 : s ≠ sym "pg_inc") (h2 : s ≠ sym "pg_dec") (h3 : s ≠ sym "pg_free")
    (h4 : s ≠ sym "pg_alloc") (hf : ∀ N, (fueled N t).find? (fun q => q.1 == s) = none) : limK rt T t s = rt s := by
  funext a m
  exact limK_const fun N => by rw [chK_ext _ h1 h2 h3 h4]; simp only [extR, tabR, hf]

/-- **What a function of the table returns with the limit, the limit returns.** -/
theorem limK_tab {s : ByteArray} {fn : MFunc} (h1 : s ≠ sym "pg_inc") (h2 : s ≠ sym "pg_dec") (h3 : s ≠ sym "pg_free")
    (h4 : s ≠ sym "pg_alloc") (hf : ∀ N, (fueled N t).find? (fun q => q.1 == s) = some (s, N, fn))
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : runFuncCFG T (limK rt T t) 0 fn a m = .ok r) : limK rt T t s a m = .ok r := by
  obtain ⟨N, hN⟩ := run_limK h
  refine limK_of_ok (N := N + 1) ?_
  rw [chK_ext _ h1 h2 h3 h4]
  simp only [extR, tabR, hf]
  exact hN _ _ (knotR_mono (Nat.le_succ N) (Nat.le_succ N) (Nat.le_refl N)) (Nat.le_succ N)

/-! ## The premises of the simulation -/

theorem limK_runsInc : RunsAt T (limK rt T t) "pg_inc" incFnLit := fun _ _ _ _ _ h _ => limK_inc h

theorem limK_runsDec [NumM] [NoArr] (ho : NumM.old = false) : RunsAt T (limK rt T t) "pg_dec" decM := fun _ _ _ _ _ h _ => by
  have hd : decM = decFnNLit := decM_new ho
  rw [hd] at h; exact limK_dec h

theorem limK_freeOK [NumM] (hal : NumM.al) (hFB : RcRet.FreeBigOK (rt (sym "pg_free_big")))
    (hf : ∀ N, (fueled N t).find? (fun q => q.1 == sym "pg_free_big") = none) : FreeOK (limK rt T t) := by
  refine ⟨fun args m ha => ?_, fun _ => ?_⟩
  · rw [limK_free]; exact wFree_eq hal ha m
  · rw [limK_rt (sne (by decide)) (sne (by decide)) (sne (by decide)) (sne (by decide)) hf]; exact hFB

theorem limK_cnt [LimB] [NumM] {N : NatRep} (hC : RtCnt N rt)
    (hf : ∀ s ∈ cntNames, ∀ n, (fueled n t).find? (fun q => q.1 == sym s) = none) : RtCnt N (limK rt T t) := by
  have k : ∀ s ∈ cntNames, limK rt T t (sym s) = rt (sym s) := fun s hs => by
    have hn : ∀ s ∈ cntNames, s ≠ "pg_inc" ∧ s ≠ "pg_dec" ∧ s ≠ "pg_free" ∧ s ≠ "pg_alloc" := by decide
    obtain ⟨n1, n2, n3, n4⟩ := hn s hs
    exact limK_rt (sne n1) (sne n2) (sne n3) (sne n4) (hf s hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o => ?_, fun e he => ?_⟩
  · rw [k _ (by decide)]; exact hC.add
  · rw [k _ (by decide)]; exact hC.sub
  · rw [k _ (by decide)]; exact hC.mul
  · rw [k _ (by decide)]; exact hC.div
  · rw [k _ (by decide)]; exact hC.mod
  · rw [k _ (by decide)]; exact hC.eq
  · rw [k _ (by decide)]; exact hC.lt
  · rw [k _ (by decide)]; exact hC.le
  · rw [k _ (by decide)]; exact hC.word
  · rw [k _ (by decide)]; exact hC.ovf
  · rw [k _ (by decide)]; exact hC.shiftr
  · rw [k _ (by cases o <;> decide)]; exact hC.bit o
  · rw [k _ (RcMain.Free.natCalls_cntNames he)]; exact hC.calls e he

end

/-! ## A declaration -/

variable {call : CallOracle} [NumM] [LiveB] [LimB]

/-- **`CallSpecCB` from the declaration theorem**: a declaration compiled by `compileDecl` to `fn`, called through an
    oracle that returns what `fn` returns. -/
theorem callSpecCB_of_declJ (hT : TOK T) [NoArr] (ho : NumM.old = false)
    (hinc : RunsAt T call "pg_inc" incFnLit) (hdec : RunsAt T call "pg_dec" decM) (hfree : FreeOK call)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd false = .ok (fn, ms'))
    (hfn : ∀ a m r, runFuncCFG T call 0 fn a m = .ok r → call (sym (mangle (nameStr f))) a m = .ok r)
    {Bf : List IVal → Bud} {Pre : List IVal → Prop} {fl : List Bool} {Y : List FVarId}
    (hfl : fl.length = fd.params.size) (hY : ∀ y ∈ Y, y ∈ declParams fd → y ∈ selF fl (declParams fd))
    (hF : ∀ (vs : List IVal), vs.length = fd.params.size → Pre vs → ∀ k,
      RCFragJ R Pg call Y [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] (Bf vs) body) :
    CallSpecCB R Pg call f fl Bf Pre := by
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hTp⟩ := id hT.ptr
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hbor hch hcl hbud hpre => ?_⟩
  obtain ⟨r, hrun, w, ⟨kf, hev⟩, rv, hr2, U', p, hp, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext⟩, hch', hcl', hb', -⟩ :=
    compileDecl_cntJ_correct hT8 hT32 hT16 hTp ho hinc hdec hfree hal hbody htys hobj hr hself hnd hc
      rfl (hF vs (by omega) hpre) hY (by omega) (by omega) has hv hinv hgl hrel hbor hch hcl hbud 0
  have hrw' : RObj R m₀' w p := by
    subst hp
    have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
    have h0 : RObj R m₀' w (UInt64.ofNat p).toNat := hrw
    rwa [e] at h0
  refine ⟨r, hfn _ _ _ hrun, w, ⟨kf + 1, ?_⟩, hrw'.firstClass, p, by rw [hr2, hp], hplt, U', m₀', D', G', hv', hinv',
    hext, hrw', hch', hcl', hb'⟩
  have hsz : (fd.params.size == vs.length) = true := by simp; omega
  simp only [callDecl, hd, hbody, hsz, ite_true]
  exact hev

end PureVeir.Proof.RcRet.Bor
