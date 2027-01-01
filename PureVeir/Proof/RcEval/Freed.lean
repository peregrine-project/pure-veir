module

public import PureVeir.Proof.RcEval.Sound
public import PureVeir.Proof.RcNumRt.MainCnt
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The run theorem without the second alternative

`freedB x n`: the evaluator returned the number `n` and only its objects are live. `eval_freed`: **if the evaluator,
started at `nextBase`, passes this check, VeIR's run returns `n` and leaves only the result allocated** (`RunFreed`,
the conclusion of `rcCnt_interp`). `linkedN_of_module`: the table of the runtime and of the program is linked to the
parsed module, from the check `numShapesB` of `rcCnt_module`.
-/

@[expose] public section

namespace PureVeir.Proof.RcEval

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.RcLink
open PureVeir.Proof.RcMain.Free (cntRep CntObj CNum RunFreed numWord idxs idxs_num cntMode decFnNLit)
open PureVeir.Proof.RcMain.Free.CntLink PureVeir.Proof.RcMain
open PureVeir.Proof.Mpn.Cnt (cntStart cntFns)
open Lean Lean.Compiler.LCNF

attribute [local instance] cntStart cntMode

/-- `a` is a number object with count 1 and value `n`, whose digits start the object `(d, s)`. -/
def digB (k : KM) (a d s n : Nat) : Bool :=
  Nat.beq (a % 2) 0 && !Nat.beq d a && decide (k.load a 4 = some 1) && decide (k.load (a + 4) 3 = some 0) &&
  decide (k.load (a + 7) 1 = some 250) && decide (k.load (a + 8) 1 = some 0) &&
  decide (k.load (a + 24) 8 = some d) &&
  match k.load (a + 16) 8 with
  | some l => Nat.ble 1 l && Nat.ble (8 * l) s && match k.words d l with
    | some ls => Nat.beq (lval ls) n && decide (ls.getLast? ≠ some 0)
    | none => false
  | none => false

/-- The only live objects are the number object `a` and its digits. -/
def numB (k : KM) (a n : Nat) : Bool :=
  match k.live with
  | [(b₁, s₁), (b₂, s₂)] =>
    (Nat.beq b₁ a && Nat.ble 32 s₁ && digB k a b₂ s₂ n) || (Nat.beq b₂ a && Nat.ble 32 s₂ && digB k a b₁ s₁ n)
  | _ => false

/-- The evaluator returned the number `n`, and only the result is live. -/
def freedB (x : Option (KV × KM)) (n : Nat) : Bool :=
  match x with
  | some (.p a, k) => if n < 2 ^ 63 then Nat.beq a (2 * n + 1) && k.live.isEmpty else numB k a n
  | _ => false

variable {n₀ d₀ B : Nat} {k : KM} {m : MemoryState}

/-- Two objects do not have one base. -/
theorem MR.base_inj (h : MR n₀ d₀ B k m) {i j : Nat} {o o' : MemoryObject} (hi : n₀ ≤ i) (ho : m.objects[i]? = some o)
    (ho' : m.objects[j]? = some o') (hb : o'.base.toNat = o.base.toNat) : j = i := by
  rcases Nat.lt_trichotomy j i with hji | hji | hji
  · have := h.sep j i o' o hji hi ho' ho; omega
  · exact hji
  · have := h.sep i j o o' hji (by omega) ho ho'; omega

theorem MR.excl (h : MR n₀ d₀ B k m) {i a s : Nat} (hi : n₀ ≤ i) (hobj : ObjAt m i a s) (j : Nat) (o : MemoryObject)
    (ho : m.objects[j]? = some o) (hj : j ≠ i) : o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat := by
  obtain ⟨o', ho', -, -, rfl, rfl, -⟩ := hobj
  rcases Nat.lt_or_gt_of_ne hj with hji | hji
  · have := h.sep j i o o' hji hi ho ho'; omega
  · have := h.sep i j o' o hji (by omega) ho' ho; omega

/-- A live heap object of the run is in the list. -/
theorem MR.mem_live (h : MR n₀ d₀ B k m) {i : Nat} {o : MemoryObject} (hi : n₀ ≤ i) (ho : m.objects[i]? = some o)
    (hl : o.live = true) : (o.base.toNat, o.size) ∈ k.live :=
  (h.live _ _).mpr ⟨i, hi, o, ho, hl, h.heap i o hi ho, rfl, rfl, (h.inv.2 o (Array.mem_of_getElem? ho)).1⟩

theorem freed_box (h : MR n₀ d₀ B k m) {n : Nat} (hn : n < 2 ^ 63) (hl : k.live = []) :
    RunFreed n₀ n (m, #[.addr (.val (ptrAt (2 * n + 1)))]) := by
  refine ⟨2 * n + 1, by omega, rfl, h.inv, .inl ⟨hn, rfl⟩, .inl ⟨hn, rfl, fun i o ho hi _ => ?_⟩⟩
  cases hc : o.live with
  | false => rfl
  | true => have := h.mem_live hi ho hc; rw [hl] at this; cases this

theorem freed_num (h : MR n₀ d₀ B k m) {a s d t n : Nat} (hn : 2 ^ 63 ≤ n) (hs : 32 ≤ s) (h1 : (a, s) ∈ k.live)
    (h2 : (d, t) ∈ k.live) (hall : ∀ x ∈ k.live, x = (a, s) ∨ x = (d, t)) (hd : digB k a d t n = true) :
    RunFreed n₀ n (m, #[.addr (.val (ptrAt a))]) := by
  unfold digB at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩ := hd
  have e1 := Nat.eq_of_beq_eq_true e1
  have e2 : d ≠ a := fun hc => by rw [hc, Nat.beq_refl] at e2; cases e2
  split at e8
  · rename_i l hl
    simp only [Bool.and_eq_true, Nat.ble_eq] at e8
    obtain ⟨⟨e8, e9⟩, e10⟩ := e8
    split at e10
    · rename_i ls hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e10
      obtain ⟨e10, e11⟩ := e10
      have e10 := Nat.eq_of_beq_eq_true e10
      obtain ⟨i, hi, oi⟩ := (h.live a s).mp h1
      obtain ⟨j, hj, oj⟩ := (h.live d t).mp h2
      have ha := h.low a s h1
      have hd0 := h.low d t h2
      obtain ⟨w1, w2, w3⟩ := words_br h.bytes hw
      obtain ⟨o, ho, o1, o2, o3, o4, o5⟩ := id oi
      obtain ⟨p, hp, p1, p2, p3, p4, p5⟩ := id oj
      have hij : j ≠ i := fun hc => by subst hc; rw [ho] at hp; cases hp; omega
      have c1 := (h.load e3).1
      have c2 := (h.load e4).1
      have c3 := (h.load e5).1
      have c4 := (h.load e6).1
      have c5 := (h.load e7).1
      have c6 := (h.load hl).1
      have hdig : LimbsAt m d ls := ⟨⟨p, Array.mem_of_getElem? hp, p1, p2, by omega, by omega, by omega⟩, w2, w3⟩
      have hhold : HeapHolds m a 32 := ⟨o, Array.mem_of_getElem? ho, o1, o2, by omega, by omega, by omega⟩
      refine ⟨a, by omega, rfl, h.inv, .inr ⟨hn, hn, d, ls, ⟨e1, hhold, c3, c4, by rw [w1]; exact c6, c5, hdig, hd0.1⟩,
        ⟨w2, e11⟩, e10⟩, .inr ⟨hn, ⟨a, [numWord j], i, s⟩, rfl, ?_, ?_⟩⟩
      · refine ⟨e1, by show a ≠ 0; omega, hs, oi, fun j' o' h1' h2' _ _ _ => h.base_inj hi ho h1' (h2'.trans o3.symm),
          BytesVal.of_scalarAt c1, BytesVal.of_scalarAt c3, BytesVal.of_scalarAt c2,
          fun j' o' h1' h2' _ => h.excl hi oi j' o' h1' h2',
          ⟨j, d, t, d, l, rfl, hij, oj, BytesVal.of_scalarAt c6, BytesVal.of_scalarAt c5, ⟨e8, Nat.le_refl _, by omega⟩,
            fun j' o' h1' h2' _ => h.excl hj oj j' o' h1' h2'⟩, fun _ => ⟨j, d, t, rfl, oj, BytesVal.of_scalarAt c5, fun h => h.elim⟩⟩
      · intro i' o' h1' h2' _ h3'
        rw [idxs_num rfl]
        have hbase : ∀ {x y : Nat}, (o'.base.toNat, o'.size) = (x, y) → o'.base.toNat = x := fun h => (Prod.mk.inj h).1
        rcases hall _ (h.mem_live h2' h1' h3') with hc | hc
        · rw [h.base_inj hi ho h1' ((hbase hc).trans o3.symm)]; simp
        · rw [h.base_inj hj hp h1' ((hbase hc).trans p3.symm)]; simp
    · cases e10
  · cases e8

/-- **The check of the evaluator's result gives the conclusion of the run theorem.** -/
theorem freedB_sound (h : MR n₀ d₀ B k m) {v : KV} {rv : RuntimeValue} (hv : VR v rv) {n : Nat}
    (hf : freedB (some (v, k)) n = true) : RunFreed n₀ n (m, #[rv]) := by
  unfold freedB at hf
  split at hf
  · rename_i a k1 he
    cases he
    obtain ⟨-, rfl⟩ := hv
    split at hf
    · rename_i hn
      simp only [Bool.and_eq_true] at hf
      obtain rfl := Nat.eq_of_beq_eq_true hf.1
      exact freed_box h hn (List.isEmpty_iff.mp hf.2)
    · rename_i hn
      unfold numB at hf
      split at hf
      · rename_i b₁ s₁ b₂ s₂ hl
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hf
        rcases hf with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
        · obtain rfl := Nat.eq_of_beq_eq_true h1
          exact freed_num h (by omega) h2 (by simp [hl]) (by simp [hl]) (fun x hx => by simpa [hl] using hx) h3
        · obtain rfl := Nat.eq_of_beq_eq_true h1
          exact freed_num h (by omega) h2 (by simp [hl]) (by simp [hl])
            (fun x hx => by rw [hl] at hx; simp at hx; exact hx.symm) h3
      · cases hf
  · cases hf

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}

/-- **If the evaluator returns the number `n` and leaves only it live, VeIR's run does.** There is no second
    alternative. The start memory enters with `nextBase` and the heap limit only. -/
theorem eval_freed (hT : TOK T) (hM : RcHandlers M) {P : List MFunc} (hP : Linked M T P)
    {f : String} {F l n base lim : Nat} (hK : EvalKernels M lim)
    (he : freedB (evalCall P F l f [] ⟨base, base, lim, 0, []⟩) n = true)
    {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m) (hb : m.nextBase = base) (h1 : lim ≤ 2 ^ 64)
    (h2 : lim ≤ m.heapLimit) :
    ∃ r, interpretSym M (sym f) #[] m = .ok r ∧ RunFreed m.objects.size n r := by
  cases hc : evalCall P F l f [] ⟨base, base, lim, 0, []⟩ with
  | none => rw [hc] at he; cases he
  | some x =>
    obtain ⟨v, k⟩ := x
    rw [hc] at he
    obtain ⟨m', rv, h3, h4, h5, -⟩ := evalCall_sound (rvs := []) hT hM hK hP hc trivial
      (mr_start hinv hb h1 h2 hnla) (Nat.le_refl _)
    exact ⟨_, h3, freedB_sound h5 h4 he⟩

/-! ## The table -/

/-- The calls of the program and of the runtime, in the functions with the table `t`, have the result types of the
    shape checks. -/
def tyB (t : List (ByteArray × MFunc)) (Q : List MFunc) : Bool :=
  (Q.all fun fn => fnTy (tyFor (fueled 0 t) fn) fn) && cntFns.all fun fn => fnTy cntTy fn

/-- **The table of a program and the runtime is linked**, from the shape checks of `rcCnt_interp`. -/
theorem linkedN {ds : List (Decl .impure)} {Cs Bs : List Name} (hrun : cntShapesB M T = true)
    (hsh : rcShapesNB M T ds Cs Bs = true) {Q : List MFunc} (hQ : ∀ fn ∈ Q, fn ∈ bodiesN ds Cs Bs)
    (hty : tyB (tableC ds Cs Bs) Q = true) : Linked M T (Q ++ cntFns) := by
  simp only [tyB, Bool.and_eq_true, List.all_eq_true] at hty
  intro fn hfn
  rcases List.mem_append.mp hfn with h | h
  · exact ⟨_, funcLinkMask_of_shaped (shapedB_sound (List.all_eq_true.mp hsh fn (hQ fn h))), hty.1 fn h⟩
  · exact ⟨cntTy, funcLinkMask_of_shaped
      (funcShapedA_sound' (cntFns_noInd fn h) (List.all_eq_true.mp hrun fn h)), hty.2 fn h⟩

/-- The table with the literals `L` for the compiled declarations. The kernel cannot run the emitter. -/
def tableL (ds : List (Decl .impure)) (Cs Bs : List Name) (L : List MFunc) : List (ByteArray × MFunc) :=
  List.zipWith (fun d fn => (sym (mangle (nameStr d.name)), fn)) ds L ++ (tableC ds Cs Bs).drop ds.length

/-- The functions that the evaluator runs for a program, without the number runtime. -/
def codeL (ds : List (Decl .impure)) (Cs Bs : List Name) (L : List MFunc) : List MFunc :=
  (tableL ds Cs Bs L).map (·.2) ++ [incFnLit, decFnNLit]

theorem tableL_eq {ds : List (Decl .impure)} {Cs Bs : List Name} {L : List MFunc}
    (h : ds.map (compC (progC ds)) = L.map some) : tableL ds Cs Bs L = tableC ds Cs Bs := by
  have key : ∀ (c : Decl .impure → Option MFunc) (xs : List (Decl .impure)) (L : List MFunc),
      xs.map c = L.map some → List.zipWith (fun d fn => (sym (mangle (nameStr d.name)), fn)) xs L =
        xs.map fun d => (sym (mangle (nameStr d.name)), (c d).getD default) := by
    intro c xs
    induction xs with
    | nil => intro L _; rfl
    | cons d xs ih =>
      intro L hL
      cases L with
      | nil => cases hL
      | cons fn L =>
        simp only [List.map_cons, List.cons.injEq] at hL
        rw [List.zipWith_cons_cons, List.map_cons, ih L hL.2, hL.1]; rfl
  unfold tableL
  rw [key _ _ _ h]
  unfold tableC
  rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append]

/-- **The run theorem of `compileProgRCN` without the second alternative**: the hypotheses of `rcCnt_module` on the
    module, literals `L` for the compiled declarations, and a run of the evaluator that returns `n` in place of the
    hypotheses on the program and the λpure run. -/
theorem rcCnt_returns (hT : TOK T) (hM : RcHandlers M) {ds : List (Decl .impure)}
    {Cs Bs : List Name} {L : List MFunc} {root : Name} {roots : List Name} {C : Compiled}
    (hlit : ds.map (compC (progC ds)) = L.map some) (hC : compileProgRCN (progC ds) roots = .ok C)
    (hmod : rcModNB ds Cs Bs C = true) (hsh : numShapesB M T ds Cs Bs C = true)
    (hty : tyB (tableL ds Cs Bs L) (codeL ds Cs Bs L) = true) {F l n base lim : Nat} (hK : EvalKernels M lim)
    (he : freedB (evalCall (codeL ds Cs Bs L ++ cntFns) F l (mangle (nameStr root)) [] ⟨base, base, lim, 0, []⟩) n =
      true) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m) (hb : m.nextBase = base) (h1 : lim ≤ 2 ^ 64)
    (h2 : lim ≤ m.heapLimit) :
    ∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size n r := by
  refine eval_freed hT hM (linkedN (cntShapesB_of_module hC hsh) (rcShapesNB_of_module hmod hsh) ?_
    (tableL_eq (Cs := Cs) (Bs := Bs) hlit ▸ hty)) hK he hinv hnla hb h1 h2
  intro fn hfn
  unfold codeL at hfn
  rw [tableL_eq hlit] at hfn
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfn
  simp only [bodiesN, List.mem_cons]
  rcases hfn with h | h | h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)

end PureVeir.Proof.RcEval
