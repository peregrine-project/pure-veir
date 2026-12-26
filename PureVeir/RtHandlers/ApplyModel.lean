module

public import PureVeir.Proof.ApplyAgree
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic

/-!
# The model of `pg_apply_1` on pointers of every kind

VeIR's run of the emitted `pg_apply_1` stores its second argument as it is, poison included.
`applyOneFnP` is the Lean-runtime model of `pg_apply_1` with the second argument any pointer value
(`LLVM.Ptr`), stored as it is; on two pointers that are not poison it is `applyOneFn`
(`applyOneFnP_val`). Since the handler development the knots `knotCall2CE` and `knotCall2SE`
(`KnotRt.lean`) model `pg_apply_1` by `applyOneFnP`; this file comes before them.

* `applyOneFnP_runs_lit`: a run of `applyOneFnP` with VeIR's oracle and a pointer result is the
  model's run of the emitted `applyFnLit` with the masked oracle (the whole-program `applyOneFn_runs_lit` for
  every second argument);
* `applyLinkP_lit`: hence VeIR's run of a module whose `pg_apply_1` has the shapes of `applyFnLit`
  returns the same result;
* `applyOneFnP_le`: monotonicity in the oracle; `ApplyLinkCP`, `applyLinkCP_lit`: the forward link
  of `pg_apply_1` in the form the knots use (`ApplyLinkC` for `applyOneFnP`).
-/

@[expose] public section

namespace PureVeir.RtHandlers

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {vctx : WfIRContext OpCode}

/-- The body of `pg_apply_1(c, x)` with `x` any pointer value (`applyOneBody` with `.addr x` in
place of `.addr (.val x)`). -/
def applyOneBodyP (call : CallOracle) (ty16 tyPtr : TypeAttr) (c : Pointer) (x : LLVM.Ptr)
    (m : MemoryState) : Interp (MemoryState × RuntimeValue) := do
  let .int 16 (.val ar) ← m.llvmLoad (ptrAt (c.address.toNat + cloArityOff)) ty16 | .ub none
  let .int 16 (.val nf) ← m.llvmLoad (ptrAt (c.address.toNat + cloNumFixedOff)) ty16 | .ub none
  if nf.toNat + 1 < ar.toNat then
    let (m, d) ← m.alloc (UInt64.ofNat (cloObjOff nf.toNat + 8)) none
    let m ← m.memcpy d c (cloObjOff nf.toNat)
    let m ← m.llvmStore (ptrAt (d.address.toNat + cloNumFixedOff))
      (.int 16 (.val (BitVec.ofNat 16 (nf.toNat + 1))))
    let m ← m.llvmStore (ptrAt (d.address.toNat + cloObjOff nf.toNat)) (.addr x)
    return (m, .addr (.val d))
  else
    let (m, arr) ← m.alloc (UInt64.ofNat (8 * ar.toNat)) (some m.depth)
    let m ← m.memcpy arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * nf.toNat)
    let m ← m.llvmStore (ptrAt (arr.address.toNat + 8 * nf.toNat)) (.addr x)
    let .addr (.val fp) ← m.llvmLoad (ptrAt (c.address.toNat + cloFunOff)) tyPtr | .ub none
    let some s := m.globalAt? fp | .ub none
    let (m, rs) ← call s #[.addr (.val arr)] m
    let [r] := rs.toList | .fail none
    return (m, r)

/-- **`pg_apply_1` on pointers of every kind**: `applyOneFn` with the second argument any pointer
value. -/
def applyOneFnP (call : CallOracle) (ty16 tyPtr : TypeAttr) (args : Array RuntimeValue)
    (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val c), .addr x] => do
    let (m', r) ← applyOneBodyP call ty16 tyPtr c x { m with depth := m.depth + 1 }
    return (m'.popFrame m.depth, #[r])
  -- as in VeIR: the load of the arity through a poison closure pointer is
  -- undefined behaviour
  | [.addr .poison, .addr _] => .ub none
  | _ => .fail none

theorem applyOneBodyP_val (call : CallOracle) (ty16 tyPtr : TypeAttr) (c x : Pointer)
    (m : MemoryState) :
    applyOneBodyP call ty16 tyPtr c (.val x) m = applyOneBody call ty16 tyPtr c x m := rfl

/-- **On two pointers that are not poison, the repaired model is the Lean-runtime.** -/
theorem applyOneFnP_val (call : CallOracle) (ty16 tyPtr : TypeAttr) (c x : Pointer)
    (m : MemoryState) :
    applyOneFnP call ty16 tyPtr #[.addr (.val c), .addr (.val x)] m =
      applyOneFn call ty16 tyPtr #[.addr (.val c), .addr (.val x)] m := by
  simp only [applyOneFnP, applyOneFn, applyOneBodyP_val]

set_option maxRecDepth 200000 in
/-- **A run of the repaired model with a pointer result is a run of the model of `applyFnLit`**
(the whole-program `applyOneFn_runs_lit` for a second argument of every kind). -/
theorem applyOneFnP_runs_lit {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (c : Pointer) (x : LLVM.Ptr) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : applyOneFnP (interpretSym M) (T (.i 16)) (T .ptr) #[.addr (.val c), .addr x] m = .ok r)
    (hconf : ∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) :
    runFuncCFG T (maskOracle M T tyPtrAll) 2 applyFnLit #[.addr (.val c), .addr x] m = .ok r := by
  simp only [applyOneFnP] at h
  obtain ⟨⟨mb, rv⟩, hb, h⟩ := Interp.bind_eq_ok h
  simp only [Interp.pure_eq, Interp.ok.injEq] at h
  subst h
  generalize hmd : ({ m with depth := m.depth + 1 } : MemoryState) = md at hb
  simp only [applyOneBodyP] at hb
  obtain ⟨v1, hl1, hb⟩ := Interp.bind_eq_ok hb
  split at hb
  rotate_left
  · cases hb
  rename_i ar
  obtain ⟨v2, hl2, hb⟩ := Interp.bind_eq_ok hb
  split at hb
  rotate_left
  · cases hb
  rename_i nf
  simp only [runFuncCFG, applyFnLit, bindArgs, Option.map_some, Option.map]
  rw [hmd]
  simp only [cloArityOff, cloNumFixedOff] at hl1 hl2
  simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1, hl2, castSem,
    binopSem, Regs.int, LLVM.Int.zext, LLVM.Int.add, LLVM.Int.mul, LLVM.Int.icmp,
    LLVM.IntPred.fromNat, blockOf, bindInto, Id.run, LLVM.IntPred.eval, ult_cond]
  by_cases hcase : nf.toNat + 1 < ar.toNat
  · simp only [hcase, ite_true] at hb ⊢
    obtain ⟨⟨m1, d⟩, ha, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m2, hm, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m3, hs3, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m4, hs4, hb⟩ := Interp.bind_eq_ok hb
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hpa := mask_alloc hT halloc (BitVec.setWidth 64 nf * 8#64 + 24#64 + 8#64) md m1 d
      (by rw [size_partial]; exact ha)
    have hnf := nf.isLt
    have hmod : (nf.toNat * 8 + 24) % 18446744073709551616 = 24 + 8 * nf.toNat := by omega
    have hne : ¬ (24 + 8 * nf.toNat = 0) := by omega
    simp only [cloNumFixedOff] at hs3
    have hne' : ¬ (cloObjOff nf.toNat = 0) := by simp [cloObjOff]
    simp only [hpa, Interp.bind_ok, regs_set_apply, String.reduceEq, ite_true, ite_false,
      ↓reduceIte, List.toList_toArray, Array.toList, execOps, execOp, Option.some.injEq,
      len_partial, hne', hm, castSem, LLVM.Int.trunc, Id.run, trunc_partial, gepSem_lit, hs3,
      toInt_partial, gepDyn_addr, hs4, Bool.false_and, Bool.false_eq_true, ↓reduceDIte, Nat.reduceLT,
      true_and, and_true, and_self, dite_true, ofInt_add_addr]
  · simp only [hcase, ite_false] at hb ⊢
    obtain ⟨⟨m1, arr⟩, ha, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m2, hm, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨m3, hs3, hb⟩ := Interp.bind_eq_ok hb
    obtain ⟨vf, hlf, hb⟩ := Interp.bind_eq_ok hb
    split at hb
    rotate_left
    · cases hb
    rename_i fp
    split at hb
    rotate_left
    · cases hb
    rename_i sf hsf
    obtain ⟨⟨m4, rs⟩, hcall, hb⟩ := Interp.bind_eq_ok hb
    split at hb
    rotate_left
    · cases hb
    rename_i r4 hr4
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hrs : rs = #[r4] := by apply Array.ext'; simpa using hr4
    subst hrs
    have hc4 : ∀ rv ∈ (#[r4] : Array RuntimeValue).toList, rv.Conforms (T .ptr) := by
      intro rv hrv; exact hconf rv (by simpa using hrv)
    have hmc := mask_ok hcall hc4
    have hnf := nf.isLt
    simp only [cloObjOff, cloFunOff, Nat.mul_zero, Nat.add_zero] at hm hlf
    simp only at hs3 hcall hmc
    have hal : md.alloc ((⟨BitVec.setWidth 64 ar⟩ : UInt64) * OfNat.ofNat 8) (some md.depth) =
        .ok (m1, arr) := by
      rw [size_full']; exact ha
    by_cases h0 : 8 * nf.toNat = 0
    · have hm2 : m2 = m1 := by rw [h0, memcpy_zero] at hm; cases hm; rfl
      subst hm2
      rw [h0, Nat.add_zero] at hs3
      have h0' : nf.toNat * 8 % 18446744073709551616 = 0 := by omega
      simp only [Interp.bind_ok, h0', regs_set_apply, String.reduceEq, ite_true, ite_false,
        ↓reduceIte, execOps, execOp, Option.some.injEq, Id.run, gepSem_lit, hal, len_full, h0,
        toInt_full, ofInt_add_addr, hs3, hlf, hsf, hmc, binopSem, Regs.int, LLVM.Int.mul,
        ↓reduceDIte, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
        List.toArray, Nat.add_zero]
    · have hmod2 : nf.toNat * 8 % 18446744073709551616 = 8 * nf.toNat := by omega
      have hne2 : ¬ (8 * nf.toNat = 0) := h0
      simp only [Interp.bind_ok, hmod2, hne2, regs_set_apply, String.reduceEq, ite_true, ite_false,
        ↓reduceIte, execOps, execOp, Option.some.injEq, Id.run, gepSem_lit, hal, len_full,
        toInt_full, ofInt_add_addr, hm, hs3, hlf, hsf, hmc, binopSem, Regs.int, LLVM.Int.mul,
        ↓reduceDIte, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
        List.toArray, Nat.add_zero]


/-- **The forward link of the repaired model**: for a module whose `pg_apply_1` has the shapes of
`applyFnLit` and whose `pg_alloc` is `pgAlloc`, a run of `applyOneFnP` with VeIR's oracle and a
pointer result is VeIR's run of `pg_apply_1` (the whole-program `applyLinkC_lit` for `applyOneFnP`). -/
theorem applyLinkP_lit {M : ModuleEnv vctx} {T : MTy → TypeAttr} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (hsh : funcShapedA M T tyPtrAll applyFnLit L P = true)
    {args : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : applyOneFnP (interpretSym M) (T (.i 16)) (T .ptr) args m = .ok r)
    (hconf : ∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) :
    interpretSym M (sym "pg_apply_1") args m = .ok r := by
  have hargs : ∃ (c : Pointer) (x : LLVM.Ptr), args = #[.addr (.val c), .addr x] := by
    unfold applyOneFnP at h
    split at h
    · rename_i c x hl
      exact ⟨c, x, Array.ext' (by simpa using hl)⟩
    all_goals cases h
  obtain ⟨c, x, rfl⟩ := hargs
  have hfit : ArgsFitM T applyFnLit #[.addr (.val c), .addr x] := by
    refine ⟨rfl, fun j h1 h2 => ?_⟩
    match j, h1 with
    | 0, _ => exact conforms_addr ⟨pa, hT⟩ _
    | 1, _ => exact conforms_addr ⟨pa, hT⟩ _
  exact funcLinkMask_of_shapedA hsh _ _ 2 r hfit (applyOneFnP_runs_lit hT halloc c x m r h hconf)


/-- **A result of the Lean-runtime model is a result of the repaired one** (on any arguments: `applyOneFn`
returns only on two pointers that are not poison). -/
theorem applyOneFnP_of_ok {call : CallOracle} {ty16 tyPtr : TypeAttr} {args : Array RuntimeValue}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : applyOneFn call ty16 tyPtr args m = .ok r) : applyOneFnP call ty16 tyPtr args m = .ok r := by
  unfold applyOneFn at h
  split at h
  · rename_i c x hl
    have ha : args = #[.addr (.val c), .addr (.val x)] := Array.ext' (by simpa using hl)
    subst ha
    rw [applyOneFnP_val]
    unfold applyOneFn
    exact h
  · cases h

theorem applyOneBodyP_le {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) (ty16 tyPtr : TypeAttr)
    (c : Pointer) (x : LLVM.Ptr) (m : MemoryState) (r : MemoryState × RuntimeValue)
    (h : applyOneBodyP c₁ ty16 tyPtr c x m = .ok r) : applyOneBodyP c₂ ty16 tyPtr c x m = .ok r := by
  unfold applyOneBodyP at h ⊢
  obtain ⟨v1, h1, h⟩ := Interp.bind_eq_ok h
  rw [h1, Interp.bind_ok]
  split at h <;> try cases h
  obtain ⟨v2, h2, h⟩ := Interp.bind_eq_ok h
  rw [h2, Interp.bind_ok]
  split at h <;> try cases h
  split at h
  · rename_i hlt; rw [if_pos hlt]; exact h
  · rename_i hlt; rw [if_neg hlt]
    obtain ⟨⟨m3, arr⟩, h3, h⟩ := Interp.bind_eq_ok h
    rw [h3, Interp.bind_ok]
    dsimp only at h ⊢
    obtain ⟨v4, h4, h⟩ := Interp.bind_eq_ok h
    rw [h4, Interp.bind_ok]
    obtain ⟨v5, h5, h⟩ := Interp.bind_eq_ok h
    rw [h5, Interp.bind_ok]
    obtain ⟨v6, h6, h⟩ := Interp.bind_eq_ok h
    rw [h6, Interp.bind_ok]
    split at h <;> try cases h
    split at h <;> try cases h
    obtain ⟨⟨m7, rs⟩, h7, h⟩ := Interp.bind_eq_ok h
    rw [hle _ _ _ _ h7, Interp.bind_ok]
    exact h

/-- **Monotonicity of the repaired model in the oracle.** -/
theorem applyOneFnP_le {c₁ c₂ : CallOracle} (hle : OracleLe c₁ c₂) (ty16 tyPtr : TypeAttr)
    (args : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (h : applyOneFnP c₁ ty16 tyPtr args m = .ok r) : applyOneFnP c₂ ty16 tyPtr args m = .ok r := by
  unfold applyOneFnP at h ⊢
  split at h
  · rename_i c x hargs
    obtain ⟨v, h1, h⟩ := Interp.bind_eq_ok h
    rw [applyOneBodyP_le hle _ _ _ _ _ _ h1, Interp.bind_ok]
    exact h
  all_goals cases h

/-- The forward link of `pg_apply_1` for results that are pointers, for the repaired model
(`ApplyLinkC` with `applyOneFnP`). -/
def ApplyLinkCP (M : ModuleEnv vctx) (T : MTy → TypeAttr) : Prop :=
  ∀ args m r, applyOneFnP (interpretSym M) (T (.i 16)) (T .ptr) args m = .ok r →
    (∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) →
    interpretSym M (sym "pg_apply_1") args m = .ok r

/-- **`ApplyLinkCP` from two checks**: the shapes of the parsed `pg_apply_1` against `applyFnLit`,
with `pg_alloc` the external of the module (`applyLinkC_lit` for the repaired model). -/
theorem applyLinkCP_lit {M : ModuleEnv vctx} {T : MTy → TypeAttr} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (hsh : funcShapedA M T tyPtrAll applyFnLit L P = true) : ApplyLinkCP M T :=
  fun _ _ _ h hc => applyLinkP_lit hT halloc hsh h hc

/-- On two pointers that are not poison, `ApplyLinkCP` is `ApplyLinkC`'s clause. -/
theorem ApplyLinkCP.val {M : ModuleEnv vctx} {T : MTy → TypeAttr} (h : ApplyLinkCP M T)
    (c x : Pointer) (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (hr : applyOneFn (interpretSym M) (T (.i 16)) (T .ptr) #[.addr (.val c), .addr (.val x)] m = .ok r)
    (hc : ∀ rv ∈ r.2.toList, rv.Conforms (T .ptr)) :
    interpretSym M (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m = .ok r :=
  h _ _ _ (by rw [applyOneFnP_val]; exact hr) hc

end PureVeir.RtHandlers
