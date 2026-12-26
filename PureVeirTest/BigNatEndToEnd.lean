import PureVeirTest.RtWitness

/-!
# End to end through the runtime: `ovf = dbl (2^62) = 2^63`

`dbl x = x + x` on the box of `2^62`: the emitted `Nat.add` finds the sum `2^63` too large for a
box and calls `lean_big_usize_to_nat`. With the witness runtime of `RtWitness.lean` as the
module's externals, the model run (`knotCallSE`) terminates (symbolic execution, the runtime call
included), so part (ii) of `pure_veir_correctSR` applies: VeIR's interpretation of `ovf` returns
a runtime number object (`NatObj NW`) of value `2^63`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.BigNatEndToEnd

open PureVeirTest.SimNonVacuity PureVeirTest.MainNonVacuity PureVeirTest.MainBNonVacuity
open PureVeirTest.PrimNonVacuity PureVeirTest.RtWitness PureVeirTest.BigNatNonVacuity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def dsO : List (Decl .impure) :=
[({ name := (`PureVeirTest.BigNat.ovf), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 40)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 4), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.BigNat.ovf._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 40)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.BigNat.dbl), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 6)⟩ : FVarId), binderName := (`x), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 27)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 11), type := (Lean.Expr.const `tobj []), value := (.fap (`Nat.add) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 6)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 6)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 27)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.BigNat.ovf._closed_0), levelParams := [], type := (Lean.Expr.const `tobj []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 42)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 6), type := (Lean.Expr.const `tobj []), value := (.lit (.nat 4611686018427387904)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 43)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 7), type := (Lean.Expr.const `tobj []), value := (.fap (`PureVeirTest.BigNat.dbl) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 42)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 43)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure)]

def rootO : Name := `PureVeirTest.BigNat.ovf

#eval progCheckP rootO dsO 100
#eval (emittedP dsO rootO, primsOf dsO rootO)

def nsO : List Name := [`PureVeirTest.BigNat.ovf, `PureVeirTest.BigNat.dbl,
  `PureVeirTest.BigNat.ovf._closed_0]
def psO : List Name := [``Nat.add]

#eval (emittedP dsO rootO == nsO, primsOf dsO rootO == psO)
theorem O_frag : InFragment (rtOfP dsO (compiledP dsO rootO).widths) (IProg.ofDeclsP dsO) dsO = true := by
  decide +kernel
theorem O_src : srcProgB dsO = true := by decide +kernel
theorem O_names : namesP dsO = true := by decide +kernel
theorem O_ar : arB dsO = true := by decide +kernel
def isNum (k : Nat) : PureVeir.Res IVal → Bool
  | .ok (.num n) => n == k
  | _ => false

theorem O_eval_b : isNum (2 ^ 63) (evalDecl (IProg.ofDeclsP dsO) 100 rootO) = true := by
  decide +kernel

theorem O_eval : evalDecl (IProg.ofDeclsP dsO) 100 rootO = .ok (.num (2 ^ 63)) := by
  have h := O_eval_b
  revert h
  generalize evalDecl (IProg.ofDeclsP dsO) 100 rootO = r
  intro h
  match r, h with
  | .ok (.num n), h => simp only [isNum, beq_iff_eq] at h; rw [h]

/-- The emitted functions (`declFns` and the emitted `Nat.add`, checked by `#eval` below). -/
def fnsO : List MFunc :=
[{ name := "PureVeirTest.BigNat.ovf", params := [], ret := .ptr,
   blocks := [
     { label := "entry", args := [],
       ops := #[.call "v0" .ptr "PureVeirTest.BigNat.ovf._closed_0" []],
       term := .ret ("v0", .ptr) }] },
 { name := "PureVeirTest.BigNat.dbl", params := [.ptr], ret := .ptr,
   blocks := [
     { label := "entry", args := [("x0", .ptr)],
       ops := #[.call "v1" .ptr "Nat.add" [("x0", .ptr), ("x0", .ptr)]],
       term := .ret ("v1", .ptr) }] },
 { name := "PureVeirTest.BigNat.ovf._closed_0", params := [], ret := .ptr,
   blocks := [
     { label := "entry", args := [],
       ops := #[.const "c0" (.i 64) 9223372036854775809, .cast "v1" "inttoptr" (.i 64) .ptr "c0",
         .call "v2" .ptr "PureVeirTest.BigNat.dbl" [("v1", .ptr)]],
       term := .ret ("v2", .ptr) }] },
 addFn "Nat.add"]

/-- info: true -/
#guard_msgs in
#eval decide (fnsP (IProg.ofDeclsP dsO) dsO nsO psO = fnsO)

theorem sym_O : mangle (nameStr rootO) = "PureVeirTest.BigNat.ovf" := by decide +kernel

/-- info: "shapesB true, pg_alloc external true, nextBase < 2^64 true, emitted builtins = primLit true" -/
#guard_msgs in
#eval checkAllP (compiledP dsO rootO) (fnsP (IProg.ofDeclsP dsO) dsO nsO psO)
  (tyOfP (fnsP (IProg.ofDeclsP dsO) dsO nsO psO)) (2 ^ 20)

open PureVeirTest.VeirCheck in
/-- The runtime entry points are not functions of the parsed module, and there is room for the
    runtime's object (25 bytes) at VeIR's start memory with heap limit `2^20`. -/
def checkO : String :=
  match parseModule (compiledP dsO rootO).module.print with
  | .ok (ctx, mop) =>
    let M := moduleEnv ctx mop
    let m := MemoryState.ofModule M (2 ^ 20)
    s!"rt not functions {rtNames.all fun s => (M.functions[sym s]?).isNone}, room {decide (m.nextBase + 25 ≤ 2 ^ 64 ∧ m.nextBase + 25 ≤ m.heapLimit)}"
  | .error e => s!"parse: {e}"

/-- info: "rt not functions true, room true" -/
#guard_msgs in
#eval checkO

/-! ## The model run terminates -/

/-- The module of `ovf` with the witness runtime. -/
abbrev MO (ctx : WfIRContext OpCode) (mop : OperationPtr) : ModuleEnv ctx := modRt ctx mop extW

theorem rs_ptr (p : Pointer) : RsConform Tm .ptr #[.addr (.val p)] := rsConform_addr rfl p

/-- Room for the runtime's object: the start memory, at any depth. -/
def Room (m : MemoryState) : Prop := m.nextBase + 25 ≤ 2 ^ 64 ∧ m.nextBase + 25 ≤ m.heapLimit

theorem Room.depth {m : MemoryState} (h : Room m) (d : Nat) : Room { m with depth := d } := h

theorem rtTy_usizeToNat : rtTy (sym "lean_big_usize_to_nat") = some .ptr := by
  simp [rtTy, rtExterns, sym_beq_sym]

set_option maxRecDepth 20000 in
/-- The runtime call: the witness's `lean_big_usize_to_nat` on `2^63`. -/
theorem runO_rt {ctx : WfIRContext OpCode} {mop : OperationPtr}
    (hfn : ∀ s ∈ rtNames, (PureVeirTest.VeirCheck.moduleEnv ctx mop).functions[sym s]? = none)
    (k : Nat) (m : MemoryState) (hinv : HeapInv m) (hr : Room m) :
    ∃ m' p', knotCallSE Tm (interpretSym (MO ctx mop)) fnsO (k + 1) (sym "lean_big_usize_to_nat")
      #[.int 64 (.val (BitVec.ofNat 64 (2 ^ 63)))] m = .ok (m', #[.addr (.val p')]) := by
  have hne : sym "lean_big_usize_to_nat" ≠ sym "pg_alloc" := sym_ne (by decide)
  have hext : interpretSym (MO ctx mop) (sym "lean_big_usize_to_nat")
      #[.int 64 (.val (BitVec.ofNat 64 (2 ^ 63)))] m = mkNat m (2 ^ 63) := by
    rw [interpretSym_eq_external (MO ctx mop) (hfn _ (by simp [rtNames, rtExterns])) (g := wordW)
      (by simp [MO, modRt, extW, hne])]
    rfl
  rcases mkNat_spec' hinv (by decide) (by decide) (n := 2 ^ 63) with ⟨e, ha, -⟩ | ⟨⟨m', rs⟩, hok, -, p', hrs, -⟩
  · exact absurd ha (alloc_room (by simpa using hr.1) (by simpa using hr.2) e)
  simp only at hrs; subst hrs
  refine ⟨m', p', ?_⟩
  rw [knotCallSE.eq_2]
  simp only
  rw [if_neg hne]
  rw [show List.find? (fun fn => sym fn.name == sym "lean_big_usize_to_nat") fnsO = none by
    simp [fnsO, addFn, sym_beq_sym]]
  simp only [rtCall, rtTy_usizeToNat, hext, hok]
  exact if_pos (rs_ptr p')

set_option maxRecDepth 20000 in
theorem runO_add {ctx : WfIRContext OpCode} {mop : OperationPtr}
    (hfn : ∀ s ∈ rtNames, (PureVeirTest.VeirCheck.moduleEnv ctx mop).functions[sym s]? = none)
    (m : MemoryState) (hinv : HeapInv m) (hg : GlobalsOK m) (hr : Room m) :
    ∃ m' p', knotCallSE Tm (interpretSym (MO ctx mop)) fnsO 4 (sym "Nat.add")
      #[.addr (.val (ptrAt (2 ^ 63 + 1))), .addr (.val (ptrAt (2 ^ 63 + 1)))] m =
        .ok (m', #[.addr (.val p')]) := by
  have hguard : GlobalsOK m ∧ ArgsFitM Tm fnsO[3]
      #[.addr (.val (ptrAt (2 ^ 63 + 1))), .addr (.val (ptrAt (2 ^ 63 + 1)))] :=
    ⟨hg, rfl, fun j h1 h2 => by
      match j, h1 with
      | 0, _ => exact conforms_addrT rfl _
      | 1, _ => exact conforms_addrT rfl _⟩
  have hp : (ptrAt (2 ^ 63 + 1)).address.toNat = 2 * 2 ^ 62 + 1 := by
    rw [ptrAt_address (by decide)]
  have hrun := run_add_ovf Tm (knotCallSE Tm (interpretSym (MO ctx mop)) fnsO 3) 0 "Nat.add" m
    hp hp (by decide) (by decide) (by decide)
  obtain ⟨m1, p1, h1⟩ := runO_rt hfn 2 ({ m with depth := m.depth + 1 } : MemoryState)
    (heapInv_depth hinv _) (hr.depth _)
  rw [show 2 ^ 62 + 2 ^ 62 = 2 ^ 63 by decide, h1] at hrun
  have hrun' : runFuncCFG Tm (knotCallSE Tm (interpretSym (MO ctx mop)) fnsO 3) 3 (addFn "Nat.add")
      #[.addr (.val (ptrAt (2 ^ 63 + 1))), .addr (.val (ptrAt (2 ^ 63 + 1)))] m =
      .ok (m1.popFrame m.depth, #[.addr (.val p1)]) := by rw [← Nat.zero_add 3, hrun]; rfl
  refine ⟨m1.popFrame m.depth, p1, ?_⟩
  rw [knotCallSE.eq_2]
  simp only
  rw [if_neg (sym_ne (by decide))]
  rw [show List.find? (fun fn => sym fn.name == sym "Nat.add") fnsO = some fnsO[3] from rfl]
  simp only
  rw [if_pos hguard]
  rw [show fnsO[3] = addFn "Nat.add" from rfl, hrun']
  exact if_pos (rs_ptr p1)

set_option maxRecDepth 20000 in
theorem runO_dbl {ctx : WfIRContext OpCode} {mop : OperationPtr}
    (hfn : ∀ s ∈ rtNames, (PureVeirTest.VeirCheck.moduleEnv ctx mop).functions[sym s]? = none)
    (m : MemoryState) (hinv : HeapInv m) (hg : GlobalsOK m) (hr : Room m) :
    ∃ m' p', knotCallSE Tm (interpretSym (MO ctx mop)) fnsO 5 (sym "PureVeirTest.BigNat.dbl")
      #[.addr (.val (ptrAt (2 ^ 63 + 1)))] m = .ok (m', #[.addr (.val p')]) := by
  have hguard : GlobalsOK m ∧ ArgsFitM Tm fnsO[1] #[.addr (.val (ptrAt (2 ^ 63 + 1)))] :=
    ⟨hg, rfl, fun j h1 h2 => by match j, h1 with | 0, _ => exact conforms_addrT rfl _⟩
  obtain ⟨m1, p1, h1⟩ := runO_add hfn ({ m with depth := m.depth + 1 } : MemoryState)
    (heapInv_depth hinv _) (hg.mono (extends_depth m _)) (hr.depth _)
  refine ⟨m1.popFrame m.depth, p1, ?_⟩
  rw [knotCallSE.eq_2]
  simp only
  rw [if_neg (sym_ne (by decide))]
  rw [show List.find? (fun fn => sym fn.name == sym "PureVeirTest.BigNat.dbl") fnsO = some fnsO[1] from rfl]
  simp only
  rw [if_pos hguard]
  simp only [fnsO] at h1
  simp [runFuncCFG, fnsO, bindArgs, runFrom, execOps, execOp, Regs.set, h1, rs_ptr]

theorem ptrFromInt_big (m : MemoryState) :
    m.ptrFromInt (.val 9223372036854775809#64) = .val (ptrAt (2 ^ 63 + 1)) := by
  have := ptrFromInt_ofInt m (a := 9223372036854775809) (by decide); simpa using this

set_option maxRecDepth 20000 in
theorem runO_closed {ctx : WfIRContext OpCode} {mop : OperationPtr}
    (hfn : ∀ s ∈ rtNames, (PureVeirTest.VeirCheck.moduleEnv ctx mop).functions[sym s]? = none)
    (m : MemoryState) (hinv : HeapInv m) (hg : GlobalsOK m) (hr : Room m) :
    ∃ m' p', knotCallSE Tm (interpretSym (MO ctx mop)) fnsO 6 (sym "PureVeirTest.BigNat.ovf._closed_0")
      #[] m = .ok (m', #[.addr (.val p')]) := by
  have hguard : GlobalsOK m ∧ ArgsFitM Tm fnsO[2] #[] :=
    ⟨hg, rfl, fun j h1 h2 => absurd h1 (by simp)⟩
  obtain ⟨m1, p1, h1⟩ := runO_dbl hfn ({ m with depth := m.depth + 1 } : MemoryState)
    (heapInv_depth hinv _) (hg.mono (extends_depth m _)) (hr.depth _)
  refine ⟨m1.popFrame m.depth, p1, ?_⟩
  rw [knotCallSE.eq_2]
  simp only
  rw [if_neg (sym_ne (by decide))]
  rw [show List.find? (fun fn => sym fn.name == sym "PureVeirTest.BigNat.ovf._closed_0") fnsO
    = some fnsO[2] from rfl]
  simp only
  rw [if_pos hguard]
  simp only [fnsO] at h1
  have hp := ptrFromInt_big ({ m with depth := m.depth + 1 } : MemoryState)
  simp [runFuncCFG, fnsO, bindArgs, runFrom, execOps, execOp, castSem, Regs.set, hp, h1, rs_ptr]

set_option maxRecDepth 20000 in
/-- The model run of `ovf` terminates, from every memory with its global objects and room for the
    runtime's object. -/
theorem ovf_model_run {ctx : WfIRContext OpCode} {mop : OperationPtr}
    (hfn : ∀ s ∈ rtNames, (PureVeirTest.VeirCheck.moduleEnv ctx mop).functions[sym s]? = none)
    (m : MemoryState) (hinv : HeapInv m) (hg : GlobalsOK m) (hr : Room m) :
    ∃ r, knotCallSE Tm (interpretSym (MO ctx mop)) fnsO 7 (sym "PureVeirTest.BigNat.ovf") #[] m =
      .ok r := by
  have hguard : GlobalsOK m ∧ ArgsFitM Tm fnsO[0] #[] :=
    ⟨hg, rfl, fun j h1 h2 => absurd h1 (by simp)⟩
  obtain ⟨m1, p1, h1⟩ := runO_closed hfn ({ m with depth := m.depth + 1 } : MemoryState)
    (heapInv_depth hinv _) (hg.mono (extends_depth m _)) (hr.depth _)
  refine ⟨(m1.popFrame m.depth, #[.addr (.val p1)]), ?_⟩
  rw [knotCallSE.eq_2]
  simp only
  rw [if_neg (sym_ne (by decide))]
  rw [show List.find? (fun fn => sym fn.name == sym "PureVeirTest.BigNat.ovf") fnsO = some fnsO[0]
    from rfl]
  simp only
  rw [if_pos hguard]
  simp only [fnsO] at h1
  simp [runFuncCFG, fnsO, bindArgs, runFrom, execOps, execOp, Regs.set, h1, rs_ptr]

open PureVeirTest.VeirCheck in
/-- **End to end through Lean's runtime path for `ovf = dbl (2^62)`.** For the parsed module whose
    externals are the witness runtime (`MO`), that passes the checks above (`checkAllP`, `checkO`),
    and whose knot functions are `fnsO`: VeIR's interpretation of `ovf` from VeIR's start memory
    returns, and its value is a runtime number object of value `2^63` (`Rv` at `.obj` for the
    representation `NW`): part (ii) of `pure_veir_correctSR`, whose premise is `ovf_model_run`,
    with `RuntimeSpec` from `RtWitness.rtW_spec`. -/
theorem ovf_end_to_end {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hsh : shapesB (moduleEnv ctx mop) Tm (tyOfP (fnsP (IProg.ofDeclsP dsO) dsO nsO psO))
      (fnsP (IProg.ofDeclsP dsO) dsO nsO psO) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (hfns : fnsP (IProg.ofDeclsP dsO) dsO nsO psO = fnsO)
    (hfnB : (rtNames.all fun s => ((moduleEnv ctx mop).functions[sym s]?).isNone) = true)
    (hroom : Room (MemoryState.ofModule (moduleEnv ctx mop) l)) :
    ∃ r, interpretSym (MO ctx mop) (sym (mangle (nameStr rootO))) #[]
        (MemoryState.ofModule (MO ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsO (compiledP dsO rootO).widths NW) r.1 .obj (.num (2 ^ 63)) rv := by
  have hfn : ∀ s ∈ rtNames, (moduleEnv ctx mop).functions[sym s]? = none := fun s hs => by
    simp only [List.all_eq_true] at hfnB
    exact Option.isNone_iff_eq_none.mp (hfnB s hs)
  have hok := ofModule_ok (MO ctx mop) l hb
  obtain ⟨r, hrun⟩ := ovf_model_run hfn (MemoryState.ofModule (MO ctx mop) l) hok.1 hok.2 hroom
  have hrt : RuntimeSpec NW (interpretSym (MO ctx mop)) psO := by
    have h := rtW_spec (ctx := ctx) (mop := mop) hfn
    exact ⟨fun ⟨g, hg, hu⟩ => by simp [psO, usizePrims] at hg hu; subst hg; simp at hu, h.models⟩
  have halloc : ∀ a m, interpretSym (MO ctx mop) (sym "pg_alloc") a m = pgAlloc a m :=
    fun a m => interpretSym_eq_external (MO ctx mop) (Option.isNone_iff_eq_none.mp hpa)
      (by unfold MO modRt extW; rfl) a m
  have H := (pure_veir_correctSR (M := MO ctx mop) NW hrt O_frag O_src O_names O_ar tm_ptr tm_int hsh
    halloc hok.1 (d := dsO[0]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩ O_eval).2 7 r
    (by rw [hfns, sym_O]; exact hrun)
  exact ⟨r, H.1, H.2.2.2⟩

end PureVeirTest.BigNatEndToEnd
