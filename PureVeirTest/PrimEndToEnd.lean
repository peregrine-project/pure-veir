import PureVeirTest.PrimNonVacuity

/-!
# An end-to-end run through a builtin

`Corpus.NearMiss.NM.matchEx` (`isZeroNat (Nat.succ Nat.zero)`): `matchEx` calls
`matchEx._closed_0`, which calls `isZeroNat` on the box of 1, which calls the emitted `Nat.decEq`
on the boxes of 1 and 0. The model run (`knotCallS` on the emitted declarations and the emitted
`Nat.decEq`) terminates from every memory with its global objects (`matchEx_model_run`, by
symbolic execution; the `Nat.decEq` step is `run_cmp`), so part (ii) of `pure_veir_correctSP`
applies: VeIR's interpretation of the parsed module from `MemoryState.ofModule` returns a value
that realises the λpure result (`matchEx_end_to_end`). That the knot's functions are `fnsM` is
checked by `#eval` (the emitter uses hash maps), as the whole-program `litCall`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.PrimEndToEnd

open PureVeirTest.SimNonVacuity PureVeirTest.MainNonVacuity PureVeirTest.MainBNonVacuity
open PureVeirTest.PrimNonVacuity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def dsM : List (Decl .impure) :=
[({ name := (`PureVeirTest.Corpus.NearMiss.NM.matchEx), levelParams := [], type := (Lean.Expr.const `UInt8 []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 59)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 3), type := (Lean.Expr.const `UInt8 []), value := (.fap (`PureVeirTest.Corpus.NearMiss.NM.matchEx._closed_0) #[]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 59)⟩ : FVarId))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.NearMiss.NM.isZeroNat), levelParams := [], type := (Lean.Expr.const `UInt8 []), params := #[({ fvarId := (⟨(Lean.Name.mkNum `_uniq 19)⟩ : FVarId), binderName := (Lean.Name.mkNum `x 1), type := (Lean.Expr.const `tobj []), borrow := false } : Param .impure)], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 53)⟩ : FVarId), binderName := (`zero), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 0)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 54)⟩ : FVarId), binderName := (`isZero), type := (Lean.Expr.const `UInt8 []), value := (.fap (`Nat.decEq) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 19)⟩ : FVarId)), (.fvar (⟨(Lean.Name.mkNum `_uniq 53)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 54)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure),
({ name := (`PureVeirTest.Corpus.NearMiss.NM.matchEx._closed_0), levelParams := [], type := (Lean.Expr.const `UInt8 []), params := #[], value := .code (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 61)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 5), type := (Lean.Expr.const `tagged []), value := (.lit (.nat 1)) } : LetDecl .impure)
  (.let ({ fvarId := (⟨(Lean.Name.mkNum `_uniq 62)⟩ : FVarId), binderName := (Lean.Name.mkNum `_x 6), type := (Lean.Expr.const `UInt8 []), value := (.fap (`PureVeirTest.Corpus.NearMiss.NM.isZeroNat) #[(.fvar (⟨(Lean.Name.mkNum `_uniq 61)⟩ : FVarId))]) } : LetDecl .impure)
  (.return (⟨(Lean.Name.mkNum `_uniq 62)⟩ : FVarId)))), inlineAttr? := none } : Decl .impure)]

def rootM : Name := `PureVeirTest.Corpus.NearMiss.NM.matchEx

/-- info: "PureVeirTest.Corpus.NearMiss.NM.matchEx: modules same (5608 characters), results same (ok (num 0))" -/
#guard_msgs in
#eval progCheckP rootM dsM 100

def nsM : List Name := [`PureVeirTest.Corpus.NearMiss.NM.matchEx,
  `PureVeirTest.Corpus.NearMiss.NM.isZeroNat, `PureVeirTest.Corpus.NearMiss.NM.matchEx._closed_0]
def psM : List Name := [``Nat.decEq]

/-- info: (true, true) -/
#guard_msgs in
#eval (emittedP dsM rootM == nsM, primsOf dsM rootM == psM)

/-- The emitted functions of the declarations (`declFns`, checked by `#eval` below, as the whole-program
    `litCall`) and the emitted `Nat.decEq`. -/
def fnsM : List MFunc :=
[{ name := "PureVeirTest.Corpus.NearMiss.NM.matchEx", params := [], ret := .i 8,
   blocks := [
     { label := "entry", args := [],
       ops := #[.call "v0" (.i 8) "PureVeirTest.Corpus.NearMiss.NM.matchEx._closed_0" []],
       term := .ret ("v0", .i 8) }] },
 { name := "PureVeirTest.Corpus.NearMiss.NM.isZeroNat", params := [.ptr], ret := .i 8,
   blocks := [
     { label := "entry", args := [("x0", .ptr)],
       ops := #[.const "c1" (.i 64) 1, .cast "v2" "inttoptr" (.i 64) .ptr "c1",
         .call "v3" (.i 8) "Nat.decEq" [("x0", .ptr), ("v2", .ptr)]],
       term := .ret ("v3", .i 8) }] },
 { name := "PureVeirTest.Corpus.NearMiss.NM.matchEx._closed_0", params := [], ret := .i 8,
   blocks := [
     { label := "entry", args := [],
       ops := #[.const "c0" (.i 64) 3, .cast "v1" "inttoptr" (.i 64) .ptr "c0",
         .call "v2" (.i 8) "PureVeirTest.Corpus.NearMiss.NM.isZeroNat" [("v1", .ptr)]],
       term := .ret ("v2", .i 8) }] },
 cmpFn "Nat.decEq" 0 "lean_nat_big_eq"]

/-- info: true -/
#guard_msgs in
#eval decide (fnsP (IProg.ofDeclsP dsM) dsM nsM psM = fnsM)

theorem primFns_M : primFns psM = [cmpFn "Nat.decEq" 0 "lean_nat_big_eq"] := by decide +kernel
theorem sym_M : mangle (nameStr rootM) = "PureVeirTest.Corpus.NearMiss.NM.matchEx" := by decide +kernel

theorem M_frag : InFragment (rtOfP dsM (compiledP dsM rootM).widths) (IProg.ofDeclsP dsM) dsM = true := by
  decide +kernel
theorem M_src : srcProgB dsM = true := by decide +kernel
theorem M_names : namesP dsM = true := by decide +kernel
theorem M_ar : arB dsM = true := by decide +kernel
theorem M_eval : evalDecl (IProg.ofDeclsP dsM) 100 rootM = .ok (.num 0) := by rfl

/-- info: "shapesB true, pg_alloc external true, nextBase < 2^64 true, emitted builtins = primLit true" -/
#guard_msgs in
#eval checkAllP (compiledP dsM rootM) (fnsP (IProg.ofDeclsP dsM) dsM nsM psM)
  (tyOfP (fnsP (IProg.ofDeclsP dsM) dsM nsM psM)) (2 ^ 20)

/-! ## The model run terminates -/

theorem conf_i8' (v : BitVec 8) : (RuntimeValue.int 8 (.val v)).Conforms (Tm (.i 8)) :=
  conforms_int ⟨_, rfl⟩ _

theorem conf_ptr (p : LLVM.Ptr) : (RuntimeValue.addr p).Conforms (Tm .ptr) :=
  conforms_addrT rfl p

theorem rs_i8 (v : BitVec 8) : RsConform Tm (.i 8) #[.int 8 (.val v)] := by
  intro rv hrv; simp at hrv; subst hrv; exact conf_i8' _

theorem ptrAt_toNat' {a : Nat} (h : a < 2 ^ 64) : (ptrAt a).address.toNat = a := by
  simp [ptrAt]; omega

set_option maxRecDepth 20000 in
theorem runM_decEq (m : MemoryState) (hg : GlobalsOK m) :
    knotCallS Tm fnsM 3 (sym "Nat.decEq") #[.addr (.val (ptrAt 3)), .addr (.val (ptrAt 1))] m =
      .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[.int 8 (.val 0#8)]) := by
  have hguard : GlobalsOK m ∧ ArgsFitM Tm fnsM[3] #[.addr (.val (ptrAt 3)), .addr (.val (ptrAt 1))] :=
    ⟨hg, rfl, fun j h1 h2 => by
      match j, h1 with
      | 0, _ => exact conf_ptr _
      | 1, _ => exact conf_ptr _⟩
  have hrun := run_cmp Tm (knotCallS Tm fnsM 2) 2 (by omega) "Nat.decEq" 0 .eq rfl "lean_nat_big_eq" m
    (p := ptrAt 3) (q := ptrAt 1) (a := 1) (b := 0) (ptrAt_toNat' (by decide)) (ptrAt_toNat' (by decide))
  have hv : (BitVec.ofBool (LLVM.IntPred.eval .eq (BitVec.ofNat 64 1) (BitVec.ofNat 64 0))).zeroExtend 8
      = 0#8 := by decide
  rw [hv] at hrun
  rw [knotCallS.eq_2]
  simp only
  rw [if_neg (sym_ne (by decide))]
  rw [show List.find? (fun fn => sym fn.name == sym "Nat.decEq") fnsM = some fnsM[3] from rfl]
  simp only
  rw [if_pos hguard]
  rw [show fnsM[3] = cmpFn "Nat.decEq" 0 "lean_nat_big_eq" from rfl, hrun]
  exact if_pos (show RsConform Tm (cmpFn "Nat.decEq" 0 "lean_nat_big_eq").ret _ from rs_i8 _)



theorem ptrFromInt_1 (m : MemoryState) : m.ptrFromInt (.val 1#64) = .val (ptrAt 1) := by
  have := ptrFromInt_ofInt m (a := 1) (by decide); simpa using this
theorem ptrFromInt_3 (m : MemoryState) : m.ptrFromInt (.val 3#64) = .val (ptrAt 3) := by
  have := ptrFromInt_ofInt m (a := 3) (by decide); simpa using this

theorem globalsOK_depth' {m : MemoryState} (h : GlobalsOK m) (d : Nat) :
    GlobalsOK ({ m with depth := d } : MemoryState) := h.mono (extends_depth m d)

set_option maxRecDepth 20000 in
theorem runM_isZero (m : MemoryState) (hg : GlobalsOK m) :
    ∃ m', knotCallS Tm fnsM 4 (sym "PureVeirTest.Corpus.NearMiss.NM.isZeroNat")
      #[.addr (.val (ptrAt 3))] m = .ok (m', #[.int 8 (.val 0#8)]) := by
  have hguard : GlobalsOK m ∧ ArgsFitM Tm fnsM[1] #[.addr (.val (ptrAt 3))] :=
    ⟨hg, rfl, fun j h1 h2 => by match j, h1 with | 0, _ => exact conf_ptr _⟩
  have hdec := runM_decEq ({ m with depth := m.depth + 1 } : MemoryState) (globalsOK_depth' hg _)
  rw [knotCallS.eq_2]
  simp only
  rw [if_neg (sym_ne (by decide))]
  rw [show List.find? (fun fn => sym fn.name == sym "PureVeirTest.Corpus.NearMiss.NM.isZeroNat") fnsM
    = some fnsM[1] from rfl]
  simp only
  rw [if_pos hguard]
  simp only [fnsM] at hdec
  simp [runFuncCFG, fnsM, bindArgs, runFrom, execOps, execOp, castSem, Regs.set,
    ptrFromInt_1, hdec, rs_i8]

set_option maxRecDepth 20000 in
theorem runM_closed (m : MemoryState) (hg : GlobalsOK m) :
    ∃ m', knotCallS Tm fnsM 5 (sym "PureVeirTest.Corpus.NearMiss.NM.matchEx._closed_0") #[] m =
      .ok (m', #[.int 8 (.val 0#8)]) := by
  have hguard : GlobalsOK m ∧ ArgsFitM Tm fnsM[2] #[] :=
    ⟨hg, rfl, fun j h1 h2 => absurd h1 (by simp)⟩
  obtain ⟨m1, hin⟩ := runM_isZero ({ m with depth := m.depth + 1 } : MemoryState) (globalsOK_depth' hg _)
  rw [knotCallS.eq_2]
  simp only
  rw [if_neg (sym_ne (by decide))]
  rw [show List.find? (fun fn => sym fn.name == sym "PureVeirTest.Corpus.NearMiss.NM.matchEx._closed_0")
    fnsM = some fnsM[2] from rfl]
  simp only
  rw [if_pos hguard]
  simp only [fnsM] at hin
  simp [runFuncCFG, fnsM, bindArgs, runFrom, execOps, execOp, castSem, Regs.set,
    ptrFromInt_3, hin, rs_i8]

set_option maxRecDepth 20000 in
/-- The model run of `matchEx` terminates, from every memory with its global objects. -/
theorem matchEx_model_run (m : MemoryState) (hg : GlobalsOK m) :
    ∃ m', knotCallS Tm fnsM 6 (sym "PureVeirTest.Corpus.NearMiss.NM.matchEx") #[] m =
      .ok (m', #[.int 8 (.val 0#8)]) := by
  have hguard : GlobalsOK m ∧ ArgsFitM Tm fnsM[0] #[] :=
    ⟨hg, rfl, fun j h1 h2 => absurd h1 (by simp)⟩
  obtain ⟨m1, hin⟩ := runM_closed ({ m with depth := m.depth + 1 } : MemoryState) (globalsOK_depth' hg _)
  rw [knotCallS.eq_2]
  simp only
  rw [if_neg (sym_ne (by decide))]
  rw [show List.find? (fun fn => sym fn.name == sym "PureVeirTest.Corpus.NearMiss.NM.matchEx")
    fnsM = some fnsM[0] from rfl]
  simp only
  rw [if_pos hguard]
  simp only [fnsM] at hin
  simp [runFuncCFG, fnsM, bindArgs, runFrom, execOps, execOp, hin, rs_i8]

open PureVeirTest.VeirCheck in
/-- **End to end for `NM.matchEx`, a program that calls a builtin.** For the module environment
    of a parsed module that passes the checks (`checkAllP` above: `shapesB` with `tyOfP`, `pg_alloc`
    external, the bound on `nextBase`) and whose knot functions are `fnsM` (`#eval` above), VeIR's
    interpretation of `matchEx` from VeIR's start memory returns, and its value realises the λpure
    result `num 0` (the `UInt8` 0, `isZeroNat 1` through `Nat.decEq 1 0`): part (ii) of
    `pure_veir_correctSP`, whose premise is `matchEx_model_run`. -/
theorem matchEx_end_to_end {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hsh : shapesB (moduleEnv ctx mop) Tm (tyOfP (fnsP (IProg.ofDeclsP dsM) dsM nsM psM))
      (fnsP (IProg.ofDeclsP dsM) dsM nsM psM) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (hfns : fnsP (IProg.ofDeclsP dsM) dsM nsM psM = fnsM) :
    ∃ r, interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr rootM))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP dsM (compiledP dsM rootM).widths) r.1 (.u 8) (.num 0) rv := by
  obtain ⟨m', hrun⟩ := matchEx_model_run (MemoryState.ofModule (moduleEnv ctx mop) l)
    (ofModule_ok _ l hb).2
  have H := (pure_veir_correctSP (platformSpec (by decide)) M_frag M_src M_names M_ar tm_ptr tm_int hsh
    (alloc_moduleEnv hpa) (ofModule_ok _ l hb).1 (d := dsM[0]) ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩
    M_eval).2 6 _ (by rw [hfns, sym_M]; exact hrun)
  exact ⟨_, H.1, H.2.2.2⟩

end PureVeirTest.PrimEndToEnd
