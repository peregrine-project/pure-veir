import PureVeir.Proof.GenOkT
import PureVeirTest.Corpus.CorpusRegress
import PureVeirTest.Corpus.CorpusTests
import PureVeirTest.VeirHarness

/-!
# Non-vacuity of the simulation

Three declarations of the first emitter corpus, as produced by `toImpure` (printed by `#lambda_pure`):

* `PureVeirTest.Regress.lcnf.More.n1._closed_0` (constructors with and without fields):
  `let _x.1 := ctor_0[LN.z]; let _x.2 := ctor_1[LN.s] _x.1; return _x.2`;
* `PureVeirTest.Corpus.NearMiss.NM.natLit` (a `Nat` literal): `let _x.1 := 3; return _x.1`;
* `PureVeirTest.Regress.pure_inductive.PI.swap_t._closed_0` (scalars): two `UInt8` literals, a
  constructor with two scalar bytes, two `sset`s, through the typed block induction
  (`compileDeclT_correct`, `swapc0_sim`).

They are transcribed as Lean terms (`n1c0`, `natLit`); `transcription_check` compiles the
transcriptions and the replayed declarations with `compileProg` and compares the printed modules.
For each, `compileDecl_correct` is applied with every hypothesis discharged (`n1c0_sim`,
`natLit_sim`): the body is straight-line (`Straight`), the emitter succeeds (`compileDecl_ok`),
the λpure value is computed by `rfl`, the call oracle runs `pgAlloc` at `@"pg_alloc"`, the
program `Pg0` has no other declarations (so the per-callee hypothesis is vacuous: the bodies make
no call), and the initial memory of a module satisfies `HeapInv` (`heapInv_empty`). The runs of
the compiled functions by `runFunc` and the harness results (`#veir_check`, VeIR's interpreter on
the parsed module) follow.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SimNonVacuity

def tobj : Expr := .const `tobj []
def fv (k : Nat) : FVarId := ⟨.num `_x k⟩
def letX (k : Nat) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := fv k, binderName := .num `_x k, type := tobj, value := v }
def decl0 (n : Name) (b : Code .impure) : Decl .impure :=
  { name := n, levelParams := [], type := tobj, params := #[], value := .code b,
    inlineAttr? := none }

def ciZ : CtorInfo :=
  { name := `PureVeirTest.Regress.lcnf.More.LN.z, cidx := 0, size := 0, usize := 0, ssize := 0 }
def ciS : CtorInfo :=
  { name := `PureVeirTest.Regress.lcnf.More.LN.s, cidx := 1, size := 1, usize := 0, ssize := 0 }

def n1c0Body : Code .impure :=
  .let (letX 1 (.ctor ciZ #[])) (.let (letX 2 (.ctor ciS #[.fvar (fv 1)])) (.return (fv 2)))
def n1c0 : Decl .impure := decl0 `PureVeirTest.Regress.lcnf.More.n1._closed_0 n1c0Body

def natLitBody : Code .impure := .let (letX 1 (.lit (.nat 3))) (.return (fv 1))
def natLit : Decl .impure := decl0 `PureVeirTest.Corpus.NearMiss.NM.natLit natLitBody

/-- A program without declarations: the bodies make no call. -/
def Pg0 : IProg := { decl? := fun _ => none, prim? := fun _ => none }

/-- The types of the module (`!llvm.ptr`, `iN`). -/
def Tm : MTy → TypeAttr
  | .ptr => ⟨.llvmPointerType default, rfl⟩
  | .i w => ⟨.integerType (IntegerType.signless w), rfl⟩

/-- The call oracle: `pgAlloc` at `@"pg_alloc"`, failure elsewhere. -/
def callA : CallOracle := fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .fail none

def R0 : RtCtx := ⟨fun _ _ => 0, fun _ => .empty, fun _ => 0, NatRep.none, ObjKinds.none, false⟩

instance : NoKinds R0 := ⟨rfl, rfl⟩

theorem heapInv_empty (L : Nat) : HeapInv { MemoryState.empty with heapLimit := L } := by
  refine ⟨fun s i h => by simp [MemoryState.empty] at h, fun o ho => ?_⟩
  simp [MemoryState.empty] at ho
  subst ho; simp

/-! ## The value of the bodies (λpure) -/

theorem n1c0_eval : evalCode Pg0 3 [] n1c0Body = .ok (.ctor ciS [.ctor ciZ [] []] []) := by
  rfl

theorem natLit_eval : evalCode Pg0 2 [] natLitBody = .ok (.num 3) := by
  rfl

/-! ## The hypotheses of `compileDecl_correct` -/

theorem n1c0_straight : Straight Pg0 n1c0Body :=
  .let _ _ (.ctor0 _ _ (by decide) (by decide)) rfl
    (.let _ _ (.ctor _ _ (by decide) (by decide) (by decide) (by decide)) rfl (.ret _))

theorem natLit_straight : Straight Pg0 natLitBody :=
  .let _ _ (.lit 3 (by decide)) rfl (.ret _)

theorem n1c0_noSelfTail : hasSelfTail n1c0.name n1c0Body = false := by
  simp [hasSelfTail, n1c0Body, letX]

theorem natLit_noSelfTail : hasSelfTail natLit.name natLitBody = false := by
  simp [hasSelfTail, natLitBody, letX]

theorem n1c0_scoped :
    CodeScoped { vars := foldVars ([] : List (Param .impure × (String × RTy))) ∅ } n1c0Body := by
  refine .let _ _ _ ⟨rfl, fun a ha => by simp at ha⟩ fun r env' h1 => ?_
  refine .let _ _ _ ⟨rfl, fun a ha => ?_⟩ fun r' env'' h2 => ?_
  · simp at ha; subst ha; simp [ArgScoped, h1, letX]
  · exact .ret _ _ (by simp [h2, letX])

theorem natLit_scoped :
    CodeScoped { vars := foldVars ([] : List (Param .impure × (String × RTy))) ∅ } natLitBody := by
  refine .let _ _ _ trivial fun r env' h1 => ?_
  exact .ret _ _ (by simp [h1, letX])

/-- `n1._closed_0`: `compileDecl` succeeds, and the compiled function, run on any memory
    with `HeapInv`, fails (heap limit) or returns a pointer realising `LN.s LN.z`. -/
theorem n1c0_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} n1c0 = .ok (fn, ms') ∧
    ∀ m : MemoryState, HeapInv m →
      OkOrFail (runFunc Tm callA fn #[] m) fun r => Extends m r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv R0 r.1 .obj (.ctor ciS [.ctor ciZ [] []] []) rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_ok (Pg := Pg0) (ms := {}) (d := n1c0) rfl n1c0_straight
    n1c0_noSelfTail (fun p hp => by simp [n1c0, decl0] at hp) rfl (fun names => by
      simpa [n1c0, decl0] using n1c0_scoped)
  refine ⟨fn, ms', hc, fun m hinv => ?_⟩
  have := compileDecl_correct (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (vs := []) (args := []) (kf := 3) rfl n1c0_straight n1c0_noSelfTail
    (fun p hp => by simp [n1c0, decl0] at hp) rfl hc rfl rfl
    (fun j h1 => absurd h1 (by simp)) hinv n1c0_eval
    (fun g d hd => by simp [ObjSig, Pg0] at hd)
  simpa using this

/-- `natLit`: the compiled function returns `lean_box 3`. -/
theorem natLit_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} natLit = .ok (fn, ms') ∧
    ∀ m : MemoryState, HeapInv m →
      OkOrFail (runFunc Tm callA fn #[] m) fun r => Extends m r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv R0 r.1 .obj (.num 3) rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_ok (Pg := Pg0) (ms := {}) (d := natLit) rfl natLit_straight
    natLit_noSelfTail (fun p hp => by simp [natLit, decl0] at hp) rfl (fun names => by
      simpa [natLit, decl0] using natLit_scoped)
  refine ⟨fn, ms', hc, fun m hinv => ?_⟩
  have := compileDecl_correct (T := Tm) (call := callA) (R := R0) (pa := default) rfl
    (fun a m => by simp [callA]) (vs := []) (args := []) (kf := 2) rfl natLit_straight natLit_noSelfTail
    (fun p hp => by simp [natLit, decl0] at hp) rfl hc rfl rfl
    (fun j h1 => absurd h1 (by simp)) hinv natLit_eval
    (fun g d hd => by simp [ObjSig, Pg0] at hd)
  simpa using this


/-! ## The transcriptions, the runs, and the harness -/

def single (d : Decl .impure) : IProg :=
  { decl? := fun n => if n == d.name then some d else none, prim? := fun _ => none }

/-- The module of a transcription and of the replayed corpus declaration, printed. -/
def transcriptionCheck (root : Name) (d : Decl .impure) : MetaM String := do
  let (decls, env) ← replayImpure root
  let (m, _) ← closeProgram env decls
  let a := match compileProg (progOfMap m) [d.name] with
    | .ok C => C.module.print | .error e => toString e
  let b := match compileProg (single d) [d.name] with
    | .ok C => C.module.print | .error e => toString e
  return if a == b then s!"{d.name}: same module ({a.length} characters)" else s!"{d.name}: modules differ"

/-- info: "PureVeirTest.Regress.lcnf.More.n1._closed_0: same module (3995 characters)" -/
#guard_msgs in
#eval transcriptionCheck `PureVeirTest.Regress.lcnf.More.n1 n1c0
/-- info: "PureVeirTest.Corpus.NearMiss.NM.natLit: same module (3494 characters)" -/
#guard_msgs in
#eval transcriptionCheck `PureVeirTest.Corpus.NearMiss.NM.natLit natLit

/-- Run the compiled function by `runFunc` and read the result back as the λpure value `v`. -/
def runCheck (d : Decl .impure) (v : IVal) : String :=
  match PureVeir.Compiler.compileDecl Pg0 {} d with
  | .error e => s!"compile error: {e}"
  | .ok (fn, _) =>
    let m0 : MemoryState := { MemoryState.empty with heapLimit := 2 ^ 32 }
    match runFunc Tm callA fn #[] m0 with
    | .ok (m, rs) =>
      match rs.toList with
      | [.addr (.val p)] =>
        match PureVeirTest.VeirCheck.relObj default m v p.address.toNat with
        | .ok () => s!"{d.name}: ok, pointer {p.address.toNat} realises {v.fmt.pretty}"
        | .error e => s!"{d.name}: ok, but {e}"
      | _ => s!"{d.name}: ok, unexpected result"
    | .ub _ => s!"{d.name}: ub"
    | .fail _ => s!"{d.name}: fail"

/--
info: "PureVeirTest.Regress.lcnf.More.n1._closed_0: ok, pointer 65536 realises (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z)"
-/
#guard_msgs in
#eval runCheck n1c0 (.ctor ciS [.ctor ciZ [] []] [])
/-- info: "PureVeirTest.Corpus.NearMiss.NM.natLit: ok, pointer 7 realises 3" -/
#guard_msgs in
#eval runCheck natLit (.num 3)

/--
info: n1: agree: (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z)
natLit: agree: 3
total 2: agree 2
-/
#guard_msgs in
#veir_check PureVeirTest.Regress.lcnf.More.n1 PureVeirTest.Corpus.NearMiss.NM.natLit


/-! ## A declaration with scalars: `PI.swap_t._closed_0`

`let _x.1 := (1 : UInt8); let _x.2 := (0 : UInt8); let _x.3 := ctor_0.0.2[P2.mk];
sset _x.3[0, 0] := _x.2; sset _x.3[0, 1] := _x.1; return _x.3` (`#lambda_pure
PureVeirTest.Regress.pure_inductive.PI.swap_t`): two fixed-width literals, a constructor with two
scalar bytes, and its initialisation chain. -/

def u8 : Expr := .const ``UInt8 []
def objE : Expr := .const `obj []
def letT (k : Nat) (ty : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := fv k, binderName := .num `_x k, type := ty, value := v }

def ciP2 : CtorInfo :=
  { name := `PureVeirTest.Regress.pure_inductive.PI.P2.mk, cidx := 0, size := 0, usize := 0,
    ssize := 2 }

def swapc0Body : Code .impure :=
  .let (letT 1 u8 (.lit (.uint8 1))) <|
  .let (letT 2 u8 (.lit (.uint8 0))) <|
  .let (letT 3 objE (.ctor ciP2 #[])) <|
  .sset (fv 3) 0 0 (fv 2) u8 <|
  .sset (fv 3) 0 1 (fv 1) u8 <|
  .return (fv 3)

def swapc0 : Decl .impure :=
  { name := `PureVeirTest.Regress.pure_inductive.PI.swap_t._closed_0, levelParams := [],
    type := objE, params := #[], value := .code swapc0Body, inlineAttr? := none }

/-- The widths of the scalar fields of `P2.mk` (one byte each). -/
def R1 : RtCtx := ⟨fun _ _ => 1, fun _ => .empty, fun _ => 0, NatRep.none, ObjKinds.none, false⟩

instance : NoKinds R1 := ⟨rfl, rfl⟩

theorem swapc0_eval :
    evalCode Pg0 10 [] swapc0Body = .ok (.ctor ciP2 [] [(1, 1), (0, 0)]) := by
  rfl

theorem swapc0_noSelfTail : hasSelfTail swapc0.name swapc0Body = false := by
  simp [hasSelfTail, swapc0Body, letT]

theorem swapc0_straight : StraightT Pg0 R1 (fun _ => some .obj) swapc0Body := by
  refine .letLit _ _ _ (.uint8 1) 1 8 rfl rfl rfl ?_
  refine .letLit _ _ _ (.uint8 0) 0 8 rfl rfl rfl ?_
  refine .init _ _ ciP2 #[] _ (.return (fv 3)) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (fun a ha => by simp at ha) ?_ (.ret _ _ (by simp [Ctx.set, letT]))
  refine .cons [] 0 0 (fv 2) u8 1 _ _ _ rfl (by decide) (by simp [Ctx.set, letT, fv])
    rfl (by decide) (by decide) (fun k' hk' => by simp at hk') ?_
  refine .cons [0 + 0] 0 1 (fv 1) u8 1 _ _ _ rfl (by decide) (by simp [Ctx.set, letT, fv])
    rfl (by decide) (by decide) (fun k' hk' hne => ?_) (.nil _ _)
  simp at hk'; subst hk'; decide

theorem swapc0_scoped :
    CodeScopedT { vars := foldVars ([] : List (Param .impure × (String × RTy))) ∅ } swapc0Body := by
  refine .let _ _ _ trivial fun r1 bt1 e1 h1 => ?_
  refine .let _ _ _ trivial fun r2 bt2 e2 h2 => ?_
  refine .let _ _ _ ⟨rfl, fun a ha => by simp at ha⟩ fun r3 bt3 e3 h3 => ?_
  refine .sset _ _ _ _ _ _ _ _ (by simp [h3, letT]) (by simp [h3, h2, letT, fv]) ?_
  refine .sset _ _ _ _ _ _ _ _ (by simp [h3, letT]) (by simp [h3, h2, h1, letT, fv]) ?_
  exact .ret _ _ (by simp [h3, letT])

/-- `PI.swap_t._closed_0` (scalars): `compileDecl` succeeds, and the compiled function,
    run on any memory with `HeapInv`, fails (heap limit) or returns a pointer realising
    `P2.mk` with the scalar fields `0 ↦ 0`, `1 ↦ 1`. -/
theorem swapc0_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg0 {} swapc0 = .ok (fn, ms') ∧
    ∀ m : MemoryState, HeapInv m →
      OkOrFail (runFunc Tm callA fn #[] m) fun r => Extends m r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv R1 r.1 .obj (.ctor ciP2 [] [(1, 1), (0, 0)]) rv := by
  obtain ⟨fn, ms', hc⟩ := compileDeclT_ok (Pg := Pg0) (ms := {}) (d := swapc0) rfl
    swapc0_straight swapc0_noSelfTail (fun p hp => by simp [swapc0] at hp) rfl
    (fun names => by simpa [swapc0] using swapc0_scoped)
  refine ⟨fn, ms', hc, fun m hinv => ?_⟩
  have := compileDeclT_correct (T := Tm) (call := callA) (R := R1) (pa := default) rfl
    (fun a m => by simp [callA]) (vs := []) (args := []) (kf := 10) rfl swapc0_straight
    swapc0_noSelfTail (fun p hp => by simp [swapc0] at hp) rfl hc rfl rfl
    (fun j h1 => absurd h1 (by simp)) hinv swapc0_eval
    (fun g d hd => by simp [ObjSig, Pg0] at hd)
  simpa using this

/-- info: "PureVeirTest.Regress.pure_inductive.PI.swap_t._closed_0: same module (4186 characters)" -/
#guard_msgs in
#eval transcriptionCheck `PureVeirTest.Regress.pure_inductive.PI.swap_t swapc0

/-- As `runCheck`, with the field widths of the compiled program for the read-back. -/
def runCheckC (d : Decl .impure) (v : IVal) : String :=
  match PureVeir.Compiler.compileDecl Pg0 {} d, compileProg (single d) [d.name] with
  | .ok (fn, _), .ok C =>
    let m0 : MemoryState := { MemoryState.empty with heapLimit := 2 ^ 32 }
    match runFunc Tm callA fn #[] m0 with
    | .ok (m, rs) =>
      match rs.toList with
      | [.addr (.val p)] =>
        match PureVeirTest.VeirCheck.relObj C m v p.address.toNat with
        | .ok () => s!"{d.name}: ok, pointer {p.address.toNat} realises {v.fmt.pretty}"
        | .error e => s!"{d.name}: ok, but {e}"
      | _ => s!"{d.name}: ok, unexpected result"
    | .ub _ => s!"{d.name}: ub"
    | .fail _ => s!"{d.name}: fail"
  | _, _ => "compile error"

/--
info: "PureVeirTest.Regress.pure_inductive.PI.swap_t._closed_0: ok, pointer 65536 realises (PureVeirTest.Regress.pure_inductive.PI.P2.mk #1=1 #0=0)"
-/
#guard_msgs in
#eval runCheckC swapc0 (.ctor ciP2 [] [(1, 1), (0, 0)])

/--
info: swap_t: agree: (PureVeirTest.Regress.pure_inductive.PI.P2.mk #1=0 #0=1)
total 1: agree 1
-/
#guard_msgs in
#veir_check PureVeirTest.Regress.pure_inductive.PI.swap_t

end PureVeirTest.SimNonVacuity
