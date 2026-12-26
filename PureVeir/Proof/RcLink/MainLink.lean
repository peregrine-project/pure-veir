module

public import PureVeir.Proof.RcLink.KnotLink
public import PureVeir.Proof.RcMain.ErasedP
import all Veir.Interpreter.Memory

/-!
# The run theorem of the counted emitter, for VeIR's interpreter

* `rcTypB ds Cs Bs`: the functions of the knot's table are typed; `rcShapesB M T ds Cs Bs`: they,
  `pg_inc` and `pg_dec` have their shapes in the parsed module `M`. Both are computations.
* `rcMain_link`: `rcMain_num` with VeIR's run: **a run of the counted knot from `root` that returns
  is `interpretSym M`'s run, and it returns the box of the λpure number.**
* `rcMain_interp`: the same as one statement on the interpreter: it returns the number, or the
  model fails at every fuel and level.
* `rcMain_module`: `rcMain_interp` for the module that `compileProgRC` emits: the shapes are asked
  of the functions of that module, and `rcModB` compares them with the table.
* `rcMainE_interp`: `rcMain_interp` for programs with erased arguments, through `subD`.
-/

@[expose] public section

namespace PureVeir.Proof.RcLink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain

/-! ## The checks do not depend on the fuel -/

theorem find_fueled (fuel : Nat) (t : List (ByteArray × MFunc)) (s : ByteArray) :
    (fueled fuel t).find? (fun q => q.1 == s) =
      (t.find? (fun q => q.1 == s)).map fun q => (q.1, fuel, q.2) := by
  unfold fueled; rw [List.find?_map]; rfl

theorem sgRC_fueled (fuel : Nat) (t : List (ByteArray × MFunc)) :
    sgRC (fueled fuel t) = sgRC (fueled 0 t) := by
  funext s
  unfold sgRC
  rw [find_fueled, find_fueled]
  cases sgRt s with
  | some x => rfl
  | none => cases t.find? (fun q => q.1 == s) <;> rfl

theorem typedRC_fueled (fuel : Nat) (t : List (ByteArray × MFunc)) :
    typedRC (fueled fuel t) = typedRC (fueled 0 t) := by
  have h3 : ptrN (fueled fuel t) = ptrN (fueled 0 t) := by
    funext n; unfold ptrN fueled; simp only [List.all_map]; rfl
  unfold typedRC sgOf
  rw [sgRC_fueled fuel t, h3]
  simp only [fueled, List.all_map]
  rfl

theorem tyFor_fueled (fuel : Nat) (t : List (ByteArray × MFunc)) :
    tyFor (fueled fuel t) = tyFor (fueled 0 t) := by
  funext fn
  unfold tyFor tyRC
  rw [sgRC_fueled fuel t]

/-! ## The computed checks -/

/-- **The functions of the table are typed.** -/
def rcTypB (ds : List (Decl .impure)) (Cs Bs : List Name) : Bool :=
  typedRC (fueled 0 (tableC ds Cs Bs))

variable {vctx : WfIRContext OpCode}

/-- The shapes of one function in the parsed module. -/
def shapedB (M : ModuleEnv vctx) (T : MTy → TypeAttr) (t : List (ByteArray × MFunc)) (fn : MFunc) : Bool :=
  if fn.name ∈ rtBodies then funcShapedA M T tyPtrAll fn (vmList M fn) (ptrList M fn)
  else funcShapedB M T (tyRC (fueled 0 t)) fn (vmList M fn) (ptrList M fn)

/-- The functions of the counted module that the knot runs. -/
def bodiesC (ds : List (Decl .impure)) (Cs Bs : List Name) : List MFunc :=
  incFnLit :: decFnLit :: (tableC ds Cs Bs).map (·.2)

/-- **The functions that the knot runs have their shapes in the parsed module.** -/
def rcShapesB (M : ModuleEnv vctx) (T : MTy → TypeAttr) (ds : List (Decl .impure))
    (Cs Bs : List Name) : Bool :=
  (bodiesC ds Cs Bs).all (shapedB M T (tableC ds Cs Bs))

theorem shapedB_sound {M : ModuleEnv vctx} {T : MTy → TypeAttr} {t : List (ByteArray × MFunc)}
    {fn : MFunc} (h : shapedB M T t fn = true) : FuncShapedC M T (tyFor (fueled 0 t) fn) fn := by
  unfold shapedB at h
  unfold tyFor
  split at h
  · rename_i hn; rw [ite_eq_left hn]; exact funcShapedA_sound (fun _ => rfl) h
  · rename_i hn; rw [ite_eq_right hn]; exact funcShapedB_sound h

theorem rcShapesB_sound {M : ModuleEnv vctx} {T : MTy → TypeAttr} {ds : List (Decl .impure)}
    {Cs Bs : List Name} (h : rcShapesB M T ds Cs Bs = true) (fuel : Nat) :
    RcShaped M T (fueled fuel (tableC ds Cs Bs)) := by
  have hall := List.all_eq_true.1 h
  unfold RcShaped
  rw [tyFor_fueled fuel]
  refine ⟨shapedB_sound (hall _ (by simp [bodiesC])), shapedB_sound (hall _ (by simp [bodiesC])),
    fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact shapedB_sound (hall _ (by
    simp only [bodiesC, List.mem_cons]
    exact .inr (.inr (List.mem_map.2 ⟨q', hq', rfl⟩))))

/-- A symbol without arguments at which the knot returns has no parameters. -/
theorem knotRC_nullary [OvfRt] {T : MTy → TypeAttr} {fns : List (ByteArray × Nat × MFunc)}
    (hty : typedRC fns = true) {fi n : Nat} {s : ByteArray} (hs : sgRt s = none) {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : knotRC T fi fns n s #[] m = .ok r) :
    ∃ rt, sgRC fns s = some ([], rt) := by
  obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
  cases n with
  | zero => rw [knotRC_zero_fn h1 h2 h3 h4] at h; cases h
  | succ n =>
    unfold knotRC at h
    rw [rcLim_other h1 h2 h3 h4] at h
    split at h
    · rename_i q hq
      have ht := List.all_eq_true.1 hty q (find?_some_mem hq).1
      simp only [Bool.and_eq_true] at ht
      have hsz := runFuncCFG_size ht.1.1 h
      have hnil : q.2.2.params = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz.symm)
      exact ⟨q.2.2.ret, by simp only [sgRC, hs, hq, hnil]⟩
    · split at h
      · have h2 := (ovfRt_ok h).1
        simp at h2
      · cases h

/-! ## The run theorem -/

section
variable {M : ModuleEnv vctx} {T : MTy → TypeAttr} {ds : List (Decl .impure)} {Cs Bs : List Name}

/-- **The run theorem of the counted emitter with the link**: every run of the counted knot from
    `root` fails or returns the box of `k`, and a run that returns is the run of VeIR's
    interpreter on the parsed module. -/
theorem rcMain_link (hT : TOK T) (hM : RcHandlers M)
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (hty : rcTypB ds Cs Bs = true)
    (hsh : rcShapesB M T ds Cs Bs = true) {root : Name} (hroot : root ∈ ds.map (·.name))
    (har : arC ds root = 0) {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (fi fuel n : Nat) :
    OkOrFail (@knotRC (ovfOf M) T fi (fueled fuel (tableC ds Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m) (RunNum k) ∧
    ∀ r, @knotRC (ovfOf M) T fi (fueled fuel (tableC ds Cs Bs)) n
        (sym (mangle (nameStr root))) #[] m = .ok r →
      interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunNum k r := by
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hnum := (letI : OvfRt := ovfOf M
    rcMain_num hT8 hT32 hT16 hT64 hTp fi fuel h hcomp hroot har hrun hcost hinv hgl n)
  refine ⟨hnum, fun r hr => ⟨?_, ?_⟩⟩
  · have hty' : typedRC (fueled fuel (tableC ds Cs Bs)) = true := by rw [typedRC_fueled]; exact hty
    have hs : sgRt (sym (mangle (nameStr root))) = none := by
      simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hroot
      obtain ⟨h1, h2, h3, h4⟩ := rcNames_sound
        (h.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
      simp [sgRt, h1, h2, h3, h4]
    obtain ⟨rt, hrt⟩ := (letI : OvfRt := ovfOf M; knotRC_nullary hty' hs hr)
    have ha : ConfL T [] (#[] : Array RuntimeValue).toList := trivial
    exact (knotRC_le_interp hT hM hty' (rcShapesB_sound hsh fuel) fi n hrt ha hr).1
  · rcases hnum with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · rw [hr] at ha; cases ha; exact hq

/-- **The run theorem, on the interpreter**: VeIR's run of the parsed module returns the box of
    `k`, or the model fails at every fuel and level. -/
theorem rcMain_interp (hT : TOK T) (hM : RcHandlers M)
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (hty : rcTypB ds Cs Bs = true)
    (hsh : rcShapesB M T ds Cs Bs = true) {root : Name} (hroot : root ∈ ds.map (·.name))
    (har : arC ds root = 0) {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunNum k r) ∨
    ∀ fi fuel n, ∃ op, @knotRC (ovfOf M) T fi (fueled fuel (tableC ds Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  by_cases hex : ∃ fi fuel n r, @knotRC (ovfOf M) T fi (fueled fuel (tableC ds Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m = .ok r
  · obtain ⟨fi, fuel, n, r, hr⟩ := hex
    exact .inl ⟨r, (rcMain_link hT hM h hcomp hty hsh hroot har hrun hcost hinv hgl fi fuel n).2 r hr⟩
  · refine .inr fun fi fuel n => ?_
    rcases (rcMain_link hT hM h hcomp hty hsh hroot har hrun hcost hinv hgl fi fuel n).1 with
      hf | ⟨a, ha, -⟩
    · exact hf
    · exact absurd ⟨fi, fuel, n, a, ha⟩ hex

/-- `rcMain_interp` for a program with erased arguments: the checks are on `ds.map (subD e)`. -/
theorem rcMainE_interp {e : FVarId} (hT : TOK T) (hM : RcHandlers M) (hok : ds.all (okD e) = true)
    (h : rcFragB (ds.map (subD e)) Cs Bs = true) (hcomp : compB (ds.map (subD e)) = true)
    (hty : rcTypB (ds.map (subD e)) Cs Bs = true)
    (hsh : rcShapesB M T (ds.map (subD e)) Cs Bs = true) {root : Name}
    (hroot : root ∈ (ds.map (subD e)).map (·.name)) (har : arC (ds.map (subD e)) root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (ds.map (subD e))) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunNum k r) ∨
    ∀ fi fuel n, ∃ op, @knotRC (ovfOf M) T fi (fueled fuel (tableC (ds.map (subD e)) Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m = .fail op :=
  rcMain_interp hT hM h hcomp hty hsh hroot har (callDecl_subD hok hrun) hcost hinv hgl

/-! ## The module of `compileProgRC` -/

/-- The functions that the knot runs are functions of the module `C`, with bodies. -/
def rcModB (ds : List (Decl .impure)) (Cs Bs : List Name) (C : Compiled) : Bool :=
  (bodiesC ds Cs Bs).all fun fn => !fn.blocks.isEmpty && C.module.funcs.any fun fn' => decide (fn' = fn)

/-- The functions of the module `C` that have a body have their shapes in the parsed module. -/
def modShapesB (M : ModuleEnv vctx) (T : MTy → TypeAttr) (ds : List (Decl .impure))
    (Cs Bs : List Name) (C : Compiled) : Bool :=
  C.module.funcs.all fun fn => fn.blocks.isEmpty || shapedB M T (tableC ds Cs Bs) fn

theorem rcShapesB_of_module {C : Compiled} (h : rcModB ds Cs Bs C = true)
    (hsh : modShapesB M T ds Cs Bs C = true) : rcShapesB M T ds Cs Bs = true := by
  refine List.all_eq_true.2 fun fn hfn => ?_
  have h1 := List.all_eq_true.1 h fn hfn
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hb, fn', hm, rfl⟩ := h1
  have h2 := List.all_eq_true.1 hsh fn' hm
  rw [hb] at h2
  simpa using h2

/-- **The run theorem for the module that `compileProgRC` emits.** `C` is the emitter's output for
    `root`, `M` a module in which its functions have their shapes (the parsed text). -/
theorem rcMain_module (hT : TOK T) (hM : RcHandlers M) (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) (hty : rcTypB ds Cs Bs = true) {root : Name} {C : Compiled}
    (_hC : compileProgRC (progC ds) [root] = .ok C) (hmod : rcModB ds Cs Bs C = true)
    (hsh : modShapesB M T ds Cs Bs C = true) (hroot : root ∈ ds.map (·.name))
    (har : arC ds root = 0) {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunNum k r) ∨
    ∀ fi fuel n, ∃ op, @knotRC (ovfOf M) T fi (fueled fuel (tableC ds Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m = .fail op :=
  rcMain_interp hT hM h hcomp hty (rcShapesB_of_module hmod hsh) hroot har hrun hcost hinv hgl

end

end PureVeir.Proof.RcLink
