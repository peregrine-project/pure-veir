module

public import PureVeir.RtHandlers.ApplyRev
public import PureVeir.Proof.GenStruct

/-!
# The check `entryArgsB` as a theorem

`entryArgsB fns`: the entry block of every function of `fns` has as many arguments as the
function has parameters. It is used by `knotG_of_ok` (the model's guard at a call from VeIR's
result). For the functions of the model of an emitted program (`fns2P`: the compiled
declarations, their companions, the emitted builtins) it holds by construction:

* `HeadArgs A fs`: the first block of the generator's state has the arguments `A`, or no block is
  closed yet and the current block has them; `GenHead g`: every successful run of `g` keeps
  `HeadArgs A` for every `A`;
* `genHead_of_straight`, `genHead_of_ctriple` (so `genCode` by `genCode_struct`),
  `genHead_terminate`, `genHead_term_start` (a block started after a closed one), `genHead_bind`;
* `runFn_head`: the first block of `runFn` has the parameters `runFn` is given;
* `compileDecl_entry`, `compileClo_entry`, `primLit_entry`, and `entryArgsB_fns2P`.
-/

@[expose] public section

namespace PureVeir.RtHandlers

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The head of the generator's blocks -/

/-- The first block has the arguments `A`, or no block is closed and the current one has them. -/
def HeadArgs (A : List MArg) (fs : FnState) : Prop :=
  match fs.blocks.toList with
  | b :: _ => b.args = A
  | [] => fs.curArgs = A

/-- A generator that keeps `HeadArgs A` for every `A` on every successful run. -/
def GenHead (ctx : FnCtx) {α : Type} (g : GenM α) : Prop :=
  ∀ A fs ms a fs' ms', g ctx fs ms = .ok ((a, fs'), ms') → HeadArgs A fs → HeadArgs A fs'

variable {ctx : FnCtx}

theorem genHead_of_straight {α : Type} {g : GenM α} (h : GenStraight ctx g) : GenHead ctx g := by
  intro A fs ms a fs' ms' hr hh
  obtain ⟨h1, -, h3, -⟩ := h fs ms a fs' ms' hr
  unfold HeadArgs at hh ⊢
  rw [h1, h3]; exact hh

theorem headArgs_push_append {A : List MArg} {fs : FnState} (b : MBlock) (more : List MBlock)
    (hb : b.args = fs.curArgs) (hh : HeadArgs A fs) (blocks : Array MBlock)
    (he : blocks = fs.blocks.push b ++ more.toArray) (fs' : FnState) (hfs : fs'.blocks = blocks) :
    HeadArgs A fs' := by
  unfold HeadArgs at hh ⊢
  rw [hfs, he]
  simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]
  revert hh
  cases fs.blocks.toList with
  | nil => intro hh; simp only [List.nil_append]; rw [hb, hh]
  | cons b0 bs => intro hh; exact hh

theorem genHead_of_ctriple {g : GenM Unit} {T : MTy → TypeAttr} {call : CallOracle}
    {Q : RuntimeValue → MemoryState → Prop}
    (h : CTriple ctx T call g (fun _ _ _ _ => False) Q) : GenHead ctx g := by
  intro A fs ms a fs' ms' hr hh
  obtain ⟨-, new, term, more, hb, -⟩ := h fs ms fs' ms' hr
  exact headArgs_push_append (closeBlock fs new term) more rfl hh _ hb fs' rfl

theorem genHead_genCode (env : Compiler.Env) (c : Code .impure) : GenHead ctx (genCode env c) :=
  genHead_of_ctriple (T := fun _ => default) (call := fun _ _ _ => .fail none)
    (genCode_struct (fun _ _ => True) env c)

theorem genHead_terminate (t : MTerm) : GenHead ctx (terminate t) := by
  intro A fs ms a fs' ms' hr hh
  rw [terminate_run] at hr
  cases hr
  exact headArgs_push_append { label := fs.cur, args := fs.curArgs, ops := fs.ops, term := t } []
    rfl hh _ (by simp) _ rfl

theorem genHead_bind {α β : Type} {g : GenM α} {f : α → GenM β} (hg : GenHead ctx g)
    (hf : ∀ a, GenHead ctx (f a)) : GenHead ctx (g >>= f) := by
  intro A fs ms b fs'' ms'' hr hh
  obtain ⟨a, fs', ms', h1, h2⟩ := GenM.bind_ok hr
  exact hf a A fs' ms' b fs'' ms'' h2 (hg A fs ms a fs' ms' h1 hh)

/-- A block started right after a closed one. -/
theorem genHead_term_start {β : Type} (t : MTerm) (l : String) (args : List MArg)
    {k : Unit → GenM β} (hk : ∀ u, GenHead ctx (k u)) :
    GenHead ctx (terminate t >>= fun _ => (startBlock l args >>= k)) := by
  intro A fs ms b fs'' ms'' hr hh
  obtain ⟨u, fs1, ms1, h1, h2⟩ := GenM.bind_ok hr
  obtain ⟨u', fs2, ms2, h3, h4⟩ := GenM.bind_ok h2
  rw [terminate_run] at h1
  cases h1
  rw [startBlock_run] at h3
  cases h3
  refine hk _ A _ _ b fs'' ms'' h4 ?_
  unfold HeadArgs at hh ⊢
  simp only [Array.toList_push]
  revert hh
  cases fs.blocks.toList with
  | nil => intro hh; exact hh
  | cons b0 bs => intro hh; exact hh

/-! ## The first block of `runFn` -/

/-- The first block of a run of `runFn` has the parameters given to `runFn`. -/
theorem runFn_head {ctx : FnCtx} {ms : ModState} {params : List MArg} {g : GenM Unit}
    (hg : GenHead ctx g) {blocks : List MBlock} {ms' : ModState}
    (h : runFn ctx ms params g = .ok (blocks, ms')) :
    ∀ b0 more, blocks = b0 :: more → b0.args = params := by
  unfold runFn at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i v hv
  obtain ⟨⟨u, fs⟩, ms1⟩ := v
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have := hg params { curArgs := params } ms u fs ms1 hv (by unfold HeadArgs; rfl)
  intro b0 more he
  unfold HeadArgs at this
  rw [he] at this
  exact this

/-! ## The model's functions -/

/-- The entry condition of one function (the body of `entryArgsB`). -/
def EntryOK (fn : MFunc) : Prop :=
  ∀ b0 more, fn.blocks = b0 :: more → b0.args.length = fn.params.length

theorem entryArgsB_of_forall {fns : List MFunc} (h : ∀ fn ∈ fns, EntryOK fn) :
    entryArgsB fns = true := by
  unfold entryArgsB
  refine List.all_eq_true.mpr fun fn hfn => ?_
  split
  · rename_i b0 more hb
    simpa using h fn hfn b0 more hb
  · rfl

theorem compileDecl_entry {P : IProg} {ms ms' : ModState} {d : Decl .impure} {N : Bool}
    {fn : MFunc} (h : Compiler.compileDecl P ms d N = .ok (fn, ms')) : EntryOK fn := by
  unfold Compiler.compileDecl at h
  cases hv : d.value with
  | extern e => simp [hv] at h
  | code body =>
    simp only [hv, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    rename_i ps hps
    split at h
    · cases h
    rename_i r hr
    split at h
    · cases h
    rename_i v hrun
    obtain ⟨blocks, ms1⟩ := v
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro b0 more hb
    refine (congrArg List.length (runFn_head ?_ hrun b0 more hb)).trans (by simp)
    refine genHead_bind (genHead_of_straight (gs_mapM (fun _ => gs_fresh _) _)) fun names => ?_
    split
    · exact genHead_bind (genHead_of_straight (gs_mapM (fun _ => gs_fresh _) _)) fun lnames =>
        genHead_term_start _ _ _ fun _ => genHead_genCode _ _
    · exact genHead_genCode _ _

theorem compileClo_entry {P : IProg} {ms ms' : ModState} {f : Name} {fn : MFunc}
    (h : Compiler.compileClo P ms f = .ok (fn, ms')) : EntryOK fn := by
  unfold Compiler.compileClo at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i v hrun
  obtain ⟨blocks, ms1⟩ := v
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  intro b0 more hb
  refine (congrArg List.length (runFn_head ?_ hrun b0 more hb)).trans (by simp)
  repeat (first
    | exact genHead_terminate _
    | refine genHead_bind ?_ fun _ => ?_
    | exact genHead_of_straight (by gs_tac; done))

theorem primLitU_entry {g : Name} {fn : MFunc} (h : primLitU g = some fn) : EntryOK fn := by
  unfold primLitU at h
  split at h <;> (try cases h) <;> (intro b0 more hb; cases hb; rfl)

theorem stubParams_length : ∀ (ps : List RTy) (i : Nat), (Prim.stubParams i ps).length = ps.length
  | [], _ => rfl
  | _ :: ps, i => congrArg (· + 1) (stubParams_length ps (i + 1))

/-- The function of a linked primitive has one parameter for each argument, whatever the arity. -/
theorem linkedFn_entry (e : NatCall) : EntryOK (linkedFn e) := by
  intro b0 more hb
  simp only [linkedFn, Prim.stubFn, List.cons.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  simp [linkedFn, Prim.stubFn, stubParams_length]

theorem primLit_entry {g : Name} {fn : MFunc} (h : primLit g = some fn) : EntryOK fn := by
  unfold primLit at h
  split at h <;> (try cases h) <;> try (intro b0 more hb; cases hb; rfl)
  split at h
  · cases h; exact linkedFn_entry _
  · exact primLitU_entry h

/-- **`entryArgsB` holds for the functions of the model of every emitted program.** -/
theorem entryArgsB_fns2P (Pg : IProg) (ds : List (Decl .impure)) (ns cs ps : List Name)
    (N : Bool) : entryArgsB (fns2P Pg ds ns cs ps N) = true := by
  refine entryArgsB_of_forall fun fn hfn => ?_
  simp only [fns2P, fns2, List.mem_append] at hfn
  rcases hfn with (h | h) | h
  · simp only [declFns, List.mem_filterMap] at h
    obtain ⟨d, -, hd⟩ := h
    split at hd
    · rename_i fn' ms' hc
      cases hd
      exact compileDecl_entry hc
    · cases hd
  · simp only [cloFns, List.mem_filterMap] at h
    obtain ⟨f, -, hf⟩ := h
    split at hf
    · split at hf
      · rename_i fn' ms' hc
        cases hf
        exact compileClo_entry hc
      · cases hf
    · cases hf
  · simp only [primFns, List.mem_filterMap] at h
    obtain ⟨g, -, hg⟩ := h
    exact primLit_entry hg

end PureVeir.RtHandlers
