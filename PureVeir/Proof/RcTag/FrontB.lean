module

public import PureVeir.Proof.RcTag.Main
public import PureVeir.Proof.RcTag.Names

/-!
# The program theorem of the borrowing emitter with the flag `natTag`

`rcFrontB_interp_tag` is `rcFrontB_interp` for the module `natTag on C`, where `C` is the output of the
emitter with borrowed parameters: VeIR's interpreter on the parsed module returns the box of the λpure
number and every heap object that the run allocated is freed, or the model fails at every fuel and level.
The checks are those of `rcFrontB_interp` on the functions after `natTag on`, with the check `tagOKT` that
the replaced functions are the emitter's builtins. `rcFrontB_start_tag`: from VeIR's start memory.
-/

@[expose] public section

namespace PureVeir.Proof.RcTag

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.Ren PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink

/-- The functions that the knot runs, by symbol: `tableIB` with the flag. -/
def tableIT (on : Bool) (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) :
    List (ByteArray × MFunc) := tagT on (tableIB e root ds projB)

/-- The checks of the emitted functions: those of `rcOutBB` on the functions with the flag, and `tagOKT`. -/
def rcOutBT (on : Bool) (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) : Bool :=
  (tableGB e root ds projB).all (fun q => inlOK q.2) &&
  typedRC (fueled 0 (tableIT on e root ds projB)) &&
  (tableIT on e root ds projB).all (fun q => !q.2.blocks.isEmpty) &&
  tagOKT on (tableIB e root ds projB)

/-- The check of the parsed module `M`: the functions of the module `C` (after `natTag on`) that have a body
    have their shapes in it. -/
def rcParsedBT {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (on : Bool)
    (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) (C : Compiled) : Bool :=
  C.module.funcs.all fun fn => fn.blocks.isEmpty || shapedB M T (tableIT on e root ds projB) fn

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {on : Bool} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {projB : Bool}

/-- With the flag off, the checks are those of `rcFrontB_interp`. -/
theorem rcOutBT_off : rcOutBT false e root ds projB = rcOutBB e root ds projB := by
  simp [rcOutBT, rcOutBB, tableIT, tagT_off, tagOKT]

theorem rcParsedBT_off (C : Compiled) :
    rcParsedBT M T false e root ds projB C = rcParsedBB M T e root ds projB C := by
  simp [rcParsedBT, rcParsedBB, tableIT, tagT_off]

/-- `natTag` does not change `pg_inc` and `pg_dec`. -/
theorem tagFn_rt {fn : MFunc} (h : fn.name = "pg_inc" ∨ fn.name = "pg_dec") : tagFn on fn = fn := by
  cases on with
  | false => rfl
  | true =>
    show natTagFn fn = fn
    unfold natTagFn
    cases hf : natTagFns.find? (·.name == fn.name) with
    | none => rfl
    | some fT =>
      exfalso
      have hn : fT.name = fn.name := by simpa using List.find?_some hf
      obtain ⟨g, hg, hT⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hf)
      have h1 := List.all_eq_true.1 natTagPrims_rt g hg
      rw [← natTagLit_name hT, hn] at h1
      rcases h with h | h <;> rw [h] at h1 <;> simp at h1

theorem tagFn_inc : tagFn on incFnLit = incFnLit := tagFn_rt (.inl rfl)

theorem tagFn_dec : tagFn on decFnNLit = decFnNLit := tagFn_rt (.inr rfl)

/-- The shapes of the functions that the knot runs, from the check of the parsed module and the link
    `emit_linkB`. -/
theorem shapedN_of_parsed_tag (h : rcCheckBB e root ds projB = true) {C : Compiled}
    (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBT on e root ds projB = true)
    (hP : rcParsedBT M T on e root ds projB (natTag on C) = true) (fuel : Nat) :
    RcShapedN M T (fueled fuel (tableIT on e root ds projB)) := by
  obtain ⟨-, hl, hi, hd⟩ := emit_linkB h hC
  have hp : ∀ fn ∈ C.module.funcs, (tagFn on fn).blocks.isEmpty = false →
      FuncShapedC M T (tyFor (fueled fuel (tableIT on e root ds projB)) (tagFn on fn)) (tagFn on fn) := by
    intro fn hf hb
    have h1 := List.all_eq_true.1 hP (tagFn on fn) (by
      rw [natTag_funcs]; exact List.mem_map.2 ⟨fn, hf, rfl⟩)
    rw [hb, Bool.false_or] at h1
    rw [tyFor_fueled fuel]
    exact shapedB_sound h1
  simp only [rcOutBT, Bool.and_eq_true] at hO
  have h1 := hp _ hi (by rw [tagFn_inc]; decide +kernel)
  have h2 := hp _ hd (by rw [tagFn_dec]; decide +kernel)
  rw [tagFn_inc] at h1
  rw [tagFn_dec] at h2
  refine ⟨h1, h2, fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have hb := List.all_eq_true.1 hO.1.2 q' hq'
  obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
  obtain ⟨q₃, hq₃, rfl⟩ := List.mem_map.1 hq''
  exact hp _ (List.mem_of_find?_eq_some (hl q₃ hq₃)) (by simpa using hb)

/-- One level: a run of the knot fails, or it is the interpreter's run, returns the number and frees
    its memory. -/
theorem rcFrontB_level_tag (hT : TOK T) (hM : RcHandlers M) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBT on e root ds projB = true)
    (hP : rcParsedBT M T on e root ds projB (natTag on C) = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN (ovfOf M) T fi (fueled fuel (tableIT on e root ds projB)) n
        (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  obtain ⟨h1, hown, -⟩ := rcCheckBB_sound h
  have G := gateR_sound h1
  have hcomp := (emit_linkB h hC).1
  have hsh := shapedN_of_parsed_tag h hC hO hP fuel
  have hbig := noBigB_of_gate h
  simp only [rcOutBT, Bool.and_eq_true] at hO
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hf := (letI : OvfRt := ovfOf M
    rcMainBE_num_freed_emit_tag on hT8 hT32 hT16 hT64 hTp fi fuel G.ok G.frag hown hcomp hO.1.1.1 hbig hO.2
      G.root_decl G.root_ar (callDecl_gate h1 hrun) hcost hinv hgl hnla n)
  have hno : NoBig (fueled fuel (tableIT on e root ds projB)) := noBig_tagT (noBig_inlT hbig fuel)
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · refine .inr ⟨r, hr, ?_, hq⟩
    have hty : typedRC (fueled fuel (tableIT on e root ds projB)) = true := by
      rw [typedRC_fueled]; exact hO.1.1.2
    have hs : sgRt (sym (mangle (nameStr root))) = none := by
      have hfr := G.frag
      simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
      obtain ⟨d, hd, he⟩ := List.mem_map.1 G.root_decl
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound
        (hfr.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
      rw [he] at n1 n2 n3 n4
      simp [sgRt, n1, n2, n3, n4]
    obtain ⟨rt, hrt⟩ := (letI : OvfRt := ovfOf M; knotRCN_nullary hty hs hr)
    exact (knotRCN_le_interp hT hM hty hsh hno fi n hrt (a := #[]) trivial hr).1

/-- **The program theorem of the emitter with borrowed parameters, with the flag `natTag`.** The statement of
    `rcFrontB_interp` for the module `natTag on C`. -/
theorem rcFrontB_interp_tag (hT : TOK T) (hM : RcHandlers M) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBT on e root ds projB = true)
    (hP : rcParsedBT M T on e root ds projB (natTag on C) = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r) ∨
    ∀ fi fuel n, ∃ op, @knotRCN (ovfOf M) T fi (fueled fuel (tableIT on e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  by_cases hex : ∃ fi fuel n r, @knotRCN (ovfOf M) T fi (fueled fuel (tableIT on e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m = .ok r
  · obtain ⟨fi, fuel, n, r, hr⟩ := hex
    rcases rcFrontB_level_tag hT hM h hC hO hP hrun hcost hinv hgl hnla fi fuel n with
      ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · exact .inl ⟨a, hq⟩
  · refine .inr fun fi fuel n => ?_
    rcases rcFrontB_level_tag hT hM h hC hO hP hrun hcost hinv hgl hnla fi fuel n with hf | ⟨a, ha, -⟩
    · exact hf
    · exact absurd ⟨fi, fuel, n, a, ha⟩ hex

/-- **The same from VeIR's start memory** (`rcFrontB_start`). -/
theorem rcFrontB_start_tag (hT : TOK T) (hM : RcHandlers M) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBT on e root ds projB = true)
    (hP : rcParsedBT M T on e root ds projB (natTag on C) = true)
    {n₀ k : Nat} (hrun : evalDecl (IProg.ofDeclsP ds) n₀ root = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) (l : Nat) (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .ok r ∧
      RunFreed k (MemoryState.ofModule M l) r) ∨
    ∀ fi fuel n, ∃ op, @knotRCN (ovfOf M) T fi (fueled fuel (tableIT on e root ds projB)) n
      (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .fail op :=
  rcFrontB_interp_tag hT hM h hC hO hP (callDecl_of_evalPB h hrun) hcost (ofModule_ok M l hb).1
    (ofModule_ok M l hb).2 (nla_ofModule M l)

end PureVeir.Proof.RcTag
