module

public import PureVeir.Proof.Arena.LinkA
public import PureVeir.Proof.Arena.Tag
public import PureVeir.Proof.RcTag.FrontB

/-!
# The program theorem of the borrowing emitter with the arena

`rcFrontB_arena` is `rcFrontB_interp` for a module whose `pg_alloc` and `pg_free` are the functions of the
arena (`ArHandlers`), from a start memory with an arena (`ArStart`): VeIR's interpreter on the parsed module
returns the box of the λpure number and at the end every block of the used region is on a free list, or the
model of the arena fails at every fuel and level.

Two flags: `alc`: the inline path of `pg_alloc` (`inlineAlloc`, as `compileProgRCBA`); `on`: `natTag`. The
module is `arMod alc on C` for the output `C` of `emitRCB0`.

Against `rcFrontB_interp` the new premises are the computed check `rcArBB`, `ArStart` for `HeapInv`,
`GlobalsOK` and `NLA`, and `hm`: the run of the model without reuse of addresses returns.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.Ren PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag

/-- The inline path of `pg_alloc`, by the flag. -/
def alcFn (alc : Bool) (fn : MFunc) : MFunc := if alc then inlineAlloc fn else fn

/-- The table after the inline paths, before `natTag`. -/
def tableIA (alc : Bool) (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) :
    List (ByteArray × MFunc) := (tableIB e root ds projB).map fun q => (q.1, alcFn alc q.2)

/-- The functions that the knot runs. -/
def tableAT (alc on : Bool) (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) :
    List (ByteArray × MFunc) := tagT on (tableIA alc e root ds projB)

/-- The module with the inline path of `pg_alloc` and `natTag`, by the flags. -/
def arMod (alc on : Bool) (C : Compiled) : Compiled :=
  natTag on { C with module := { funcs := C.module.funcs.map (alcFn alc) } }

/-- The checks of the emitted functions. -/
def rcOutBA (alc on : Bool) (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) : Bool :=
  (tableGB e root ds projB).all (fun q => inlOK q.2) &&
  (tableGB e root ds projB).all (fun q => !alc || allocInlOK (inlineDec q.2)) &&
  typedRC (fueled 0 (tableAT alc on e root ds projB)) &&
  (tableAT alc on e root ds projB).all (fun q => !q.2.blocks.isEmpty) &&
  tagOKT on (tableIA alc e root ds projB)

/-- The check of the parsed module `M`. -/
def rcParsedBA {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (alc on : Bool)
    (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) (C : Compiled) : Bool :=
  C.module.funcs.all fun fn => fn.blocks.isEmpty || shapedB M T (tableAT alc on e root ds projB) fn

/-- The check of the table for the arena. -/
def rcArBB (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) : Bool :=
  let R := reachD root ds
  arCheckB (dsOf e R ds) (PureVeir.Proof.RcBlink.sigB root projB (dsOf e R ds)) projB (csOf R ds) (bsOf R ds) root

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on : Bool} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {projB : Bool}

theorem arMod_funcs (C : Compiled) :
    (arMod alc on C).module.funcs = C.module.funcs.map fun fn => PureVeir.Proof.RcTag.tagFn on (alcFn alc fn) := by
  unfold arMod
  rw [natTag_funcs, List.map_map]; rfl

theorem alcFn_inc : alcFn alc incFnLit = incFnLit := by
  cases alc <;> decide +kernel

theorem alcFn_dec : alcFn alc decFnNLit = decFnNLit := by
  cases alc <;> decide +kernel

theorem shapedN_arena (h : rcCheckBB e root ds projB = true) {C : Compiled}
    (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBA alc on e root ds projB = true)
    (hP : rcParsedBA M T alc on e root ds projB (arMod alc on C) = true) (fuel : Nat) :
    RcShapedN M T (fueled fuel (tableAT alc on e root ds projB)) := by
  obtain ⟨-, hl, hi, hd⟩ := emit_linkB h hC
  have hp : ∀ fn ∈ C.module.funcs, (PureVeir.Proof.RcTag.tagFn on (alcFn alc fn)).blocks.isEmpty = false →
      FuncShapedC M T (tyFor (fueled fuel (tableAT alc on e root ds projB))
        (PureVeir.Proof.RcTag.tagFn on (alcFn alc fn))) (PureVeir.Proof.RcTag.tagFn on (alcFn alc fn)) := by
    intro fn hf hb
    have h1 := List.all_eq_true.1 hP _ (by rw [arMod_funcs]; exact List.mem_map.2 ⟨fn, hf, rfl⟩)
    rw [hb, Bool.false_or] at h1
    rw [tyFor_fueled fuel]
    exact shapedB_sound h1
  simp only [rcOutBA, Bool.and_eq_true] at hO
  have h1 := hp _ hi (by rw [alcFn_inc, tagFn_inc]; decide +kernel)
  have h2 := hp _ hd (by rw [alcFn_dec, tagFn_dec]; decide +kernel)
  rw [alcFn_inc, tagFn_inc] at h1
  rw [alcFn_dec, tagFn_dec] at h2
  refine ⟨h1, h2, fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have hb := List.all_eq_true.1 hO.1.2 q' hq'
  obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq'
  obtain ⟨q₃, hq₃, rfl⟩ := List.mem_map.1 hq₂
  obtain ⟨q₄, hq₄, rfl⟩ := List.mem_map.1 hq₃
  exact hp _ (List.mem_of_find?_eq_some (hl q₄ hq₄)) (by simpa using hb)

theorem tableIA_true : tableIA true e root ds projB = inlAT (tableGB e root ds projB) := by
  simp [tableIA, tableIB, inlAT, alcFn]

theorem tableIA_false : tableIA false e root ds projB = inlT (tableGB e root ds projB) := by
  simp [tableIA, tableIB, inlT, alcFn]

/-- **One level with the arena**: a run of the knot fails, or it is the interpreter's run, returns the number
    and frees all its memory. -/
theorem rcFrontB_arena_level (hT : TOK T) (hM : ArHandlers M T) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBA alc on e root ds projB = true)
    (hP : rcParsedBA M T alc on e root ds projB (arMod alc on C) = true)
    (hA : rcArBB e root ds projB = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (tableGB e root ds projB)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) (fi fuel n : Nat) :
    OkOrFail (@knotAN (ovfOf M) T fi (fueled fuel (tableAT alc on e root ds projB)) n
        (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r := by
  obtain ⟨h1, hown, -⟩ := rcCheckBB_sound h
  have G := gateR_sound h1
  have hcomp := (emit_linkB h hC).1
  have hsh := shapedN_arena h hC hO hP fuel
  have hbig := noBigB_of_gate h
  simp only [rcOutBA, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨hinl, halc⟩, hty⟩, -⟩, htag⟩ := hO
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hf : OkOrFail (@knotAN (ovfOf M) T fi (fueled fuel (tableAT alc on e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m) (RunArena lo hi k) := by
    letI : OvfRt := ovfOf M
    unfold tableAT
    cases alc with
    | true =>
      rw [tableIA_true] at htag ⊢
      exact rcMainBE_arena_freed_emit_tag on hT8 hT32 hT16 hT64 hTp fi fuel G.ok G.frag hown hcomp hinl hbig hA
        G.root_decl G.root_ar (callDecl_gate h1 hrun) hcost hst n hm
        (List.all_eq_true.2 fun q hq => by simpa using List.all_eq_true.1 halc q hq) htag
    | false =>
      rw [tableIA_false] at htag ⊢
      exact rcMainBE_arena_freed_call_tag on hT8 hT32 hT16 hT64 hTp fi fuel G.ok G.frag hown hcomp hinl hbig hA
        G.root_decl G.root_ar (callDecl_gate h1 hrun) hcost hst n hm htag
  have hno : NoBig (fueled fuel (tableAT alc on e root ds projB)) := by
    refine noBig_tagT fun q hq => ?_
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
    exact noBig_inlT hbig fuel (q₂.1, fuel, q₂.2) (List.mem_map.2 ⟨q₂, hq₂, rfl⟩)
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · refine .inr ⟨r, hr, ?_, hq⟩
    have hty' : typedRC (fueled fuel (tableAT alc on e root ds projB)) = true := by
      rw [typedRC_fueled]; exact hty
    have hs : sgRt (sym (mangle (nameStr root))) = none := by
      have hfr := G.frag
      simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
      obtain ⟨d, hd, he⟩ := List.mem_map.1 G.root_decl
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound
        (hfr.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
      rw [he] at n1 n2 n3 n4
      simp [sgRt, n1, n2, n3, n4]
    obtain ⟨rt, hrt⟩ := (letI : OvfRt := ovfOf M; knotAN_nullary hty' hs hr)
    exact (knotAN_le_interp hT hM hty' hsh hno fi n hrt (a := #[]) trivial hr).1

/-- **The program theorem of the borrowing emitter with the arena.** `ds` is a λpure program, `root` its main
    function, `C` the emitter's output, `M` the parsed module `arMod alc on C`, whose `pg_alloc` and `pg_free`
    are the functions of the arena. If the checks hold and `root` returns the number `k` in λpure, then VeIR's
    run of `root` from a start memory with the arena `[lo, hi)` returns the box of `k`, and at the end every
    block of the used region is on a free list; or the model of the arena fails at every fuel and level: when
    the arena is full, at a request of more than 65528 bytes, at a call of `pg_free_big`, at a stack object
    above the heap limit of `m`, and where the module's `lean_nat_overflow_mul` does not return the box of a
    product below `2^63` with the arena kept (`arMul`). The second alternative is about the model only: at
    `pg_free_big` and at the multiplication VeIR's run can go on, and the theorem says nothing about it.

    `hm`: the run of the model, whose allocator never gives an address again, returns at some fuel and
    level. The model's multiplication fails at a product from `2^63` on, so `hm` excludes the programs with
    such a product. -/
theorem rcFrontB_arena (hT : TOK T) (hM : ArHandlers M T) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBA alc on e root ds projB = true)
    (hP : rcParsedBA M T alc on e root ds projB (arMod alc on C) = true)
    (hA : rcArBB e root ds projB = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (tableGB e root ds projB)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r) ∨
    ∀ fi fuel n, ∃ op, @knotAN (ovfOf M) T fi (fueled fuel (tableAT alc on e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  by_cases hex : ∃ fi fuel n r, @knotAN (ovfOf M) T fi (fueled fuel (tableAT alc on e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m = .ok r
  · obtain ⟨fi, fuel, n, r, hr⟩ := hex
    rcases rcFrontB_arena_level hT hM h hC hO hP hA hrun hcost hst hm fi fuel n with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · exact .inl ⟨a, hq⟩
  · refine .inr fun fi fuel n => ?_
    rcases rcFrontB_arena_level hT hM h hC hO hP hA hrun hcost hst hm fi fuel n with hf | ⟨a, ha, -⟩
    · exact hf
    · exact absurd ⟨fi, fuel, n, a, ha⟩ hex

end PureVeir.Proof.Arena
