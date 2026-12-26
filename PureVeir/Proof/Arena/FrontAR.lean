module

public import PureVeir.Proof.Arena.FrontA
public import PureVeir.Proof.RcRlink.FrontS

/-!
# The program theorem of the reuse emitter with the arena

`rcFrontS_arena` is `rcFrontS_interp` (the reuse-link development) for a module whose `pg_alloc` and `pg_free` are the
functions of the arena, with the flags `alc` and `on` of `FrontA.lean`: one gate, one run of the emitter, the
computed checks, a run of the λpure program and its budget. The new premises are those of `rcFrontB_arena`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.Ren PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag PureVeir.Proof.RcRlink

/-- The table after the inline paths, before `natTag`. -/
def tableRA (alc : Bool) (root : Name) (X : Cnt) : List (ByteArray × MFunc) :=
  (tableIR root X).map fun q => (q.1, alcFn alc q.2)

/-- The functions that the knot runs. -/
def tableRT (alc on : Bool) (root : Name) (X : Cnt) : List (ByteArray × MFunc) := tagT on (tableRA alc root X)

/-- The checks of the emitted functions. -/
def rcOutRA (alc on : Bool) (root : Name) (X : Cnt) : Bool :=
  (tableGR root X).all (fun q => inlOK q.2) &&
  (tableGR root X).all (fun q => !alc || allocInlOK (inlineDec q.2)) &&
  typedRC (fueled 0 (tableRT alc on root X)) &&
  (tableRT alc on root X).all (fun q => !q.2.blocks.isEmpty) &&
  tagOKT on (tableRA alc root X)

/-- The check of the parsed module `M`. -/
def rcParsedRA {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (alc on : Bool)
    (root : Name) (X : Cnt) (C : Compiled) : Bool :=
  C.module.funcs.all fun fn => fn.blocks.isEmpty || shapedB M T (tableRT alc on root X) fn

/-- The check of the table for the arena. -/
def rcArR (root : Name) (X : Cnt) : Bool := arCheckR X.dr X.ss (X.Cs root) (X.Bs root) root

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on : Bool} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {fc fs : Nat} {A : Tab}

theorem shapedR_arena (hX : cntOf e root ds K = X) (h : cntGate root X = true) {C : Compiled}
    (hC : emitR e root ds K = .ok C) (hO : rcOutRA alc on root X = true)
    (hP : rcParsedRA M T alc on root X (arMod alc on C) = true) (fuel : Nat) :
    RcShapedN M T (fueled fuel (tableRT alc on root X)) := by
  obtain ⟨-, hl, hi, hd⟩ := emit_linkR hX h hC
  have hp : ∀ fn ∈ C.module.funcs, (PureVeir.Proof.RcTag.tagFn on (alcFn alc fn)).blocks.isEmpty = false →
      FuncShapedC M T (tyFor (fueled fuel (tableRT alc on root X))
        (PureVeir.Proof.RcTag.tagFn on (alcFn alc fn))) (PureVeir.Proof.RcTag.tagFn on (alcFn alc fn)) := by
    intro fn hf hb
    have h1 := List.all_eq_true.1 hP _ (by rw [arMod_funcs]; exact List.mem_map.2 ⟨fn, hf, rfl⟩)
    rw [hb, Bool.false_or] at h1
    rw [tyFor_fueled fuel]
    exact shapedB_sound h1
  simp only [rcOutRA, Bool.and_eq_true] at hO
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

/-- **One level with the arena**, from a run of the counted program. -/
theorem knotR_arena_level (hT : TOK T) (hM : ArHandlers M T) (hX : cntOf e root ds K = X)
    (h : cntGate root X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutRA alc on root X = true) (hP : rcParsedRA M T alc on root X (arMod alc on C) = true)
    (hA : rcArR root X = true) {n₀ k : Nat}
    (hrun : callDecl (progR X.dr X.ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR X.dr X.ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableGR root X)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) (fi fuel n : Nat) :
    OkOrFail (@knotAN (ovfOf M) T fi (fueled (fuel + 4) (tableRT alc on root X)) n
        (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r := by
  have G := cntGate_sound h
  have hcomp := (emit_linkR hX h hC).1
  have hsh := shapedR_arena hX h hC hO hP (fuel + 4)
  have hbig := noBigR_of_gate h
  simp only [rcOutRA, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨hinl, halc⟩, hty⟩, -⟩, htag⟩ := hO
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hf : OkOrFail (@knotAN (ovfOf M) T fi (fueled (fuel + 4) (tableRT alc on root X)) n
      (sym (mangle (nameStr root))) #[] m) (RunArena lo hi k) := by
    letI : OvfRt := ovfOf M
    unfold tableRT
    cases alc with
    | true =>
      have e1 : tableRA true root X = inlAT (tableGR root X) := by simp [tableRA, tableIR, inlAT, alcFn]
      rw [e1] at htag ⊢
      have := rcMainR_arena_freed_emit hT8 hT32 hT16 hT64 hTp fi fuel G.frag hcomp hinl
        (List.all_eq_true.2 fun q hq => by simpa using List.all_eq_true.1 halc q hq) hbig hA G.root_decl
        G.root_ar hrun hcost hst n hm
      rw [inlFnsA_fueled] at this
      exact knotAN_tag_okOrFail htag this
    | false =>
      have e1 : tableRA false root X = inlT (tableGR root X) := by simp [tableRA, tableIR, inlT, alcFn]
      rw [e1] at htag ⊢
      have := rcMainR_arena_freed_call hT8 hT32 hT16 hT64 hTp fi fuel G.frag hcomp hinl hbig hA G.root_decl
        G.root_ar hrun hcost hst n hm
      rw [inlFnsD_fueled] at this
      exact knotAN_tag_okOrFail htag this
  have hno : NoBig (fueled (fuel + 4) (tableRT alc on root X)) := by
    refine noBig_tagT fun q hq => ?_
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
    exact noBig_inlT hbig (fuel + 4) (q₂.1, fuel + 4, q₂.2) (List.mem_map.2 ⟨q₂, hq₂, rfl⟩)
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · refine .inr ⟨r, hr, ?_, hq⟩
    have hty' : typedRC (fueled (fuel + 4) (tableRT alc on root X)) = true := by
      rw [typedRC_fueled]; exact hty
    have hs : sgRt (sym (mangle (nameStr root))) = none := by
      obtain ⟨d, hd, he⟩ := List.mem_map.1 G.root_decl
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound
        ((rcFragR_sound G.frag).names _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
      rw [he] at n1 n2 n3 n4
      simp [sgRt, n1, n2, n3, n4]
    obtain ⟨rt, hrt⟩ := (letI : OvfRt := ovfOf M; knotAN_nullary hty' hs hr)
    exact (knotAN_le_interp hT hM hty' hsh hno fi n hrt (a := #[]) trivial hr).1

/-- **The program theorem of the emitter with reset and reuse, with the arena.** The statement of
    `rcFrontS_interp` for the module `arMod alc on C` with the allocator and the free function of the arena:
    VeIR's run returns the box of `k`, and at the end every block of the used region is on a free list, or the
    model of the arena fails at every fuel and level (the cases are those of `rcFrontB_arena`). -/
theorem rcFrontS_arena (hT : TOK T) (hM : ArHandlers M T) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutRA alc on root X = true) (hP : rcParsedRA M T alc on root X (arMod alc on C) = true)
    (hA : rcArR root X = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableGR root X)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r) ∨
    ∀ fi fuel n, ∃ op, @knotAN (ovfOf M) T fi (fueled (fuel + 4) (tableRT alc on root X)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  simp only [rcCheckT, Bool.and_eq_true] at h
  have h1 := h.1
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b, hb⟩ := sizes_of_flow h.2 (srcB_sound h1.1.1).2.2.2.1 (callDecl_srcD h1.1.1 hrun)
  obtain ⟨⟨m₁, h3⟩, h4⟩ := counted_run h.1 hrun hb
  have key := knotR_arena_level hT hM hX h1.1.2 hC hO hP hA h3 (Nat.lt_of_le_of_lt h4 (hcost _ _ hb)) hst hm
  by_cases hex : ∃ fi fuel n r, @knotAN (ovfOf M) T fi (fueled (fuel + 4) (tableRT alc on root X)) n
      (sym (mangle (nameStr root))) #[] m = .ok r
  · obtain ⟨fi, fuel, n, r, hr⟩ := hex
    rcases key fi fuel n with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · exact .inl ⟨a, hq⟩
  · refine .inr fun fi fuel n => ?_
    rcases key fi fuel n with hf | ⟨a, ha, -⟩
    · exact hf
    · exact absurd ⟨fi, fuel, n, a, ha⟩ hex

end PureVeir.Proof.Arena
