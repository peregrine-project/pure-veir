module

public import PureVeir.Proof.RcRlink.LinkR
public import PureVeir.Proof.RcBlink.FrontB

/-!
# The knot with reset and reuse against VeIR's interpreter

`knotR_level`: from the check of the counted program, one successful run of the emitter, the computed
checks of its output and of the parsed module, and a run of the counted program that gives the number `k`:
a run of the knot fails, or it is the run of `interpretSym`, returns the box of `k`, and every heap object
that it allocated is freed. The rule for the knot is `knotRCN_below` (the borrow-link development), which holds for every
table without the symbol `pg_free_big`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.Ren PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink

/-- The table of the knot: the functions of the module before `inlineDec`. -/
def tableGR (root : Name) (X : Cnt) : List (ByteArray × MFunc) := tableR X.dr X.ss (X.Cs root) (X.Bs root)

/-- The functions of the module that the knot runs, by symbol. -/
def tableIR (root : Name) (X : Cnt) : List (ByteArray × MFunc) :=
  (tableGR root X).map fun q => (q.1, inlineDec q.2)

/-- The checks of the emitted functions: the inline fast path applies to them (`inlOK`), and after it
    they are typed and have a body. -/
def rcOutR (root : Name) (X : Cnt) : Bool :=
  (tableGR root X).all (fun q => inlOK q.2) && typedRC (fueled 0 (tableIR root X)) &&
  (tableIR root X).all (fun q => !q.2.blocks.isEmpty)

/-- The check of the parsed module `M`: the functions of the emitted module `C` that have a body have
    their shapes in it. -/
def rcParsedR {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (root : Name)
    (X : Cnt) (C : Compiled) : Bool :=
  C.module.funcs.all fun fn => fn.blocks.isEmpty || shapedB M T (tableIR root X) fn

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt}

/-- The shapes of the functions that the knot runs, from the check of the parsed module and the link. -/
theorem shapedR_of_parsed (hX : cntOf e root ds K = X) (h : cntGate root X = true) {C : Compiled}
    (hC : emitR e root ds K = .ok C) (hO : rcOutR root X = true) (hP : rcParsedR M T root X C = true)
    (fuel : Nat) : RcShapedN M T (fueled fuel (tableIR root X)) := by
  obtain ⟨-, hl, hi, hd⟩ := emit_linkR hX h hC
  have hp : ∀ fn ∈ C.module.funcs, fn.blocks.isEmpty = false →
      FuncShapedC M T (tyFor (fueled fuel (tableIR root X)) fn) fn := by
    intro fn hf hb
    have h1 := List.all_eq_true.1 hP fn hf
    rw [hb, Bool.false_or] at h1
    rw [tyFor_fueled fuel]
    exact shapedB_sound h1
  simp only [rcOutR, Bool.and_eq_true] at hO
  refine ⟨hp _ hi (by decide +kernel), hp _ hd (by decide +kernel), fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have hb := List.all_eq_true.1 hO.2 q' hq'
  obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
  exact hp _ (List.mem_of_find?_eq_some (hl q'' hq'')) (by simpa using hb)

theorem noBigR_of_gate (h : cntGate root X = true) :
    noBigR X.dr X.ss (X.Cs root) (X.Bs root) = true := by
  refine List.all_eq_true.2 fun q hq => ?_
  have hk : q.1 ∈ (namesR X.dr X.ss (X.Cs root) (X.Bs root)).map sym := by
    rw [← tableR_fst]; exact List.mem_map.2 ⟨q, hq, rfl⟩
  obtain ⟨s, hs, he⟩ := List.mem_map.1 hk
  rw [← he]
  have : s ≠ "pg_free_big" := fun e => (cntGate_sound h).aux s hs (by rw [e]; exact List.mem_cons_self)
  simpa using sym_ne this

/-- **One level of the knot with reset and reuse.** -/
theorem knotR_level (hT : TOK T) (hM : RcHandlers M) (hX : cntOf e root ds K = X)
    (h : cntGate root X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutR root X = true) (hP : rcParsedR M T root X C = true) {n₀ k : Nat}
    (hrun : callDecl (progR X.dr X.ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR X.dr X.ss) root [] < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN (ovfOf M) T fi (fueled (fuel + 4) (tableIR root X)) n (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  have G := cntGate_sound h
  have hcomp := (emit_linkR hX h hC).1
  have hsh := shapedR_of_parsed hX h hC hO hP (fuel + 4)
  have hbig := noBigR_of_gate h
  simp only [rcOutR, Bool.and_eq_true] at hO
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hf := (letI : OvfRt := ovfOf M
    rcMainR_num_freed_emit hT8 hT32 hT16 hT64 hTp fi fuel G.frag hcomp hO.1.1 hbig G.root_decl
      G.root_ar hrun hcost hinv hgl hnla n)
  rw [inlFns_fueled] at hf
  have hno : NoBig (fueled (fuel + 4) (tableIR root X)) := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
    simpa using List.all_eq_true.1 hbig q'' hq''
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · refine .inr ⟨r, hr, ?_, hq⟩
    have hty : typedRC (fueled (fuel + 4) (tableIR root X)) = true := by
      rw [typedRC_fueled]; exact hO.1.2
    have hs : sgRt (sym (mangle (nameStr root))) = none := by
      obtain ⟨d, hd, he⟩ := List.mem_map.1 G.root_decl
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound
        ((rcFragR_sound G.frag).names _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
      rw [he] at n1 n2 n3 n4
      simp [sgRt, n1, n2, n3, n4]
    obtain ⟨rt, hrt⟩ := (letI : OvfRt := ovfOf M; knotRCN_nullary hty hs hr)
    exact (knotRCN_le_interp hT hM hty hsh hno fi n hrt (a := #[]) trivial hr).1

end PureVeir.Proof.RcRlink
