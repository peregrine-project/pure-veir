module

public import PureVeir.Proof.RcMain.GateP
public import PureVeir.Proof.RcLink.MainLink
public import PureVeir.Proof.RcLive.Run

/-!
# One theorem for the counted emitter

`rcFront_interp` combines `rcEmit_num` (the emitter-link development), `rcMain_module` (the counting-link development) and
`rcMain_num_freed` (the leak-freedom development): from the check `rcCheckB` on the λpure program, one successful run
of the counted emitter `emitRC0`, and the computed checks of its output (`rcOutB` on the emitted
module, `rcParsedB` on the parsed one), **VeIR's interpreter returns the box of the λpure number
and every heap object that the run allocated is freed, or the model fails at every fuel and level**.
-/

@[expose] public section

namespace PureVeir.Proof.RcFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcLink

/-- **The result of a run from the memory `m`**: the box of the number `k`, and every heap object
    that the run allocated is dead. -/
def RunFreed (k : Nat) (m : MemoryState) (r : MemoryState × Array RuntimeValue) : Prop :=
  RunNum k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
    m.objects.size ≤ i → o.frame = none → o.live = false

/-- The checks of the emitted module `C`: the functions are typed, and those that the knot runs are
    in the module with a body. -/
def rcOutB (e : FVarId) (root : Name) (ds : List (Decl .impure)) (C : Compiled) : Bool :=
  let R := reachD root ds
  rcTypB (dsOf e R ds) (csOf R ds) (bsOf R ds) && rcModB (dsOf e R ds) (csOf R ds) (bsOf R ds) C

/-- The check of the parsed module `M`: the emitted functions have their shapes in it. -/
def rcParsedB {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (e : FVarId)
    (root : Name) (ds : List (Decl .impure)) (C : Compiled) : Bool :=
  let R := reachD root ds
  modShapesB M T (dsOf e R ds) (csOf R ds) (bsOf R ds) C

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)}

/-- One level: a run of the counted knot fails, or it is the interpreter's run, returns the number
    and frees its memory. -/
theorem rcFront_level (hT : TOK T) (hM : RcHandlers M) (h : rcCheckB e root ds = true)
    {C : Compiled} (hC : emitRC0 e root ds = .ok C) (hO : rcOutB e root ds C = true)
    (hP : rcParsedB M T e root ds C = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (dsOf e (reachD root ds) ds)) root [] < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (fi fuel n : Nat) :
    OkOrFail (@knotRC (ovfOf M) T fi (fueled fuel (tableG e root ds)) n (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  have G := gateR_sound h
  have hcomp := (emit_link h hC).1
  simp only [rcOutB, Bool.and_eq_true] at hO
  have hr := callDecl_subD (e := e) G.ok (callDecl_gate h hrun)
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hL := (rcMain_link hT hM G.frag hcomp hO.1 (rcShapesB_of_module hO.2 hP) G.root_decl
    G.root_ar hr hcost hinv hgl fi fuel n).2
  rcases (letI : OvfRt := ovfOf M
    Live.rcMain_num_freed hT8 hT32 hT16 hT64 hTp fi fuel G.frag hcomp G.root_decl G.root_ar hr
      hcost hinv hgl n) with hf | ⟨r, hk, hq⟩
  · exact .inl hf
  · exact .inr ⟨r, hk, (hL r hk).1, hq⟩

/-- **The program theorem of the counted emitter.** `ds` is a λpure program, `root` its main
    function, `C` the emitter's output, `M` the parsed module. If the checks hold and `root`
    returns the number `k` in λpure (with the full table of builtins), then VeIR's run of `root`
    returns the box of `k` and every heap object that it allocated is freed, or the model fails at
    every fuel and level.

    `hcost` bounds the references of the run (the counters are 32-bit words). The model fails when
    memory runs out, at a number `≥ 2^63`, and where the module's `lean_nat_overflow_mul` does not return
    the box of a product below `2^63` with only dead new objects (`ovfRt`). -/
theorem rcFront_interp (hT : TOK T) (hM : RcHandlers M) (h : rcCheckB e root ds = true)
    {C : Compiled} (hC : emitRC0 e root ds = .ok C) (hO : rcOutB e root ds C = true)
    (hP : rcParsedB M T e root ds C = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC (dsOf e (reachD root ds) ds)) root [] < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r) ∨
    ∀ fi fuel n, ∃ op, @knotRC (ovfOf M) T fi (fueled fuel (tableG e root ds)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  by_cases hex : ∃ fi fuel n r, @knotRC (ovfOf M) T fi (fueled fuel (tableG e root ds)) n
      (sym (mangle (nameStr root))) #[] m = .ok r
  · obtain ⟨fi, fuel, n, r, hr⟩ := hex
    rcases rcFront_level hT hM h hC hO hP hrun hcost hinv hgl fi fuel n with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · exact .inl ⟨a, hq⟩
  · refine .inr fun fi fuel n => ?_
    rcases rcFront_level hT hM h hC hO hP hrun hcost hinv hgl fi fuel n with hf | ⟨a, ha, -⟩
    · exact hf
    · exact absurd ⟨fi, fuel, n, a, ha⟩ hex

end PureVeir.Proof.RcFront
