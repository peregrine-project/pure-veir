module

public import PureVeir.Proof.RcBlink.LinkB
public import PureVeir.Proof.RcBlink.KnotN
public import PureVeir.Proof.RcFront.Prog
public import PureVeir.Proof.StartMem
public import PureVeir.Proof.InlineDec.Entry

/-!
# One theorem for the emitter with borrowed parameters

`rcFrontB_interp` is `rcFront_interp` for `compileProgRCB` (borrowed parameters, `pg_free_big` in
`pg_dec`, and the inline fast path of `pg_dec`): from the check `rcCheckBB` on the λpure program, one
successful run of `emitRCB0`, and the computed checks of its output (`rcOutBB`) and of the parsed
module (`rcParsedBB`), **VeIR's interpreter returns the box of the λpure number and every heap object
that the run allocated is freed, or the model fails at every fuel and level**.

The one additional hypothesis on the start memory is `NLA m`; it holds of VeIR's start memory
(`nla_ofModule`).
-/

@[expose] public section

namespace PureVeir.Proof.RcBlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.Ren PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront

/-! ## The checks of the output -/

/-- The functions of the module that the knot runs, by symbol: `tableGB` after `inlineDec`. -/
def tableIB (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) :
    List (ByteArray × MFunc) :=
  (tableGB e root ds projB).map fun q => (q.1, inlineDec q.2)

/-- The checks of the emitted functions: the inline fast path applies to them (`inlOK`), and after it
    they are typed and have a body. -/
def rcOutBB (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) : Bool :=
  (tableGB e root ds projB).all (fun q => inlOK q.2) &&
  typedRC (fueled 0 (tableIB e root ds projB)) &&
  (tableIB e root ds projB).all (fun q => !q.2.blocks.isEmpty)

/-- The check of the parsed module `M`: the functions of the emitted module `C` that have a body have
    their shapes in it. -/
def rcParsedBB {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (e : FVarId)
    (root : Name) (ds : List (Decl .impure)) (projB : Bool) (C : Compiled) : Bool :=
  C.module.funcs.all fun fn => fn.blocks.isEmpty || shapedB M T (tableIB e root ds projB) fn

theorem inlFns_fueled (fuel : Nat) (t : List (ByteArray × MFunc)) :
    inlFns (fueled fuel t) = fueled fuel (t.map fun q => (q.1, inlineDec q.2)) := by
  simp [inlFns, fueled]

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {projB : Bool}

/-- The shapes of the functions that the knot runs, from the check of the parsed module and the link
    `emit_linkB`. -/
theorem shapedN_of_parsed (h : rcCheckBB e root ds projB = true) {C : Compiled}
    (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBB e root ds projB = true)
    (hP : rcParsedBB M T e root ds projB C = true) (fuel : Nat) :
    RcShapedN M T (fueled fuel (tableIB e root ds projB)) := by
  obtain ⟨-, hl, hi, hd⟩ := emit_linkB h hC
  have hp : ∀ fn ∈ C.module.funcs, fn.blocks.isEmpty = false →
      FuncShapedC M T (tyFor (fueled fuel (tableIB e root ds projB)) fn) fn := by
    intro fn hf hb
    have h1 := List.all_eq_true.1 hP fn hf
    rw [hb, Bool.false_or] at h1
    rw [tyFor_fueled fuel]
    exact shapedB_sound h1
  simp only [rcOutBB, Bool.and_eq_true] at hO
  refine ⟨hp _ hi (by decide +kernel), hp _ hd (by decide +kernel), fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have hb := List.all_eq_true.1 hO.2 q' hq'
  obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
  exact hp _ (List.mem_of_find?_eq_some (hl q'' hq'')) (by simpa using hb)

theorem noBigB_of_gate (h : rcCheckBB e root ds projB = true) :
    noBigB (dsOf e (reachD root ds) ds) (sigB root projB (dsOf e (reachD root ds) ds)) projB
      (csOf (reachD root ds) ds) (bsOf (reachD root ds) ds) = true := by
  refine List.all_eq_true.2 fun q hq => ?_
  have hk : q.1 ∈ (namesC (dsOf e (reachD root ds) ds) (csOf (reachD root ds) ds)
      (bsOf (reachD root ds) ds)).map sym := by
    rw [← tableB_fst (S := sigB root projB (dsOf e (reachD root ds) ds)) (projB := projB)]
    exact List.mem_map.2 ⟨q, hq, rfl⟩
  obtain ⟨s, hs, he⟩ := List.mem_map.1 hk
  rw [← he]
  simpa using sym_ne ((rcCheckBB_sound h).2.2 s hs)

/-! ## The program theorem -/

/-- One level: a run of the knot fails, or it is the interpreter's run, returns the number and frees
    its memory. -/
theorem rcFrontB_level (hT : TOK T) (hM : RcHandlers M) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBB e root ds projB = true)
    (hP : rcParsedBB M T e root ds projB C = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (fi fuel n : Nat) :
    OkOrFail (@knotRCN (ovfOf M) T fi (fueled fuel (tableIB e root ds projB)) n
        (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r := by
  obtain ⟨h1, hown, -⟩ := rcCheckBB_sound h
  have G := gateR_sound h1
  have hcomp := (emit_linkB h hC).1
  have hsh := shapedN_of_parsed h hC hO hP fuel
  have hbig := noBigB_of_gate h
  simp only [rcOutBB, Bool.and_eq_true] at hO
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hf := (letI : OvfRt := ovfOf M
    rcMainBE_num_freed_emit hT8 hT32 hT16 hT64 hTp fi fuel G.ok G.frag hown hcomp hO.1.1 hbig
      G.root_decl G.root_ar (callDecl_gate h1 hrun) hcost hinv hgl hnla n)
  have hno : NoBig (fueled fuel (tableIB e root ds projB)) := by
    have := noBig_of_B hbig fuel
    rwa [inlFns_fueled] at this
  rw [inlFns_fueled] at hf
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · refine .inr ⟨r, hr, ?_, hq⟩
    have hty : typedRC (fueled fuel (tableIB e root ds projB)) = true := by
      rw [typedRC_fueled]; exact hO.1.2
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

/-- **The program theorem of the emitter with borrowed parameters.** `ds` is a λpure program, `root`
    its main function, `C` the emitter's output, `M` the parsed module. If the checks hold and `root`
    returns the number `k` in λpure (with the full table of builtins), then VeIR's run of `root`
    returns the box of `k` and every heap object that it allocated is freed, or the model fails at
    every fuel and level.

    `hcost` bounds the references of the run (the counters are 32-bit words). The model fails when
    memory runs out, at a number `≥ 2^63`, at a call of `pg_free_big`, and where the module's
    `lean_nat_overflow_mul` does not return the box of a product below `2^63` with only dead new objects
    (`ovfRt`). -/
theorem rcFrontB_interp (hT : TOK T) (hM : RcHandlers M) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBB e root ds projB = true)
    (hP : rcParsedBB M T e root ds projB C = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32)
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed k m r) ∨
    ∀ fi fuel n, ∃ op, @knotRCN (ovfOf M) T fi (fueled fuel (tableIB e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  by_cases hex : ∃ fi fuel n r, @knotRCN (ovfOf M) T fi (fueled fuel (tableIB e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m = .ok r
  · obtain ⟨fi, fuel, n, r, hr⟩ := hex
    rcases rcFrontB_level hT hM h hC hO hP hrun hcost hinv hgl hnla fi fuel n with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · exact .inl ⟨a, hq⟩
  · refine .inr fun fi fuel n => ?_
    rcases rcFrontB_level hT hM h hC hO hP hrun hcost hinv hgl hnla fi fuel n with hf | ⟨a, ha, -⟩
    · exact hf
    · exact absurd ⟨fi, fuel, n, a, ha⟩ hex

/-! ## The hypotheses for a front -/

/-- The run of the front (`evalDecl` with the builtins of the never-freeing route) is the run that
    `rcFrontB_interp` asks for. -/
theorem callDecl_of_evalPB (h : rcCheckBB e root ds projB = true) {n k : Nat}
    (hr : evalDecl (IProg.ofDeclsP ds) n root = .ok (.num k)) :
    callDecl (progFull ds) (n + 1) root [] = .ok (.num k) :=
  callDecl_of_evalP (rcCheckBB_sound h).1 hr

/-- **`rcFrontB_interp` from VeIR's start memory**, with the run and the budget in the form that a
    front gives them. -/
theorem rcFrontB_start (hT : TOK T) (hM : RcHandlers M) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBB e root ds projB = true)
    (hP : rcParsedBB M T e root ds projB C = true)
    {n₀ k : Nat} (hrun : evalDecl (IProg.ofDeclsP ds) n₀ root = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) (l : Nat) (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .ok r ∧
      RunFreed k (MemoryState.ofModule M l) r) ∨
    ∀ fi fuel n, ∃ op, @knotRCN (ovfOf M) T fi (fueled fuel (tableIB e root ds projB)) n
      (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .fail op :=
  rcFrontB_interp hT hM h hC hO hP (callDecl_of_evalPB h hrun) hcost (ofModule_ok M l hb).1
    (ofModule_ok M l hb).2 (nla_ofModule M l)

end PureVeir.Proof.RcBlink
