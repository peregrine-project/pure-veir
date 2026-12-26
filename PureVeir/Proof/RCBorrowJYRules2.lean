module

public import PureVeir.Proof.RCBorrowY
public import PureVeir.Proof.RCBorrowJoin
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Scalar rules with borrowed variables and join-point frames

The owned-only scalar rules of the fragment with join points (`PureVeir.Proof.RCJoin`: `sim_slit_cntJ`,
`sim_scases_cntJ`, `sim_sproj_cntJ`, `sim_uproj_cntJ`) under the invariant with borrowed variables
`CntPreY` (`PureVeir.Proof.RCBorrowYDefs`): the proofs are the owned-only with `YOK` of the start registers
carried to the continuation (`YOK.let`, the registers of `Yv` do not change). The owned-only
`ctripleJ_deadTail` (dead alternatives) has a false precondition and needs no counterpart.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop}

/-- **A scalar literal with borrowed variables** (`sim_slit_cntJ` with `YOK` carried): `let y : uw := (k : UIntw)`; `y` is not a
    reference (neither owned nor borrowed), the memory and the counts are unchanged. -/
theorem sim_slit_cntYJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {l : LitValue} {n w : Nat}
    (hval : d.value = .lit l) (hl : litUInt l = some (n, w)) (hty : rtyOf d.type = .ok (.u w))
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ Yv) {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u w) } k)
      (CntPreY R M U { env with vars := env.vars.insert d.fvarId (r, .u w) } ((d.fvarId, .num n) :: ρ)
        O V Yv Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  obtain ⟨hk, -⟩ := litUInt_spec hl
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ Yv ++ V, z ≠ d.fvarId := fun z hz h => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hyY (h ▸ hz)
    · exact hyV (h ▸ hz)
  have hgen : genLet env (.lit l) (.u w) = constI w n := by
    cases l <;> simp only [litUInt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;>
      obtain ⟨rfl, rfl⟩ := hl <;> simp [genLet, litOf, coerce]
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreY R M U env ρ O V Yv Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n' regs m =>
      n₀ ≤ n' ∧ OldName n' r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (cInt w n) ∧ CntPreY R M U env ρ O V Yv Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n' regs m => Mid r n' regs m) (fun bs => ?_) fun r => ?_
    · rw [hval, hgen]
      refine Triple.conseq (constI_spec w n _) ?_ (fun _ _ _ _ h => h)
      rintro n' regs m ⟨rfl, rfl, rfl, hpre⟩
      exact ⟨by omega, oldName_new digitFree_c, AgreeBelow.set digitFree_c (Nat.le_refl _) _, rfl,
        Regs.set_same _ _ _, hpre⟩
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n' regs m ⟨hle, hold, hag, rfl, hr, ⟨hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩, hY⟩
      have hrel : Rv R m₀ (.u w) (.num n) (cInt w n) := by
        show w = w ∧ (BitVec.ofInt w (n : Int)).toNat = n
        refine ⟨rfl, ?_⟩
        rw [bitVec_ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
      exact ⟨⟨namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hbud, hBw⟩,
        hY.let hyY hnb hag⟩

/-- **`cases` on a scalar with borrowed variables** (`sim_scases_cntJ` with `YOK` carried): the switch reads the discriminant's register;
    the selected alternative continues under the invariant. -/
theorem sim_scases_cntYJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {cs : Cases .impure} {q : String}
    {w kv : Nat} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .u w)) (hx : ρ.find? cs.discr = some (.num kv))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (halt : altForTag cs.alts.toList kv = some code₀) {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleJ ctx T call Φ (genCode env cs.alts[j].getCode)
        (fun bs n regs m => CntPreY R M U env ρ O V Yv Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTripleJ ctx T call Φ (genCode env (.cases cs)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  rw [genCode_cases]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.u w = t := by simpa using hst
  refine CTriple.conseq (casesTail_spec (fun c => genCode env c) cs q w hw
    (fun code bs n regs m => Φ bs ∧ (CntPreY R M U env ρ O V Yv Tx B bs n regs m ∧ code = code₀)) Q halts)
    ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨hΦ, hpre⟩
  obtain ⟨⟨hnb, hinvC⟩, hY⟩ := id hpre
  obtain ⟨L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := id hinvC
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs.1 cs.discr _ hx trivial
  rw [hq] at hs; cases hs
  obtain ⟨bv, rfl, hbv⟩ := rv_u_num' hrel
  exact ⟨bv, Regs.int_of hr, code₀, by rw [hbv]; exact halt, fun n' hn' => ⟨hΦ, ⟨⟨hnb.mono hn', hinvC⟩, hY⟩, rfl⟩⟩

/-- **A scalar projection with borrowed variables** (`sim_sproj_cntJ` with `YOK` carried; `x` may be a
    borrowed variable): `let y : uw := sproj n off x` reads the
    scalar field of the counted object of `x`; `y` is not a reference, the memory and the counts
    are unchanged. The layout premises are those of the persistent route (`SprojLayout`: `n` is
    `size + usize` of the constructor of `x`, the field has `w / 8` bytes) and that the field lies
    in the scalar area (`off + w / 8 ≤ ssize`). -/
theorem sim_sproj_cntYJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n off : Nat} {x : FVarId} {q : String} {w : Nat}
    {sg : IntegerType.Signedness} (hT : (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {v : Nat}
    (hval : d.value = .sproj n off x) (hty : rtyOf d.type = .ok (.u w))
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (hv : (sc.find? (·.1 == n + off)).map (·.2) = some v)
    (hn : n = ctorWords ci) (hwid : scalarWidth R ci (n + off) = w / 8)
    (hss : off + w / 8 ≤ ci.ssize)
    (hacc : x ∈ O ∨ x ∈ V ∨ x ∈ Yv) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V)
    (hyY : d.fvarId ∉ Yv)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u w) } k)
      (CntPreY R M U { env with vars := env.vars.insert d.fvarId (r, .u w) } ((d.fvarId, .num v) :: ρ)
        O V Yv Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ Yv ++ V, z ≠ d.fvarId := fun z hz h => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hyY (h ▸ hz)
    · exact hyV (h ▸ hz)
  have hacc' : x ∈ O ∨ x ∈ Yv ++ V := by
    rcases hacc with h | h | h
    · exact .inl h
    · exact .inr (List.mem_append_right _ h)
    · exact .inr (List.mem_append_left _ h)
  have hw8 : 8 * (w / 8) = w := by rcases hw with rfl | rfl | rfl | rfl <;> rfl
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreY R M U env ρ O V Yv Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n' regs m =>
      n₀ ≤ n' ∧ OldName n' r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.int w (.val (BitVec.ofNat w v))) ∧ v < 2 ^ w ∧
      CntPreY R M U env ρ O V Yv Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n' regs m => Mid r n' regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet]
      refine Triple.bind_var fun st hst => ?_
      obtain ⟨p, t⟩ := st
      have hload : Triple ctx T call (loadAt (.i w) p (ctorScalarOff n off))
          (fun n' r m => n' = n₀ ∧ r = regs₀ ∧ m = m₁ ∧ CntPreY R M U env ρ O V Yv Tx B bs n' r m)
          (fun r n' regs m => Mid r n' regs m) := by
        refine Triple.conseq (loadAt_spec (by unfold ctorScalarOff; omega) _) ?_ (fun _ _ _ _ h => h)
        rintro n' regs m ⟨rfl, rfl, rfl, hpre⟩
        obtain ⟨hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs, hch, hcl, hb, hBw⟩ := id hpre.1
        obtain ⟨pa, hpref, hpx⟩ : ∃ pa, (pa ∈ L ++ Tx ∨ pa ∈ Bw) ∧ VarAddr env regs x pa := by
          rcases hacc' with hxa | hxa
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨pa, .inl (List.mem_append_left _ hp), hr⟩
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨pa, .inr hp, hr⟩
        rw [hq] at hst; cases hst
        obtain ⟨q', hq', hrq, hplt⟩ := hpx
        rw [hq] at hq'; cases hq'
        obtain ⟨s', t', rv₀, hs', hr₀, hrel₀⟩ := hvs.1 x _ hx trivial
        rw [hq] at hs'; cases hs'
        rw [hrq] at hr₀; cases hr₀
        have hP : (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat = pa :=
          UInt64.toNat_ofNat_of_lt (show pa < 2 ^ 64 from hplt)
        have hrel' : RObj R m₀ (.ctor ci objs sc) pa := by
          have h0 : RObj R m₀ (.ctor ci objs sc) (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat := hrel₀
          rwa [hP] at h0
        obtain ⟨hhdr, hhold, -, -, hscs⟩ : HeaderAt m₀ pa ci.cidx ci.size ∧
            HeapHolds m₀ pa (ctorBytes ci.size ci.usize ci.ssize) ∧ objs.length = ci.size ∧
            RFields R m₀ objs (pa + ctorObjOff 0) ∧ ScalarsAt R m₀ pa ci sc := by
          rw [RObj_ctorN] at hrel'
          rcases hrel' with ⟨-, -, -, -, hsc0, -⟩ | ⟨h1, h2, h3, h4, h5, -⟩
          · rw [hsc0] at hv; simp at hv
          · exact ⟨h1, h2, h3, h4, h5⟩
        have hsa := hscs (n + off) v hv
        have hoff : scalarOff ci (n + off) = ctorScalarOff n off := by
          simp only [scalarOff, ← hn, show ¬ (n + off < n) by omega, ite_false]
          congr 1; omega
        rw [hoff, hwid] at hsa
        have heven : pa % 2 = 0 := hhdr.2.2.2
        have hpG : pa ∈ G.map CEnt.a := by
          have h1 : pa % 2 = 1 ∨ pa ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
            rcases hpref with h | h
            · exact .inr (List.mem_append_left _ h)
            · exact hBw pa h
          rcases h1 with h | h
          · omega
          · rcases hcl pa h with h' | h'
            · omega
            · exact h'
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpG
        have hc := hch.obj g hg
        have hg8 := hch.udisj.size g (hch.sub g hg)
        have hcbE : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ci.size + 8 * ci.usize + ci.ssize := rfl
        have hcw : ctorWords ci = ci.size + ci.usize := rfl
        have hcb : g.a + ctorBytes ci.size ci.usize ci.ssize ≤ g.a + g.s :=
          CAny.inObj hvw hc hhold (Nat.le_refl _) (by omega) (by omega)
        have hsa' : ScalarAt m (g.a + ctorScalarOff n off) (w / 8) v :=
          CHeap.scalarAt hvw hch hg hsa (by unfold ctorScalarOff; omega)
            (by unfold ctorScalarOff; omega)
        refine ⟨⟨UInt64.ofNat g.a⟩, hrq, ?_⟩
        have hlt := hsa'.lt (by rcases hw with rfl | rfl | rfl | rfl <;> decide)
        rw [gepPtr_eq (by rw [hP]; omega), hP,
          llvmLoad_of_scalarAt hsa' (by unfold ctorScalarOff; omega) hT hw]
        refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, ?_, hpre⟩
        · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
            (AgreeBelow.set digitFree_v (by omega) _)
        · have := hsa'.1; rwa [hw8] at this
      simp only
      split
      · exact Triple.bind (Triple.conseq (Triple.modifyMod _ (fun _ => _)) (fun _ _ _ h => h)
          (fun _ _ _ _ h => h)) fun _ => hload
      · exact hload
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n' regs m ⟨hle, hold, hag, rfl, hr, hvlt, ⟨hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs,
        hch, hcl, hbud, hBw⟩, hY⟩
      have hrel : Rv R m₀ (.u w) (.num v) (.int w (.val (BitVec.ofNat w v))) := by
        show w = w ∧ (BitVec.ofNat w v).toNat = v
        exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt]⟩
      exact ⟨⟨namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hvw, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hbud, hBw⟩,
        hY.let hyY hnb hag⟩

/-- **A `usize` projection with borrowed variables** (`sim_uproj_cntJ` with `YOK` carried; `x` may be a
    borrowed variable): `let y : u64 := uproj i x` reads the word
    `i` of the counted object of `x` (`i < size + usize`, the persistent route's `UprojLayout`);
    `y` is not a reference, the memory and the counts are unchanged. -/
theorem sim_uproj_cntYJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n : Nat} {x : FVarId} {q : String}
    {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {v : Nat}
    (hval : d.value = .uproj n x) (hty : rtyOf d.type = .ok (.u 64))
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (hv : (sc.find? (·.1 == n)).map (·.2) = some v) (hn : n < ctorWords ci)
    (hacc : x ∈ O ∨ x ∈ V ∨ x ∈ Yv) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V)
    (hyY : d.fvarId ∉ Yv)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u 64) } k)
      (CntPreY R M U { env with vars := env.vars.insert d.fvarId (r, .u 64) } ((d.fvarId, .num v) :: ρ)
        O V Yv Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ Yv ++ V, z ≠ d.fvarId := fun z hz h => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hyY (h ▸ hz)
    · exact hyV (h ▸ hz)
  have hacc' : x ∈ O ∨ x ∈ Yv ++ V := by
    rcases hacc with h | h | h
    · exact .inl h
    · exact .inr (List.mem_append_right _ h)
    · exact .inr (List.mem_append_left _ h)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreY R M U env ρ O V Yv Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n' regs m =>
      n₀ ≤ n' ∧ OldName n' r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.int 64 (.val (BitVec.ofNat 64 v))) ∧ v < 2 ^ 64 ∧
      CntPreY R M U env ρ O V Yv Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n' regs m => Mid r n' regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet, coerce, beq_self_eq_true, ite_true]
      refine Triple.bind_var fun st hst => ?_
      obtain ⟨p, t⟩ := st
      show Triple ctx T call (loadAt (.i 64) p (ctorScalarOff n 0) >>= fun r => pure r) _ _
      rw [bind_pure]
      · refine Triple.conseq (loadAt_spec (by unfold ctorScalarOff; omega) _) ?_ (fun _ _ _ _ h => h)
        rintro n' regs m ⟨rfl, rfl, rfl, hpre⟩
        obtain ⟨hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs, hch, hcl, hb, hBw⟩ := id hpre.1
        obtain ⟨pa, hpref, hpx⟩ : ∃ pa, (pa ∈ L ++ Tx ∨ pa ∈ Bw) ∧ VarAddr env regs x pa := by
          rcases hacc' with hxa | hxa
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨pa, .inl (List.mem_append_left _ hp), hr⟩
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨pa, .inr hp, hr⟩
        rw [hq] at hst; cases hst
        obtain ⟨q', hq', hrq, hplt⟩ := hpx
        rw [hq] at hq'; cases hq'
        obtain ⟨s', t', rv₀, hs', hr₀, hrel₀⟩ := hvs.1 x _ hx trivial
        rw [hq] at hs'; cases hs'
        rw [hrq] at hr₀; cases hr₀
        have hP : (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat = pa :=
          UInt64.toNat_ofNat_of_lt (show pa < 2 ^ 64 from hplt)
        have hrel' : RObj R m₀ (.ctor ci objs sc) pa := by
          have h0 : RObj R m₀ (.ctor ci objs sc) (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat := hrel₀
          rwa [hP] at h0
        obtain ⟨hhdr, hhold, -, -, hscs⟩ : HeaderAt m₀ pa ci.cidx ci.size ∧
            HeapHolds m₀ pa (ctorBytes ci.size ci.usize ci.ssize) ∧ objs.length = ci.size ∧
            RFields R m₀ objs (pa + ctorObjOff 0) ∧ ScalarsAt R m₀ pa ci sc := by
          rw [RObj_ctorN] at hrel'
          rcases hrel' with ⟨-, -, -, -, hsc0, -⟩ | ⟨h1, h2, h3, h4, h5, -⟩
          · rw [hsc0] at hv; simp at hv
          · exact ⟨h1, h2, h3, h4, h5⟩
        have hsa := hscs n v hv
        have hoff : scalarOff ci n = ctorScalarOff n 0 := by simp only [scalarOff, hn, ite_true]
        have hwid : scalarWidth R ci n = 8 := by simp only [scalarWidth, hn, ite_true]
        rw [hoff, hwid] at hsa
        have heven : pa % 2 = 0 := hhdr.2.2.2
        have hpG : pa ∈ G.map CEnt.a := by
          have h1 : pa % 2 = 1 ∨ pa ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
            rcases hpref with h | h
            · exact .inr (List.mem_append_left _ h)
            · exact hBw pa h
          rcases h1 with h | h
          · omega
          · rcases hcl pa h with h' | h'
            · omega
            · exact h'
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpG
        have hc := hch.obj g hg
        have hg8 := hch.udisj.size g (hch.sub g hg)
        have hcbE : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ci.size + 8 * ci.usize + ci.ssize := rfl
        have hcw : ctorWords ci = ci.size + ci.usize := rfl
        have hcb : g.a + ctorBytes ci.size ci.usize ci.ssize ≤ g.a + g.s :=
          CAny.inObj hvw hc hhold (Nat.le_refl _) (by omega) (by omega)
        have hsa' : ScalarAt m (g.a + ctorScalarOff n 0) 8 v :=
          CHeap.scalarAt hvw hch hg hsa (by unfold ctorScalarOff; omega)
            (by unfold ctorScalarOff; omega)
        refine ⟨⟨UInt64.ofNat g.a⟩, hrq, ?_⟩
        have hlt := hsa'.lt (by decide)
        rw [gepPtr_eq (by rw [hP]; omega), hP,
          llvmLoad_i64_of_wordAt hsa' (by unfold ctorScalarOff; omega) hT]
        refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, ?_, hpre⟩
        · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
            (AgreeBelow.set digitFree_v (by omega) _)
        · exact hsa'.1
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n' regs m ⟨hle, hold, hag, rfl, hr, hvlt, ⟨hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs,
        hch, hcl, hbud, hBw⟩, hY⟩
      have hrel : Rv R m₀ (.u 64) (.num v) (.int 64 (.val (BitVec.ofNat 64 v))) := by
        show 64 = 64 ∧ (BitVec.ofNat 64 v).toNat = v
        exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt]⟩
      exact ⟨⟨namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hvw, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hbud, hBw⟩,
        hY.let hyY hnb hag⟩

end PureVeir.Proof
