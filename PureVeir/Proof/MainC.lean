module

public import PureVeir.Proof.LinkMask
public import PureVeir.Proof.MainProg

/-!
# The main theorem with the masked link

`pure_veir_correctC`: `pure_veir_correct` for the model `knotCallC` (results of the emitted
functions checked against their declared result types), with the link of each emitted function
given by `FuncShapedC`: the shapes of the parsed operations for every oracle whose results
conform, a statement about the parsed module alone. The semantic `call` clause of the control-flow simulation
`FuncShaped` (VeIR's call results conform) is no longer a hypothesis.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

theorem compileDecl_ret {N bit : Bool} {Pg : IProg} {ms ms' : ModState} {d : Decl .impure}
    {fn : MFunc} {rt : RTy} (hr : rtyOf d.type = .ok rt)
    (h : Compiler.compileDecl Pg ms d N bit = .ok (fn, ms')) : fn.ret = rt.mty := by
  unfold Compiler.compileDecl at h
  split at h
  · rename_i body hb
    simp only [bind, Except.bind, pure, Except.pure, hr] at h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · cases h

open Classical in
theorem OkOrFail.check {x : Interp (MemoryState × Array RuntimeValue)}
    {Q : MemoryState × Array RuntimeValue → Prop} {P : Array RuntimeValue → Prop}
    (h : OkOrFail x Q) (hP : ∀ r, Q r → P r.2) :
    OkOrFail (match x with
      | .ok (m', rs) => if P rs then .ok (m', rs) else .fail none
      | y => y) Q := by
  rcases h with ⟨op, rfl⟩ | ⟨⟨m', rs⟩, rfl, hq⟩
  · exact .inl ⟨op, rfl⟩
  · simp only [if_pos (hP _ hq)]; exact .inr ⟨_, rfl, hq⟩

theorem knotCallC_apply {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    (hna : ∀ fn ∈ fns, fn.name ≠ "pg_apply_1") (k : Nat) (a : Array RuntimeValue)
    (m : MemoryState) : ∃ op, knotCallC T R Pg fns k (sym "pg_apply_1") a m = .fail op := by
  have hne : sym "pg_apply_1" ≠ sym "pg_alloc" := fun h => by
    have := sym_inj h; simp at this
  cases k with
  | zero => exact ⟨none, by simp [knotCallC, hne]⟩
  | succ k =>
    simp only [knotCallC, hne, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hmem, hp⟩ := find?_some_mem hfn
      simp only [beq_iff_eq] at hp
      exact absurd (sym_inj hp) (hna fn hmem)
    · exact ⟨none, rfl⟩

/-- The knot for `knotCallC`. -/
theorem knotC {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16)
    (hL : KnotLinked R Pg fns) :
    ∀ n k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCallC T R Pg fns k) g ps rt n := by
  obtain ⟨sg, hT8⟩ := hTi 8
  obtain ⟨sg16, hT16⟩ := hTi 16
  obtain ⟨sg32, hT32⟩ := hTi 32
  obtain ⟨sg64, hT64⟩ := hTi 64
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k g d ps rt hsig m vs args w hinv hrl hcd
    obtain ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ := hsig
    have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := fun h => hL.notAlloc g d hd (sym_inj h)
    cases k with
    | zero => exact .inl ⟨none, by simp [knotCallC, hne]⟩
    | succ k =>
      simp only [knotCallC, hne, ite_false]
      split
      · rename_i fn hfn
        obtain ⟨hname, ⟨body, tys, rt', hbody, htys, hrt', Γ, Δ, hΓp, hcode⟩, ms, ms', hc⟩ :=
          hL.find g d fn hd hfn
        split
        · rename_i hg
          obtain ⟨hgl, -, hsrcok⟩ := hg
          have htp : tys = ps := by rw [hps] at htys; cases htys; rfl
          have hrr : rt' = rt := by rw [hrt] at hrt'; cases hrt'; rfl
          subst htp hrr
          have hret : fn.ret = rt'.mty := compileDecl_ret hrt' hc
          have hP : ∀ r : MemoryState × Array RuntimeValue,
              (Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt' w rv) →
              RsConform T fn.ret r.2 := by
            rintro ⟨m', rs⟩ ⟨-, -, rv, hrs, hrv⟩ x hx
            simp only at hrs; subst hrs
            simp at hx; subst hx
            rw [hret]; exact rv_conforms hT hTi hrv
          refine OkOrFail.check ?_ hP
          have hsok : ∀ n', callDecl Pg n' g vs = .ok w →
              SrcOK R Pg d.name n' (bindParams [] (declParams d) vs) body := fun n' h => by
            rw [hname]
            exact hsrcok g d body tys rt' n' vs w ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ rfl hbody
              (by simpa using hrl) h
          have hpm : PapMem R Pg m := papMem_of_globalsOK hgl
          have hlen : vs.length = d.params.size := by
            obtain ⟨j', hj', hl, -⟩ := callDecl_inv' hd hbody hcd; exact hl
          have hargs : args.length = d.params.size := by rw [← hrl.1]; exact hlen
          have hcall := knotCallC_alloc T R Pg fns k
          have hap : ∀ j, j < n → ApplySpec R Pg (knotCallC T R Pg fns k) j :=
            fun j _ m' f us v w' c x _ _ _ _ _ _ => .inl (knotCallC_apply hL.notApply k _ _)
          have hcsT : ∀ g' d' ps' rt'', FSig Pg g' d' ps' rt'' → ∀ j, j < n →
              CallSpecT R Pg (knotCallC T R Pg fns k) g' ps' rt'' j :=
            fun g' d' ps' rt'' hs j hj => hs.elim (fun hs => ih j hj k g' d' ps' rt'' hs)
              (fun hp => callSpecT_noPrim hp.1 (hL.noPrim g' hp.1) ps' rt'' j)
          have hcs : ∀ g' d', ObjSig Pg g' d' → ∀ j, j < n →
              CallSpec R Pg (knotCallC T R Pg fns k) g' j :=
            fun g' d' hs j hj => callSpec_of_T hs (ih j hj k g' d' _ _ (SigT.of_obj hs))
          rcases hcode with ⟨hself, hC⟩ | ⟨hself, hC⟩
          · have hd' : Pg.decl? d.name = some d := by rw [hname]; exact hd
            have hsrc : callDecl Pg n d.name vs = .ok w := by rw [hname]; exact hcd
            exact compileDecl_loop_correctT hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself hd' htys
              hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc (hsok _ hcd)
              hcs hcsT hap hRar hRclo har16 hpm k
          · obtain ⟨n', hn', -, hsrc⟩ := callDecl_inv' hd hbody hcd
            have hsok' := SrcOK.anti _ _ _ n' (hsok _ hcd) (by omega)
            exact compileDecl_cfg_correctT hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself htys
              hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc hsok'
              (fun g' d' hs j hj => hcs g' d' hs j (by omega))
              (fun g' d' ps' rt'' hs j hj => hcsT g' d' ps' rt'' hs j (by omega))
              (fun j hj => hap j (by omega)) hRar hRclo har16 hpm k
        · exact .inl ⟨none, rfl⟩
      · exact .inl ⟨none, rfl⟩

/-- The hypotheses of `pure_veir_correctC`: `MainHyps` with the link of each emitted function
    given by its shapes for conforming oracles. -/
structure MainHypsC {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (R : RtCtx) (Pg : IProg) (fns : List MFunc) (m₀ : MemoryState) : Prop where
  tptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa
  tint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩
  rar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar
  rclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo")
  ar16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16
  linked : KnotLinked R Pg fns
  shaped : ∀ fn ∈ fns, FuncShapedC M T (tyOf fns) fn
  alloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m
  heap : HeapInv m₀
  globals : GlobalsOK m₀

/-- **The main theorem, with the masked link.** -/
theorem pure_veir_correctC {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
    {R : RtCtx} {Pg : IProg} {fns : List MFunc} {m₀ : MemoryState}
    (H : MainHypsC M T R Pg fns m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT Pg main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl Pg n main = .ok v) :
    (∀ k, OkOrFail (knotCallC T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) ∧
    (∀ k r, knotCallC T R Pg fns k (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv) := by
  obtain ⟨pa, hT⟩ := H.tptr
  have hcd : callDecl Pg (n + 1) main [] = .ok v := by
    obtain ⟨hd, ⟨b, hb⟩, hps, -⟩ := hsig
    have hp : d.params.size = 0 := by
      have := mapM_rtyOf_length _ _ hps; simp at this; exact this.symm
    exact callDecl_of_evalDecl hd hb hp h
  have hrl : RvListT R m₀ [] [] [] := ⟨rfl, rfl, fun j h1 => absurd h1 (Nat.not_lt_zero _)⟩
  have hspec : ∀ k, OkOrFail (knotCallC T R Pg fns k (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt v rv := fun k =>
    knotC hT H.tint H.rar H.rclo H.ar16 H.linked (n + 1) k main d [] rt hsig m₀ [] [] v H.heap hrl hcd
  have hle := knotCallC_le_mask (R := R) (Pg := Pg) hT H.alloc
    (fun fn h => funcLinkMask_of_shaped (H.shaped fn h))
  refine ⟨hspec, fun k r hr => ⟨?_, ?_⟩⟩
  · have hm := hle (k) _ _ _ _ hr
    have := mask_le M T (tyOf fns) (sym (mangle (nameStr main))) #[] m₀
    rw [hm] at this
    rcases Interp.rel_iff.mp this with h1 | h1
    · cases h1
    · exact h1.symm
  · rcases hspec k with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · rw [hr] at ha; cases ha; exact hq

/-- **The main theorem with the masked link, for a program given by its declarations.** -/
theorem pure_veir_correctC_ds {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (hfrag : InFragment (rtOf ds widths) (IProg.ofDecls ds) ds = true)
    (hnames : namesB ds = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : ∀ fn ∈ declFns (IProg.ofDecls ds) ds ns,
      FuncShapedC M T (tyOf (declFns (IProg.ofDecls ds) ds ns)) fn)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀) (hglob : GlobalsOK m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDecls ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDecls ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCallC T (rtOf ds widths) (IProg.ofDecls ds) (declFns (IProg.ofDecls ds) ds ns) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) ∧
    (∀ k r, knotCallC T (rtOf ds widths) (IProg.ofDecls ds) (declFns (IProg.ofDecls ds) ds ns) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOf ds widths) r.1 rt v rv) :=
  pure_veir_correctC
    { tptr := hptr, tint := hint, rar := rtOf_rar ds widths, rclo := fun _ _ _ => rfl,
      ar16 := rtOf_ar16 har, linked := knotLinked_declFns hfrag hnames, shaped := hsh,
      alloc := halloc, heap := hheap, globals := hglob } hsig h

end PureVeir.Proof
