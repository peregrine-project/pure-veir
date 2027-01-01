module

public import PureVeir.Proof.RcFrontRT.Knot
public import PureVeir.Proof.RcFrontRT.OwnDeriv
public import PureVeir.Proof.RcFrontRT.Reuse
public import PureVeir.Proof.RcFrontR.Run
public import PureVeir.Proof.RcNumR.Limit
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Every declaration of a checked program with reset and reuse returns over the ideal runtime

`callSpecCB_total`: every declaration of a counted program that the checks accept, called on arguments on which it returns
with a fuel below `N`, returns through `limI T B t`, the limit of the plain knot over the ideal runtime below `B`, for every
table `t` with the names of the program, its declarations, its builtins and its reset and reuse functions. The induction is
on `N`, as in `RcFrontT/Prog.lean`; the facts of the declarations are those of `RcFrontR/Prog.lean`.

`xR ss`: the extra bytes of a call: a reuse costs a new object. `rcMainR_total`: the main function returns when the memory
has the bytes of its evaluation.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof
open PureVeir.Proof.RcMain (natPrimsC fueled rcNames_sound tParams tParams_find TEnv)
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcMain.Free.Reu (rtRN tabR_none tabR_look tagsRB tagsRB_sound)
open PureVeir.Proof.RcMain.Live.Bor (Dom.params)
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skArity skFn semF semOK progR callDecl_sem callDecl_sem_inv spR spR_reset
  spR_reuse spR_none progR_decl arR compCR compBR namesR skOK rcFragR FragR rcFragR_sound typR_of_check)
open PureVeir.Proof.RcMain.Live.Reu.Gap (app_free)
open PureVeir.Proof.RcLink (TOK)
open PureVeir.Proof.RcNumR (limI limP_runsInc limP_runsDec limP_alloc limP_tab idealB_mono limI_freeOK limI_cnt)

attribute [local instance] rankAny

/-- Some syntactic lemmas of `RcReuse` have this parameter, which they do not use. -/
local instance liveProg : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

variable {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
  {Cs Bs : List Name}

/-- **The extra bytes of a call**: a call of a reuse costs the bytes of a new object, whether it allocates or not. -/
@[reducible] def xR (ss : List Sk) : XtraB := ⟨fun f _ =>
  match ss.find? fun s => skName s == f with
  | some (.reuse _ n) => cell (ctorBytes n 0 0)
  | some (.reuseD _ n) => cell (ctorBytes n 0 0)
  | _ => 0⟩

theorem xR_eq (f : Name) (vs : List IVal) : (xR ss).x f vs = match ss.find? fun s => skName s == f with
    | some (.reuse _ n) => cell (ctorBytes n 0 0)
    | some (.reuseD _ n) => cell (ctorBytes n 0 0)
    | _ => 0 := rfl

theorem xR_reuse {f : Name} {t n : Nat} (h : spR ss f = some (.reuse t n)) (vs : List IVal) :
    cell (ctorBytes n 0 0) ≤ (xR ss).x f vs := by
  unfold spR at h
  rw [xR_eq]
  split at h
  · cases h
  · rename_i hf; cases h; rw [hf]; exact Nat.le_refl _
  · cases h

theorem xR_reuseD {t n : Nat} (h : semOK dr ss (.reuseD t n) = true) (vs : List IVal) :
    (xR ss).x (RCB.reuseName t n) vs = cell (ctorBytes n 0 0) := by
  simp only [semOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.1.1.2
  rw [xR_eq, show RCB.reuseName t n = skName (.reuseD t n) from rfl, h1]

/-- A name that is no name of `ss` has no extra bytes. -/
theorem xR_none {f : Name} (h : ∀ s ∈ ss, skName s ≠ f) (vs : List IVal) : (xR ss).x f vs = 0 := by
  have : ss.find? (fun s => skName s == f) = none := by
    rw [List.find?_eq_none]; intro s hs; simpa using h s hs
  rw [xR_eq, this]

section
open PureVeir.Proof.Mpn.Cnt (cntStart)

attribute [local instance] cntStart cntMode

variable [LiveB] [LimB] {T : MTy → Veir.TypeAttr} {t : List (ByteArray × MFunc)} {B : Nat}

/-- **Every declaration of a checked program with reset and reuse returns over the ideal runtime**, on arguments on which
    it returns in the counted program, within the references and bytes of its evaluation. -/
theorem callSpecCB_total (hT : TOK T) (hB : LimB.lim ≤ B)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) (htag : tagsRB dr = true)
    (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs)
    (hfst : t.map (·.1) = (namesR dr ss Cs Bs).map sym)
    (htD : ∀ d ∈ dr, (sym (mangle (nameStr d.name)), (compCR dr ss d).getD default) ∈ t)
    (htB : ∀ f ∈ Bs, (sym (mangle (nameStr f)), (primLit f).getD default) ∈ t)
    (htS : ∀ s ∈ ss, (sym (mangle (nameStr (skName s))), skFn s) ∈ t) :
    letI := xR ss
    ∀ N, ∀ g ∈ dr.map (·.name), CallSpecCB (rtRN dr ss) (progR dr ss) (limI T B t) g (F g) (budF (progR dr ss) g)
      (PreE (progR dr ss) Cs (arR dr ss) N g) := by
  letI := xR ss
  have hfr := rcFragR_sound h
  have htyp := typR_of_check hfr
  have hlook : ∀ s fn, (s, fn) ∈ t → ∀ N, (fueled N t).find? (fun q => q.1 == s) = some (s, N, fn) :=
    fun s fn hm N => tabR_look hfr hfst N hm
  have mD : ∀ d ∈ dr, mangle (nameStr d.name) ∈ namesR dr ss Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mB : ∀ f ∈ Bs, mangle (nameStr f) ∈ namesR dr ss Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩))))
  have mS : ∀ s ∈ ss, mangle (nameStr (skName s)) ∈ namesR dr ss Cs Bs := fun s hs =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))
  have hrt : ∀ s ∈ "pg_free_big" :: cntNames, ∀ N, (fueled N t).find? (fun q => q.1 == sym s) = none := fun s hs N => by
    rcases List.mem_cons.1 hs with rfl | hs
    · exact tabR_none hfst hbig N
    · exact tabR_none hfst (fun hs' => (hfr.names _ hs').2 ((by decide : ∀ s ∈ cntNames, s ∈ rtNames) s hs)) N
  have hr : RcNumR.MonoC (Loop.Conv.idealB T B) := idealB_mono B
  have hC : RtCnt cntRep (limI T B t) := limI_cnt hT hB hrt
  have hinc : RunsAt T (limI T B t) "pg_inc" incFnLit := limP_runsInc hr
  have hdec : RunsAt T (limI T B t) "pg_dec" decM := limP_runsDec hr
  have hfree : FreeOK (limI T B t) := limI_freeOK hT B (hrt _ List.mem_cons_self)
  have hall : ∀ a m, limI T B t (sym "pg_alloc") a m = pgAlloc a m := limP_alloc hr
  have hrun : ∀ s fn, s ∈ namesR dr ss Cs Bs → (sym s, fn) ∈ t → ∀ a m r,
      runFuncCFG T (limI T B t) 0 fn a m = .ok r → limI T B t (sym s) a m = .ok r := fun s fn hs hm a m r h => by
    obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.names _ hs).1
    exact limP_tab hr n1 n2 n3 n4 (hlook _ _ hm) h
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hTp⟩ := id hT.ptr
  -- the functions of reset and reuse
  have hreset : ∀ f n M, spR ss f = some (.reset n M) → ResetSpecC (limI T B t) f n M := fun f n M hsp => by
    obtain ⟨hm, rfl⟩ := spR_reset hsp
    have hok := (hfr.sem _ hm).2
    simp only [skOK, decide_eq_true_eq] at hok
    exact resetSpecC rfl hT8 hT32 hT16 hTp hinc hdec hfree hok fun _ a m r h =>
      hrun _ _ (mS _ hm) (htS _ hm) a m r (runFuncCFG_of 0 h)
  have hreuse : ∀ f t' n, spR ss f = some (.reuse t' n) → ReuseSpecC (rtRN dr ss) (limI T B t) f t' n :=
    fun f t' n hsp => by
    obtain ⟨hm, rfl⟩ := spR_reuse hsp
    have hok := (hfr.sem _ hm).2
    simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact reuseSpecC hall hok.1.1 hok.1.2 hok.2 fun _ a m r h =>
      hrun _ _ (mS _ hm) (htS _ hm) a m r (runFuncCFG_of 0 h)
  have hreuseD : ∀ N t' n, Sk.reuseD t' n ∈ ss → CallSpecCB (rtRN dr ss) (progR dr ss) (limI T B t)
      (RCB.reuseName t' n) (F (RCB.reuseName t' n)) (budF (progR dr ss) (RCB.reuseName t' n))
      (PreE (progR dr ss) Cs (arR dr ss) N (RCB.reuseName t' n)) := fun N t' n hm => by
    have hok := (hfr.sem _ hm).2
    have hsem := (hfr.sem _ hm).1
    simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨ht, hn⟩, h0⟩, hF⟩ := hok
    have hsp := reuseLitD_callSpecCB (R := rtRN dr ss) (Pg := progR dr ss) (ci := RCB.reuseCI t' n) (n := n)
      (Bf := fun vs => ⟨(budF (progR dr ss) (RCB.reuseName t' n) vs).r,
        max (cell (ctorBytes n 0 0)) (budF (progR dr ss) (RCB.reuseName t' n) vs).b⟩) rfl hT8 hT32 hT16 hTp hdec hfree hall
      (fun _ a m r h => hrun _ _ (mS _ hm) (htS _ hm) a m r (runFuncCFG_of 0 h)) (fun v vs h1 h2 => ?_)
      (fun _ => Nat.le_max_left _ _) h0 hn ht rfl rfl rfl
    · rw [hF]
      refine ⟨fun K U G as Tx vs k m m₀ D hv hinv hgl hvl hln hrel has hbor hch hcl hbud hpre => ?_⟩
      obtain ⟨⟨kn, w, -, hc⟩, hvs, -⟩ := hpre
      have hx : cell (ctorBytes n 0 0) ≤ (budF (progR dr ss) (RCB.reuseName t' n) vs).b := by
        rw [← xR_reuseD hsem vs]; exact xtra_le_needN _ hc
      refine hsp.spec K U G as Tx vs k m m₀ D hv hinv hgl hvl hln hrel has hbor hch hcl (hbud.budget ?_) ?_
      · refine ⟨Nat.le_refl _, ?_⟩
        show max _ _ + _ ≤ _ + _
        rw [Nat.max_eq_right hx]; exact Nat.le_refl _
      obtain ⟨-, hw⟩ := callDecl_sem_inv hsem hc
      cases vs with
      | nil => cases hw
      | cons v us =>
        have hus : SVals us := (SVals_iff us).mpr fun u hu => (hvs u (List.mem_cons_of_mem _ hu)).sval
        obtain ⟨_, _, he, hv0, -⟩ := RcMain.Live.Reu.semF_reuseD hw
        cases he
        exact ⟨v, us, rfl, RcMain.Live.Reu.CValP.rarg (hvs v List.mem_cons_self) hv0, hus⟩
    · refine ⟨0 + 4, ?_⟩
      rw [show RCB.reuseName (RCB.reuseCI t' n).cidx n = skName (.reuseD t' n) from rfl,
        callDecl_sem hsem (by simp [skArity, h2])]
      simp [semF, h1.skArg, Res.ofOption]
  have hprim : ∀ f ∈ Bs, ∀ ps ty, PrimSig (progR dr ss) f ps ty →
      PrimSpecC (rtRN dr ss) (progR dr ss) (limI T B t) f ps ty := fun f hf ps ty hs => by
    have h1 := hfr.prim f hf
    refine primSpecC_of (Pg := progR dr ss) rfl hT hC h1 (by simp [progR, h1]) (fun fn hfn => ?_) hs
    rintro a m Q - - ⟨r, hr1, hr2⟩
    exact ⟨r, hrun _ _ (mB f hf) (by have := htB f hf; rwa [hfn] at this) a m r hr1, hr2⟩
  intro N
  induction N with
  | zero =>
    intro g _
    exact ⟨fun K U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ hpre => by
      obtain ⟨⟨n, w, hn, -⟩, -⟩ := hpre; omega⟩
  | succ N ih =>
    intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
    obtain ⟨d', hm', hd', hn, b, tys, hdr⟩ := hfr.decl d hd
    rw [← hn] at hd' ⊢
    obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcomp d' hm')
    have hc : ∃ ms', Compiler.compileDecl (progR dr ss) {} d' false = .ok (fn, ms') := by
      unfold compCR at hfn
      split at hfn
      · rename_i fn' ms' hc; cases hfn; exact ⟨ms', hc⟩
      · cases hfn
    obtain ⟨ms', hc⟩ := hc
    have ht : (sym (mangle (nameStr d'.name)), fn) ∈ t := by
      have := htD d' hm'
      rwa [hfn] at this
    have htl : tys.length = d'.params.size := by simpa using mapM_rtyOf_length _ _ hdr.htys
    refine callSpecCB_of_declJ (Y := Yv d'.name) (tys := tys) hT rfl hinc hdec hfree hall hd' hdr.val hdr.htys hdr.obj
      hdr.res hdr.self hdr.nodup hc (hrun _ _ (mD d' hm') ht) hdr.fl hdr.bor fun vs hlen hpre k => ?_
    obtain ⟨⟨n, w, hnN, hcall⟩, hvs, hbl⟩ := hpre
    cases n with
    | zero => simp [callDecl] at hcall
    | succ n =>
      have hcall' := hcall
      simp only [callDecl, hd', hdr.val, hlen, beq_self_eq_true, ite_true] at hcall'
      have hcost : budC (progR dr ss) n (bindParams [] (declParams d') vs) b ≤ budF (progR dr ss) d'.name vs := by
        unfold budF budC
        rw [← costCall_eq_costF _ (n := n + 1) (by rw [hcall]; simp),
          ← needCall_eq_needN _ (n := n + 1) (by rw [hcall]; simp)]
        simp only [costCall, needCall, hd', hdr.val, hlen, beq_self_eq_true, ite_true]
        exact ⟨Nat.le_refl _, Nat.le_add_left _ _⟩
      have hS : SpecR (rtRN dr ss) (progR dr ss) F (limI T B t) Cs Bs (spR ss) (arR dr ss) N := by
        refine ⟨fun f fd ps hs hsp => ?_, hreset, hreuse, fun f t' n hsp vs => xR_reuse hsp vs, hprim, htyp⟩
        rcases progR_decl hs.1 with ⟨hm, rfl⟩ | ⟨s, hsm, rfl, rfl⟩
        · exact ih _ (List.mem_map.2 ⟨fd, hm, rfl⟩)
        · obtain ⟨t', n, rfl⟩ := spR_none (hfr.sem s hsm).1 hsp
          exact hreuseD N t' n hsm
      have hbl' : (budC (progR dr ss) n (bindParams [] (declParams d') vs) b).b < 2 ^ 64 :=
        Nat.lt_of_le_of_lt hcost.2 hbl
      exact frag_of_own hS hdr.own (tagsRB_sound htag hm' hdr.val) n w [] _ _ _ [] (by omega) (fun _ h => h)
        (fun _ h => by cases h)
        (fun y _ t ht => by rw [tParams_find] at ht; split at ht <;> simp_all [TEnv.find])
        (invP_decl htl hdr.obj hdr.nodup hlen hvs)
        (Dom.params (fun x h => by simp [TEnv.find] at h) (by simpa [declParams] using hlen.symm)) hcall' hbl'
        (by bomega)
end

section
open PureVeir.Proof.Mpn.Cnt (cntStart)

attribute [local instance] cntStart cntMode

/-- **The main function of a checked program with reset and reuse returns over the ideal runtime below `B`**, from a memory
    with the bytes `A` of its evaluation in the counted program, where a reuse counts as a new object. -/
theorem rcMainR_total {T : MTy → Veir.TypeAttr} {t : List (ByteArray × MFunc)} {B : Nat} (hT : TOK T)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) (htag : tagsRB dr = true)
    (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs)
    (hfst : t.map (·.1) = (namesR dr ss Cs Bs).map sym)
    (htD : ∀ d ∈ dr, (sym (mangle (nameStr d.name)), (compCR dr ss d).getD default) ∈ t)
    (htB : ∀ f ∈ Bs, (sym (mangle (nameStr f)), (primLit f).getD default) ∈ t)
    (htS : ∀ s ∈ ss, (sym (mangle (nameStr (skName s))), skFn s) ∈ t)
    {root : Name} (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) {A : Nat} (hneed : letI := xR ss; needN (progR dr ss) root [] ≤ A)
    (hA : A < 2 ^ 64) (hroom : m.nextBase + A ≤ min B (min (2 ^ 64) m.heapLimit)) :
    ∃ r, limI T B t (sym (mangle (nameStr root))) #[] m = .ok r := by
  letI := xR ss
  letI : LiveB := ⟨m.objects.size⟩
  letI : LimB := ⟨m.nextBase + A, m.depth⟩
  have hfr := rcFragR_sound h
  have hfl : F root = [] := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hroot
    obtain ⟨d', -, hd', hn, b, tys, hdr⟩ := hfr.decl d hd
    have h1 := hdr.fl
    have h2 : d'.params.size = 0 := by simpa [arR, IProg.arity?, hd'] using har
    rw [hn, h2] at h1
    exact List.eq_nil_of_length_eq_zero h1
  have hS := callSpecCB_total (t := t) (B := B) hT (show m.nextBase + A ≤ B by omega) h hcomp htag hbig hfst htD htB htS
    (n₀ + 1) root hroot
  rw [hfl] at hS
  have hneed' : needN (progR dr ss) root [] ≤ A := hneed
  have hfit : Fits [] (selT [] [] ++ []) (budF (progR dr ss) root [] + 0) m := by
    refine ⟨?_, ⟨?_, ?_, ?_⟩, Arena.of_nla hnla⟩
    · show total [] (selT [] [] ++ []) + (costF (progR dr ss) root [] + 0) < 2 ^ 32
      simpa [total, selT] using hcost
    · show m.nextBase + (needN (progR dr ss) root [] + 0) ≤ m.nextBase + A; omega
    · show m.nextBase + A ≤ 2 ^ 64; omega
    · show m.nextBase + A ≤ m.heapLimit; omega
  obtain ⟨r, hr, -⟩ := hS.spec [] [] [] [] [] [] 0 m m [] (CountView.refl _ m).toD hinv hgl rfl rfl
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h) (fun _ h => by cases h)
    (PureVeir.Proof.RcMain.Free.Reu.cHeap_init m fun _ => Nat.le_refl _) cClosed_init hfit
    ⟨⟨n₀, _, Nat.lt_succ_self _, hrun⟩, by simp, Nat.lt_of_le_of_lt hneed' hA⟩
  exact ⟨r, hr⟩
end

end PureVeir.Proof.RcRet.Tok
