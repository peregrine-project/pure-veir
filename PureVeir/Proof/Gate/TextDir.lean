module

public import PureVeir.Proof.Gate.TextTab
public import PureVeir.Proof.DirApply.Mod
import all PureVeir.Compiler.Mlir
import all PureVeir.Compiler.DirectApply
import all Init.Prelude
import all Init.Core
import all Init.Meta.Defs
import all Init.Data.Repr
import all Init.Data.Char.Basic
import all Init.Data.ToString.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic

/-!
# Closures on registers: `pg_apply_1` and the companions pass the checks of the text

`applyDir p` depends on the numbers `p k` of registers only through the arguments of its calls through a pointer: a call for
the arity `k` repeats its last argument up to `p k` arguments. `padF E` adds such arguments, and each check on `padF E f`
follows from the one on `f` (`inlineDec_pad`, `fnTyB_pad`, `inlF_pad`). So one computation, for `p k = max 3 k`, is enough
(`applyDir_ok`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam Sigs fnTyB blockTyB opTyB opCallB sgRt termTyB jumpTyB)
open PureVeir.Proof.Loop
open PureVeir.Proof.Dir (cloD dirCloN mem_dirAr)

/-! ## More arguments in the calls through a pointer -/

/-- A call through a pointer. -/
def isInd : MOp → Bool
  | .callInd .. => true
  | _ => false

/-- The arguments `E f` are added to a call through `f`. -/
def padO (E : String → List MArg) : MOp → MOp
  | .callInd r t f as => .callInd r t f (as ++ E f)
  | o => o

def padB (E : String → List MArg) (b : MBlock) : MBlock := { b with ops := b.ops.map (padO E) }

def padF (E : String → List MArg) (f : MFunc) : MFunc := { f with blocks := f.blocks.map (padB E) }

variable {E : String → List MArg}

theorem padO_id {o : MOp} (h : isInd o = false) : padO E o = o := by cases o <;> first | rfl | cases h

theorem padO_def (o : MOp) : opDef (padO E o) = opDef o := by cases o <;> rfl

theorem padO_dec (o : MOp) : isDecCall (padO E o) = isDecCall o := by cases o <;> rfl

theorem padO_res (o : MOp) : decRes1 (padO E o) = decRes1 o := by cases o <;> rfl

theorem splitDec_pad (term : MTerm) : ∀ (ops : List MOp) (k : Nat) (lbl : String) (args : List MArg) (acc : List MOp),
    splitDec term k lbl args (acc.map (padO E)) (ops.map (padO E)) =
      ((splitDec term k lbl args acc ops).1, (splitDec term k lbl args acc ops).2.map (padB E))
  | [], k, lbl, args, acc => by
    rw [List.map_nil, splitDec_nil, splitDec_nil]
    simp [mkBlock, padB]
  | o :: rest, k, lbl, args, acc => by
    rw [List.map_cons]
    cases ho : isDecCall o with
    | false =>
      rw [splitDec_cons_other term k lbl args _ ((padO_dec o).trans ho), splitDec_cons_other term k lbl args acc ho]
      exact splitDec_pad term rest k lbl args (o :: acc)
    | true =>
      obtain ⟨r, p, rfl⟩ := isDecCall_eq ho
      have ih := splitDec_pad term rest (k + 1) (decPre k ++ "done") [] []
      rw [List.map_nil] at ih
      rw [show padO E (.call r .ptr "pg_dec" [(p, .ptr)]) = .call r .ptr "pg_dec" [(p, .ptr)] from rfl, splitDec_cons_dec,
        splitDec_cons_dec, ih]
      simp [padB, mkBlock, decTest, decObjB, decDecrB, decLowB, decSlowB, padO]

theorem foldl_pad : ∀ (bs : List MBlock) (st : Nat × List MBlock), (bs.map (padB E)).foldl inlStep (st.1, st.2.map (padB E)) =
    ((bs.foldl inlStep st).1, (bs.foldl inlStep st).2.map (padB E))
  | [], _ => rfl
  | b :: bs, st => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← foldl_pad bs (inlStep st b)]
    congr 1
    have h := splitDec_pad (E := E) b.term b.ops.toList st.1 b.label b.args []
    rw [List.map_nil] at h
    simp only [inlStep, padB, Array.toList_map, List.map_append]
    rw [h]

/-- The inline path of `pg_dec` does not see the added arguments. -/
theorem inlineDec_pad (f : MFunc) : inlineDec (padF E f) = padF E (inlineDec f) := by
  have h := foldl_pad (E := E) f.blocks (0, [])
  show ({ f with blocks := _ } : MFunc) = { f with blocks := _ }
  congr 1
  exact congrArg (·.2) h

theorem bDef_pad (b : MBlock) : bDef (padB E b) = bDef b := by
  simp only [bDef, padB, Array.toList_map, List.filterMap_map]
  congr 1
  exact congrArg (fun g => List.filterMap g b.ops.toList) (funext padO_def)

theorem gam_pad (f : MFunc) : gam (padF E f) = gam f := by
  rw [gam_eq, gam_eq]
  simp only [padF, List.flatMap_map, bDef_pad]

theorem jumpTyB_pad (G : String → Option MTy) (bs : List MBlock) (l : String) (args : List MArg) :
    jumpTyB G (bs.map (padB E)) l args = jumpTyB G bs l args := by
  have h : blockOf (bs.map (padB E)) l = (blockOf bs l).map (padB E) := by
    unfold blockOf; rw [List.find?_map]; rfl
  unfold jumpTyB
  rw [h]
  cases blockOf bs l <;> rfl

theorem termTyB_pad (G : String → Option MTy) (bs : List MBlock) (rt : MTy) (t : MTerm) :
    termTyB G (bs.map (padB E)) rt t = termTyB G bs rt t := by
  cases t <;> simp only [termTyB, jumpTyB_pad]

/-- **The types with the added arguments**: they are pointers, and a call that gets more arguments has at least three. -/
theorem fnTyB_pad {sg sg' : Sigs} {fn : MFunc} (h : fnTyB sg fn = true) (h1 : ∀ s, sg.ty s = sg'.ty s) (h2 : sg.ci = sg'.ci)
    (h3 : ∀ n, sg.cn n = true → 3 ≤ n) (h4 : ∀ n, 3 ≤ n → sg'.cn n = true)
    (hE : ∀ f, ∀ a ∈ E f, (gam fn).lookup a.1 = some .ptr)
    (hL : ∀ b ∈ fn.blocks, ∀ o ∈ b.ops.toList, ∀ r t f as, o = .callInd r t f as → E f = [] ∨ 3 ≤ as.length) :
    fnTyB sg' (padF E fn) = true := by
  unfold fnTyB at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  rw [gam_pad]
  refine ⟨List.all_eq_true.2 fun b' hb' => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    have h5 := List.all_eq_true.1 h.1 b hb
    unfold blockTyB at h5 ⊢
    simp only [Bool.and_eq_true] at h5 ⊢
    refine ⟨⟨h5.1.1, List.all_eq_true.2 fun o' ho' => ?_⟩, (termTyB_pad _ _ _ _).trans h5.2⟩
    simp only [padB, Array.toList_map, List.mem_map] at ho'
    obtain ⟨o, ho, rfl⟩ := ho'
    have h6 := List.all_eq_true.1 h5.1.2 o ho
    unfold opTyB at h6 ⊢
    rw [Bool.and_eq_true] at h6 ⊢
    rw [padO_def]
    refine ⟨h6.1, ?_⟩
    have h7 := h6.2
    cases o <;> try exact h7
    · simp only [padO, opCallB, h1] at h7 ⊢; exact h7
    · rename_i r t f as
      simp only [padO, opCallB, Bool.and_eq_true, Bool.or_eq_true, RcLink.argsTyB, decide_eq_true_eq] at h7 ⊢
      refine ⟨⟨h2 ▸ h7.1.1, h7.1.2⟩, ?_⟩
      rcases hL b hb _ ho r t f as rfl with h8 | h8
      · rw [h8, List.append_nil]; exact h7.2.imp id fun h9 => ⟨h4 _ (h3 _ h9.1), h9.2⟩
      · refine .inr ⟨h4 _ (by rw [List.length_append]; omega), ?_⟩
        have h9 := (h7.2.resolve_left fun h9 => by
          have := congrArg List.length h9
          simp at this; omega).2
        rw [List.length_append, List.map_append, h9, ← List.replicate_append_replicate, List.map_append]
        congr 1
        rw [List.map_replicate]
        refine List.eq_replicate_iff.2 ⟨by simp, fun x hx => ?_⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact hE f a ha
  · have h5 := h.2
    simp only [padF]
    cases hb : fn.blocks with
    | nil => rfl
    | cons b bs => rw [hb] at h5; exact h5

/-- **The conditions of the inline path** with the added arguments, whose names the function reads already. -/
theorem inlF_pad {f : MFunc} (h : InlF f) (hE : ∀ g, ∀ a ∈ E g, a.1 ∈ fnReads f) : InlF (padF E f) := by
  have hr : fnDecRes (padF E f) = fnDecRes f := by
    unfold fnDecRes padF
    simp only [List.flatMap_map]
    congr 1; funext b
    simp only [padB, Array.toList_map, decResOps, List.filterMap_map]
    exact congrArg (fun g => List.filterMap g b.ops.toList) (funext padO_res)
  refine ⟨h.name, by rw [gam_pad]; exact h.names, fun s hs => ?_, fun l hl => ?_, fun b hb => ?_, ?_⟩
  · rw [hr]
    refine h.reads s ?_
    obtain ⟨b', hb', h1⟩ := List.mem_flatMap.1 hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rcases List.mem_append.1 h1 with h1 | h1
    · simp only [padB, Array.toList_map, List.flatMap_map] at h1
      obtain ⟨o, ho, h2⟩ := List.mem_flatMap.1 h1
      have h3 : s ∈ Proof.opReads o ∨ s ∈ fnReads f := by
        cases o <;> try exact .inl h2
        rename_i r t g as
        simp only [padO, Proof.opReads, List.map_append, List.mem_cons, List.mem_append] at h2 ⊢
        rcases h2 with h2 | h2 | h2
        · exact .inl (.inl h2)
        · exact .inl (.inr h2)
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h2
          exact .inr (hE g a ha)
      exact h3.elim (fun h3 => List.mem_flatMap.2 ⟨b, hb, List.mem_append_left _ (List.mem_flatMap.2 ⟨o, ho, h3⟩)⟩) id
    · exact List.mem_flatMap.2 ⟨b, hb, List.mem_append_right _ h1⟩
  · obtain ⟨b', hb', h1⟩ := List.mem_flatMap.1 hl
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact h.tgts l (List.mem_flatMap.2 ⟨b, hb, h1⟩)
  · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact h.labN b' hb'
  · simp only [padF, List.map_map]; exact h.labs

/-! ## `pg_apply_1` -/

/-- The least numbers of registers. -/
def p3 (k : Nat) : Nat := max 3 k

/-- The further arguments for the numbers `p k`. -/
def padE (p : Nat → Nat) (f : String) : List MArg :=
  match dirAr.find? fun k => dn k "fp" == f with
  | some k => List.replicate (p k - p3 k) ("x1", .ptr)
  | none => []

theorem padE_x1 {p : Nat → Nat} {f : String} : ∀ a ∈ padE p f, a = ("x1", .ptr) := by
  intro a ha
  unfold padE at ha
  split at ha
  · exact List.eq_of_mem_replicate ha
  · cases ha

theorem ap_noInd : (applyRCLit.blocks.map fun b => if b.label == "full" then { b with label := "arr" } else b).all (fun b =>
    b.ops.toList.all fun | .callInd _ _ f _ => (dirAr.find? fun k => dn k "fp" == f).isNone | _ => true) = true := by
  decide +kernel

theorem blk_noInd : dirAr.all (fun k => ((dirBlocks p3 k).take 3).all (fun b => b.ops.toList.all fun o => !isInd o) &&
    decide (dirAr.find? (fun j => dn j "fp" == dn k "fp") = some k)) = true := by decide +kernel

theorem dirArgs_pad {p : Nat → Nat} (hp : ∀ k, p3 k ≤ p k) (k : Nat) :
    dirArgs (p k) k = dirArgs (p3 k) k ++ List.replicate (p k - p3 k) ("x1", .ptr) := by
  have h1 := hp k
  have h2 : k ≤ p3 k := Nat.le_max_right _ _
  unfold dirArgs
  rw [List.append_assoc, List.replicate_append_replicate]
  congr 2; omega

theorem padB_id {b : MBlock} (h : ∀ o ∈ b.ops.toList, padO E o = o) : padB E b = b := by
  unfold padB
  have : b.ops.map (padO E) = b.ops := by
    apply Array.toList_inj.1
    rw [Array.toList_map]
    exact (List.map_congr_left h).trans (List.map_id _)
  rw [this]

theorem flat_congr {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self, flat_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **`pg_apply_1` for the numbers `p k`** is the one for the least numbers with the further arguments. -/
theorem applyDir_pad {p : Nat → Nat} (hp : ∀ k, p3 k ≤ p k) : applyDir p applyRCLit = padF (padE p) (applyDir p3 applyRCLit) := by
  unfold applyDir padF
  simp only [List.map_append, List.map_cons, List.map_flatMap]
  congr 1
  refine congr (congrArg _ ?_) (congr (congrArg _ ?_) ?_)
  · refine ((List.map_congr_left fun b hb => ?_).trans (List.map_id _)).symm
    refine padB_id fun o ho => ?_
    have h := List.all_eq_true.1 (List.all_eq_true.1 ap_noInd b hb) o ho
    cases o <;> try rfl
    rename_i r t f as
    simp only [Option.isNone_iff_eq_none] at h
    simp only [padO, padE, h, List.append_nil]
  · exact (padB_id fun o ho => by simp [dirSwitch, mkBlock] at ho).symm
  · refine flat_congr fun k hk => ?_
    have h := List.all_eq_true.1 blk_noInd k hk
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : ∀ b ∈ (dirBlocks p3 k).take 3, padB (padE p) b = b := fun b hb => padB_id fun o ho =>
      padO_id (by simpa using List.all_eq_true.1 (List.all_eq_true.1 h.1 b hb) o ho)
    have h2 : ∀ q, dirBlocks q k = (dirBlocks p3 k).take 3 ++ [mkBlock (dn k "c") []
        [.callInd (dn k "r") .ptr (dn k "fp") (dirArgs (q k) k)] (.ret (dn k "r", .ptr))] := fun _ => rfl
    rw [h2 p, h2 p3, List.map_append, (List.map_congr_left h1).trans (List.map_id _)]
    congr 1
    simp only [List.map_cons, List.map_nil, padB, mkBlock, List.map_toArray, padO, padE, h.2, dirArgs_pad hp k]

/-- The computations for the least numbers. -/
def appB (f : MFunc) : Bool :=
  let g := inlineDec f
  fnTyB ⟨sgRt, true, fun n => decide (3 ≤ n)⟩ g && decide ((gam g).lookup "x1" = some .ptr) && (fnReads f).contains "x1" &&
  g.blocks.all (fun b => b.ops.toList.all fun
    | .callInd _ _ h as => (dirAr.find? fun k => dn k "fp" == h).isNone || decide (3 ≤ as.length)
    | _ => true) &&
  f.blocks.all (fun b => b.ops.toList.all fun o => !isSelf f.name o) && !g.blocks.isEmpty && decide (f.params.length ≠ 1)

def inlFB (f : MFunc) : Bool :=
  f.name != "pg_dec" && (gam f).all (fun p => !freshB p.1) && (fnReads f).all (fun s => !freshB s && !(fnDecRes f).contains s) &&
  (fnTargets f).all (fun l => !freshB l) && f.blocks.all (fun b => !freshB b.label) && decide (f.blocks.map (·.label)).Nodup

theorem inlFB_ok {f : MFunc} (h : inlFB f = true) : InlF f := by
  unfold inlFB at h
  simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, fun s hs => ⟨(h3 s hs).1, by simpa using (h3 s hs).2⟩, h4, h5, h6⟩

theorem appDir_fin : appB (applyDir p3 applyRCLit) = true ∧ inlFB (applyDir p3 applyRCLit) = true := by decide +kernel

theorem natN_app (on : Bool) : natN on "pg_apply_1" := fun _ g hg => by
  have h : natTagPrims.all (fun g => mangle (nameStr g) != "pg_apply_1") = true := by decide +kernel
  simpa using List.all_eq_true.1 h g hg

variable {on lp : Bool}

/-- **`pg_apply_1` with calls on registers passes the checks**, for all numbers `p k` from `max 3 k` on. -/
theorem applyDir_ok {p : Nat → Nat} (hp : ∀ k, p3 k ≤ p k) : EntF on lp (applyDir p applyRCLit) ∧
    Keep on lp (applyDir p applyRCLit) ∧ ∀ cn : Nat → Bool, (∀ n, 3 ≤ n → cn n = true) →
      fnTyB ⟨sgRt, true, cn⟩ (finF on lp (applyDir p applyRCLit)) = true := by
  obtain ⟨h1, h2⟩ := appDir_fin
  have hI := inlFB_ok h2
  unfold appB at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h1
  have hN : natN on (applyDir p applyRCLit).name := natN_app on
  rw [applyDir_pad hp] at hN ⊢
  generalize applyDir p3 applyRCLit = f at *
  have hI' : InlF (padF (padE p) f) := inlF_pad hI fun g a ha => by rw [padE_x1 a ha]; exact List.contains_iff_mem.1 a3
  have hs : NoSelf (padF (padE p) f) := fun b' hb' r t as ho => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    simp only [padB, Array.toList_map, List.mem_map] at ho
    obtain ⟨o, ho, h3⟩ := ho
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 a5 b hb) o ho
    cases o <;> cases h3
    simp [isSelf, padF] at h4
  obtain ⟨h3, h4⟩ := noSelf_loop hI'.name hs
  have h5 : loopFnIf lp (padF (padE p) f) = padF (padE p) f := by cases lp <;> first | rfl | exact h3
  have h6 : finF on lp (padF (padE p) f) = padF (padE p) (inlineDec f) := by rw [finF_id hN, h5, inlineDec_pad]
  refine ⟨⟨fun _ => loopOK_id h3, fun _ => by rw [h3, h4], by rw [h5]; exact hI'.ok, fun h => ?_, ?_, .inl ?_⟩, keep_id hN,
    fun cn hcn => ?_⟩
  · subst h; rw [h5]; exact tagOK_id hN
  · rw [h6]
    simp only [padF]
    simpa using a6
  · exact a7
  · rw [h6]
    refine fnTyB_pad a1 (fun _ => rfl) rfl (fun n h => of_decide_eq_true h) hcn (fun g a ha => by rw [padE_x1 a ha]; exact a2) ?_
    intro b hb o ho r t g as he
    subst he
    have h7 := List.all_eq_true.1 (List.all_eq_true.1 a4 b hb) _ ho
    simp only [Bool.or_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h7
    exact h7.imp (fun h => by unfold padE; rw [h]) id

/-! ## The companions -/

variable {S : String → Option (List MTy × MTy)}

theorem dirPs_ptr {c : Nat} {ps : List MArg} (h : ∀ a ∈ ps, a.2 = .ptr) (hc : ps.length ≤ c) :
    (dirPs c ps).map (·.2) = List.replicate c .ptr := by
  refine List.eq_replicate_iff.2 ⟨by simp [dirPs]; omega, fun x hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  rcases List.mem_append.1 ha with ha | ha
  · exact h a ha
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; rfl

theorem pn_dx (i : Nat) : (pn ("dx" ++ toString i)).1 = 'd' := by
  unfold pn; rw [String.toList_append]; rfl

/-- **The function of a closure on registers**, for every number of parameters. -/
theorem dirClo_ok {s : String} {n c : Nat} (hs : s ≠ "pg_dec") (hc : s ++ "._clo" ≠ "pg_dec")
    (hS : S s = some (List.replicate n .ptr, .ptr)) : TyF S (dirCloN s n c) ∧ InlF (dirCloN s n c) := by
  have hr : (pn (nm "v" (2 * n))) = ('v', 2 * n) := pn_nm 'v' (p := "v") rfl _
  have hv : ∀ a ∈ cloArgs n, (∃ k, a = (cloV k, MTy.ptr)) := fun a ha => by
    rw [cloArgs_eq] at ha
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha; exact ⟨k, rfl⟩
  refine lit_ok (g := fun _ _ => some .ptr) (D := fun _ _ => False) (ls := []) hc (fun b h => ?_) (fun _ _ h => by cases h)
    (by simp [dirCloN]) (fun b h => by
      simp only [dirCloN, List.mem_singleton] at h; subst h; exact (by decide : freshB "entry" = false)) (fun _ h => by cases h)
    ⟨_, [], rfl, rfl⟩
  have hin : ∀ p ∈ bDef b, p ∈ gam (dirCloN s n c) := fun p hp => mem_gam h hp
  simp only [dirCloN, List.mem_singleton] at h
  subst h
  refine ⟨fun p hp => ?_, fun o ho => ?_, fun t ht => ?_, fun _ h => (by cases h), ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨k, rfl⟩ := hv p hp
      exact ⟨rfl, nr (pn_cloV _) rfl⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      exact ⟨rfl, by rw [pn_dx]; decide⟩
  · simp only [List.mem_singleton] at ho; subst ho
    refine litO_call ⟨rfl, nr hr rfl⟩ (fun x hx => ?_) (fun h => absurd h hs) hS ?_
    · obtain ⟨p, h1, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, rfl⟩ := hv p h1
      exact ⟨nr (pn_cloV _) rfl, id⟩
    · have h1 : (cloArgs n).length = n := by rw [cloArgs_eq]; simp
      have h2 : ArgsG (gam (dirCloN s n c)) (cloArgs n) (List.replicate (cloArgs n).length .ptr) := args_all fun a ha => by
        obtain ⟨k, rfl⟩ := hv a ha
        exact hin _ (List.mem_append_left _ (List.mem_append_left _ ha))
      rwa [h1] at h2
  · simp only [termReads, List.mem_singleton] at ht
    subst ht
    exact ⟨nr hr rfl, id⟩
  · exact hin (nm "v" (2 * n), .ptr) (List.mem_append_right _ (by simp [opDef]))

theorem dirClo_noSelf {s : String} {n c : Nat} : NoSelf (dirCloN s n c) := by
  intro b hb r t as h
  simp only [dirCloN, List.mem_singleton] at hb
  subst hb
  simp only [List.mem_singleton] at h
  have h1 : (dirCloN s n c).name = s := (MOp.call.inj h).2.2.1
  have := congrArg String.length h1
  simp [dirCloN] at this

end PureVeir.Proof.RcMain.Gate
