module

public import PureVeir.Proof.Gate.TextComm
public import PureVeir.Proof.RcReuse.Sem
public import PureVeir.Proof.RCCloN
import all Init.Data.Repr

/-!
# The functions of closures, reset and reuse pass the checks of the text, for every size

A name of these functions is a letter and a number (`pn`). For each function `g` gives the type of a letter and a number, and
`D` says which of them are results of `pg_dec`. `LitB` is the condition on a block, `lit_ok` gives `TyF` and `InlF` from it.
`noSelf_loop`: a function that does not call itself has no loop, also after the inline path.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam)
open PureVeir.Proof.Loop
open PureVeir.Proof.RcMain.Live.Reu (Sk skFn skName)

variable {S : String → Option (List MTy × MTy)}

/-! ## Names as a letter and a number -/

/-- The letter and the number of a name. -/
def pn (s : String) : Char × Nat := (s.toList.headD ' ', Nat.ofDigitChars 10 (s.toList.drop 1) 0)

theorem pn_nm (c : Char) {p : String} (hp : p.toList = [c]) (k : Nat) : pn (p ++ toString k) = (c, k) := by
  unfold pn
  rw [toList_name, hp]
  simp

theorem pn_x (k : Nat) : pn s!"x{k}" = ('x', k) := pn_nm 'x' (p := "x") rfl k
theorem pn_v (k : Nat) : pn s!"v{k}" = ('v', k) := pn_nm 'v' (p := "v") rfl k
theorem pn_a (k : Nat) : pn s!"a{k}" = ('a', k) := pn_nm 'a' (p := "a") rfl k
theorem pn_c (k : Nat) : pn s!"c{k}" = ('c', k) := pn_nm 'c' (p := "c") rfl k
theorem pn_o (k : Nat) : pn s!"o{k}" = ('o', k) := pn_nm 'o' (p := "o") rfl k
theorem pn_k (k : Nat) : pn s!"k{k}" = ('k', k) := pn_nm 'k' (p := "k") rfl k

theorem pn_lit : pn "x0" = ('x', 0) ∧ pn "v1" = ('v', 1) ∧ pn "v3" = ('v', 3) ∧ pn "c2" = ('c', 2) ∧ pn "k1" = ('k', 1) ∧
    pn "k2" = ('k', 2) ∧ pn "k3" = ('k', 3) ∧ pn "k5" = ('k', 5) ∧ pn "k6" = ('k', 6) ∧ pn "k7" = ('k', 7) ∧
    pn "k8" = ('k', 8) ∧ pn "k9" = ('k', 9) ∧ pn "k10" = ('k', 10) ∧ pn "k11" = ('k', 11) := by
  have h : ∀ {s p : String} {c : Char} {k : Nat}, p.toList = [c] → nm p k = s → pn s = (c, k) :=
    fun hp he => he ▸ pn_nm _ hp _
  refine ⟨h (p := "x") rfl ?_, h (p := "v") rfl ?_, h (p := "v") rfl ?_, h (p := "c") rfl ?_, h (p := "k") rfl ?_,
    h (p := "k") rfl ?_, h (p := "k") rfl ?_, h (p := "k") rfl ?_, h (p := "k") rfl ?_, h (p := "k") rfl ?_,
    h (p := "k") rfl ?_, h (p := "k") rfl ?_, h (p := "k") rfl ?_, h (p := "k") rfl ?_⟩ <;>
    (apply String.toList_inj.mp; simp [Nat.repr, Nat.toDigits, Nat.toDigitsCore])

/-- The letters of the names. -/
theorem nr {s : String} {c : Char} {k : Nat} (h : pn s = (c, k)) (hc : (c == 'r') = false) : (pn s).1 ≠ 'r' := by
  rw [h]; simpa using hc

theorem fresh_pn {s : String} (h : (pn s).1 ≠ 'r') : freshB s = false := by
  cases h1 : freshB s with
  | false => rfl
  | true =>
    unfold freshB at h1
    unfold pn at h
    rcases hs : s.toList with _ | ⟨c, cs⟩
    · rw [hs] at h1; cases h1
    · rw [hs] at h1 h
      simp only [List.take_succ_cons, beq_iff_eq, List.cons.injEq] at h1
      exact absurd h1.1 h

/-! ## The condition on a block -/

/-- A name that may be read: no name of the inline path and no result of `pg_dec`. -/
def RdP (D : Char → Nat → Prop) (s : String) : Prop := (pn s).1 ≠ 'r' ∧ ¬ D (pn s).1 (pn s).2

/-- An operation: the types of its names, what it reads, whether it is a call of `pg_dec`. -/
structure LitO (g : Char → Nat → Option MTy) (D : Char → Nat → Prop) (o : MOp) : Prop where
  ty : ∀ p, opDef o = some p → g (pn p.1).1 (pn p.1).2 = some p.2 ∧ (pn p.1).1 ≠ 'r'
  rd : ∀ s ∈ opReads o, RdP D s
  dec : ∀ r, decRes1 o = some r → D (pn r).1 (pn r).2

/-- A block: `ls` are the labels without arguments. -/
structure LitB (S : String → Option (List MTy × MTy)) (g : Char → Nat → Option MTy) (D : Char → Nat → Prop)
    (ls : List String) (A : Av) (rt : MTy) (b : MBlock) : Prop where
  args : ∀ p ∈ b.args, g (pn p.1).1 (pn p.1).2 = some p.2 ∧ (pn p.1).1 ≠ 'r'
  ops : ∀ o ∈ b.ops.toList, LitO g D o ∧ OpT S A o
  rd : ∀ s ∈ termReads b.term, RdP D s
  tgt : ∀ l ∈ termTargets b.term, l ∈ ls
  term : TermT (fun _ as => as = []) A rt b.term

/-- **The two properties from the conditions on the blocks.** -/
theorem lit_ok {f : MFunc} {g : Char → Nat → Option MTy} {D : Char → Nat → Prop} {ls : List String} (hn : f.name ≠ "pg_dec")
    (h : ∀ b ∈ f.blocks, LitB S g D ls (gam f) f.ret b) (hls : ∀ b ∈ f.blocks, b.label ∈ ls → b.args = [])
    (hl : (f.blocks.map (·.label)).Nodup) (hf : ∀ b ∈ f.blocks, freshB b.label = false) (hf' : ∀ l ∈ ls, freshB l = false)
    (he : ∃ b bs, f.blocks = b :: bs ∧ b.args.map (·.2) = f.params) : TyF S f ∧ InlF f := by
  have hG : ∀ p ∈ gam f, g (pn p.1).1 (pn p.1).2 = some p.2 ∧ (pn p.1).1 ≠ 'r' := fun p hp => by
    obtain ⟨b, hb, h1⟩ := List.mem_flatMap.1 hp
    rcases List.mem_append.1 h1 with h1 | h1
    · exact (h b hb).args p h1
    · obtain ⟨o, ho, h2⟩ := List.mem_filterMap.1 h1
      exact ((h b hb).ops o ho).1.ty p h2
  refine ⟨⟨fun s t t' h1 h2 => ?_, fun b hb o ho => ((h b hb).ops o ho).2, fun b hb => ?_, he⟩,
    ⟨hn, fun p hp => fresh_pn (hG p hp).2, fun s hs => ?_, fun l hl => ?_, hf, hl⟩⟩
  · exact Option.some.inj ((hG _ h1).1.symm.trans (hG _ h2).1)
  · refine (h b hb).term.imp (fun _ h => h) fun l hl args ha c hc hcl => ?_
    rw [ha, hls c hc (hcl ▸ (h b hb).tgt l hl)]; exact .nil
  · have h1 : RdP D s := by
      obtain ⟨b, hb, h1⟩ := mem_fnReads.1 hs
      rcases List.mem_append.1 h1 with h1 | h1
      · obtain ⟨o, ho, h2⟩ := List.mem_flatMap.1 h1
        exact ((h b hb).ops o ho).1.rd s h2
      · exact (h b hb).rd s h1
    refine ⟨fresh_pn h1.1, fun h2 => h1.2 ?_⟩
    obtain ⟨b, hb, h3⟩ := List.mem_flatMap.1 h2
    obtain ⟨o, ho, h4⟩ := List.mem_filterMap.1 h3
    exact ((h b hb).ops o ho).1.dec s h4
  · obtain ⟨b, hb, h1⟩ := List.mem_flatMap.1 hl
    exact hf' l ((h b hb).tgt l h1)

/-! ## No loop -/

/-- The function does not call itself. -/
def NoSelf (f : MFunc) : Prop := ∀ b ∈ f.blocks, ∀ r t as, MOp.call r t f.name as ∉ b.ops.toList

theorem loopFn_none {f : MFunc} (h : ∀ b ∈ f.blocks, tailArgs f.name f.blocks b = none) : loopFn f = f := by
  unfold loopFn
  split
  · rfl
  · rename_i b bs hb
    split
    · rfl
    · rw [ite_eq_right]
      rw [← hb, Bool.not_eq_true, List.any_eq_false]
      intro c hc; rw [h c hc]; simp

/-- **A function that does not call itself has no loop**, also after the inline path. -/
theorem noSelf_loop {f : MFunc} (hn : f.name ≠ "pg_dec") (h : NoSelf f) : loopFn f = f ∧ loopFn (inlineDec f) = inlineDec f := by
  refine ⟨loopFn_none fun b hb => tailArgs_none fun r ty as h1 => absurd (List.mem_of_getLast? h1) (h b hb r ty as),
    loopFn_none fun q hq => ?_⟩
  obtain ⟨b, hb, k, h1⟩ := inlineDec_from hq
  exact split_none (self := f.name) hn _ k _ _ [] (fun r ty as h2 => absurd (List.mem_of_getLast? h2) (h b hb r ty as)) q h1

/-! ## The operations over the fields -/

/-- The operations of `rmOps`: three for each field, with the names `c + 3 i`, `c + 3 i + 1`, `c + 3 i + 2`. -/
theorem rmOps_mem {f : String} {b : Bool} {N : Nat} {o : MOp} : ∀ (ks : List Nat) (c : Nat), o ∈ rmOps f b N ks c →
    ∃ i z, c ≤ i ∧ i + 3 ≤ rmNext b N ks c ∧ (i - c) % 3 = 0 ∧ MOp.load s!"v{i + 1}" MTy.ptr s!"a{i}" ∈ rmOps f b N ks c ∧
      (o = .gep s!"a{i}" "x0" z ∨ o = .load s!"v{i + 1}" .ptr s!"a{i}" ∨ o = .call s!"v{i + 2}" .ptr f [(s!"v{i + 1}", .ptr)])
  | [], _, h => by cases h
  | k :: ks, c, h => by
    have hle : ∀ (ks : List Nat) (c : Nat), c ≤ rmNext b N ks c := by
      intro ks
      induction ks with
      | nil => intro c; exact Nat.le_refl _
      | cons k ks ih =>
        intro c; rw [rmNext]; split
        · have := ih (c + 3); omega
        · exact ih c
    rw [rmOps] at h ⊢
    rw [rmNext]
    split at h
    · rename_i hk
      rw [ite_eq_left hk, ite_eq_left hk]
      rcases List.mem_append.1 h with h | h
      · refine ⟨c, ((8 + 8 * k : Nat) : Int), Nat.le_refl _, hle _ _, by simp, List.mem_append_left _ (by simp), ?_⟩
        simpa using h
      · obtain ⟨i, z, h1, h2, h3, h4, h5⟩ := rmOps_mem ks (c + 3) h
        exact ⟨i, z, by omega, h2, by omega, List.mem_append_right _ h4, h5⟩
    · rename_i hk
      rw [ite_eq_right hk, ite_eq_right hk]
      exact rmOps_mem ks c h

/-- The operations of `reuseFill`. -/
theorem fill_mem {o : String} {c j n : Nat} {hw : Int} {x : MOp} (h : x ∈ reuseFill o c j n hw) :
    x = .const s!"c{c}" (.i 64) hw ∨ x = .store s!"c{c}" (.i 64) o ∨
      ∃ k z, k < n ∧ (x = .gep s!"a{j + k}" o z ∨ x = .store s!"x{k + 1}" .ptr s!"a{j + k}") := by
  simp only [reuseFill, reuseStoreOps, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at h
  rcases h with h | h | ⟨k, h1, h2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rw [List.mem_range'_1] at h1
    exact .inr (.inr ⟨k, _, by omega, h2⟩)

theorem rmNext_le {b : Bool} {N : Nat} : ∀ (ks : List Nat) (c : Nat), c ≤ rmNext b N ks c
  | [], _ => Nat.le_refl _
  | k :: ks, c => by
    rw [rmNext]; split
    · have := rmNext_le (b := b) (N := N) ks (c + 3); omega
    · exact rmNext_le ks c

theorem rmNext_mod {b : Bool} {N : Nat} : ∀ (ks : List Nat) (c : Nat), (rmNext b N ks c - c) % 3 = 0
  | [], c => by rw [rmNext, Nat.sub_self]
  | k :: ks, c => by
    rw [rmNext]; split
    · have := rmNext_mod (b := b) (N := N) ks (c + 3)
      have := rmNext_le (b := b) (N := N) ks (c + 3); omega
    · exact rmNext_mod ks c

/-! ## Simple operations -/

section
variable {g : Char → Nat → Option MTy} {D : Char → Nat → Prop} {A : Av}

/-- An operation that is no call. -/
def isCall : MOp → Bool
  | .call .. => true
  | .callInd .. => true
  | _ => false

theorem litO_simple {o : MOp} (hc : isCall o = false) (h1 : ∀ p, opDef o = some p → g (pn p.1).1 (pn p.1).2 = some p.2 ∧
    (pn p.1).1 ≠ 'r') (h2 : ∀ s ∈ opReads o, RdP D s) : LitO g D o ∧ OpT S A o := by
  refine ⟨⟨h1, h2, fun r hr => ?_⟩, ?_⟩
  · cases o <;> first | (simp [decRes1] at hr; done) | (simp [isCall] at hc; done)
  · cases o <;> first | trivial | (simp [isCall] at hc; done)

theorem litO_call {r f : String} {t : MTy} {as : List MArg} {ps : List MTy} (h1 : g (pn r).1 (pn r).2 = some t ∧ (pn r).1 ≠ 'r')
    (h2 : ∀ s ∈ as.map (·.1), RdP D s) (h3 : f = "pg_dec" → D (pn r).1 (pn r).2) (h4 : S f = some (ps, t))
    (h5 : ArgsG A as ps) : LitO g D (.call r t f as) ∧ OpT S A (.call r t f as) := by
  refine ⟨⟨fun p hp => by cases hp; exact h1, h2, fun r' hr => ?_⟩, ps, h4, h5⟩
  unfold decRes1 at hr
  split at hr
  · rename_i heq; cases heq; cases hr; exact h3 rfl
  · cases hr
end

/-! ## Closures -/

theorem pn_cloV (k : Nat) : pn (cloV k) = ('v', 2 * k + 1) := pn_nm 'v' (p := "v") rfl _
theorem pn_cloA (k : Nat) : pn (cloA k) = ('a', 2 * k) := pn_nm 'a' (p := "a") rfl _

theorem cloLoads_mem {o : MOp} : ∀ (n : Nat), o ∈ cloLoads n → ∃ k, k < n ∧
    (o = .load (cloV k) .ptr "x0" ∨ (∃ z, o = .gep (cloA k) "x0" z) ∨ o = .load (cloV k) .ptr (cloA k))
  | 0, h => by cases h
  | n + 1, h => by
    rw [cloLoads] at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨k, h1, h2⟩ := cloLoads_mem n h; exact ⟨k, by omega, h2⟩
    · cases n with
      | zero => exact ⟨0, by omega, .inl (by simpa [cloLoad] using h)⟩
      | succ n =>
        simp only [cloLoad, List.mem_cons, List.not_mem_nil, or_false] at h
        exact ⟨n + 1, by omega, .inr (h.imp (fun h => ⟨_, h⟩) id)⟩

theorem cloV_def : ∀ (n k : Nat), k < n → (cloV k, MTy.ptr) ∈ (cloLoads n).filterMap opDef
  | n + 1, k, h => by
    rw [cloLoads, List.filterMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact List.mem_append_left _ (cloV_def n k h)
    · refine List.mem_append_right _ ?_
      cases k <;> simp [cloLoad, opDef]

theorem cloArgs_eq (n : Nat) : cloArgs n = (List.range n).map fun k => (cloV k, MTy.ptr) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cloArgs, ih, List.range_succ, List.map_append]; rfl

theorem args_all {A : Av} {t : MTy} : ∀ {as : List MArg}, (∀ a ∈ as, (a.1, t) ∈ A) → ArgsG A as (List.replicate as.length t)
  | [], _ => .nil
  | a :: as, h => .cons (h a List.mem_cons_self) (args_all fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- **The function of a closure**, for every number of parameters. -/
theorem clo_ok {s : String} {n : Nat} (hs : s ≠ "pg_dec") (hc : s ++ "._clo" ≠ "pg_dec")
    (hS : S s = some (List.replicate n .ptr, .ptr)) : TyF S (cloLitN s n) ∧ InlF (cloLitN s n) := by
  have hb : ∀ b ∈ (cloLitN s n).blocks, b = cloBlockN s n := fun b hb => by simpa [cloLitN] using hb
  have hx : ("x0", MTy.ptr) ∈ gam (cloLitN s n) := by
    rw [gam_eq]; simp [cloLitN, cloBlockN, bDef]
  refine lit_ok (g := fun _ _ => some .ptr) (D := fun _ _ => False) (ls := []) hc (fun b h => ?_) (fun _ _ h => by cases h)
    (by simp [cloLitN]) (fun b h => by rw [hb b h]; exact (by decide : freshB "entry" = false)) (fun _ h => by cases h)
    ⟨_, [], rfl, rfl⟩
  rw [hb b h]
  have hr : (pn (nm "v" (2 * n))) = ('v', 2 * n) := pn_nm 'v' (p := "v") rfl _
  refine ⟨fun p hp => ?_, fun o ho => ?_, fun t ht => ?_, fun _ h => (by cases h), ?_⟩
  · simp only [cloBlockN, List.mem_singleton] at hp; subst hp
    exact ⟨rfl, nr pn_lit.1 rfl⟩
  · simp only [cloBlockN, List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · obtain ⟨k, -, h1⟩ := cloLoads_mem n ho
      rcases h1 with rfl | ⟨z, rfl⟩ | rfl
      · refine litO_simple rfl (fun p hp => ?_) fun s hs => ?_
        · cases hp; exact ⟨rfl, nr (pn_cloV _) rfl⟩
        · rw [List.mem_singleton.1 hs]; exact ⟨nr pn_lit.1 rfl, id⟩
      · refine litO_simple rfl (fun p hp => ?_) fun s hs => ?_
        · cases hp; exact ⟨rfl, nr (pn_cloA _) rfl⟩
        · rw [List.mem_singleton.1 hs]; exact ⟨nr pn_lit.1 rfl, id⟩
      · refine litO_simple rfl (fun p hp => ?_) fun s hs => ?_
        · cases hp; exact ⟨rfl, nr (pn_cloV _) rfl⟩
        · rw [List.mem_singleton.1 hs]; exact ⟨nr (pn_cloA _) rfl, id⟩
    · refine litO_call ⟨rfl, nr hr rfl⟩ (fun s hs => ?_) (fun h => absurd h hs) hS ?_
      · rw [cloArgs_eq] at hs
        obtain ⟨p, h1, rfl⟩ := List.mem_map.1 hs
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 h1
        exact ⟨nr (pn_cloV _) rfl, id⟩
      · have h1 : (cloArgs n).length = n := by rw [cloArgs_eq]; simp
        have h2 : ArgsG (gam (cloLitN s n)) (cloArgs n) (List.replicate (cloArgs n).length .ptr) := args_all fun a ha => by
          rw [cloArgs_eq] at ha
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
          rw [gam_eq]
          simp only [cloLitN, cloBlockN, bDef, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_append]
          exact List.mem_append_right _ (List.mem_append_left _ (cloV_def n k (List.mem_range.1 hk)))
        rwa [h1] at h2
  · simp only [cloBlockN, termReads, List.mem_singleton] at ht
    subst ht
    exact ⟨nr hr rfl, id⟩
  · show (nm "v" (2 * n), MTy.ptr) ∈ gam (cloLitN s n)
    rw [gam_eq]
    simp [cloLitN, cloBlockN, bDef, opDef]

theorem clo_noSelf {s : String} {n : Nat} : NoSelf (cloLitN s n) := by
  intro b hb r t as h
  simp only [cloLitN, List.mem_singleton] at hb
  subst hb
  simp only [cloBlockN, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · obtain ⟨k, -, h1 | ⟨z, h1⟩ | h1⟩ := cloLoads_mem n h <;> cases h1
  · have h1 : (cloLitN s n).name = s := (MOp.call.inj h).2.2.1
    have := congrArg String.length h1
    simp [cloLitN] at this

/-! ## Reset and reuse -/

section
variable {g : Char → Nat → Option MTy} {D : Char → Nat → Prop}

theorem ty_of {s : String} {c : Char} {k : Nat} {t : MTy} (h : pn s = (c, k)) (hc : (c == 'r') = false) (hg : g c k = some t) :
    g (pn s).1 (pn s).2 = some t ∧ (pn s).1 ≠ 'r' := ⟨by rw [h]; exact hg, nr h hc⟩

theorem rd_of {s : String} {c : Char} {k : Nat} (h : pn s = (c, k)) (hc : (c == 'r') = false) (hd : ¬ D c k) : RdP D s :=
  ⟨nr h hc, by rw [h]; exact hd⟩

/-- An operation that is no call and defines `r`. -/
theorem lit_def {A : Av} {o : MOp} {r : String} {t : MTy} {c : Char} {k : Nat} (hc : isCall o = false) (h : opDef o = some (r, t))
    (hr : pn r = (c, k)) (hc' : (c == 'r') = false) (hg : g c k = some t) (h2 : ∀ s ∈ opReads o, RdP D s) :
    LitO g D o ∧ OpT S A o :=
  litO_simple hc (fun p hp => by rw [h] at hp; cases hp; exact ty_of hr hc' hg) h2

/-- An operation that defines no name. -/
theorem lit_eff {A : Av} {o : MOp} (hc : isCall o = false) (h : opDef o = none) (h2 : ∀ s ∈ opReads o, RdP D s) :
    LitO g D o ∧ OpT S A o :=
  litO_simple hc (fun p hp => by rw [h] at hp; cases hp) h2

theorem all0 {P : String → Prop} : ∀ s ∈ ([] : List String), P s := fun _ h => by cases h
theorem all1 {P : String → Prop} {a : String} (h : P a) : ∀ s ∈ [a], P s := fun s hs => by
  rw [List.mem_singleton.1 hs]; exact h
theorem all2 {P : String → Prop} {a b : String} (h : P a) (h' : P b) : ∀ s ∈ [a, b], P s := fun s hs => by
  rcases List.mem_cons.1 hs with rfl | hs
  · exact h
  · rw [List.mem_singleton.1 hs]; exact h'
end

/-- The types of the names of the check of the header. -/
def kT (n : Nat) : Option MTy :=
  if n = 1 ∨ n = 2 then some (.i 32) else if n = 3 ∨ n = 8 ∨ n = 9 then some (.i 1)
  else if n = 6 ∨ n = 7 then some (.i 8) else if n = 10 then some (.i 64) else some .ptr

section
variable {g : Char → Nat → Option MTy} {D : Char → Nat → Prop} {A : Av}

/-- The check of the header. -/
theorem hdr_ok (hg : ∀ n, g 'k' n = kT n) (hga : ∀ n, g 'x' n = some .ptr) (hD : ∀ n, n ≠ 4 → ¬ D 'k' n) (hDx : ∀ n, ¬ D 'x' n)
    (n : Nat) : ∀ o ∈ hdrOps n, LitO g D o ∧ OpT S A o := by
  obtain ⟨x0, -, -, -, k1, k2, k3, k5, k6, k7, k8, k9, -, -⟩ := pn_lit
  intro o ho
  simp only [hdrOps, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lit_def rfl rfl k1 rfl (by rw [hg]; rfl) (all1 (rd_of x0 rfl (hDx _)))
  · exact lit_def rfl rfl k2 rfl (by rw [hg]; rfl) all0
  · exact lit_def rfl rfl k3 rfl (by rw [hg]; rfl) (all2 (rd_of k1 rfl (hD _ (by decide))) (rd_of k2 rfl (hD _ (by decide))))
  · exact lit_def rfl rfl k5 rfl (by rw [hg]; rfl) (all1 (rd_of x0 rfl (hDx _)))
  · exact lit_def rfl rfl k6 rfl (by rw [hg]; rfl) (all1 (rd_of k5 rfl (hD _ (by decide))))
  · exact lit_def rfl rfl k7 rfl (by rw [hg]; rfl) all0
  · exact lit_def rfl rfl k8 rfl (by rw [hg]; rfl) (all2 (rd_of k6 rfl (hD _ (by decide))) (rd_of k7 rfl (hD _ (by decide))))
  · exact lit_def rfl rfl k9 rfl (by rw [hg]; rfl) (all2 (rd_of k3 rfl (hD _ (by decide))) (rd_of k8 rfl (hD _ (by decide))))

/-- The operations over the fields. -/
theorem rm_ok {f : String} {b : Bool} {N : Nat} {ks : List Nat} {c : Nat} (hS : S f = some ([.ptr], .ptr))
    (hga : ∀ n, g 'a' n = some .ptr) (hgv : ∀ n, c ≤ n → n < rmNext b N ks c → g 'v' n = some .ptr)
    (hDa : ∀ n, ¬ D 'a' n) (hDx : ∀ n, ¬ D 'x' n)
    (hDv : ∀ i, c ≤ i → i + 3 ≤ rmNext b N ks c → (i - c) % 3 = 0 → ¬ D 'v' (i + 1) ∧ (f = "pg_dec" → D 'v' (i + 2)))
    (hA : ∀ i, MOp.load s!"v{i + 1}" MTy.ptr s!"a{i}" ∈ rmOps f b N ks c → (s!"v{i + 1}", MTy.ptr) ∈ A) :
    ∀ o ∈ rmOps f b N ks c, LitO g D o ∧ OpT S A o := by
  intro o ho
  obtain ⟨i, z, h1, h2, h3, h4, rfl | rfl | rfl⟩ := rmOps_mem ks c ho
  · exact lit_def rfl rfl (pn_a i) rfl (hga _) (all1 (rd_of pn_lit.1 rfl (hDx _)))
  · exact lit_def rfl rfl (pn_v (i + 1)) rfl (hgv _ (by omega) (by omega)) (all1 (rd_of (pn_a i) rfl (hDa _)))
  · refine litO_call (ty_of (pn_v (i + 2)) rfl (hgv _ (by omega) (by omega))) (all1 (rd_of (pn_v (i + 1)) rfl (hDv i h1 h2 h3).1))
      (fun h => ?_) hS (.cons (hA i h4) .nil)
    rw [pn_v]; exact (hDv i h1 h2 h3).2 h

/-- The header store and the field stores. -/
theorem fill_ok {o : String} {co : Char} {ko : Nat} (ho : pn o = (co, ko)) (hco : (co == 'r') = false) (hDo : ¬ D co ko) {c j n : Nat}
    {hw : Int} (hgc : g 'c' c = some (.i 64)) (hga : ∀ n, g 'a' n = some .ptr) (hDc : ∀ n, ¬ D 'c' n) (hDa : ∀ n, ¬ D 'a' n)
    (hDx : ∀ n, ¬ D 'x' n) : ∀ x ∈ reuseFill o c j n hw, LitO g D x ∧ OpT S A x := by
  intro x hx
  rcases fill_mem hx with rfl | rfl | ⟨k, z, -, rfl | rfl⟩
  · exact lit_def rfl rfl (pn_c c) rfl hgc all0
  · exact lit_eff rfl rfl (all2 (rd_of (pn_c c) rfl (hDc _)) (rd_of ho hco hDo))
  · exact lit_def rfl rfl (pn_a _) rfl (hga _) (all1 (rd_of ho hco hDo))
  · exact lit_eff rfl rfl (all2 (rd_of (pn_x _) rfl (hDx _)) (rd_of (pn_a _) rfl (hDa _)))
end

/-! ### Reset -/

/-- The types of the names of a reset. -/
def gR (cu : Nat) (c : Char) (n : Nat) : Option MTy :=
  if c = 'k' then kT n else if c = 'c' then (if n = cu then some (.i 8) else some (.i 64))
  else if c = 'v' then (if n = 1 then some (.i 64) else if n = 3 then some (.i 1) else some .ptr) else some .ptr

/-- The results of `pg_dec` in a reset. -/
def dR (cu cs : Nat) (c : Char) (n : Nat) : Prop := c = 'v' ∧ ((4 ≤ n ∧ n < cu ∧ (n - 4) % 3 = 2) ∨ n = cs)

theorem mem_gam_op {f : MFunc} {b : MBlock} (hb : b ∈ f.blocks) {o : MOp} (ho : o ∈ b.ops.toList) {p : String × MTy}
    (hp : opDef o = some p) : p ∈ gam f := mem_gam hb (mem_opDefs ho hp)

/-- **The reset**, for every number of fields and every mask. -/
theorem reset_ok {name : String} {n N : Nat} (hn : name ≠ "pg_dec") (hi : S "pg_inc" = some ([.ptr], .ptr))
    (hd : S "pg_dec" = some ([.ptr], .ptr)) : TyF S (resetMLitH name n N) ∧ InlF (resetMLitH name n N) := by
  obtain ⟨x0, v1, v3, c2, k1, k2, k3, k5, k6, k7, k8, k9, k10, k11⟩ := pn_lit
  generalize hcu : rmNext false N (List.range n) 4 = cu
  generalize hcs : rmNext true N (List.range n) (cu + 2) = cs
  have hcu4 : 4 ≤ cu := hcu ▸ rmNext_le _ _
  have hcs4 : cu + 2 ≤ cs := hcs ▸ rmNext_le _ _
  have hDk : ∀ m, ¬ dR cu cs 'k' m := fun m h => absurd h.1 (by decide)
  have hDx : ∀ m, ¬ dR cu cs 'x' m := fun m h => absurd h.1 (by decide)
  have hDa : ∀ m, ¬ dR cu cs 'a' m := fun m h => absurd h.1 (by decide)
  have hDc : ∀ m, ¬ dR cu cs 'c' m := fun m h => absurd h.1 (by decide)
  have hDv : ∀ m, m < 4 ∨ (cu ≤ m ∧ m ≠ cs) → ¬ dR cu cs 'v' m := fun m h h1 => by
    rcases h1.2 with h2 | h2 <;> omega
  have hgv : ∀ m, 4 ≤ m → gR cu 'v' m = some .ptr := fun m h => by
    have h1 : m ≠ 1 := by omega
    have h3 : m ≠ 3 := by omega
    simp [gR, h1, h3]
  have hgc : ∀ m, m ≠ cu → gR cu 'c' m = some (.i 64) := fun m h => by simp [gR, h]
  have hblk : (resetMLitH name n N).blocks =
      [{ label := "entry", args := [("x0", MTy.ptr)],
         ops := #[MOp.cast "v1" "ptrtoint" MTy.ptr (MTy.i 64) "x0", MOp.const "c2" (MTy.i 64) 1,
                  MOp.binop "k10" "and" (MTy.i 64) "v1" "c2", MOp.icmp "v3" 0 (MTy.i 64) "k10" "c2"],
         term := MTerm.condBr "v3" "box" [] "chk" [] },
       { label := "box", args := [], ops := #[MOp.cast "k11" "inttoptr" (MTy.i 64) MTy.ptr "c2"], term := MTerm.ret ("k11", MTy.ptr) },
       { label := "chk", args := [], ops := (hdrOps n).toArray, term := MTerm.condBr "k9" "uniq" [] "shared" [] },
       { label := "uniq", args := [],
         ops := (rmOps "pg_dec" false N (List.range n) 4 ++
          [MOp.const s!"c{cu}" (MTy.i 8) 0, MOp.gep s!"a{cu + 1}" "x0" 6, MOp.store s!"c{cu}" (MTy.i 8) s!"a{cu + 1}"]).toArray,
         term := MTerm.ret ("x0", MTy.ptr) },
       { label := "shared", args := [],
         ops := (rmOps "pg_inc" true N (List.range n) (cu + 2) ++
          [MOp.call s!"v{cs}" MTy.ptr "pg_dec" [("x0", MTy.ptr)], MOp.const s!"c{cs + 1}" (MTy.i 64) 1,
           MOp.cast s!"v{cs + 2}" "inttoptr" (MTy.i 64) MTy.ptr s!"c{cs + 1}"]).toArray,
         term := MTerm.ret (s!"v{cs + 2}", MTy.ptr) }] := by
    subst hcu; subst hcs; rfl
  have hx : ("x0", MTy.ptr) ∈ gam (resetMLitH name n N) := by
    refine mem_gam (b := _) (by rw [hblk]; exact List.mem_cons_self) ?_
    simp [bDef]
  refine lit_ok (g := gR cu) (D := dR cu cs) (ls := ["box", "chk", "uniq", "shared"]) hn (fun b h => ?_) (fun b h hl => ?_)
    (by rw [hblk]; simp only [List.map_cons, List.map_nil]; decide) (fun b h => ?_) (by decide) ⟨_, _, hblk, rfl⟩
  · have hin : ∀ b', b' ∈ (resetMLitH name n N).blocks → ∀ o ∈ b'.ops.toList, ∀ p, opDef o = some p → p ∈ gam (resetMLitH name n N) :=
      fun b' h1 o h2 p h3 => mem_gam_op h1 h2 h3
    have hb := hin b h
    rw [hblk] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun p hp => ?_, fun o ho => ?_, all1 (rd_of v3 rfl (hDv _ (by omega))), fun l hl => ?_, ⟨rfl, rfl⟩⟩
      · simp only [List.mem_singleton] at hp; subst hp; exact ty_of x0 rfl rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        · exact lit_def rfl rfl v1 rfl rfl (all1 (rd_of x0 rfl (hDx _)))
        · exact lit_def rfl rfl c2 rfl (hgc _ (by omega)) all0
        · exact lit_def rfl rfl k10 rfl rfl (all2 (rd_of v1 rfl (hDv _ (by omega))) (rd_of c2 rfl (hDc _)))
        · exact lit_def rfl rfl v3 rfl rfl (all2 (rd_of k10 rfl (hDk _)) (rd_of c2 rfl (hDc _)))
      · simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp
    · refine ⟨fun p hp => (by cases hp), fun o ho => ?_, all1 (rd_of k11 rfl (hDk _)), fun l hl => (by cases hl), ?_⟩
      · simp only [List.mem_singleton] at ho; subst ho
        exact lit_def rfl rfl k11 rfl rfl (all1 (rd_of c2 rfl (hDc _)))
      · exact hb (MOp.cast "k11" "inttoptr" (MTy.i 64) MTy.ptr "c2") (by simp) _ rfl
    · refine ⟨fun p hp => (by cases hp), fun o ho => ?_, all1 (rd_of k9 rfl (hDk _)), fun l hl => ?_, ⟨rfl, rfl⟩⟩
      · exact hdr_ok (fun m => by simp [gR]) (fun m => by simp [gR]) (fun m _ => hDk m) hDx n o (by simpa using ho)
      · simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp
    · refine ⟨fun p hp => (by cases hp), fun o ho => ?_, all1 (rd_of x0 rfl (hDx _)), fun l hl => (by cases hl), hx⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho hb
      rcases ho with ho | rfl | rfl | rfl
      · refine rm_ok hd (fun m => by simp [gR]) (fun m h1 _ => hgv m h1) hDa hDx (fun i h1 h2 h3 => ?_)
          (fun i h1 => hb _ (.inl h1) _ rfl) o ho
        rw [hcu] at h2
        refine ⟨fun h4 => ?_, fun _ => ⟨rfl, .inl ⟨by omega, by omega, by omega⟩⟩⟩
        rcases h4.2 with h5 | h5 <;> omega
      · exact lit_def rfl rfl (pn_c cu) rfl (by simp [gR]) all0
      · exact lit_def rfl rfl (pn_a _) rfl (by simp [gR]) (all1 (rd_of x0 rfl (hDx _)))
      · exact lit_eff rfl rfl (all2 (rd_of (pn_c _) rfl (hDc _)) (rd_of (pn_a _) rfl (hDa _)))
    · refine ⟨fun p hp => (by cases hp), fun o ho => ?_, all1 (rd_of (pn_v _) rfl (hDv _ (by omega))), fun l hl => (by cases hl), ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho hb
        rcases ho with ho | rfl | rfl | rfl
        · refine rm_ok hi (fun m => by simp [gR]) (fun m h1 _ => hgv m (by omega)) hDa hDx (fun i h1 h2 h3 => ?_)
            (fun i h1 => hb _ (.inl h1) _ rfl) o ho
          rw [hcs] at h2
          exact ⟨hDv _ (by omega), fun h => absurd h (by decide)⟩
        · refine litO_call (ty_of (pn_v cs) rfl (hgv _ (by omega))) (all1 (rd_of x0 rfl (hDx _))) (fun _ => ?_) hd (.cons hx .nil)
          rw [pn_v]; exact ⟨rfl, .inr rfl⟩
        · exact lit_def rfl rfl (pn_c _) rfl (hgc _ (by omega)) all0
        · exact lit_def rfl rfl (pn_v _) rfl (hgv _ (by omega)) (all1 (rd_of (pn_c _) rfl (hDc _)))
      · exact hb (MOp.cast s!"v{cs + 2}" "inttoptr" (MTy.i 64) MTy.ptr s!"c{cs + 1}") (by simp) _ rfl
  · rw [hblk] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · simp at hl
    all_goals rfl
  · rw [hblk] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact (by decide : freshB "entry" = false)
    · exact (by decide : freshB "box" = false)
    · exact (by decide : freshB "chk" = false)
    · exact (by decide : freshB "uniq" = false)
    · exact (by decide : freshB "shared" = false)

/-! ### Reuse -/

/-- The types of the names of a reuse. -/
def gU (n : Nat) (c : Char) (m : Nat) : Option MTy :=
  if c = 'k' then kT m else if c = 'c' then some (.i 64)
  else if c = 'v' then (if m = n + 4 then some (.i 1) else if m ≤ n + 4 then some (.i 64) else some .ptr) else some .ptr

/-- The results of `pg_dec` in a reuse that releases the old fields. -/
def dU (n : Nat) (c : Char) (m : Nat) : Prop := (c = 'k' ∧ m = 4) ∨ (c = 'v' ∧ 4 * n + 10 ≤ m ∧ (m - (4 * n + 10)) % 3 = 2)

/-- The first block of a reuse. -/
def uEntry (n : Nat) (l : String) : MBlock :=
  { label := "entry", args := (List.range' 0 (n + 1)).map fun k => (s!"x{k}", MTy.ptr),
    ops := #[MOp.cast s!"v{n + 1}" "ptrtoint" MTy.ptr (MTy.i 64) s!"x{0}", MOp.const s!"c{n + 2}" (MTy.i 64) 1,
             MOp.binop s!"v{n + 3}" "and" (MTy.i 64) s!"v{n + 1}" s!"c{n + 2}",
             MOp.icmp s!"v{n + 4}" 0 (MTy.i 64) s!"v{n + 3}" s!"c{n + 2}"],
    term := MTerm.condBr s!"v{n + 4}" "fresh" [] l [] }

/-- The last block of a reuse. -/
def uFresh (t n : Nat) : MBlock :=
  { label := "fresh", args := [],
    ops := (MOp.const s!"c{2 * n + 6}" (MTy.i 64) (ctorBytes n 0 0 : Nat) ::
            MOp.call s!"o{2 * n + 7}" MTy.ptr "pg_alloc" [(s!"c{2 * n + 6}", MTy.i 64)] ::
            reuseFill s!"o{2 * n + 7}" (2 * n + 8) (2 * n + 9) n (reuseHW t n)).toArray,
    term := MTerm.ret (s!"o{2 * n + 7}", MTy.ptr) }

section
variable {n t : Nat} {D : Char → Nat → Prop} {f : MFunc} {ls : List String}

theorem uEntry_ok (hD : ∀ c m, D c m → dU n c m) {l : String} (h1 : "fresh" ∈ ls) (h2 : l ∈ ls) {rt : MTy} :
    LitB S (gU n) D ls (gam f) rt (uEntry n l) := by
  have hv : ∀ m, m ≤ n + 4 → ¬ D 'v' m := fun m h h3 => by
    rcases hD _ _ h3 with h4 | h4
    · exact absurd h4.1 (by decide)
    · omega
  have hc : ∀ m, ¬ D 'c' m := fun m h3 => by rcases hD _ _ h3 with h4 | h4 <;> exact absurd h4.1 (by decide)
  have hx : ∀ m, ¬ D 'x' m := fun m h3 => by rcases hD _ _ h3 with h4 | h4 <;> exact absurd h4.1 (by decide)
  have g1 : ∀ m, m < n + 4 → gU n 'v' m = some (.i 64) := fun m h => by
    have h3 : m ≠ n + 4 := by omega
    have h4 : m ≤ n + 4 := by omega
    simp [gU, h3, h4]
  refine ⟨fun p hp => ?_, fun o ho => ?_, all1 (rd_of (pn_v _) rfl (hv _ (Nat.le_refl _))), fun l' hl => ?_, ⟨rfl, rfl⟩⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    exact ty_of (pn_x k) rfl rfl
  · simp only [uEntry, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact lit_def rfl rfl (pn_v _) rfl (g1 _ (by omega)) (all1 (rd_of (pn_x _) rfl (hx _)))
    · exact lit_def rfl rfl (pn_c _) rfl rfl all0
    · exact lit_def rfl rfl (pn_v _) rfl (g1 _ (by omega)) (all2 (rd_of (pn_v _) rfl (hv _ (by omega))) (rd_of (pn_c _) rfl (hc _)))
    · exact lit_def rfl rfl (pn_v _) rfl (by simp [gU]) (all2 (rd_of (pn_v _) rfl (hv _ (by omega))) (rd_of (pn_c _) rfl (hc _)))
  · simp only [uEntry, termTargets, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact h1
    · exact h2

theorem uFresh_ok (hD : ∀ c m, D c m → dU n c m) (hS : S "pg_alloc" = some ([.i 64], .ptr)) (hf : uFresh t n ∈ f.blocks) :
    LitB S (gU n) D ls (gam f) .ptr (uFresh t n) := by
  have hN : ∀ c m, c ≠ 'k' → c ≠ 'v' → ¬ D c m := fun c m h1 h2 h3 => by
    rcases hD _ _ h3 with h4 | h4
    · exact h1 h4.1
    · exact h2 h4.1
  have hin : ∀ o ∈ (uFresh t n).ops.toList, ∀ p, opDef o = some p → p ∈ gam f := fun o h2 p h3 => mem_gam_op hf h2 h3
  refine ⟨fun p hp => (by cases hp), fun o ho => ?_, all1 (rd_of (pn_o _) rfl (hN _ _ (by decide) (by decide))),
    fun l' hl => (by cases hl), ?_⟩
  · have h0 : o ∈ MOp.const s!"c{2 * n + 6}" (MTy.i 64) (ctorBytes n 0 0 : Nat) ::
            MOp.call s!"o{2 * n + 7}" MTy.ptr "pg_alloc" [(s!"c{2 * n + 6}", MTy.i 64)] ::
            reuseFill s!"o{2 * n + 7}" (2 * n + 8) (2 * n + 9) n (reuseHW t n) := ho
    rcases List.mem_cons.1 h0 with rfl | h0
    · exact lit_def rfl rfl (pn_c _) rfl rfl all0
    rcases List.mem_cons.1 h0 with rfl | h0
    · exact litO_call (ty_of (pn_o _) rfl rfl) (all1 (rd_of (pn_c _) rfl (hN _ _ (by decide) (by decide))))
        (fun h => absurd h (by decide)) hS (.cons (hin (.const s!"c{2 * n + 6}" (.i 64) (ctorBytes n 0 0 : Nat)) List.mem_cons_self _ rfl) .nil)
    · exact fill_ok (pn_o _) rfl (hN _ _ (by decide) (by decide)) rfl (fun _ => rfl) (fun _ => hN _ _ (by decide) (by decide))
        (fun _ => hN _ _ (by decide) (by decide)) (fun _ => hN _ _ (by decide) (by decide)) o h0
  · exact hin (MOp.call s!"o{2 * n + 7}" MTy.ptr "pg_alloc" [(s!"c{2 * n + 6}", MTy.i 64)])
      (List.mem_cons_of_mem _ List.mem_cons_self) _ rfl

theorem uEntry_x (hf : uEntry n l ∈ f.blocks) : (s!"x{0}", MTy.ptr) ∈ gam f :=
  mem_gam hf (List.mem_append_left _ (List.mem_map.2 ⟨0, by simp, rfl⟩))

theorem uEntry_args {l : String} : (uEntry n l).args.map (·.2) = List.replicate (n + 1) MTy.ptr := by
  simp [uEntry, Function.comp_def, List.map_const']
end

/-- **The reuse**, for every constructor. -/
theorem reuse_ok {t n : Nat} (hn : (reuseLit t n).name ≠ "pg_dec") (ha : S "pg_alloc" = some ([.i 64], .ptr)) :
    TyF S (reuseLit t n) ∧ InlF (reuseLit t n) := by
  have hblk : (reuseLit t n).blocks = [uEntry n "inplace",
      { label := "inplace", args := [], ops := (reuseFill s!"x{0}" (n + 5) (n + 6) n (reuseHW t n)).toArray,
        term := MTerm.ret (s!"x{0}", MTy.ptr) }, uFresh t n] := rfl
  refine lit_ok (g := gU n) (D := fun _ _ => False) (ls := ["inplace", "fresh"]) hn (fun b h => ?_) (fun b h hl => ?_)
    (by rw [hblk]; simp only [List.map_cons, List.map_nil, uEntry, uFresh]; decide) (fun b h => ?_) (by decide)
    ⟨_, _, hblk, uEntry_args⟩
  · have hx := uEntry_x (f := reuseLit t n) (n := n) (l := "inplace") (by rw [hblk]; simp)
    have hF : uFresh t n ∈ (reuseLit t n).blocks := by rw [hblk]; simp
    rw [hblk] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact uEntry_ok (fun _ _ h => h.elim) (by simp) (by simp)
    · refine ⟨fun p hp => (by cases hp), fun o ho => ?_, all1 (rd_of (pn_x _) rfl id), fun l' hl => (by cases hl), hx⟩
      exact fill_ok (pn_x _) rfl id rfl (fun _ => rfl) (fun _ => id) (fun _ => id) (fun _ => id) o (by simpa using ho)
    · exact uFresh_ok (fun _ _ h => h.elim) ha hF
  · rw [hblk] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · simp [uEntry] at hl
    all_goals rfl
  · rw [hblk] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact (by decide : freshB "entry" = false)
    · exact (by decide : freshB "inplace" = false)
    · exact (by decide : freshB "fresh" = false)

/-- **The reuse that releases the old fields**, for every constructor. -/
theorem reuseD_ok {t n : Nat} (hn : (reuseLitDH t n).name ≠ "pg_dec") (ha : S "pg_alloc" = some ([.i 64], .ptr))
    (hd : S "pg_dec" = some ([.ptr], .ptr)) : TyF S (reuseLitDH t n) ∧ InlF (reuseLitDH t n) := by
  have hblk : (reuseLitDH t n).blocks = [uEntry n "chk",
      { label := "chk", args := [], ops := (hdrOps n).toArray, term := MTerm.condBr "k9" "inplace" [] "decf" [] },
      { label := "inplace", args := [],
        ops := (rmOps "pg_dec" false 0 (List.range n) (4 * n + 10) ++ reuseFill s!"x{0}" (n + 5) (n + 6) n (reuseHW t n)).toArray,
        term := MTerm.ret (s!"x{0}", MTy.ptr) },
      { label := "decf", args := [], ops := #[MOp.call s!"k{4}" MTy.ptr "pg_dec" [(s!"x{0}", MTy.ptr)]], term := MTerm.br "fresh" [] },
      uFresh t n] := by
    simp [reuseLitDH, reuseLitD, uEntry, uFresh]
  have hN : ∀ c m, c ≠ 'k' → c ≠ 'v' → ¬ dU n c m := fun c m h1 h2 h3 => by
    rcases h3 with h4 | h4
    · exact h1 h4.1
    · exact h2 h4.1
  have hNx := fun m => hN 'x' m (by decide) (by decide)
  have hNa := fun m => hN 'a' m (by decide) (by decide)
  have hNc := fun m => hN 'c' m (by decide) (by decide)
  refine lit_ok (g := gU n) (D := dU n) (ls := ["chk", "inplace", "decf", "fresh"]) hn (fun b h => ?_) (fun b h hl => ?_)
    (by rw [hblk]; simp only [List.map_cons, List.map_nil, uEntry, uFresh]; decide) (fun b h => ?_) (by decide)
    ⟨_, _, hblk, uEntry_args⟩
  · have hx := uEntry_x (f := reuseLitDH t n) (n := n) (l := "chk") (by rw [hblk]; simp)
    have hF : uFresh t n ∈ (reuseLitDH t n).blocks := by rw [hblk]; simp
    have hin : ∀ o ∈ b.ops.toList, ∀ p, opDef o = some p → p ∈ gam (reuseLitDH t n) := fun o h2 p h3 => mem_gam_op h h2 h3
    rw [hblk] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact uEntry_ok (fun _ _ h => h) (by simp) (by simp)
    · have hk : ∀ m, m ≠ 4 → ¬ dU n 'k' m := fun m h1 h2 => by
        rcases h2 with h3 | h3
        · exact h1 h3.2
        · exact absurd h3.1 (by decide)
      refine ⟨fun p hp => (by cases hp), fun o ho => ?_, all1 (rd_of (pn_lit.2.2.2.2.2.2.2.2.2.2.2.1) rfl (hk _ (by decide))),
        fun l hl => ?_, ⟨rfl, rfl⟩⟩
      · exact hdr_ok (fun m => by simp [gU]) (fun m => by simp [gU]) hk hNx n o (by simpa using ho)
      · simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp
    · refine ⟨fun p hp => (by cases hp), fun o ho => ?_, all1 (rd_of (pn_x _) rfl (hNx _)), fun l' hl => (by cases hl), hx⟩
      have ho' : o ∈ rmOps "pg_dec" false 0 (List.range n) (4 * n + 10) ++ reuseFill s!"x{0}" (n + 5) (n + 6) n (reuseHW t n) := by
        simpa using ho
      rcases List.mem_append.1 ho' with h1 | h1
      · refine rm_ok hd (fun m => by simp [gU]) (fun m h2 _ => ?_) hNa hNx (fun i h2 h3 h4 => ?_) (fun i h2 => ?_) o h1
        · have h3 : m ≠ n + 4 := by omega
          have h4 : ¬ m ≤ n + 4 := by omega
          simp [gU, h3, h4]
        · refine ⟨fun h5 => ?_, fun _ => .inr ⟨rfl, by omega, by omega⟩⟩
          rcases h5 with h6 | h6
          · exact absurd h6.1 (by decide)
          · omega
        · exact hin _ (by simpa using .inl h2) _ rfl
      · exact fill_ok (pn_x _) rfl (hNx _) rfl (fun _ => rfl) hNc hNa hNx o h1
    · refine ⟨fun p hp => (by cases hp), fun o ho => ?_, fun s hs => (by cases hs), fun l' hl => ?_, rfl⟩
      · simp only [List.mem_singleton] at ho
        subst ho
        refine litO_call (ty_of (pn_k 4) rfl rfl) (all1 (rd_of (pn_x _) rfl (hNx _))) (fun _ => ?_) hd (.cons hx .nil)
        rw [pn_k]; exact .inl ⟨rfl, rfl⟩
      · rw [List.mem_singleton.1 hl]; simp
    · exact uFresh_ok (fun _ _ h => h) ha hF
  · rw [hblk] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · simp [uEntry] at hl
    all_goals rfl
  · rw [hblk] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact (by decide : freshB "entry" = false)
    · exact (by decide : freshB "chk" = false)
    · exact (by decide : freshB "inplace" = false)
    · exact (by decide : freshB "decf" = false)
    · exact (by decide : freshB "fresh" = false)

/-! ## All functions of reset and reuse -/

/-- The functions of the runtime that reset and reuse call. -/
def sRt (s : String) : Option (List MTy × MTy) :=
  if s = "pg_inc" then some ([.ptr], .ptr) else if s = "pg_dec" then some ([.ptr], .ptr)
  else if s = "pg_alloc" then some ([.i 64], .ptr) else none

theorem noSelf_ty {f : MFunc} (h : TyF S f) (hn : S f.name = none) : NoSelf f := fun b hb r t as ho => by
  obtain ⟨ps, h1, -⟩ := h.ops b hb _ ho
  rw [hn] at h1; cases h1

theorem sk_ok (s : Sk) (hi : S "pg_inc" = some ([.ptr], .ptr)) (hd : S "pg_dec" = some ([.ptr], .ptr))
    (ha : S "pg_alloc" = some ([.i 64], .ptr)) (hn : (skFn s).name ≠ "pg_dec") : TyF S (skFn s) ∧ InlF (skFn s) := by
  cases s with
  | reset n N => exact reset_ok hn hi hd
  | reuse t n => exact reuse_ok hn ha
  | reuseD t n => exact reuseD_ok hn ha hd

/-- **A function of reset or reuse has no loop.** -/
theorem sk_noSelf (s : Sk) (hn : sRt (skFn s).name = none) : NoSelf (skFn s) :=
  noSelf_ty (sk_ok (S := sRt) s rfl rfl rfl fun h => by rw [h] at hn; cases hn).1 hn

theorem skFn_name (s : Sk) : (skFn s).name = mangle (nameStr (skName s)) := by cases s <;> rfl

end PureVeir.Proof.RcMain.Gate
