module

public import PureVeir.Proof.Gate.TextGen
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# Finished functions

`FnG S f`: the names, the types, the labels and the jumps of a finished function, as the generator leaves them.
`compileDecl_text`: every declaration whose body passes the ownership check has it. `FnG.loopOK`: **the check of the loop pass
accepts such a function.**
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef)
open PureVeir.Proof.Loop
open PureVeir.Proof.RcMain.Live.Reu (Sp OSyn)

variable {S : String → Option (List MTy × MTy)}

/-- **A finished function** with the table `M` of its labels. -/
structure FnG (S : String → Option (List MTy × MTy)) (f : MFunc) (M : LT) : Prop where
  keys : (M.map (·.1)).Nodup
  labN : ∀ e ∈ M, okN e.1 = true
  sub : ∀ e ∈ M, e.2.2 ⊆ f.blocks.flatMap bDef
  nodup : ((f.blocks.flatMap bDef).map (·.1)).Nodup
  defN : ∀ p ∈ f.blocks.flatMap bDef, okN p.1 = true
  labs : (f.blocks.map (·.label)).Nodup
  blks : BlksG S f.ret M f.blocks
  /-- The first block has the parameters, and no other names are set at its start. -/
  entry : ∃ b bs, f.blocks = b :: bs ∧ b.args.map (·.2) = f.params ∧ (b.label, f.params, []) ∈ M ∧
    ∀ c ∈ bs, Hit f.blocks c.label

theorem GN.ok {n n' : Nat} {s : String} (h : GN n n' s) : okN s = true := h.2

/-- **Every declaration whose body passes the ownership check** is compiled to such a function. -/
theorem compileDecl_text {Pg Q : IProg} {F : Name → List Bool} {Cs Bs : List Name} {sp : Name → Option Sp} (hS : SOK S Pg Bs)
    (hQ : ∀ f, Q.decl? f = Pg.decl? f) {d : Decl .impure} {b : Code .impure} {ts : List RTy}
    (hb : d.value = .code b) (hts : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ts) (ho : ∀ t ∈ ts, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hs : hasSelfTail d.name b = false) {Y : List FVarId} {O V : List FVarId}
    {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat}
    (h : OSyn Pg F Cs Bs sp Y [] (tParams [] (declParams d)) O V W Z σ δ b) (hu : JU b) {ms ms' : ModState} {fn : MFunc}
    (hc : Compiler.compileDecl Q ms d = .ok (fn, ms')) :
    fn.name = mangle (nameStr d.name) ∧ fn.params = List.replicate d.params.size .ptr ∧ fn.ret = .ptr ∧ ∃ M, FnG S fn M := by
  have hlt : ts.length = d.params.size := by have := mapM_rtyOf_length _ _ hts; simpa using this
  have hps : ts.map RTy.mty = List.replicate d.params.size .ptr := by
    rw [← hlt]; clear hlt hts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, ih fun t h => ho t (List.mem_cons_of_mem _ h), ho t List.mem_cons_self]; rfl
  unfold Compiler.compileDecl at hc
  simp only [hb, hts, hr, hs, Bool.false_eq_true, ite_false, runFn] at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  rename_i r heq
  cases hc
  split at heq
  · cases heq
  rename_i r' hrun
  cases heq
  obtain ⟨⟨u, fs'⟩, ms1⟩ := r'
  refine ⟨rfl, hps, rfl, ?_⟩
  obtain ⟨names, fs1, ms2, h1, h2⟩ := GenM.bind_ok hrun
  rw [mapM_fresh_run] at h1; cases h1
  have hn : (List.range ts.length).map (fun k => toString "x" ++ toString k) = (List.range' 0 ts.length).map (nm "x") := by
    rw [List.range_eq_range']; rfl
  dsimp only at h2
  rw [hn] at h2
  generalize hnm : (List.range' 0 ts.length).map (nm "x") = names at h2
  have hl : names.length = ts.length := by rw [← hnm]; simp
  have hG : names.Nodup ∧ ∀ x ∈ names, GN 0 ts.length x := by
    subst hnm
    refine ⟨List.pairwise_map.2 (List.Pairwise.imp (fun h e => h (fresh_ne pfx_x.1 pfx_x.1 e)) List.nodup_range'), fun x hx => ?_⟩
    obtain ⟨k, h3, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range'_1] at h3
    exact (GN.fresh pfx_x k).mono (Nat.zero_le _) (by omega)
  have hz1 : (names.zip (ts.map RTy.mty)).map (·.1) = names := List.map_fst_zip (by simp [hl])
  have hz2 : (names.zip (ts.map RTy.mty)).map (·.2) = ts.map RTy.mty := List.map_snd_zip (by simp [hl])
  have hi : InvL S .ptr [("entry", ts.map RTy.mty, [])] []
      { next := 0 + ts.length, blocks := #[], cur := "entry", curArgs := names.zip (ts.map RTy.mty), ops := #[] } := by
    refine { keys := by simp, keyN := fun e he => ?_, sub := fun e he => ?_, nodup := ?_, defN := fun p hp => ?_, labs := by simp [finS],
             blks := fun pre b post he => ?_, cur := by simp [hz2], curF := by simp [finS], ops := trivial }
    · rw [List.mem_singleton] at he; subst he; exact .inl rfl
    · rw [List.mem_singleton] at he; subst he; exact fun _ h => by cases h
    · simp only [defsS, List.flatMap_nil, List.nil_append, List.filterMap_nil, List.append_nil]
      rw [hz1]; exact hG.1
    · simp only [defsS, List.flatMap_nil, List.nil_append, List.filterMap_nil, List.append_nil] at hp
      exact (hG.2 _ (List.of_mem_zip hp).1).mono (Nat.le_refl _) (by simp)
    · simp at he
  have hE : EnvA (tParams [] (declParams d)) { vars := foldVars (d.params.toList.zip (names.zip ts)) ∅ }
      (names.zip (ts.map RTy.mty)) := by
    have := EnvA.params (Γ := []) (env := {}) (A := []) (fun x t hx => by cases hx) (by omega : names.length = d.params.size)
      hlt ho (env' := { vars := foldVars (d.params.toList.zip (names.zip ts)) ∅ }) rfl
    rwa [List.append_nil] at this
  obtain ⟨M, i, m, hd, -, b1, new, e, h3, h4, -, h6, -⟩ := genCode_text (L := []) hS hQ rfl rfl rfl h hu hE
    (fun j l ps h => by simp at h) _ _ _ _ _ _ _ h2 hi (fun x hx => by simpa [avS, availG] using hx) (fun _ h => by cases h)
  have e1 : defsS fs' = fs'.blocks.toList.flatMap bDef := by simp [defsS, hd.1, hd.2]
  simp only [List.nil_append] at e
  refine ⟨M, { keys := i.keys, labN := fun e he => ?_, sub := fun e he => ?_, nodup := ?_, defN := fun p hp => ?_,
               labs := i.labs, blks := i.blks, entry := ?_ }⟩
  · rcases i.keyN e he with h | h
    · rw [h]; decide
    · exact h.2
  · rw [← e1]; exact i.sub e he
  · rw [← e1]; exact i.nodup
  · rw [← e1] at hp; exact (i.defN p hp).2
  · refine ⟨b1, new, e, by rw [h4, hz2], ?_, fun c hc => ?_⟩
    · rw [h3]; exact m (by simp)
    · dsimp only; rw [e]; exact (h6 c hc).resolve_left (by simp)

/-! ## The names that are set at each block -/

/-- The names that a block passes on. -/
def outNm (b : MBlock) (av : List String) : List String :=
  b.args.map (·.1) ++ av ++ b.ops.toList.flatMap fun o => (opWrites o).toList

/-- The step of `availStep` for one jump. -/
def updA (o : List String) (A : Avail) (l : String) : Avail :=
  match A.at l with
  | none => (l, o) :: A
  | some al => if al.all o.contains then A else A.map fun p => if p.1 == l then (l, al.filter o.contains) else p

/-- The step of `availStep` for one block. -/
def stepA (A : Avail) (b : MBlock) : Avail :=
  match A.at b.label with
  | none => A
  | some av => (termTargets b.term).foldl (updA (outNm b av)) A

theorem availStep_eq (bs : List MBlock) (A : Avail) : availStep bs A = bs.foldl stepA A := rfl

theorem at_cons (l x : String) (o : List String) (A : Avail) : Avail.at ((l, o) :: A) x = if l = x then some o else A.at x := by
  unfold Avail.at
  rw [List.find?_cons]
  by_cases h : l = x
  · rw [ite_eq_left h]; simp [h]
  · have : (l == x) = false := by simpa using h
    rw [ite_eq_right h]; simp only [this]

theorem at_map (l x : String) (o : List String) : ∀ A : Avail,
    Avail.at (A.map fun p => if p.1 == l then (l, o) else p) x = if x = l then (A.at x).map fun _ => o else A.at x
  | [] => by simp [Avail.at]
  | (k, v) :: A => by
    rw [List.map_cons]
    have ih := at_map l x o A
    by_cases hk : k = l
    · subst hk
      simp only [beq_self_eq_true, ite_true, at_cons, ih]
      by_cases hx : x = k
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    · have : (k == l) = false := by simpa using hk
      simp only [this, Bool.false_eq_true, ite_false, at_cons, ih]
      by_cases hx : x = l
      · subst hx; simp [hk]
      · simp [hx]

theorem updA_other {o : List String} {A : Avail} {l x : String} (h : x ≠ l) : (updA o A l).at x = A.at x := by
  unfold updA
  split
  · rw [at_cons, ite_eq_right (Ne.symm h)]
  · split
    · rfl
    · rw [at_map, ite_eq_right h]

theorem updA_self {o : List String} {A : Avail} {l : String} : ∃ al, (updA o A l).at l = some al ∧ (∀ s ∈ al, s ∈ o) ∧
    (∀ a, A.at l = some a → ∀ s ∈ al, s ∈ a) ∧
    ∀ s ∈ o, (∀ a, A.at l = some a → s ∈ a) → s ∈ al := by
  unfold updA
  split
  · rename_i h
    exact ⟨o, by rw [at_cons, ite_eq_left rfl], fun _ h => h, fun a ha => (by rw [h] at ha; cases ha), fun _ h _ => h⟩
  · rename_i a h
    split
    · rename_i h1
      refine ⟨a, h, fun s hs => by simpa using List.all_eq_true.1 h1 s hs, fun b hb => ?_, fun s _ hs => hs a h⟩
      rw [h] at hb; cases hb; exact fun _ h => h
    · refine ⟨a.filter o.contains, by rw [at_map, ite_eq_left rfl, h]; rfl, fun s hs => ?_, fun b hb s hs => ?_, fun s h1 h2 => ?_⟩
      · simpa using (List.mem_filter.1 hs).2
      · rw [h] at hb; cases hb; exact (List.mem_filter.1 hs).1
      · exact List.mem_filter.2 ⟨h2 a h, by simpa using h1⟩

theorem foldl_other {o : List String} {x : String} : ∀ (ls : List String) (A : Avail), x ∉ ls → (ls.foldl (updA o) A).at x = A.at x
  | [], _, _ => rfl
  | l :: ls, A, h => by
    rw [List.mem_cons, not_or] at h
    rw [List.foldl_cons, foldl_other ls _ h.2, updA_other h.1]

theorem foldl_self {o : List String} {x : String} : ∀ (ls : List String) (A : Avail), x ∈ ls →
    ∃ al, (ls.foldl (updA o) A).at x = some al ∧ (∀ s ∈ al, s ∈ o) ∧ (∀ a, A.at x = some a → ∀ s ∈ al, s ∈ a) ∧
      ∀ s ∈ o, (∀ a, A.at x = some a → s ∈ a) → s ∈ al
  | l :: ls, A, h => by
    rw [List.foldl_cons]
    by_cases h1 : x = l
    · subst h1
      obtain ⟨a1, e1, p1, q1, r1⟩ := updA_self (o := o) (A := A) (l := x)
      by_cases h2 : x ∈ ls
      · obtain ⟨a2, e2, p2, q2, r2⟩ := foldl_self ls (updA o A x) h2
        exact ⟨a2, e2, p2, fun a ha s hs => q1 a ha s (q2 a1 e1 s hs), fun s hs h3 => r2 s hs fun a ha => by
          rw [e1] at ha; cases ha; exact r1 s hs h3⟩
      · exact ⟨a1, by rw [foldl_other ls _ h2, e1], p1, q1, r1⟩
    · obtain ⟨a2, e2, p2, q2, r2⟩ := foldl_self ls (updA o A l) ((List.mem_cons.1 h).resolve_left h1)
      rw [updA_other h1] at q2 r2
      exact ⟨a2, e2, p2, q2, r2⟩

/-- The blocks go forward, and with the names `R` at their start they read only names that are set. -/
structure Flow (bs : List MBlock) (R : String → String → Prop) : Prop where
  fwd : ∀ pre b post, bs = pre ++ b :: post → ∀ l ∈ termTargets b.term, l ∉ pre.map (·.label) ++ [b.label]
  blk : ∀ b ∈ bs, ∀ av : List String, (∀ s, R b.label s → s ∈ av) →
    ∃ av', scanO (b.args.map (·.1) ++ av) b.ops.toList = some av' ∧ (∀ s, s ∈ av' ↔ s ∈ outNm b av) ∧
      (∀ s ∈ termReads b.term, s ∈ av') ∧ ∀ l ∈ termTargets b.term, ∀ s, R l s → s ∈ av'

/-- The state of a pass after the blocks `pre`; the first block has the label `l₀`. -/
structure PassI (R : String → String → Prop) (l₀ : String) (pre : List MBlock) (A : Avail) : Prop where
  low : ∀ x al, A.at x = some al → ∀ s, R x s → s ∈ al
  stab : ∀ b ∈ pre, ∀ av, A.at b.label = some av → ∀ l ∈ termTargets b.term, ∃ al, A.at l = some al ∧ ∀ s ∈ al, s ∈ outNm b av
  ent : A.at l₀ = some []

theorem PassI.step {bs : List MBlock} {R : String → String → Prop} {l₀ : String} (hF : Flow bs R) {pre post : List MBlock}
    {b : MBlock} {A : Avail} (h : PassI R l₀ pre A) (hb : bs = pre ++ b :: post) (h0 : l₀ ∉ termTargets b.term) :
    PassI R l₀ (pre ++ [b]) (stepA A b) := by
  have hf := hF.fwd pre b post hb
  unfold stepA
  cases hA : A.at b.label with
  | none =>
    refine ⟨h.low, fun c hc av h1 => ?_, h.ent⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact h.stab c hc av h1
    · rw [List.mem_singleton] at hc; subst hc; rw [hA] at h1; cases h1
  | some av =>
    obtain ⟨av', -, h2, -, h4⟩ := hF.blk b (by rw [hb]; simp) av (h.low _ _ hA)
    dsimp only
    refine ⟨fun x al hx s hs => ?_, fun c hc avc h1 l hl => ?_, ?_⟩
    · by_cases h5 : x ∈ termTargets b.term
      · obtain ⟨a, e, -, -, r⟩ := foldl_self (o := outNm b av) _ A h5
        rw [hx] at e; cases e
        exact r s ((h2 s).1 (h4 x h5 s hs)) fun a ha => h.low x a ha s hs
      · rw [foldl_other _ _ h5] at hx; exact h.low x al hx s hs
    · have hcl : c.label ∉ termTargets b.term := fun h6 => hf _ h6 (by
        rcases List.mem_append.1 hc with hc | hc
        · exact List.mem_append_left _ (List.mem_map_of_mem (f := (·.label)) hc)
        · rw [List.mem_singleton] at hc; subst hc; simp)
      rw [foldl_other _ _ hcl] at h1
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨al, e, h7⟩ := h.stab c hc avc h1 l hl
        by_cases h5 : l ∈ termTargets b.term
        · obtain ⟨a, e', -, q, -⟩ := foldl_self (o := outNm b av) _ A h5
          exact ⟨a, e', fun s hs => h7 s (q al e s hs)⟩
        · exact ⟨al, by rw [foldl_other _ _ h5]; exact e, h7⟩
      · rw [List.mem_singleton] at hc; subst hc
        rw [hA] at h1; cases h1
        obtain ⟨a, e', p, -, -⟩ := foldl_self (o := outNm c av) _ A hl
        exact ⟨a, e', p⟩
    · rw [foldl_other _ _ h0]; exact h.ent

theorem PassI.pass {bs : List MBlock} {R : String → String → Prop} {l₀ : String} (hF : Flow bs R)
    (h0 : ∀ b ∈ bs, l₀ ∉ termTargets b.term) : ∀ (post pre : List MBlock) (A : Avail), bs = pre ++ post → PassI R l₀ pre A →
      PassI R l₀ bs (post.foldl stepA A)
  | [], pre, A, hb, h => by rw [List.append_nil] at hb; subst hb; exact h
  | b :: post, pre, A, hb, h => by
    rw [List.foldl_cons]
    exact PassI.pass hF h0 post (pre ++ [b]) _ (by rw [hb]; simp) (h.step hF hb (h0 b (by rw [hb]; simp)))

/-- A stable table does not change. -/
theorem stepA_stable {A : Avail} {b : MBlock} (h : ∀ av, A.at b.label = some av → ∀ l ∈ termTargets b.term,
    ∃ al, A.at l = some al ∧ ∀ s ∈ al, s ∈ outNm b av) : stepA A b = A := by
  unfold stepA
  split
  · rfl
  · rename_i av hA
    have := h av hA
    generalize termTargets b.term = ls at this
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨al, h1, h2⟩ := this l List.mem_cons_self
      have h3 : updA (outNm b av) A l = A := by
        unfold updA
        rw [h1]
        dsimp only
        rw [ite_eq_left]
        rw [List.all_eq_true]; exact fun s hs => by simpa using h2 s hs
      rw [List.foldl_cons, h3]
      exact ih fun l hl => this l (List.mem_cons_of_mem _ hl)

theorem pass_stable {A : Avail} : ∀ bs : List MBlock, (∀ b ∈ bs, stepA A b = A) → bs.foldl stepA A = A
  | [], _ => rfl
  | b :: bs, h => by
    rw [List.foldl_cons, h b List.mem_cons_self]
    exact pass_stable bs fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- **The table of the names passes its check** if the blocks go forward and some names `R` make them read set names only. -/
theorem availB_flow {b : MBlock} {bs : List MBlock} {R : String → String → Prop} (hF : Flow (b :: bs) R)
    (h0 : ∀ c ∈ b :: bs, b.label ∉ termTargets c.term) (hR : ∀ s, ¬ R b.label s) :
    availB (availF (b :: bs)) (b :: bs) = true := by
  have hi : PassI R b.label [] [(b.label, [])] := by
    refine ⟨fun x al hx s hs => ?_, fun _ h => (by cases h), by simp [Avail.at]⟩
    rw [at_cons] at hx
    split at hx
    · rename_i h1; subst h1; exact absurd hs (hR s)
    · simp [Avail.at] at hx
  have h1 := hi.pass hF h0 (b :: bs) [] _ rfl
  rw [← availStep_eq] at h1
  have h2 : availStep (b :: bs) (availStep (b :: bs) [(b.label, [])]) = availStep (b :: bs) [(b.label, [])] := by
    rw [availStep_eq (b :: bs) (availStep _ _)]
    exact pass_stable _ fun c hc => stepA_stable (h1.stab c hc)
  have h3 : availF (b :: bs) = availStep (b :: bs) [(b.label, [])] := by
    show availIter (b :: bs) (bs.length + 2) [(b.label, [])] = _
    rw [availIter]
    dsimp only
    split
    · rename_i h; exact (eq_of_beq h).symm
    · rw [availIter]; dsimp only; rw [h2]; simp
  rw [h3]
  unfold availB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h1.ent, fun c hc => ?_⟩
  unfold blockOK
  split
  · rfl
  · rename_i av hA
    obtain ⟨av', e, h4, h5, -⟩ := hF.blk c hc av (h1.low _ _ hA)
    rw [e]
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun s hs => by simpa using h5 s hs, fun l hl => ?_⟩
    obtain ⟨al, h6, h7⟩ := h1.stab c hc av hA l hl
    rw [h6]
    simp only [List.all_eq_true]
    exact fun s hs => by simpa using (h4 s).2 (h7 s hs)

/-! ## `loopOK` -/

theorem opDef_writes (o : MOp) : opWrites o = (opDef o).map (·.1) := by cases o <;> rfl

theorem scanO_opsG : ∀ (os : List MOp) (A : Av) (av : List String), OpsG S A os → (∀ s ∈ A.map (·.1), s ∈ av) →
    ∃ av', scanO av os = some av' ∧ (∀ s, s ∈ av' ↔ s ∈ av ∨ s ∈ os.flatMap fun o => (opWrites o).toList) ∧
      ∀ s ∈ (availG A os).map (·.1), s ∈ av'
  | [], A, av, _, h => ⟨av, rfl, by simp, h⟩
  | o :: os, A, av, h, hA => by
    obtain ⟨⟨h1, h2, -⟩, h3⟩ := h
    have h4 : ((opReads o).all av.contains && !isAlloca o) = true := by
      rw [h2]; simp only [Bool.not_false, Bool.and_true, List.all_eq_true]
      exact fun s hs => by simpa using hA s (h1 s hs)
    obtain ⟨av', e, h5, h6⟩ := scanO_opsG os (opNew o ++ A) ((opWrites o).toList ++ av) h3 fun s hs => by
      rw [List.map_append, List.mem_append] at hs
      rcases hs with hs | hs
      · refine List.mem_append_left _ ?_
        obtain ⟨p, h7, rfl⟩ := List.mem_map.1 hs
        have := opNew_sub o h7
        rw [opDef_writes]
        cases h8 : opDef o with
        | none => rw [h8] at this; cases this
        | some q => rw [h8] at this; simp only [Option.toList, List.mem_singleton] at this; subst this; simp
      · exact List.mem_append_right _ (hA s hs)
    refine ⟨av', by rw [scanO, h4]; exact e, fun s => ?_, h6⟩
    rw [h5, List.flatMap_cons]
    simp only [List.mem_append]
    constructor
    · rintro ((h | h) | h) <;> simp [h]
    · rintro (h | h | h) <;> simp [h]

theorem argsG_reads {A : Av} {args : List MArg} {ts : List MTy} (h : ArgsG A args ts) : ∀ s ∈ args.map (·.1), s ∈ A.map (·.1) := by
  induction h with
  | nil => exact fun _ h => by cases h
  | cons h1 _ ih =>
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact nm_of h1
    · exact ih s hs

theorem jmpG_reads {M : LT} {A : Av} {l : String} {args : List MArg} (h : JmpG M A l args) : ∀ s ∈ args.map (·.1), s ∈ A.map (·.1) := by
  obtain ⟨ts, D, -, h1, -⟩ := h; exact argsG_reads h1

theorem termG_reads {M : LT} {A : Av} {rt : MTy} {t : MTerm} (h : TermG (JmpG M A) A rt t) :
    ∀ s ∈ termReads t, s ∈ A.map (·.1) := by
  intro s hs
  cases t with
  | ret v => rw [termReads, List.mem_singleton] at hs; subst hs; exact nm_of h
  | br l args => exact jmpG_reads h s hs
  | condBr c t ta e ea =>
    simp only [termReads, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | hs | hs
    · exact h.1
    · exact jmpG_reads h.2.1 s hs
    · exact jmpG_reads h.2.2 s hs
  | switch v ty d cs => rw [termReads, List.mem_singleton] at hs; subst hs; exact h.1
  | unreachable => cases hs

theorem termG_targets {M : LT} {A : Av} {rt : MTy} {t : MTerm} (h : TermG (JmpG M A) A rt t) :
    ∀ l ∈ termTargets t, ∃ args, JmpG M A l args := by
  intro l hl
  cases t with
  | ret v => cases hl
  | br m args => rw [termTargets, List.mem_singleton] at hl; subst hl; exact ⟨_, h⟩
  | condBr c t ta e ea =>
    simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨_, h.2.1⟩
    · exact ⟨_, h.2.2⟩
  | switch v ty d cs =>
    simp only [termTargets, List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨c, hc, rfl⟩
    · exact ⟨_, h.2.1⟩
    · exact ⟨_, h.2.2 c hc⟩
  | unreachable => cases hl

variable {f : MFunc} {M : LT}

theorem FnG.blkG (h : FnG S f M) {b : MBlock} (hb : b ∈ f.blocks) : ∃ fin, BlkG S f.ret M fin b := by
  obtain ⟨pre, post, h1⟩ := List.append_of_mem hb; exact ⟨_, h.blks pre b post h1⟩

theorem FnG.flow (h : FnG S f M) : Flow f.blocks fun l s => ∃ ts D, (l, ts, D) ∈ M ∧ s ∈ D.map (·.1) := by
  refine ⟨fun pre b post hb => (h.blks pre b post hb).choose_spec.2.2.2, fun b hb av hav => ?_⟩
  obtain ⟨fin, D, h1, h2, h3, -⟩ := h.blkG hb
  obtain ⟨av', e, h4, h5⟩ := scanO_opsG b.ops.toList (b.args ++ D) (b.args.map (·.1) ++ av) h2 fun s hs => by
    rw [List.map_append, List.mem_append] at hs
    exact List.mem_append.2 (hs.imp id fun hs => hav s ⟨_, D, h1, hs⟩)
  refine ⟨av', e, fun s => by rw [h4]; unfold outNm; simp only [List.mem_append], fun s hs => h5 s (termG_reads h3 s hs), ?_⟩
  rintro l hl s ⟨ts, D', h6, h7⟩
  obtain ⟨args, ts', D'', h8, -, h9⟩ := termG_targets h3 l hl
  cases key_uniq h.keys h6 h8
  exact h5 s (names_mono h9 h7)

theorem okN_ls (i : Nat) : okN (s!"ls{i}") = false := by
  have : (s!"ls{i}") = "ls" ++ toString i := rfl
  rw [this]; simp [okN, toList_name]

theorem loopArgs_ls {as : List MArg} {x : String} (h : x ∈ (loopArgs as).map (·.1)) : okN x = false := by
  obtain ⟨p, h1, rfl⟩ := List.mem_map.1 h
  obtain ⟨⟨a, i⟩, -, rfl⟩ := List.mem_map.1 h1
  exact okN_ls i

theorem loopArgs_nodup (as : List MArg) : ((loopArgs as).map (·.1)).Nodup := by
  have : (loopArgs as).map (·.1) = (List.range' 0 as.length).map fun i => s!"ls{i}" := by
    unfold loopArgs
    rw [List.map_map, ← List.zipIdx_map_snd 0 as, List.map_map]; rfl
  rw [this]
  refine List.pairwise_map.2 (List.Pairwise.imp (fun h e => h ?_) List.nodup_range')
  exact fresh_ne (p := "ls") (q := "ls") (by simp [DigitFree]) (by simp [DigitFree]) e

/-- **The check of the loop pass accepts every function of the generator.** -/
theorem FnG.loopOK (h : FnG S f M) : Loop.loopOK f = true := by
  unfold Loop.loopOK
  rw [Bool.or_eq_true]
  right
  obtain ⟨b, bs, hb, -, he, -⟩ := h.entry
  have hF := h.flow
  have hO := fun c (hc : c ∈ f.blocks) => h.blkG hc
  have hN : ∀ c ∈ f.blocks, ∀ p ∈ bDef c, okN p.1 = true := fun c hc p hp => h.defN p (List.mem_flatMap.2 ⟨c, hc, hp⟩)
  have hL := h.labN
  have hK := h.keys
  rw [hb] at hF hO hN ⊢
  rw [Bool.and_eq_true]
  constructor
  · unfold startOK
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨loopArgs_nodup _, fun c hc => ⟨⟨⟨?_, fun h1 => ?_⟩, fun a ha h1 => ?_⟩, fun o ho x hx h1 => ?_⟩⟩
    · obtain ⟨_, D, h1, -⟩ := hO c hc
      have := hL _ h1
      rintro h2; dsimp only at this; rw [h2] at this; exact absurd this (by decide)
    · obtain ⟨_, D, -, -, h2, -⟩ := hO c hc
      obtain ⟨_, _, _, h3, -⟩ := termG_targets h2 _ h1
      exact absurd (show okN loopStart = true from hL _ h3) (by decide)
    · have := hN c hc a (List.mem_append_left _ ha)
      rw [loopArgs_ls h1] at this; cases this
    · rw [opDef_writes] at hx
      cases h2 : opDef o with
      | none => rw [h2] at hx; cases hx
      | some p =>
        rw [h2] at hx; simp only [Option.map_some, Option.toList, List.mem_singleton] at hx
        have := hN c hc p (List.mem_append_right _ (List.mem_filterMap.2 ⟨o, ho, h2⟩))
        rw [← hx, loopArgs_ls h1] at this; cases this
  · refine availB_flow hF (fun c hc h1 => ?_) fun s ⟨ts, D, h1, h2⟩ => ?_
    · obtain ⟨pre, post, h2⟩ := List.append_of_mem hc
      refine hF.fwd pre c post h2 _ h1 ?_
      cases pre with
      | nil => cases h2; simp
      | cons a pre => cases h2; simp
    · cases key_uniq hK h1 he; cases h2

end PureVeir.Proof.RcMain.Gate
