module

public import PureVeir.Proof.InlineDec.Knot
import all Veir.Interpreter.Memory

/-!
# Runs with renamed registers under a refined oracle

`execOp_ren`, `execOps_ren`, `runFrom_ren`: the operations, and the blocks, of a function whose
registers are renamed by `ρ`, run with an oracle `c'` that refines `c` on every memory
(`ORef c' c`), refine (`RefR`) the operations and the blocks before the renaming, run with `c`.
`ρ'` is a left inverse of `ρ` on the names that occur (`gd ρ ρ'`).

With `ρ = ρ' = id` this is the refinement of the runs of one function under two oracles
(`runFuncCFG_oref`), here without the condition `NLA` of `runFuncCFG_refR`.
-/

@[expose] public section

namespace PureVeir.Proof.Ren

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr}

/-- `c'` refines `c` on every memory. -/
def ORef (c' c : CallOracle) : Prop := ∀ s a m, RefR Eq (c' s a m) (c s a m)

/-! ## The renaming -/

/-- `ρ'` inverts `ρ` at `s`. -/
def gd (ρ ρ' : String → String) (s : String) : Bool := ρ' (ρ s) == s

/-- The left registers hold at `ρ s` what the right registers hold at `s`. -/
def RR (ρ ρ' : String → String) (ri ro : Regs) : Prop := ∀ s, gd ρ ρ' s = true → ri (ρ s) = ro s

def renA (ρ : String → String) (as : List MArg) : List MArg := as.map fun a => (ρ a.1, a.2)

def renOp (ρ : String → String) : MOp → MOp
  | .const r t v => .const (ρ r) t v
  | .binop r op t a b => .binop (ρ r) op t (ρ a) (ρ b)
  | .icmp r p t a b => .icmp (ρ r) p t (ρ a) (ρ b)
  | .cast r op s d a => .cast (ρ r) op s d (ρ a)
  | .gep r b o => .gep (ρ r) (ρ b) o
  | .gepDyn r b i => .gepDyn (ρ r) (ρ b) (ρ i)
  | .load r t p => .load (ρ r) t (ρ p)
  | .store v t p => .store (ρ v) t (ρ p)
  | .call r t f as => .call (ρ r) t f (renA ρ as)
  | .callInd r t fp as => .callInd (ρ r) t (ρ fp) (renA ρ as)
  | .addressof r s => .addressof (ρ r) s
  | .alloca r n => .alloca (ρ r) (ρ n)
  | .memcpy d s n => .memcpy (ρ d) (ρ s) (ρ n)

def renT (ρ : String → String) : MTerm → MTerm
  | .ret v => .ret (ρ v.1, v.2)
  | .br l as => .br l (renA ρ as)
  | .condBr c t ta e ea => .condBr (ρ c) t (renA ρ ta) e (renA ρ ea)
  | .switch v t d cs => .switch (ρ v) t d cs
  | .unreachable => .unreachable

def renB (ρ : String → String) (b : MBlock) : MBlock :=
  { label := b.label, args := renA ρ b.args, ops := (b.ops.toList.map (renOp ρ)).toArray,
    term := renT ρ b.term }

/-- `ρ'` inverts `ρ` at the names that an operation reads or writes. -/
def gdOp (ρ ρ' : String → String) (o : MOp) : Bool :=
  (opReads o).all (gd ρ ρ') && (opWrites o).all (gd ρ ρ')

def gdB (ρ ρ' : String → String) (b : MBlock) : Bool :=
  b.args.all (fun a => gd ρ ρ' a.1) && b.ops.toList.all (gdOp ρ ρ') && (termReads b.term).all (gd ρ ρ')

variable {ρ ρ' : String → String}

theorem RR.set {ri ro : Regs} (h : RR ρ ρ' ri ro) {r : String} (hr : gd ρ ρ' r = true)
    (v : RuntimeValue) : RR ρ ρ' (ri.set (ρ r) v) (ro.set r v) := by
  intro s hs
  by_cases he : s = r
  · subst he; simp
  · have hne : ρ s ≠ ρ r := fun e => he (by
      have h1 : ρ' (ρ s) = s := by simpa [gd] using hs
      have h2 : ρ' (ρ r) = r := by simpa [gd] using hr
      rw [← h1, e, h2])
    rw [Regs.set_other _ _ hne, Regs.set_other _ _ he]; exact h s hs

/-- A write on the left to a name that is not the image of a good name. -/
theorem RR.set_left {ri ro : Regs} (h : RR ρ ρ' ri ro) {r : String} (hr : ρ (ρ' r) ≠ r)
    (v : RuntimeValue) : RR ρ ρ' (ri.set r v) ro := by
  intro s hs
  have hne : ρ s ≠ r := fun e => hr (by
    have h1 : ρ' (ρ s) = s := by simpa [gd] using hs
    rw [← e, h1])
  rw [Regs.set_other _ _ hne]; exact h s hs

theorem RR.int {ri ro : Regs} (h : RR ρ ρ' ri ro) {a : String} (ha : gd ρ ρ' a = true) (w : Nat) :
    ri.int (ρ a) w = ro.int a w := by
  simp only [Regs.int, h a ha]

theorem RR.mapM {ri ro : Regs} (h : RR ρ ρ' ri ro) :
    ∀ (as : List MArg), (∀ a ∈ as, gd ρ ρ' a.1 = true) →
      (renA ρ as).mapM (fun a => ri a.1) = as.mapM (fun a => ro a.1)
  | [], _ => rfl
  | a :: as, ha => by
    have ih := RR.mapM h as fun b hb => ha b (by simp [hb])
    simp only [renA, List.map_cons, List.mapM_cons] at ih ⊢
    rw [h a.1 (ha a (by simp)), ih]

theorem RR.bindInto {ri ro : Regs} (h : RR ρ ρ' ri ro) :
    ∀ (as : List MArg) (vs : List RuntimeValue), (∀ a ∈ as, gd ρ ρ' a.1 = true) →
      match bindInto ri (renA ρ as) vs, bindInto ro as vs with
      | some ri', some ro' => RR ρ ρ' ri' ro'
      | none, none => True
      | _, _ => False
  | [], [], _ => h
  | [], _ :: _, _ => trivial
  | _ :: _, [], _ => trivial
  | (s, t) :: ps, v :: vs, ha => by
    have ih := RR.bindInto h ps vs fun b hb => ha b (by simp [hb])
    have hs : gd ρ ρ' s = true := ha (s, t) (by simp)
    show match (PureVeir.Proof.bindInto ri (renA ρ ps) vs).map (fun r => r.set (ρ s) v),
      (PureVeir.Proof.bindInto ro ps vs).map (fun r => r.set s v) with
      | some ri', some ro' => RR ρ ρ' ri' ro'
      | none, none => True
      | _, _ => False
    revert ih
    cases PureVeir.Proof.bindInto ri (renA ρ ps) vs <;> cases PureVeir.Proof.bindInto ro ps vs <;>
      simp only [Option.map] <;> intro ih <;> first | exact ih.set hs v | exact ih | exact trivial

theorem RR.bindArgs :
    ∀ (as : List MArg) (vs : List RuntimeValue), (∀ a ∈ as, gd ρ ρ' a.1 = true) →
      match bindArgs (renA ρ as) vs, bindArgs as vs with
      | some ri', some ro' => RR ρ ρ' ri' ro'
      | none, none => True
      | _, _ => False
  | [], [], _ => fun _ _ => rfl
  | [], _ :: _, _ => trivial
  | _ :: _, [], _ => trivial
  | (s, t) :: ps, v :: vs, ha => by
    have ih := RR.bindArgs ps vs fun b hb => ha b (by simp [hb])
    have hs : gd ρ ρ' s = true := ha (s, t) (by simp)
    show match (PureVeir.Proof.bindArgs (renA ρ ps) vs).map (fun r => r.set (ρ s) v),
      (PureVeir.Proof.bindArgs ps vs).map (fun r => r.set s v) with
      | some ri', some ro' => RR ρ ρ' ri' ro'
      | none, none => True
      | _, _ => False
    revert ih
    cases PureVeir.Proof.bindArgs (renA ρ ps) vs <;> cases PureVeir.Proof.bindArgs ps vs <;>
      simp only [Option.map] <;> intro ih <;> first | exact ih.set hs v | exact ih | exact trivial

/-! ## Operations -/

/-- The states after an operation. -/
def RS (ρ ρ' : String → String) (a b : Regs × MemoryState) : Prop := RR ρ ρ' a.1 b.1 ∧ a.2 = b.2

theorem execOp_ren {c' c : CallOracle} (hc : ORef c' c) {ri ro : Regs} (h : RR ρ ρ' ri ro)
    (m : MemoryState) (o : MOp) (hg : gdOp ρ ρ' o = true) :
    RefR (RS ρ ρ') (execOp T c' (renOp ρ o) (ri, m)) (execOp T c o (ro, m)) := by
  simp only [gdOp, Bool.and_eq_true, List.all_eq_true] at hg
  obtain ⟨hr, hw⟩ := hg
  have fin : ∀ (r : String) (v : RuntimeValue) (m' : MemoryState), gd ρ ρ' r = true →
      RefR (RS ρ ρ') (Interp.ok (ri.set (ρ r) v, m') : Interp (Regs × MemoryState))
        (Interp.ok (ro.set r v, m')) := fun r v m' hg => ⟨h.set hg v, rfl⟩
  cases o with
  | const r ty v =>
    have hw : gd ρ ρ' r = true := by simpa [opWrites] using hw
    cases ty with
    | i w => exact fin _ _ _ hw
    | ptr => exact trivial
  | binop r op ty a b =>
    have hw : gd ρ ρ' r = true := by simpa [opWrites] using hw
    cases ty with
    | i w =>
      simp only [renOp, execOp, h.int (hr a (by simp [opReads])), h.int (hr b (by simp [opReads]))]
      split
      · split
        · exact fin _ _ _ hw
        · unfold binopFail; split <;> first | exact rfl | exact trivial
      · exact trivial
    | ptr => exact trivial
  | icmp r pred ty a b =>
    have hw : gd ρ ρ' r = true := by simpa [opWrites] using hw
    cases ty with
    | i w =>
      simp only [renOp, execOp, h.int (hr a (by simp [opReads])), h.int (hr b (by simp [opReads]))]
      split
      · exact fin _ _ _ hw
      · exact trivial
    | ptr => exact trivial
  | cast r op src dst a =>
    have hw : gd ρ ρ' r = true := by simpa [opWrites] using hw
    simp only [renOp, execOp, h a (hr a (by simp [opReads]))]
    split
    · split
      · exact fin _ _ _ hw
      · exact trivial
    · exact trivial
  | gep r b off =>
    have hw : gd ρ ρ' r = true := by simpa [opWrites] using hw
    simp only [renOp, execOp, h b (hr b (by simp [opReads]))]
    split
    · exact fin _ _ _ hw
    · exact trivial
  | gepDyn r b i =>
    have hw : gd ρ ρ' r = true := by simpa [opWrites] using hw
    simp only [renOp, execOp, h b (hr b (by simp [opReads])), h i (hr i (by simp [opReads]))]
    split
    · exact fin _ _ _ hw
    · exact fin _ _ _ hw
    · exact fin _ _ _ hw
    · exact trivial
  | load r ty p =>
    have hw : gd ρ ρ' r = true := by simpa [opWrites] using hw
    simp only [renOp, execOp, h p (hr p (by simp [opReads]))]
    split
    · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ fin _ _ _ hw
    · exact rfl
    · exact trivial
  | store v ty p =>
    simp only [renOp, execOp, h v (hr v (by simp [opReads])), h p (hr p (by simp [opReads]))]
    split
    · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ ⟨h, rfl⟩
    · exact rfl
    · exact trivial
  | call r ty f args =>
    have hw : gd ρ ρ' r = true := by simpa [opWrites] using hw
    simp only [renOp, execOp, h.mapM args fun a ha =>
      hr a.1 (by simp only [opReads]; exact List.mem_map_of_mem ha)]
    split
    · refine RefR.bind (hc _ _ _) fun a b hab => ?_
      subst hab
      split
      · exact fin _ _ _ hw
      · exact trivial
    · exact trivial
  | callInd r ty fp args =>
    have hw : gd ρ ρ' r = true := by simpa [opWrites] using hw
    simp only [renOp, execOp, h fp (hr fp (by simp [opReads])), h.mapM args fun a ha =>
      hr a.1 (by simp only [opReads]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha))]
    split
    · split
      · refine RefR.bind (hc _ _ _) fun a b hab => ?_
        subst hab
        split
        · exact fin _ _ _ hw
        · exact trivial
      · exact rfl
    · exact rfl
    · exact trivial
  | addressof r s =>
    have hw : gd ρ ρ' r = true := by simpa [opWrites] using hw
    simp only [renOp, execOp]
    split
    · exact fin _ _ _ hw
    · exact trivial
  | alloca r n =>
    have hw : gd ρ ρ' r = true := by simpa [opWrites] using hw
    simp only [renOp, execOp, h n (hr n (by simp [opReads]))]
    split
    · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ fin _ _ _ hw
    · split
      · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ fin _ _ _ hw
      · exact rfl
    · exact trivial
  | memcpy d s n =>
    simp only [renOp, execOp, h d (hr d (by simp [opReads])), h s (hr s (by simp [opReads])),
      h n (hr n (by simp [opReads]))]
    split
    · split
      · exact ⟨h, rfl⟩
      · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ ⟨h, rfl⟩
    · split
      · exact ⟨h, rfl⟩
      · split
        · exact RefR.bind (RefR.refl _) fun a b hab => hab ▸ ⟨h, rfl⟩
        · exact rfl
    · exact rfl
    · exact trivial

theorem execOps_ren {c' c : CallOracle} (hc : ORef c' c) :
    ∀ (os : List MOp) {ri ro : Regs} (m : MemoryState), RR ρ ρ' ri ro →
      os.all (gdOp ρ ρ') = true →
      RefR (RS ρ ρ') (execOps T c' (os.map (renOp ρ)) (ri, m)) (execOps T c os (ro, m))
  | [], _, _, _, h, _ => ⟨h, rfl⟩
  | o :: os, ri, ro, m, h, hg => by
    simp only [List.all_cons, Bool.and_eq_true] at hg
    rw [List.map_cons, execOps_cons, execOps_cons]
    refine RefR.bind (execOp_ren hc h m o hg.1) fun a b ⟨hab, hm⟩ => ?_
    obtain ⟨ri', m'⟩ := a
    obtain ⟨ro', m''⟩ := b
    simp only at hm hab
    subst hm
    exact execOps_ren hc os m' hab hg.2

/-! ## Terminators and jumps -/

/-- The exits of a renamed terminator: the same value, or the same label with renamed arguments. -/
def RE (ρ : String → String) : RuntimeValue ⊕ (String × List MArg) →
    RuntimeValue ⊕ (String × List MArg) → Prop
  | .inl v, .inl v' => v = v'
  | .inr (l, as), .inr (l', as') => l = l' ∧ as = renA ρ as'
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

theorem termExit_ren {ri ro : Regs} (h : RR ρ ρ' ri ro) (t : MTerm)
    (hg : (termReads t).all (gd ρ ρ') = true) :
    RefR (RE ρ) (termExit ri (renT ρ t)) (termExit ro t) := by
  simp only [List.all_eq_true] at hg
  cases t with
  | ret v =>
    obtain ⟨v, t⟩ := v
    simp only [renT, termExit, h v (hg v (by simp [termReads]))]
    split
    · exact rfl
    · exact trivial
  | br l as => exact ⟨rfl, rfl⟩
  | condBr c t ta e ea =>
    simp only [renT, termExit, h c (hg c (by simp [termReads]))]
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact rfl
    · exact trivial
  | switch v ty d cs =>
    cases ty with
    | i w =>
      simp only [renT, termExit, h.int (hg v (by simp [termReads]))]
      split
      · exact ⟨rfl, rfl⟩
      · exact rfl
      · exact trivial
    | ptr => exact trivial
  | unreachable => exact rfl

/-- The jump to the block `l` with the arguments `as`, with at most `f` blocks. -/
def jmp (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) (f : Nat) (l : String)
    (as : List MArg) (regs : Regs) (m : MemoryState) : Interp (RuntimeValue × MemoryState) :=
  match blockOf bs l, as.mapM (fun a => regs a.1) with
  | some b, some vs =>
    match bindInto regs b.args vs with
    | some regs' => runFrom T call bs f b.ops.toList b.term regs' m
    | none => .fail none
  | _, _ => .fail none

theorem runFrom_jmp (call : CallOracle) (bs : List MBlock) (f : Nat) (ops : List MOp) (term : MTerm)
    (regs : Regs) (m : MemoryState) :
    runFrom T call bs (f + 1) ops term regs m = (execOps T call ops (regs, m) >>= fun s =>
      termExit s.1 term >>= fun e => match e with
        | .inl rv => .ok (rv, s.2)
        | .inr (l, as) => jmp T call bs f l as s.1 s.2) := by
  rw [runFrom_succ]
  rfl

theorem jmp_zero (call : CallOracle) (bs : List MBlock) (l : String) (as : List MArg) (regs : Regs)
    (m : MemoryState) : jmp T call bs 0 l as regs m = .fail none := by
  unfold jmp
  split
  · split
    · rfl
    · rfl
  · rfl

/-- More fuel does not change a defined jump. -/
theorem jmp_fuel (call : CallOracle) (bs : List MBlock) (f : Nat) (l : String) (as : List MArg)
    (regs : Regs) (m : MemoryState) : jmp T call bs f l as regs m = .fail none ∨
      jmp T call bs f l as regs m = jmp T call bs (f + 1) l as regs m := by
  unfold jmp
  split
  · split
    · exact runFrom_fuel T call bs f 1 _ _ _ _
    · exact .inl rfl
  · exact .inl rfl

/-- Jumps with `f` blocks refine, for the labels in `P`. -/
def JR (T : MTy → TypeAttr) (ρ ρ' : String → String) (P : String → Prop) (c' c : CallOracle)
    (L R : List MBlock) (f : Nat) : Prop :=
  ∀ l, P l → ∀ (as : List MArg), (∀ a ∈ as, gd ρ ρ' a.1 = true) → ∀ (ri ro : Regs) (m : MemoryState),
    RR ρ ρ' ri ro → RefR Eq (jmp T c' L f l (renA ρ as) ri m) (jmp T c R f l as ro m)

/-- A segment refines when the jumps with one block less do. -/
theorem runFrom_ren {c' c : CallOracle} (hc : ORef c' c) {P : String → Prop} {L R : List MBlock}
    {f : Nat} (hJ : JR T ρ ρ' P c' c L R f) (ops : List MOp) (term : MTerm)
    (ho : ops.all (gdOp ρ ρ') = true) (ht : (termReads term).all (gd ρ ρ') = true)
    (hP : ∀ l ∈ termTargets term, P l) {ri ro : Regs} (h : RR ρ ρ' ri ro) (m : MemoryState) :
    RefR Eq (runFrom T c' L (f + 1) (ops.map (renOp ρ)) (renT ρ term) ri m)
      (runFrom T c R (f + 1) ops term ro m) := by
  rw [runFrom_jmp, runFrom_jmp]
  refine RefR.bind (execOps_ren hc ops m h ho) fun a b ⟨hab, hm⟩ => ?_
  obtain ⟨ri', m'⟩ := a
  obtain ⟨ro', m''⟩ := b
  simp only at hm hab
  subst hm
  refine RefR.bind ((termExit_ren hab term ht).and_ok
    (P := fun e => ∀ l as, e = .inr (l, as) → P l ∧ ∀ a ∈ as, gd ρ ρ' a.1 = true)
    fun e he l as hle => ?_) fun e e' ⟨hee, hin⟩ => ?_
  · subst hle
    have h1 := termExit_inr he
    exact ⟨hP l h1.1, fun a ha => List.all_eq_true.1 ht _ (h1.2 a ha)⟩
  · cases e with
    | inl v =>
      cases e' with
      | inl v' => cases hee; exact rfl
      | inr x => exact hee.elim
    | inr x =>
      obtain ⟨l, as⟩ := x
      cases e' with
      | inl v' => exact hee.elim
      | inr x' =>
        obtain ⟨l', as'⟩ := x'
        obtain ⟨rfl, rfl⟩ := hee
        obtain ⟨h1, h2⟩ := hin _ _ rfl
        exact hJ _ h1 as' h2 _ _ _ hab

/-- A jump to a renamed block refines when the jumps with one block less do. -/
theorem jmp_ren {c' c : CallOracle} (hc : ORef c' c) {P : String → Prop} {L R : List MBlock}
    {f : Nat} (hJ : JR T ρ ρ' P c' c L R f) {l : String} {b : MBlock} (hb : blockOf R l = some b)
    (hb' : blockOf L l = some (renB ρ b)) (hg : gdB ρ ρ' b = true)
    (hP : ∀ l ∈ termTargets b.term, P l) (as : List MArg) (ha : ∀ a ∈ as, gd ρ ρ' a.1 = true)
    {ri ro : Regs} (h : RR ρ ρ' ri ro) (m : MemoryState) :
    RefR Eq (jmp T c' L (f + 1) l (renA ρ as) ri m) (jmp T c R (f + 1) l as ro m) := by
  simp only [gdB, Bool.and_eq_true] at hg
  obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hg
  unfold jmp
  rw [hb, hb', h.mapM as ha]
  cases as.mapM (fun a => ro a.1) with
  | none => exact trivial
  | some vs =>
    have hbi := h.bindInto b.args vs (List.all_eq_true.1 hg1)
    simp only [renB]
    revert hbi
    cases bindInto ri (renA ρ b.args) vs with
    | none => intro _; exact trivial
    | some ri' =>
      cases bindInto ro b.args vs with
      | none => intro hbi; exact hbi.elim
      | some ro' => intro hbi; exact runFrom_ren hc hJ _ _ hg2 hg3 hP hbi m

/-! ## One function under two oracles -/

theorem gd_id (s : String) : gd id id s = true := by simp [gd]

theorem renA_id (as : List MArg) : renA id as = as := by simp [renA]

theorem renOp_id (o : MOp) : renOp id o = o := by
  cases o <;> simp [renOp, renA_id]

theorem renT_id (t : MTerm) : renT id t = t := by
  cases t <;> simp [renT, renA_id]

theorem renB_id (b : MBlock) : renB id b = b := by
  have h : renOp id = id := funext renOp_id
  simp [renB, renA_id, renT_id, h]

theorem gdOp_id (o : MOp) : gdOp id id o = true := by
  simp only [gdOp, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun s _ => gd_id s, ?_⟩
  cases opWrites o <;> simp [gd_id]

theorem gdB_id (b : MBlock) : gdB id id b = true := by
  simp only [gdB, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨fun a _ => gd_id _, fun o _ => gdOp_id o⟩, fun s _ => gd_id s⟩

theorem jr_id {c' c : CallOracle} (hc : ORef c' c) (bs : List MBlock) :
    ∀ f, JR T id id (fun _ => True) c' c bs bs f
  | 0 => fun l _ as _ ri ro m _ => by rw [jmp_zero]; exact trivial
  | f + 1 => fun l _ as ha ri ro m h => by
    cases hb : blockOf bs l with
    | none => unfold jmp; rw [hb]; exact trivial
    | some b =>
      exact jmp_ren hc (jr_id hc bs f) hb (by rw [renB_id]; exact hb) (gdB_id b)
        (fun _ _ => trivial) as ha h m

/-- **A run refines the run of the same function under an oracle that its oracle refines.** -/
theorem runFuncCFG_oref {c' c : CallOracle} (hc : ORef c' c) (fuel : Nat) (fn : MFunc)
    (args : Array RuntimeValue) (m : MemoryState) :
    RefR Eq (runFuncCFG T c' fuel fn args m) (runFuncCFG T c fuel fn args m) := by
  unfold runFuncCFG
  split
  · rename_i b rest _
    split
    · rename_i regs _
      cases fuel with
      | zero => exact trivial
      | succ f =>
        refine RefR.bind (R := Eq) ?_ fun a b hab => by subst hab; exact RefR.refl _
        have h := runFrom_ren hc (jr_id (T := T) hc fn.blocks f) b.ops.toList b.term
          (List.all_eq_true.2 fun o _ => gdOp_id o) (List.all_eq_true.2 fun s _ => gd_id s)
          (fun _ _ => trivial) (ri := regs) (ro := regs) (fun _ _ => rfl)
          { m with depth := m.depth + 1 }
        have hi : renOp id = id := funext renOp_id
        rwa [hi, List.map_id, renT_id] at h
    · exact trivial
  · exact trivial

end PureVeir.Proof.Ren
