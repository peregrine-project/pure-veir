module

public import PureVeir.Proof.Gate.Extern
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The program after the reset/reuse pass

`ProgOK Es Ds root Bs`: the class of programs. `Es`: the functions that the emitter supplies (`Extern.lean`); the route
without arrays has `Es = []`, the route with arrays the array functions. For a program of the class:

* `ProgOK.p1_src`, `ProgOK.p1_rt`, `ProgOK.p1_ex`: the declarations after the reset/reuse pass, those of the source, those
  of the functions of reset and reuse, and those of `Es`;
* `ProgOK.env`: the hypothesis `RrEnv` of the theorem on one declaration;
* `ProgOK.reach1`: borrow inference reaches every declaration.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skArity semName)
open PureVeir.Proof.RcRlink (Kd shSk shNm)

/-- The body of a declaration with code. -/
def bodyD (d : Decl .impure) : Code .impure :=
  match d.value with
  | .code b => b
  | .extern _ => .return ⟨.anonymous⟩

/-- The names in the closures of the program. -/
def cloN (Ds : List (Decl .impure)) : List Name := Ds.flatMap fun d => RCB.papNames (bodyD d)

/-- The number of calls of the program after the reset/reuse pass. -/
def callsRr (Ds : List (Decl .impure)) (rrd : RCB.RMode) : Nat :=
  (Ds.map fun d => (RCB.callees (rrB (progC Ds) rrd d (bodyD d))).length).sum

/-- **The class of programs.** `Ds`: the declarations that `root` reaches; `Bs`: the builtins that they call; `Es`: the
    functions that the emitter supplies. -/
structure ProgOK (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (Bs : List Name) (rrd : RCB.RMode) : Prop where
  /-- Each declaration is typed code of the fragment. -/
  decl : ∀ d ∈ Ds, DeclOK (pS Es Ds) (cloN Ds) Bs d (bodyD d)
  /-- The alternatives of a `cases` have distinct tags. -/
  dist : ∀ d ∈ Ds, distC (bodyD d) = true
  /-- The names are distinct. -/
  nd : (Ds.map (·.name)).Nodup
  prim : ∀ f ∈ Bs, f ∈ natPrimsC
  /-- The main function is declared, without parameters. -/
  root_in : ∃ d ∈ Ds, d.name = root ∧ d.params.size = 0
  /-- Every declaration is reached from `root`. -/
  conn : ∀ M : Name → Prop, M root → (∀ d ∈ Ds, M d.name → ∀ g ∈ RCB.callees (bodyD d), M g) → ∀ d ∈ Ds, M d.name
  /-- No symbol of the program begins with `_rcb_re`. -/
  rt : ∀ d ∈ Ds, rtSym (sy d.name) = false
  /-- The program has at most `maxNames` calls after the pass, with the functions of reset and reuse. -/
  calls : 1 + (RCB.rrProg (pX Es Ds) [root] false rrd).2.length + callsRr Ds rrd ≤ maxNames
  /-- The functions of `Es` have flags, and names of their own. -/
  ex : ExOK Es
  exD : ∀ d ∈ Ds, ∀ e ∈ Es, d.name ≠ e.name
  exB : ∀ f ∈ Bs, ∀ e ∈ Es, f ≠ e.name
  /-- A closure is made of a declaration of the program. -/
  clo : ∀ f ∈ cloN Ds, f ∈ Ds.map (·.name)

variable {Es : List MemCall} {Ds : List (Decl .impure)} {root : Name} {Bs : List Name} {rrd : RCB.RMode}

/-! ## The source program -/

theorem progC_mem (hn : (Ds.map (·.name)).Nodup) {d : Decl .impure} (hd : d ∈ Ds) :
    (progC Ds).decl? d.name = some d := by
  show Ds.find? (fun x => x.name == d.name) = some d
  induction Ds with
  | nil => cases hd
  | cons a ds ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    rcases List.mem_cons.1 hd with rfl | hd
    · simp
    · have hne : (a.name == d.name) = false := by
        refine beq_eq_false_iff_ne.2 fun e => hn.1 ?_
        rw [e]; exact List.mem_map.2 ⟨d, hd, rfl⟩
      rw [hne]; exact ih hn.2 hd

theorem progC_some {f : Name} {d : Decl .impure} (h : (progC Ds).decl? f = some d) : d ∈ Ds ∧ d.name = f :=
  IProg.ofDecls_decl (ds := Ds) h

theorem pX_decl (f : Name) : (pX Es Ds).decl? f = match (progC Ds).decl? f with
    | some d => some d
    | none => (Es.find? (·.name == f)).map exDecl := rfl

theorem pX_mem (hn : (Ds.map (·.name)).Nodup) {d : Decl .impure} (hd : d ∈ Ds) : (pX Es Ds).decl? d.name = some d := by
  rw [pX_decl, progC_mem hn hd]

/-- The declarations that the passes get: those of the source, and those of `Es`. -/
theorem pX_some {f : Name} {d : Decl .impure} (h : (pX Es Ds).decl? f = some d) :
    (d ∈ Ds ∧ d.name = f) ∨ ∃ e ∈ Es, e.name = f ∧ d = exDecl e := by
  rw [pX_decl] at h
  split at h
  · rename_i h1; cases h; exact .inl (progC_some h1)
  · obtain ⟨e, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨e, List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1, rfl⟩

theorem pX_none {f : Name} (h1 : (progC Ds).decl? f = none) (h2 : ∀ e ∈ Es, f ≠ e.name) : (pX Es Ds).decl? f = none := by
  rw [pX_decl, h1]
  dsimp only
  rw [List.find?_eq_none.2 fun e he => by simpa using (h2 e he).symm]; rfl

/-- A name that is not declared for the passes is not declared in the source, and not one of `Es`. -/
theorem pX_none_inv {f : Name} (h : (pX Es Ds).decl? f = none) :
    (progC Ds).decl? f = none ∧ ∀ e ∈ Es, f ≠ e.name := by
  rw [pX_decl] at h
  split at h
  · cases h
  · rename_i h1
    refine ⟨h1, fun e he h2 => ?_⟩
    rw [Option.map_eq_none_iff, List.find?_eq_none] at h
    exact h e he (by simp [h2])

theorem DeclOK.body {P : IProg} {Cs : List Name} {d : Decl .impure} {b : Code .impure} (h : DeclOK P Cs Bs d b) :
    bodyD d = b := by unfold bodyD; rw [h.val]

theorem ProgOK.val (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) : d.value = .code (bodyD d) :=
  (h.decl d hd).val

theorem ProgOK.exRt (h : ProgOK Es Ds root Bs rrd) {f : Name} (hf : RtName f) : ∀ e ∈ Es, f ≠ e.name := fun e he h1 => by
  have := rtSym_rt hf
  rw [h1, h.ex.rt e he] at this; cases this

theorem ProgOK.noRtC (h : ProgOK Es Ds root Bs rrd) {f : Name} (hf : RtName f) : (progC Ds).decl? f = none := by
  cases hd : (progC Ds).decl? f with
  | none => rfl
  | some d =>
    obtain ⟨h1, rfl⟩ := progC_some hd
    have := rtSym_rt hf
    rw [h.rt d h1] at this; cases this

theorem ProgOK.noRt (h : ProgOK Es Ds root Bs rrd) {f : Name} (hf : RtName f) : (pX Es Ds).decl? f = none :=
  pX_none (h.noRtC hf) (h.exRt hf)

theorem ProgOK.bsRt (h : ProgOK Es Ds root Bs rrd) {f : Name} (hf : f ∈ Bs) : ¬ RtName f := fun hr => by
  have := rtSym_rt hr
  rw [prim_rt (h.prim f hf)] at this; cases this

theorem ProgOK.src_ne (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) {f : Name} (hf : RtName f) :
    d.name ≠ f := fun e => by
  have h2 := h.noRt hf
  rw [← e, pX_mem h.nd hd] at h2; cases h2

theorem ProgOK.bodyOf (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    RCB.bodyOf (pX Es Ds) d.name = some (d, bodyD d) := by
  unfold RCB.bodyOf; rw [pX_mem h.nd hd]; dsimp only; rw [h.val hd]

theorem bodyOf_decl {P : IProg} {f : Name} {d : Decl .impure} {b : Code .impure} (h : RCB.bodyOf P f = some (d, b)) :
    P.decl? f = some d ∧ d.value = .code b := by
  unfold RCB.bodyOf at h
  split at h
  · rename_i d' hd
    split at h
    · rename_i b' hb; cases h; exact ⟨hd, hb⟩
    · cases h
  · cases h

theorem sum_map_le {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := sum_map_le (f := f) (g := g) (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons]; omega

/-- The passes reach every declaration of the source. -/
theorem ProgOK.reach0 (h : ProgOK Es Ds root Bs rrd) : ∀ d ∈ Ds, d.name ∈ RCB.reach (pX Es Ds) [root] := by
  have hU : ∀ f, RCB.bodyOf (pX Es Ds) f ≠ none → f ∈ Ds.map (·.name) := fun f hf => by
    obtain ⟨⟨d, b⟩, hb⟩ := Option.ne_none_iff_exists'.1 hf
    obtain ⟨h0, hv⟩ := bodyOf_decl hb
    rcases pX_some h0 with ⟨h1, h2⟩ | ⟨e, -, -, rfl⟩
    · exact List.mem_map.2 ⟨d, h1, h2⟩
    · cases hv
  have hs : ((Ds.map (·.name)).map (callsN (pX Es Ds))).sum ≤ callsRr Ds rrd := by
    rw [List.map_map]
    refine sum_map_le fun d hd => ?_
    show callsN (pX Es Ds) d.name ≤ _
    unfold callsN
    rw [h.bodyOf hd]
    exact (rr_rrCode _ _ (bodyD d)).length
  obtain ⟨h1, h2⟩ := reach_spec (roots := [root]) hU (by have := h.calls; rw [List.length_singleton]; omega)
  refine h.conn (fun f => (∃ d ∈ Ds, d.name = f) → f ∈ RCB.reach (pX Es Ds) [root]) ?_ ?_ |> fun k d hd => k d hd ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact h1 _ (List.mem_singleton.2 rfl) (by rw [h.bodyOf hd]; simp)
  · rintro d hd hM g hg ⟨d', hd', rfl⟩
    exact h2.closed _ (hM ⟨d, hd, rfl⟩) d _ (h.bodyOf hd) _ hg (by rw [h.bodyOf hd']; simp)

/-! ## The program after the reset/reuse pass -/

/-- The program after the reset/reuse pass. -/
abbrev p1 (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (rrd : RCB.RMode) : IProg :=
  (RCB.rrProg (pX Es Ds) [root] false rrd).1
/-- The same program for the typing rules. -/
abbrev s1 (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (rrd : RCB.RMode) : IProg := stP (p1 Es Ds root rrd)
/-- Its shapes. -/
abbrev shs (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (rrd : RCB.RMode) : List (Nat × Option Nat) :=
  (RCB.rrProg (pX Es Ds) [root] false rrd).2
/-- The roots of borrow inference. -/
abbrev rts (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (rrd : RCB.RMode) : List Name :=
  [root] ++ (shs Es Ds root rrd).map shNm

/-- The declaration of a shape. -/
def shD (rrd : Bool) : Nat × Option Nat → Decl .impure
  | (n, none) => RCB.rrDecl (RCB.resetName n) 1
  | (n, some t) => if rrd then RCB.ctorDeclRR (RCB.reuseName t n) (RCB.reuseCI t n) n
      else RCB.rrDecl (RCB.reuseName t n) (n + 1)

theorem shD_name (q : Nat × Option Nat) : (shD rrd q).name = shNm q := by
  obtain ⟨n, _ | t⟩ := q
  · rfl
  · obtain ⟨rrd, jp⟩ := rrd; cases rrd <;> rfl

theorem shNm_inj {q q' : Nat × Option Nat} (h : shNm q = shNm q') : q = q' := by
  obtain ⟨n, _ | t⟩ := q <;> obtain ⟨n', _ | t'⟩ := q' <;> simp only [shNm, RCB.resetName, RCB.reuseName] at h
  · cases h; rfl
  · cases h
  · cases h
  · cases h; rfl

theorem shNm_rt (q : Nat × Option Nat) : RtName (shNm q) := by
  obtain ⟨n, _ | t⟩ := q
  · exact .inl ⟨n, rfl⟩
  · exact .inr (.inl ⟨t, n, rfl⟩)

theorem shSk_name (q : Nat × Option Nat) : skName (shSk rrd q) = shNm q := by
  obtain ⟨n, _ | t⟩ := q
  · rfl
  · obtain ⟨rrd, jp⟩ := rrd; cases rrd <;> rfl

/-- The declarations of the source after the pass. -/
def trRr (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (rrd : RCB.RMode) (f : Name) : Option (Decl .impure) :=
  ((pX Es Ds).decl? f).map fun d => if (RCB.reach (pX Es Ds) [root]).contains f then
    (match d.value with
      | .code b => rrDc (pS Es Ds) rrd d b
      | .extern _ => d) else d

theorem p1_decl (f : Name) : (p1 Es Ds root rrd).decl? f = match trRr Es Ds root rrd f with
    | some d => some d
    | none => ((shs Es Ds root rrd).map (shD rrd)).find? (·.name == f) := by
  have : (shs Es Ds root rrd).map (shD rrd) = (shs Es Ds root rrd).map fun
      | (n, none) => RCB.rrDecl (RCB.resetName n) 1
      | (n, some t) => if rrd then RCB.ctorDeclRR (RCB.reuseName t n) (RCB.reuseCI t n) n
          else RCB.rrDecl (RCB.reuseName t n) (n + 1) := by
    congr 1
  rw [this]
  unfold p1 shs RCB.rrProg trRr
  simp only [Bool.false_or, Bool.false_eq_true, ite_false]
  rfl

theorem trRr_mem (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    trRr Es Ds root rrd d.name = some (rrDc (pS Es Ds) rrd d (bodyD d)) := by
  unfold trRr
  rw [pX_mem h.nd hd, Option.map_some, if_pos (List.contains_iff_mem.2 (h.reach0 d hd)), h.val hd]

theorem trRr_none {f : Name} (h : (pX Es Ds).decl? f = none) : trRr Es Ds root rrd f = none := by
  unfold trRr; rw [h]; rfl

theorem ProgOK.pX_ex (h : ProgOK Es Ds root Bs rrd) {e : MemCall} (he : e ∈ Es) :
    (pX Es Ds).decl? e.name = some (exDecl e) := by
  cases hd : (pX Es Ds).decl? e.name with
  | none => exact absurd rfl ((pX_none_inv hd).2 e he)
  | some d =>
    rcases pX_some hd with ⟨h1, h2⟩ | ⟨e', h1, h2, rfl⟩
    · exact absurd h2 (h.exD d h1 e he)
    · have hn := h.ex.nd
      have : ∀ {l : List MemCall}, (l.map (·.name)).Nodup → e' ∈ l → e ∈ l → e' = e := by
        intro l
        induction l with
        | nil => intro _ h; cases h
        | cons a l ih =>
          intro hn h3 h4
          rw [List.map_cons, List.nodup_cons] at hn
          rcases List.mem_cons.1 h3 with h5 | h5 <;> rcases List.mem_cons.1 h4 with h6 | h6
          · rw [h5, h6]
          · exact absurd (List.mem_map.2 ⟨e, h6, by rw [← h5, h2]⟩) hn.1
          · exact absurd (List.mem_map.2 ⟨e', h5, by rw [← h6, h2]⟩) hn.1
          · exact ih hn.2 h5 h6
      rw [this hn h1 he]

/-- **A declaration of the source after the pass.** -/
theorem ProgOK.p1_src (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    (p1 Es Ds root rrd).decl? d.name = some (rrDc (pS Es Ds) rrd d (bodyD d)) := by
  rw [p1_decl, trRr_mem h hd]

theorem ProgOK.s1_src (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    (s1 Es Ds root rrd).decl? d.name = some (rrDc (pS Es Ds) rrd d (bodyD d)) := stP_code (h.p1_src hd) rfl

/-- **A function of `Es` after the pass.** -/
theorem ProgOK.p1_ex (h : ProgOK Es Ds root Bs rrd) {e : MemCall} (he : e ∈ Es) :
    (p1 Es Ds root rrd).decl? e.name = some (exDecl e) := by
  have : trRr Es Ds root rrd e.name = some (exDecl e) := by
    unfold trRr
    rw [h.pX_ex he, Option.map_some]
    split <;> rfl
  rw [p1_decl, this]

theorem find_shD {l : List (Nat × Option Nat)} {q : Nat × Option Nat} (hq : q ∈ l) :
    (l.map (shD rrd)).find? (·.name == shNm q) = some (shD rrd q) := by
  cases hf : (l.map (shD rrd)).find? (·.name == shNm q) with
  | none =>
    have := List.find?_eq_none.1 hf _ (List.mem_map.2 ⟨q, hq, rfl⟩)
    simp [shD_name] at this
  | some d =>
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
    have := List.find?_some hf
    rw [beq_iff_eq, shD_name] at this
    rw [shNm_inj this]

/-- **The declaration of a function of reset or reuse.** -/
theorem ProgOK.p1_rt (h : ProgOK Es Ds root Bs rrd) {q : Nat × Option Nat} (hq : q ∈ shs Es Ds root rrd) :
    (p1 Es Ds root rrd).decl? (shNm q) = some (shD rrd q) := by
  rw [p1_decl, trRr_none (h.noRt (shNm_rt q))]
  exact find_shD hq

/-- The declarations of the program after the pass. -/
theorem ProgOK.p1_some (h : ProgOK Es Ds root Bs rrd) {f : Name} {d1 : Decl .impure}
    (hd : (p1 Es Ds root rrd).decl? f = some d1) :
    (∃ d ∈ Ds, d.name = f ∧ d1 = rrDc (pS Es Ds) rrd d (bodyD d)) ∨
      (∃ q ∈ shs Es Ds root rrd, f = shNm q ∧ d1 = shD rrd q) ∨ ∃ e ∈ Es, e.name = f ∧ d1 = exDecl e := by
  cases h0 : (pX Es Ds).decl? f with
  | some d =>
    rcases pX_some h0 with ⟨h1, rfl⟩ | ⟨e, he, rfl, -⟩
    · rw [h.p1_src h1] at hd; cases hd
      exact .inl ⟨d, h1, rfl, rfl⟩
    · rw [h.p1_ex he] at hd; cases hd
      exact .inr (.inr ⟨e, he, rfl, rfl⟩)
  | none =>
    rw [p1_decl, trRr_none h0] at hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hd)
    have := List.find?_some hd
    rw [beq_iff_eq, shD_name] at this
    exact .inr (.inl ⟨q, hq, this.symm, rfl⟩)

/-- The declarations with code after the pass. -/
theorem ProgOK.p1_body (h : ProgOK Es Ds root Bs rrd) {f : Name} (hb : RCB.bodyOf (p1 Es Ds root rrd) f ≠ none) :
    (∃ d ∈ Ds, d.name = f) ∨ ∃ q ∈ shs Es Ds root rrd, shNm q = f := by
  obtain ⟨⟨d1, b⟩, hb⟩ := Option.ne_none_iff_exists'.1 hb
  obtain ⟨h0, hv⟩ := bodyOf_decl hb
  rcases h.p1_some h0 with ⟨d, h1, h2, -⟩ | ⟨q, hq, h2, -⟩ | ⟨e, -, -, rfl⟩
  · exact .inl ⟨d, h1, h2⟩
  · exact .inr ⟨q, hq, h2.symm⟩
  · cases hv

/-- The code of the declaration of a shape has no calls. -/
theorem shD_lin (q : Nat × Option Nat) : ∃ b, (shD rrd q).value = .code b ∧ Lin b := by
  obtain ⟨n, _ | t⟩ := q
  · exact ⟨_, rfl, .ret _⟩
  · obtain ⟨rrd, jp⟩ := rrd; cases rrd
    · exact ⟨_, rfl, .ret _⟩
    · exact ⟨_, rfl, .let _ _ rfl (.ret _)⟩

theorem ProgOK.s1_rt (h : ProgOK Es Ds root Bs rrd) {q : Nat × Option Nat} (hq : q ∈ shs Es Ds root rrd) :
    (s1 Es Ds root rrd).decl? (shNm q) = some (shD rrd q) := by
  obtain ⟨b, hb, -⟩ := shD_lin (rrd := rrd) q
  exact stP_code (h.p1_rt hq) hb

theorem ProgOK.s1_ex (h : ProgOK Es Ds root Bs rrd) {e : MemCall} (he : e ∈ Es) :
    (s1 Es Ds root rrd).decl? e.name = some (stD (exDecl e)) := stP_some (h.p1_ex he)

/-- The declarations for the typing rules. -/
theorem ProgOK.s1_some (h : ProgOK Es Ds root Bs rrd) {f : Name} {d1 : Decl .impure}
    (hd : (s1 Es Ds root rrd).decl? f = some d1) :
    (∃ d ∈ Ds, d.name = f ∧ d1 = rrDc (pS Es Ds) rrd d (bodyD d)) ∨
      (∃ q ∈ shs Es Ds root rrd, f = shNm q ∧ d1 = shD rrd q) ∨ ∃ e ∈ Es, e.name = f ∧ d1 = stD (exDecl e) := by
  obtain ⟨d0, h0, rfl⟩ := stP_inv hd
  rcases h.p1_some h0 with ⟨d, h1, h2, rfl⟩ | ⟨q, hq, h2, rfl⟩ | ⟨e, he, h2, rfl⟩
  · exact .inl ⟨d, h1, h2, stD_code rfl⟩
  · obtain ⟨b, hb, -⟩ := shD_lin (rrd := rrd) q
    exact .inr (.inl ⟨q, hq, h2, stD_code hb⟩)
  · exact .inr (.inr ⟨e, he, h2, rfl⟩)

/-- The source declarations for the typing rules. -/
theorem ProgOK.pS_some (h : ProgOK Es Ds root Bs rrd) {f : Name} {d : Decl .impure}
    (hd : (pS Es Ds).decl? f = some d) : (d ∈ Ds ∧ d.name = f) ∨ ∃ e ∈ Es, e.name = f ∧ d = stD (exDecl e) := by
  obtain ⟨d0, h0, rfl⟩ := stP_inv hd
  rcases pX_some h0 with ⟨h1, h2⟩ | ⟨e, he, h2, rfl⟩
  · rw [stD_code (h.val h1)]; exact .inl ⟨h1, h2⟩
  · exact .inr ⟨e, he, h2, rfl⟩

/-- The number of parameters of a shape. -/
def shAr : Nat × Option Nat → Nat
  | (_, none) => 1
  | (n, some _) => n + 1

theorem shD_sig {P : IProg} {f : Name} {q : Nat × Option Nat} (h : P.decl? f = some (shD rrd q)) :
    SigT P f (shD rrd q) (List.replicate (shAr q) .obj) .obj := by
  obtain ⟨n, _ | t⟩ := q
  · exact sigT_rrDecl h
  · obtain ⟨rrd, jp⟩ := rrd; cases rrd
    · exact sigT_rrDecl h
    · exact sigT_ctorDeclRR h

theorem sigT_objs {P : IProg} {f : Name} {d : Decl .impure} {ps : List RTy} {rt : RTy} (h : SigT P f d ps rt)
    (hp : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) : ∀ t ∈ ps, t = .obj := by
  have := mapM_objs hp
  rw [h.2.2.1] at this
  cases this
  exact fun t ht => List.eq_of_mem_replicate ht

theorem shD_par (q : Nat × Option Nat) : ∀ p ∈ (shD rrd q).params.toList, rtyOf p.type = .ok .obj := by
  have h1 : ∀ f k, ∀ p ∈ (RCB.rrDecl f k).params.toList, rtyOf p.type = .ok .obj := fun f k p hp => by
    simp only [RCB.rrDecl, Array.toList_map, List.mem_map] at hp
    obtain ⟨_, -, rfl⟩ := hp; rfl
  have h2 : ∀ f ci k, ∀ p ∈ (RCB.ctorDeclRR f ci k).params.toList, rtyOf p.type = .ok .obj := fun f ci k p hp => by
    simp only [RCB.ctorDeclRR, List.toList_toArray, List.mem_map] at hp
    obtain ⟨_, -, rfl⟩ := hp; rfl
  obtain ⟨n, _ | t⟩ := q
  · exact h1 _ _
  · obtain ⟨rrd, jp⟩ := rrd; cases rrd
    · exact h1 _ _
    · exact h2 _ _ _

theorem stEx_par (e : MemCall) : ∀ p ∈ (stD (exDecl e)).params.toList, rtyOf p.type = .ok .obj := by
  rw [stD_params]; exact exDecl_par e

/-- The signature that borrow inference gives. -/
abbrev sg (Es : List MemCall) (Ds : List (Decl .impure)) (root : Name) (rrd : RCB.RMode) : RCB.Sig :=
  inferX Es (p1 Es Ds root rrd) (rts Es Ds root rrd) true

theorem ProgOK.rets (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    RetOwned (s1 Es Ds root rrd) (sg Es Ds root rrd) d.name :=
  retOwned_st (infer_retsX (h.exD d hd)) (h.p1_src hd) rfl

/-- **The program after the reset/reuse pass satisfies the hypothesis of the theorem on one declaration.** -/
theorem ProgOK.env (h : ProgOK Es Ds root Bs rrd) :
    RrEnv (pS Es Ds) (s1 Es Ds root rrd) (sg Es Ds root rrd) Bs where
  noRt _ hf := stP_none.2 (h.noRt hf)
  bsRt _ hf := h.bsRt hf
  sig f fd ps hs := by
    rcases h.pS_some hs.1 with ⟨h1, rfl⟩ | ⟨e, he, rfl, rfl⟩
    · exact ⟨_, h.s1_src h1, ⟨_, rfl⟩, hs.2.2.1, hs.2.2.2⟩
    · exact ⟨_, h.s1_ex he, hs.2⟩
  none f h0 hr := by
    cases hd : (s1 Es Ds root rrd).decl? f with
    | none => rfl
    | some d1 =>
      have h0 := stP_none.1 h0
      rcases h.s1_some hd with ⟨d, h1, rfl, -⟩ | ⟨q, -, rfl, -⟩ | ⟨e, he, rfl, -⟩
      · rw [pX_mem h.nd h1] at h0; cases h0
      · exact absurd (shNm_rt q) hr
      · rw [h.pX_ex he] at h0; cases h0
  obj f fd ps hs := by
    rcases h.s1_some hs.1 with ⟨d, h1, rfl, rfl⟩ | ⟨q, -, rfl, rfl⟩ | ⟨e, -, rfl, rfl⟩
    · exact sigT_objs hs (h.decl d h1).par
    · exact sigT_objs hs (shD_par q)
    · exact sigT_objs hs (stEx_par e)
  rtOwn f hr i := by
    refine infer_keepX (h.exRt hr) ?_ i
    by_cases hf : f ∈ RCB.reach (p1 Es Ds root rrd) (rts Es Ds root rrd)
    · refine .inl (List.mem_append_left _ ?_)
      rcases h.p1_body (reach_body f hf) with ⟨d, h1, rfl⟩ | ⟨q, hq, rfl⟩
      · exact absurd rfl (h.src_ne h1 hr)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩)
    · exact .inr hf
  noM n M := by
    have hr : RtName (RCB.resetMName n M) := .inr (.inr (.inl ⟨n, M, rfl⟩))
    cases hd : (s1 Es Ds root rrd).decl? (RCB.resetMName n M) with
    | none => rfl
    | some d1 =>
      rcases h.s1_some hd with ⟨d, h1, h2, -⟩ | ⟨⟨n', _ | t⟩, -, h2, -⟩ | ⟨e, he, h2, -⟩
      · exact absurd h2 (h.src_ne h1 hr)
      · simp [shNm, RCB.resetName, RCB.resetMName] at h2
      · simp [shNm, RCB.reuseName, RCB.resetMName] at h2
      · exact absurd h2.symm (h.exRt hr e he)
  rtObj f d1 hr hd p hp := by
    unfold RCB.isObjParam
    rcases h.s1_some hd with ⟨d, h1, rfl, rfl⟩ | ⟨q, -, rfl, rfl⟩ | ⟨e, -, rfl, rfl⟩
    · rw [(h.decl d h1).par p hp]
    · rw [shD_par q p hp]
    · rw [stEx_par e p hp]

/-! ## The functions of reset and reuse that the code calls -/

/-- A name in a closure is a declaration of the source. -/
theorem papSrc {Pg : IProg} {io : FVarId → Bool} {pf : Name → Option (List Bool)} {Cs : List Name} {Γ : TEnv}
    {c : Code .impure} (hd : DSynP Pg io pf Cs Bs Γ c) :
    ∀ f ∈ RCB.papNames c, ∃ fd ps, SigT Pg f fd ps .obj ∧ 0 < ps.length := by
  induction hd with
  | ret | jmp => intro f h; simp [RCB.papNames] at h
  | «let» Γ d k t hv _ _ _ _ ih =>
    intro f h
    rcases (papNames_let f).1 h with ⟨args, _, e⟩ | h
    · rw [e] at hv
      cases hv with
      | pap g args xs fd ps _ _ _ hs hl => exact ⟨fd, ps, hs, by omega⟩
    · exact ih f h
  | casesO Γ cs _ _ _ ih | casesS Γ cs w _ _ _ ih =>
    intro f h
    rw [RCB.papNames] at h
    obtain ⟨a, ha, h⟩ := mem_flatMap_alts.1 h
    exact ih a ha f h
  | jp Γ d k ps _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro f h
    rw [RCB.papNames] at h
    exact (List.mem_append.1 h).elim (ihb f) (ihk f)

theorem ProgOK.papSrc (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    ∀ f ∈ RCB.papNames (rrB (pS Es Ds) rrd d (bodyD d)),
      ∃ d' ∈ Ds, d'.name = f ∧ 0 < d'.params.size ∧ f ∈ cloN Ds := by
  intro f hf
  have h1 := (rr_rrCode _ _ (bodyD d)).papNames f hf
  have hc : f ∈ cloN Ds := List.mem_flatMap.2 ⟨d, hd, h1⟩
  obtain ⟨fd, ps, hs, hl⟩ := Gate.papSrc (h.decl d hd).syn f h1
  obtain ⟨d', h2, rfl⟩ := List.mem_map.1 (h.clo f hc)
  have e : fd = d' := Option.some.inj (hs.1.symm.trans (stP_code (pX_mem h.nd h2) (h.val h2)))
  subst e
  refine ⟨fd, h2, rfl, ?_, hc⟩
  have := mapM_rtyOf_length _ _ hs.2.2.1
  simp only [Array.length_toList] at this
  omega

theorem p1_shapes : shs Es Ds root rrd = ((RCB.reach (pX Es Ds) [root]).flatMap fun f =>
    match RCB.bodyOf { pX Es Ds with decl? := trRr Es Ds root rrd } f with
    | some (_, b) => RCB.rrShapes b
    | none => []).eraseDups := rfl

/-- **The functions of reset and reuse that the code calls are shapes.** -/
theorem ProgOK.shape (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) (q : Nat × Option Nat)
    (hq : shNm q ∈ RCB.callees (rrB (pS Es Ds) rrd d (bodyD d))) : q ∈ shs Es Ds root rrd := by
  have hnp : shNm q ∉ RCB.papNames (rrB (pS Es Ds) rrd d (bodyD d)) := fun hp => by
    obtain ⟨d', h1, h2, -⟩ := h.papSrc hd _ hp
    exact h.src_ne h1 (shNm_rt q) h2
  have hs : q ∈ RCB.rrShapes (rrB (pS Es Ds) rrd d (bodyD d)) := by
    obtain ⟨n, _ | t⟩ := q
    · exact ((mem_rrShapes _).1 n hq).resolve_left hnp
    · exact ((mem_rrShapes _).2 t n hq).resolve_left hnp
  rw [p1_shapes, List.mem_eraseDups, List.mem_flatMap]
  refine ⟨d.name, h.reach0 d hd, ?_⟩
  have : RCB.bodyOf { pX Es Ds with decl? := trRr Es Ds root rrd } d.name =
      some (rrDc (pS Es Ds) rrd d (bodyD d), rrB (pS Es Ds) rrd d (bodyD d)) := by
    unfold RCB.bodyOf
    dsimp only
    rw [trRr_mem h hd]; rfl
  rw [this]; exact hs

theorem ProgOK.called (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    ∀ f ∈ RCB.callees (rrB (pS Es Ds) rrd d (bodyD d)), (f ∈ RCB.callees (bodyD d) ∧ ¬ RtName f) ∨
      ∃ q ∈ shs Es Ds root rrd, f = shNm q ∧ q.1 < 256 ∧ ∀ t, q.2 = some t → t < 245 ∧ 0 < q.1 := by
  intro f hf
  rcases (h.decl d hd).called h.env f hf with h1 | ⟨n, h3, rfl⟩ | ⟨t, n, h1, h2, h3, rfl⟩
  · exact .inl h1
  · exact .inr ⟨(n, none), h.shape hd (n, none) hf, rfl, h3, fun t ht => by cases ht⟩
  · exact .inr ⟨(n, some t), h.shape hd (n, some t) hf, rfl, h3, fun t' ht => by cases ht; exact ⟨h1, h2⟩⟩

/-- A called name of the source is a declaration, a function of `Es` or a builtin. -/
theorem ProgOK.srcCalled (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    ∀ f ∈ RCB.callees (bodyD d), (∃ d' ∈ Ds, d'.name = f) ∨ ((pX Es Ds).decl? f = none ∧ f ∈ Bs) ∨
      ∃ e ∈ Es, e.name = f := by
  intro f hf
  rcases DSynP.called (h.decl d hd).syn f hf with ⟨fd, ps, hs⟩ | h1
  · rcases h.pS_some hs.1 with ⟨h1, h2⟩ | ⟨e, he, h2, -⟩
    · exact .inl ⟨fd, h1, h2⟩
    · exact .inr (.inr ⟨e, he, h2⟩)
  · exact .inr (.inl ⟨stP_none.1 h1.1, h1.2⟩)

theorem ProgOK.rtIn (h : ProgOK Es Ds root Bs rrd) {d : Decl .impure} (hd : d ∈ Ds) :
    RtIn (s1 Es Ds root rrd) (rrB (pS Es Ds) rrd d (bodyD d)) := by
  intro f hf hr fd ps hs
  rcases h.called hd f hf with ⟨-, h1⟩ | ⟨q, hq, rfl, -⟩
  · exact absurd hr h1
  · have h2 := shD_sig (h.s1_rt hq)
    have h3 : ps = List.replicate (shAr q) .obj := by
      have h4 := mapM_rtyOf_length _ _ hs.2.2.1
      obtain ⟨n, _ | t⟩ := q
      · have e : fd = RCB.rrDecl (RCB.resetName n) 1 := Option.some.inj (hs.1.symm.trans rfl)
        subst e
        have h5 := sigT_rrDecl (P := rtP) (f := RCB.resetName n) (g := RCB.resetName n) (k := 1) rfl
        exact Except.ok.inj (hs.2.2.1.symm.trans h5.2.2.1)
      · have e : fd = RCB.rrDecl (RCB.reuseName t n) (n + 1) := Option.some.inj (hs.1.symm.trans rfl)
        subst e
        have h5 := sigT_rrDecl (P := rtP) (f := RCB.reuseName t n) (g := RCB.reuseName t n) (k := n + 1) rfl
        exact Except.ok.inj (hs.2.2.1.symm.trans h5.2.2.1)
    rw [h3]; exact ⟨_, h2⟩

/-- **Borrow inference reaches every declaration of the source.** -/
theorem ProgOK.reach1 (h : ProgOK Es Ds root Bs rrd) :
    (∀ d ∈ Ds, d.name ∈ RCB.reach (p1 Es Ds root rrd) (rts Es Ds root rrd)) ∧
      ∀ q ∈ shs Es Ds root rrd, shNm q ∈ RCB.reach (p1 Es Ds root rrd) (rts Es Ds root rrd) := by
  have hb : ∀ d ∈ Ds, RCB.bodyOf (p1 Es Ds root rrd) d.name =
      some (rrDc (pS Es Ds) rrd d (bodyD d), rrB (pS Es Ds) rrd d (bodyD d)) := fun d hd => by
    unfold RCB.bodyOf; rw [h.p1_src hd]; rfl
  have hq : ∀ q ∈ shs Es Ds root rrd, ∃ b, RCB.bodyOf (p1 Es Ds root rrd) (shNm q) = some (shD rrd q, b) ∧ Lin b :=
    fun q hq => by
      obtain ⟨b, h1, h2⟩ := shD_lin (rrd := rrd) q
      exact ⟨b, by unfold RCB.bodyOf; rw [h.p1_rt hq]; dsimp only; rw [h1], h2⟩
  have hU : ∀ f, RCB.bodyOf (p1 Es Ds root rrd) f ≠ none → f ∈ Ds.map (·.name) ++ (shs Es Ds root rrd).map shNm :=
    fun f hf => by
      rcases h.p1_body hf with ⟨d, h1, rfl⟩ | ⟨q, hq, rfl⟩
      · exact List.mem_append_left _ (List.mem_map.2 ⟨d, h1, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩)
  have hs : ((Ds.map (·.name) ++ (shs Es Ds root rrd).map shNm).map (callsN (p1 Es Ds root rrd))).sum ≤ callsRr Ds rrd := by
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have h1 : ((shs Es Ds root rrd).map (callsN (p1 Es Ds root rrd) ∘ shNm)).sum ≤
        ((shs Es Ds root rrd).map fun _ => 0).sum := sum_map_le fun q hq' => by
      obtain ⟨b, h1, h2⟩ := hq q hq'
      show callsN _ (shNm q) ≤ 0
      unfold callsN; rw [h1]; dsimp only; rw [h2.callees]; exact Nat.le_refl _
    have h2 : ∀ l : List (Nat × Option Nat), (l.map fun _ => 0).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.sum_cons, ih]
    have h3 : (Ds.map (callsN (p1 Es Ds root rrd) ∘ (·.name))).sum ≤ callsRr Ds rrd := sum_map_le fun d hd => by
      show callsN _ d.name ≤ _
      unfold callsN; rw [hb d hd]; exact Nat.le_refl _
    rw [h2] at h1; omega
  obtain ⟨h1, h2⟩ := reach_spec (roots := rts Es Ds root rrd) hU (by
    have : 1 + (shs Es Ds root rrd).length + callsRr Ds rrd ≤ maxNames := h.calls
    simp only [rts, List.length_append, List.length_singleton, List.length_map]; omega)
  refine ⟨?_, fun q hq' => h1 _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq', rfl⟩)) ?_⟩
  · refine h.conn (fun f => (∃ d ∈ Ds, d.name = f) → f ∈ RCB.reach (p1 Es Ds root rrd) (rts Es Ds root rrd)) ?_ ?_ |>
      fun k d hd => k d hd ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact h1 _ (List.mem_append_left _ (List.mem_singleton.2 rfl)) (by rw [hb d hd]; simp)
    · rintro d hd hM g hg ⟨d', hd', rfl⟩
      exact h2.closed _ (hM ⟨d, hd, rfl⟩) _ _ (hb d hd) _ ((rr_rrCode _ _ (bodyD d)).keeps _ hg)
        (by rw [hb d' hd']; simp)
  · obtain ⟨b, h3, -⟩ := hq q hq'; rw [h3]; simp

end PureVeir.Proof.RcMain.Gate
