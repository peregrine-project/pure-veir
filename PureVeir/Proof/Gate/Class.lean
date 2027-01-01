module

public import PureVeir.Proof.Gate.Bound
public import PureVeir.Proof.RcRlink.FrontR
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The class of programs as a computed check of the source

`classB e root ds` looks only at the source program `ds`; no pass runs. `classB_accepts`: it gives `cntGate` of the counted program, for all kinds with borrowed projections.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcMain.Live.Bor (pfT)
open PureVeir.Proof.RcRlink (Kd Cnt cntOf cntGate srcD srcB)

/-- The check of `DeclOK`: typed code with object parameters, an object result, and distinct binders. -/
def declOKB (P : IProg) (Cs Bs : List Name) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b =>
    d.params.toList.all (fun p => isObjTy p.type) && isObjTy d.type && nodupB (declParams d) &&
      dsynB P (RC.declCtx P d true).isObj (pfT P) Cs Bs (tParams [] (declParams d)) b &&
      nodupB (binds b) && (declParams d).all (fun x => !(binds b).contains x && !tkB x) &&
      (binds b).all (fun x => !tkB x)
  | .extern _ => false

theorem declOKB_sound {P : IProg} {Cs Bs : List Name} {d : Decl .impure} (h : declOKB P Cs Bs d = true) :
    DeclOK P Cs Bs d (bodyD d) := by
  unfold declOKB at h
  unfold bodyD
  split at h
  · rename_i b hv
    rw [hv]
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact ⟨hv, fun p hp => isObjTy_sound (h1 p hp), isObjTy_sound h2, nodupB_sound h3, dsynB_sound _ _ h4,
      nodupB_sound h5, fun x hx => (h6 x hx).1, fun x hx => (h6 x hx).2, h7⟩
  · cases h

/-- **The class**, on the declarations `Ds` that `root` reaches:

* `srcB`: only builtins of the list `natPrimsC`, the main function is declared, no variable is `e`;
* each declaration is typed code with object parameters and an object result, distinct binders and distinct
  alternatives; the main function has no parameters; a closure is made of a function with less than 8190 parameters;
* no two names have the same symbol, and no symbol is one of the runtime, begins with `_rcb_re`, or is another
  symbol with `._clo` behind it;
* the size (calls, closures, and constructor applications twice) is below 5·10^11. -/
def classB (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Bool :=
  let Ds := srcD e root ds
  let Bs := bsOf (reachD root ds) ds
  let Cs := cloN Ds
  let L := Ds.map (·.name) ++ Bs
  srcB e root ds &&
  Ds.all (fun d => declOKB (progC Ds) Cs Bs d && distC (bodyD d) && !rtSym (sy d.name) &&
    (decide (d.name ≠ root) || decide (d.params.size = 0)) && (!Cs.contains d.name || decide (d.params.size < 8190))) &&
  nodupS (L.map sy) && L.all (fun f => !fixSyms.contains (sy f)) &&
  Cs.all (fun g => L.all fun f => decide (sy g ++ "._clo" ≠ sy f)) &&
  decide (sizeP Ds < 500000000000)

theorem inj_of_nodup {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, _, h, _, _, _ => by cases h
  | x :: l, h, a, ha, b, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · rw [h1, h2]
    · exact absurd (List.mem_map.2 ⟨b, h2, by rw [← h1]; exact e.symm⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, h1, by rw [← h2]; exact e⟩) h.1
    · exact inj_of_nodup h.2 a h1 b h2 e

theorem nodup_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 (List.mem_map.2 ⟨x, hx, rfl⟩), nodup_of_map h.2⟩

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {rrd : RCB.RMode}

/-- Every kept declaration is reached from `root`. -/
theorem conn_srcD (hc : closedB root (reachD root ds) ds = true) (M : Name → Prop) (hr : M root)
    (hM : ∀ d ∈ srcD e root ds, M d.name → ∀ g ∈ RCB.callees (bodyD d), M g) : ∀ d ∈ srcD e root ds, M d.name := by
  simp only [closedB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
  have key : ∀ f ∈ reachD root ds, f ∈ reachD root ds ∧ M f := by
    refine reachD_sound (M := fun f => f ∈ reachD root ds ∧ M f) ⟨hc.1, hr⟩ fun f hf g hg => ⟨hc.2 f hf.1 g hg, ?_⟩
    unfold refsN at hg
    split at hg
    · rename_i d hd
      obtain ⟨h1, rfl⟩ := progC_some hd
      have hm : subD e d ∈ srcD e root ds :=
        List.mem_map.2 ⟨d, List.mem_filter.2 ⟨h1, List.contains_iff_mem.2 hf.1⟩, rfl⟩
      have h2 := hM _ hm (by rw [subD_name]; exact hf.2) g
      cases hv : d.value with
      | extern x => unfold refsD at hg; rw [hv] at hg; cases hg
      | code b =>
        have hs : (subD e d).value = .code (subB e b) := by unfold subD; rw [hv]
        refine h2 ?_
        unfold bodyD
        rw [hs]
        refine (mem_refsD_callees hs).1 ((mem_refsD hs).2 ?_)
        rw [effC_subB]; exact (mem_refsD hv).1 hg
    · cases hg
  intro d hd
  obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd
  rw [subD_name]
  exact (key _ (List.contains_iff_mem.1 (List.mem_filter.1 h0).2)).2

theorem pS_nil {Ds : List (Decl .impure)} (hv : ∀ d ∈ Ds, ∃ b, d.value = .code b) : pS [] Ds = progC Ds := by
  unfold pS
  rw [pX_nil]
  unfold stP
  have : (fun f => ((progC Ds).decl? f).map stD) = (progC Ds).decl? := by
    funext f
    cases hd : (progC Ds).decl? f with
    | none => rfl
    | some d =>
      obtain ⟨b, hb⟩ := hv d (progC_some hd).1
      rw [Option.map_some, stD_code hb]
  rw [this]

/-- **The computed check gives the class.** -/
theorem classB_sound (h : classB e root ds = true) :
    ProgOK [] (srcD e root ds) root (bsOf (reachD root ds) ds) rrd ∧
      SymOK (srcD e root ds) (bsOf (reachD root ds) ds) ∧
      ∀ d ∈ srcD e root ds, d.name ∈ cloN (srcD e root ds) → d.params.size < 8190 := by
  unfold classB srcB at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, -⟩, hB⟩, hr⟩, hD⟩, hn⟩, hf⟩, hcl⟩, hk⟩ := h
  have hn := nodupS_sound hn
  have hi := inj_of_nodup hn
  obtain ⟨d0, hd0, hr0⟩ := List.mem_map.1 hr
  have hdk := fun d hd => declOKB_sound (hD d hd).1.1.1.1
  have hnd := (List.nodup_append.1 (nodup_of_map hn)).1
  refine ⟨⟨fun d hd => ?_, fun d hd => (hD d hd).1.1.1.2,
    hnd, hB, ⟨d0, hd0, hr0, ((hD d0 hd0).1.2).resolve_left (fun h => h hr0)⟩,
    conn_srcD hc, fun d hd => (hD d hd).1.1.2, calls_of_size hk, .nil, fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
    fun f hf => ?_⟩,⟨hi, hcl, hf⟩, fun d hd hm => (hD d hd).2.resolve_left fun h => h hm⟩
  · rw [pS_nil fun d hd => ⟨_, (hdk d hd).val⟩]; exact hdk d hd
  · obtain ⟨d, hd, h1⟩ := List.mem_flatMap.1 hf
    obtain ⟨fd, ps, hs, -⟩ := papSrc (hdk d hd).syn f h1
    obtain ⟨h2, rfl⟩ := progC_some hs.1
    exact List.mem_map.2 ⟨fd, h2, rfl⟩

/-- **The check of the counted program accepts every program of the class**, for all kinds of the emitter. -/
theorem classB_accepts {K : Kd} (hp : K.projB = true) (h : classB e root ds = true) :
    cntGate root (cntOf e root ds K) = true := by
  obtain ⟨h1, h2, h3⟩ := classB_sound h
  rw [cntOf_eq]
  exact infer_accepts h1 hp h2 rfl h3

end PureVeir.Proof.RcMain.Gate
