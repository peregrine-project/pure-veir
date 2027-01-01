module

public import PureVeir.Proof.Gate.EmitAll
public import PureVeir.Proof.Gate.EmitSk
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The emitter succeeds on every program of the class

* `compileProg_ok`: the worklist of `compileProg` ends without an error if every name that it can meet is a declaration that
  `compileDecl` compiles or a builtin of the fragment, and there are at most `maxNames` names;
* `gate_emits`: so for a counted program that passes the check, with the right number of arguments in its jumps;
* `classR_emits`: **`emitR` succeeds on every program of the class** (with `jarS`), for every kind with borrowed projections.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq PureVeir.Proof
open PureVeir.Proof.RcRlink (Kd cntOf CGate CntOK Cnt WorkOK passR emitR shSk shNm all2_left rdOK)
open PureVeir.Proof.RcMain.Live.Reu (Sk skName rcFragR_sound arR progR)

/-! ## Loops in `Except` -/

theorem ex_bind_mk {ε α β : Type} {x : Except ε α} {f : α → Except ε β} (Q : α → Prop) (h : ∃ a, x = .ok a ∧ Q a)
    (h2 : ∀ a, Q a → ∃ b, f a = .ok b) : ∃ b, (x >>= f) = .ok b := by
  obtain ⟨a, rfl, h3⟩ := h; exact h2 a h3

/-- The success of a loop that can stop with `Q`, with the invariant `I k`. -/
theorem ex_forIn_mk {ε α σ : Type} (I : Nat → σ → Prop) (Q : σ → Prop) {f : α → σ → Except ε (ForInStep σ)}
    (hstep : ∀ k a s, I k s → ∃ r, f a s = .ok r ∧ match r with | .yield s' => I (k + 1) s' | .done s' => Q s') :
    ∀ (l : List α) (k : Nat) (s : σ), I k s → ∃ s', forIn l s f = .ok s' ∧ (Q s' ∨ I (k + l.length) s')
  | [], k, s, hi => ⟨s, rfl, .inr hi⟩
  | a :: l, k, s, hi => by
    obtain ⟨r, h1, h2⟩ := hstep k a s hi
    rw [List.forIn_cons, h1]
    cases r with
    | done b => exact ⟨b, rfl, .inl h2⟩
    | yield b =>
      obtain ⟨s', h3, h4⟩ := ex_forIn_mk I Q hstep l (k + 1) b h2
      refine ⟨s', h3, ?_⟩
      rw [List.length_cons, show k + (l.length + 1) = k + 1 + l.length by omega]; exact h4

/-- The success of a loop that never stops early. -/
theorem ex_forIn_all {ε α σ : Type} {f : α → σ → Except ε (ForInStep σ)} : ∀ (l : List α)
    (_ : ∀ a ∈ l, ∀ s, ∃ s', f a s = .ok (.yield s')) (s : σ), ∃ s', forIn l s f = .ok s' ∧ True
  | [], _, s => ⟨s, rfl, trivial⟩
  | a :: l, h, s => by
    obtain ⟨s1, h1⟩ := h a List.mem_cons_self s
    rw [List.forIn_cons, h1]
    exact ex_forIn_all l (fun b hb => h b (List.mem_cons_of_mem _ hb)) s1

theorem loop_end {ε σ : Type} {x : Except ε σ} {Q I : σ → Prop} (h : ∃ s, x = .ok s ∧ (Q s ∨ I s)) (h2 : ∀ s, I s → Q s) :
    ∃ s, x = .ok s ∧ Q s := by
  obtain ⟨s, h1, h3⟩ := h; exact ⟨s, h1, h3.elim id (h2 s)⟩

/-! ## The worklist -/

variable {P : IProg} {roots : List Name} {S : Name → Prop}

/-- What the worklist needs of a name: a declaration that `compileDecl` compiles, or a builtin of the fragment. -/
def NameOk (P : IProg) (f : Name) : Prop :=
  (∃ d, P.decl? f = some d ∧ ∀ ms, ∃ fn ms', Compiler.compileDecl P ms d false = .ok (fn, ms')) ∨
    (P.decl? f = none ∧ f ∈ natPrimsC)

theorem compileProg_ok (hP : ProgE S P) (hS : ∀ r ∈ roots, S r) (hn : roots.Nodup) (hN : ∀ f, S f → NameOk P f)
    (hc : ∀ f d b g, S f → P.decl? f = some d → d.value = .code b → .clo g ∈ effC b →
      ∀ ms, ∃ r, compileClo P ms g = .ok r)
    {R : List Name} (hR : ∀ f, S f → f ∈ R) (hl : R.length ≤ maxNames) :
    ∃ C, compileProg P roots false false = .ok C := by
  unfold compileProg
  simp only [Bool.false_eq_true, ite_false]
  refine ex_bind_mk (fun s : ModState × Array Name × Array MFunc × Nat =>
    WInv P roots S s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ s.1.refs.size ≤ s.2.2.2) ?_ ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine loop_end (ex_forIn_mk
      (fun k (s : ModState × Array Name × Array MFunc × Nat) =>
        s.2.2.2 = k ∧ WInv P roots S s.1 s.2.1 s.2.2.1 s.2.2.2)
      (fun s => WInv P roots S s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ s.1.refs.size ≤ s.2.2.2) ?_ _ 0 _ ⟨rfl, WInv.init hS hn⟩)
      fun s' h3 => ⟨h3.2, ?_⟩
    · rintro k _ ⟨ms, don, fs, i⟩ ⟨rfl, hi⟩
      dsimp only at hi ⊢
      split
      · rename_i hlt
        split
        · rename_i hm
          exact ⟨_, rfl, rfl, hi.skip hlt (by simpa using hm)⟩
        · rcases hN _ (hi.inS ms.refs[i] (by simp)) with ⟨d, hd, hcd⟩ | ⟨hd, hpr⟩
          · obtain ⟨fn, ms', h1⟩ := hcd ms
            rw [hd]
            dsimp only
            rw [h1]
            exact ⟨_, rfl, rfl, hi.stepD hP hlt hd h1⟩
          · rw [hd]
            dsimp only
            rw [ite_eq_left (builtinSig_natPrimsC hpr), compileBuiltin_eq P hpr]
            exact ⟨_, rfl, rfl, hi.stepB hlt hd (.inr (.inl ⟨hd, builtinSig_natPrimsC hpr, compileBuiltin_eq P hpr⟩))⟩
      · rename_i hge
        exact ⟨_, rfl, hi, Nat.le_of_not_lt hge⟩
    · have h4 := nodup_length_le (l := s'.1.refs.toList) (R := R) h3.2.nodup fun f hf =>
        hR f (h3.2.inS f (by simpa using hf))
      have h5 := h3.1
      simp only [List.length_range', Array.length_toList, Std.Legacy.Range.size] at h4 h5
      omega
  · rintro ⟨ms, don, fs, i⟩ ⟨hW, hsz⟩
    dsimp only at hW hsz ⊢
    rw [ite_eq_right (by omega)]
    refine ex_bind_mk (fun _ => True) ?_ ?_
    · rw [← Array.forIn_toList]
      refine ex_forIn_all _ (fun g hg s => ?_) _
      obtain ⟨f, d, b, h1, h2, h3, h4⟩ := hW.clos g (by simpa using hg)
      obtain ⟨r, h5⟩ := hc f d b g (hW.inS f (hW.sub f h1)) h2 h3 h4 s.1
      rw [h5]
      exact ⟨_, rfl⟩
    · rintro ⟨ms2, fs2, ars⟩ -
      obtain ⟨ap, hap, -⟩ := okName_sound (applyFn_name P)
      refine ex_bind_mk (fun _ => True) ⟨ap, hap, trivial⟩ fun ap _ => ?_
      refine ex_bind_mk (fun _ => True) ?_ fun fs3 _ => ex_bind_mk (fun _ => True) ?_ fun fs4 _ => ?_
      · refine ex_forIn_all _ (fun e he s => ?_) _
        dsimp only
        split <;> exact ⟨_, rfl⟩
      · refine ex_forIn_all _ (fun e he s => ?_) _
        dsimp only
        split <;> exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩

/-! ## The counted program -/

variable {root : Name} {X : Cnt}

/-- **`compileProg` succeeds on a counted program that passes the check**, if the jumps have the right number of arguments and
    the declared functions of reset and reuse compile. -/
theorem gate_emits (G : CGate root X) (O : CntOK P X) (hA : ∀ d ∈ X.dr, arC .nil (bodyD d) = true)
    (hsk : ∀ d ∈ X.rd, ∀ ms, ∃ fn ms', Compiler.compileDecl P ms d false = .ok (fn, ms')) :
    ∃ C, compileProg P [root] false false = .ok C := by
  have W := G.work O
  have hfr := rcFragR_sound G.frag
  have hin := (List.nodup_append.1 hfr.nodup).1
  have hdr : ∀ d ∈ X.dr, ∃ b ts, Live.Reu.DeclR X.dr X.ss X.F X.Yv (X.Cs root) (X.Bs root) d b ts := fun d hd => by
    obtain ⟨d', hd', -, he, b, ts, hD⟩ := hfr.decl d hd
    obtain rfl := RcBlink.inj_of_nodup_map hin hd' hd (by rw [he])
    exact ⟨b, ts, hD⟩
  refine compileProg_ok W.progE (by simpa using G.root_in) (by simp) (fun f hf => ?_)
    (fun f d b g hf hd hv hg ms => ?_) (fun _ h => h) G.size
  · cases h : (progC X.all).decl? f with
    | none =>
      exact .inr ⟨W.none f hf h, hfr.prim f (List.mem_filter.2 ⟨hf, by rw [h]; rfl⟩)⟩
    | some d =>
      have hP := (W.look hf).trans h
      obtain ⟨hm, hnm⟩ := W.look_mem hf hP
      refine .inl ⟨d, hP, fun ms => ?_⟩
      rcases List.mem_append.1 hm with hm' | hm'
      · obtain ⟨b, ts, hD⟩ := hdr d hm'
        have h1 := hA d hm'
        unfold bodyD at h1
        rw [hD.val] at h1
        rw [RcRlink.compileDecl_congr (Q := progR X.dr X.ss) hD.val hD.self fun g hg => G.sig O (G.closed _ hf g ?_)]
        · exact compileDecl_okO (fun _ => rfl) hD.val hD.htys hD.obj hD.res hD.self hD.own h1 ms
        · rw [RcRlink.refsN_decl h]; exact (mem_refsD hD.val).2 hg
      · exact hsk d hm' ms
  · obtain ⟨hm, hnm⟩ := W.look_mem hf hd
    have hgC : g ∈ X.Cs root := by
      refine List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨d, List.mem_filter.2 ⟨hm, ?_⟩, (mem_closD hv).2 hg⟩)
      rw [hnm]; simpa using hf
    obtain ⟨h1, h2, -, -⟩ := hfr.clo g hgC
    obtain ⟨d1, hd1, rfl⟩ := List.mem_map.1 h1
    obtain ⟨b1, ts, hD⟩ := hdr d1 hd1
    have hl : arR X.dr X.ss d1.name = ts.length := by
      rw [mapM_rtyOf_length _ _ hD.htys]
      simp [arR, IProg.arity?, G.progR_dr hd1]
    exact ⟨_, compileClo_eq ⟨O.decl d1 (List.mem_append_left _ hd1), ⟨b1, hD.val⟩, hD.htys, hD.res⟩ hD.obj (by omega) ms⟩

/-! ## The whole emitter -/

/-- **The emitter succeeds if `compileProg` does on the output of the passes**: the functions of the runtime have no errors. -/
theorem compileProgRCBR_ok {K : Kd} {C0 : Compiled} (hm : ∀ q ∈ (passR P root K).2.2, q.2 ≠ 0)
    (h0 : compileProg (passR P root K).1 [root] false = .ok C0) :
    ∃ C, compileProgRCBR P [root] true false false K.projB K.mask false K.rrd (tail := true) = .ok C := by
  obtain ⟨mask, ⟨rrd, jp⟩, projB⟩ := K
  have hk : ∀ (f : Nat × Option Nat → Name) (l : List (Nat × Option Nat)), (∀ q, f q = shNm q) →
      l.map f = l.map shNm := fun f l hf => by rw [funext hf]
  unfold compileProgRCBR
  simp only [Bool.not_false, Bool.and_true, Bool.true_and, ite_true]
  rw [hk _ _ (by rintro ⟨n, _ | t⟩ <;> rfl)]
  refine ex_bind_mk (fun _ => True) ⟨C0, h0, trivial⟩ fun C0 _ => ?_
  refine ex_bind_mk (fun _ => True) ⟨_, applyFnRC_eq _, trivial⟩ fun ap _ => ?_
  refine ex_bind_mk (fun _ => True) (ex_forIn_all _ (fun q _ s => ?_) _) fun mine _ => ?_
  · obtain ⟨n, _ | t⟩ := q
    · simp only [Bool.false_eq_true, ite_false, resetFn_eq]; exact ⟨_, rfl⟩
    · cases rrd
      · simp only [Bool.false_eq_true, ite_false, reuseFn_eq]; exact ⟨_, rfl⟩
      · simp only [ite_true, reuseFnD_eq]; exact ⟨_, rfl⟩
  · refine ex_bind_mk (fun _ => True) (ex_forIn_all _ (fun q hq s => ?_) _) fun mine _ => ?_
    · rw [resetMFn_eq]; exact ⟨_, rfl⟩
    · rw [RcBlink.incFn_eq, RcBlink.decFnN_eq]; exact ⟨_, rfl⟩

variable {e : FVarId} {ds : List (Decl .impure)} {K : Kd}

/-- **`emitR` succeeds on every program of the class** with the right number of arguments in its jumps. -/
theorem classR_emits (hp : K.projB = true) (hf : freshE e = true) (h : classR root ds = true) (hj : jarS root ds = true) :
    ∃ C, emitR e root (uqP ds) K = .ok C := by
  have hS : classS root ds = true := by unfold classR at h; exact (Bool.and_eq_true _ _ ▸ h).1
  obtain ⟨-, h1, h2, h3⟩ := classS_sound (rrd := K.rrd) hf hS
  have G := RcRlink.cntGate_sound (infer_accepts h1 hp h2 rfl h3)
  have O := RcRlink.cntOf_ok e root (uqP ds) K
  rw [cntOf_eq] at O
  have hpe : passR (progC (dsOf e (reachD root (uqP ds)) (uqP ds))) root K = _ := passR_eq hp
  obtain ⟨C0, h0⟩ := gate_emits G O (h1.jumps hp (classR_jumps h) (jarS_src hS hj)) fun d hd ms => by
    rw [h1.rd_eq hp] at hd
    obtain ⟨s, hs, h4⟩ := List.mem_filterMap.1 hd
    exact h1.sk_ok (mem_ssN.1 hs).1 h4 _ ms
  exact compileProgRCBR_ok (fun q hq => by rw [hpe] at hq; exact h1.mask_ne q hq) h0

end PureVeir.Proof.RcMain.Gate
