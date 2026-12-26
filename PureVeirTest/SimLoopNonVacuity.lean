import PureVeirTest.SimJpNonVacuity

/-!
# Non-vacuity of the simulation of self tail calls (the control-flow simulation development)

A declaration written for this test (the corpus loops, `sumTo` and `count8`, bind scalars:
`Nat.decEq`, `UInt8` arithmetic): follow the left child of a `Tree` until a leaf,

`goLeft x := cases x | Tree.node => let l := oproj[0] x; let r := goLeft l; return r | _ => return x`.

The self tail call is compiled to `br ^loop(l)`. `compileDecl_okL` gives success of the emitter
in loop mode, and `compileDecl_loop_correct` the relation of the run with the λpure result, for
the program that consists of `goLeft`, on `node (node leaf a b) c d` (two iterations).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.SimLoopNonVacuity

open PureVeirTest.SimNonVacuity PureVeirTest.SimCfgNonVacuity

def glName : Name := `PureVeirTest.SimLoop.goLeft

def glAlt : Code .impure :=
  .let (letX 2 (.oproj 0 (fv 1))) <|
  .let (letX 3 (.fap glName #[.fvar (fv 2)])) <|
  .return (fv 3)

def glBody : Code .impure :=
  .cases (.mk `PureVeirTest.Regress.cases.Cases.Tree objE (fv 1)
    #[.ctorAlt ciNode glAlt, .default (.return (fv 1))])

def goLeft : Decl .impure :=
  { name := glName, levelParams := [], type := objE, params := #[loP], value := .code glBody,
    inlineAttr? := none }

/-- The program of `goLeft` alone. -/
def Pg1 : IProg := { decl? := fun n => if n = glName then some goLeft else none, prim? := fun _ => none }

/-- Arity 1 for `goLeft`, companion symbols as the emitter names them. -/
def R1 : RtCtx := ⟨fun _ _ => 0, fun f => sym (mangle (nameStr f) ++ "._clo"),
  fun f => if f = glName then 1 else 0, NatRep.none, ObjKinds.none, false⟩

instance : NoKinds R1 := ⟨rfl, rfl⟩

theorem gl_sig : ObjSig Pg1 glName goLeft :=
  ⟨by simp [Pg1], ⟨_, rfl⟩, fun p hp => by simp [goLeft, loP] at hp; subst hp; rfl, rfl⟩

theorem gl_sig_inv {g : Name} {d : Decl .impure} (h : ObjSig Pg1 g d) : g = glName ∧ d = goLeft := by
  obtain ⟨hd, -⟩ := h
  simp only [Pg1] at hd
  split at hd
  · cases hd; rename_i h; exact ⟨h, rfl⟩
  · cases hd

/-- The test oracle fails on a call whose single argument is a pointer (`pgAlloc` fails on a
    pointer), so every `CallSpecT` at a signature of one object parameter holds vacuously. -/
theorem callSpecT_callA_obj1 {R : RtCtx} {Pg : IProg} {f : Name} {rt : RTy} {k : Nat} :
    CallSpecT R Pg callA f [.obj] rt k := by
  intro m vs args w hinv hrl hcd
  obtain ⟨hl1, hl2, hr⟩ := hrl
  have hvl : vs.length = 1 := by simpa using hl2.symm
  have hal : args.length = 1 := by rw [← hl1, hvl]
  match args, hal with
  | [a], _ =>
    obtain ⟨P, rfl⟩ := rv_obj_addr (hr 0 (by rw [hvl]; decide) (by simp) (by simp))
    refine Or.inl ⟨none, ?_⟩
    unfold callA
    split <;> rfl

set_option maxHeartbeats 1000000 in
/-- The test oracle fails on a call whose first argument is a pointer (`pgAlloc` takes one
    `i64`), so `CallSpecT` at a signature whose first parameter is an object holds vacuously. -/
theorem callSpecT_callA_obj_first {R : RtCtx} {Pg : IProg} {f : Name} {ps : List RTy} {rt : RTy}
    {k : Nat} (hps : ps.length ≠ 1) (hp0 : ps[0]? = some .obj) :
    CallSpecT R Pg callA f ps rt k := by
  intro m vs args w hinv hrl hcd
  obtain ⟨hl1, hl2, hr⟩ := hrl
  have hps0 : 0 < ps.length := by
    cases ps with
    | nil => simp at hp0
    | cons _ _ => simp
  have hv0 : 0 < vs.length := by rw [← hl2]; exact hps0
  have ha0 : 0 < args.length := by rw [← hl1]; exact hv0
  have hrel : Rv R m ps[0] vs[0] args[0] := hr 0 hv0 ha0 hps0
  have hp0' : ps[0] = RTy.obj := by
    have := hp0
    rw [List.getElem?_eq_getElem hps0] at this
    exact (Option.some.inj this)
  rw [hp0'] at hrel
  obtain ⟨P, hP⟩ := rv_obj_addr hrel
  have hshape : ∃ b t, args = .addr (.val P) :: b :: t := by
    match args, ha0 with
    | a :: t, _ =>
      have hat : a = .addr (.val P) := by simpa using hP
      subst hat
      match t with
      | [] =>
        exfalso
        have h1 : vs.length = 1 := by rw [hl1]; rfl
        exact hps (by rw [hl2, h1])
      | b :: t' => exact ⟨b, t', rfl⟩
  obtain ⟨b, t, rfl⟩ := hshape
  refine Or.inl ⟨none, ?_⟩
  unfold callA
  split <;> rfl

theorem gl_sigT_inv {g : Name} {d : Decl .impure} {ps : List RTy} {rt : RTy}
    (h : SigT Pg1 g d ps rt) : g = glName ∧ d = goLeft ∧ ps = [.obj] ∧ rt = .obj := by
  obtain ⟨hd, -, hps, hr⟩ := h
  simp only [Pg1] at hd
  split at hd
  · cases hd
    rename_i hg
    refine ⟨hg, rfl, ?_, ?_⟩
    · simp only [goLeft, loP] at hps; cases hps; rfl
    · simp only [goLeft] at hr; cases hr; rfl
  · cases hd

theorem gl_codeOK : CodeOK R1 Pg1 (some (goLeft.name, goLeft.params.toList.map fun _ => RTy.obj)) (fun _ => none) .obj (fun _ => some .obj) glBody := by
  refine .cases _ rfl (by simp [scalarTypeNames, Cases.typeName]) ?_ ?_
  · intro j k h
    match j with
    | 0 => simp [glBody, Cases.alts, ctorTag?, ciNode] at h; omega
    | 1 => simp [glBody, Cases.alts, ctorTag?] at h
    | j + 2 => simp [glBody, Cases.alts] at h
  · intro j h
    match j, h with
    | 0, _ =>
      exact .let _ _ (.base _ (.oproj _ _)) (LetArgsOK.allObj _) rfl rfl
        (.let _ _ (.base _ (.fap _ _ _ gl_sig rfl)) (LetArgsOK.allObj _) rfl rfl (.ret _ rfl))
    | 1, _ => exact .ret _ rfl
    | j + 2, h => exact absurd h (by simp [Cases.alts])

theorem gl_selfTail : hasSelfTail goLeft.name glBody = true := by
  simp [hasSelfTail, glBody, Cases.alts, glAlt, letX, goLeft, Alt.getCode]
  rw [hasSelfTail.eq_def]
  first | rfl | decide | simp [fv, glName]

theorem gl_params : ∀ p ∈ goLeft.params.toList, rtyOf p.type = .ok .obj :=
  fun p hp => by simp [goLeft, loP] at hp; subst hp; rfl

theorem gl_scoped (k : Nat) : CodeScopedC
    { vars := foldVars (goLeft.params.toList.zip (((List.range' k goLeft.params.size).map (nm "l")).zip
      (goLeft.params.toList.map fun _ => RTy.obj))) ∅ } glBody := by
  refine .cases _ _ (by simp [goLeft, glBody, foldVars, loP, Cases.discr]) fun j h => ?_
  match j, h with
  | 0, _ =>
    refine .let _ _ _ (by simp [LetScopedC, LetScoped, goLeft, foldVars, loP, letX]) fun r1 _ e1 h1 _ => ?_
    refine .let _ _ _ (by simp [LetScopedC, LetScoped, ArgScoped, letX, h1, fv]) fun r2 _ e2 h2 _ => ?_
    exact .ret _ _ (by simp [h2, letX, fv])
  | 1, _ => exact .ret _ _ (by simp [goLeft, foldVars, loP])
  | j + 2, h => exact absurd h (by simp [Cases.alts])

def lf : IVal := .ctor ciLeaf [] []

/-- Trees whose left spine ends in a leaf. -/
inductive Spine : IVal → Prop
  | leaf : Spine lf
  | node (l a b : IVal) : Spine l → Spine (.ctor ciNode [l, a, b] [])

theorem gl_call (k : Nat) (v : IVal) :
    callDecl Pg1 (k + 1) glName [v] = evalCode Pg1 k [(fv 1, v)] glBody := rfl

/-- `goLeft` returns the leaf. -/
theorem gl_ret : ∀ (k : Nat) (v w : IVal), Spine v → callDecl Pg1 k glName [v] = .ok w → w = lf
  | 0, _, _, _, h => by simp [callDecl] at h
  | k + 1, v, w, hv, h => by
    rw [gl_call] at h
    cases hv with
    | leaf =>
      match k, h with
      | 0, h => cases h
      | 1, h => cases h
      | k + 2, h =>
        have e : evalCode Pg1 (k + 2) [(fv 1, lf)] glBody = .ok lf := rfl
        rw [e] at h; cases h; rfl
    | node l a b hl =>
      match k, h with
      | 0, h => cases h
      | 1, h => cases h
      | 2, h => cases h
      | 3, h => cases h
      | k + 4, h =>
        have e : evalCode Pg1 (k + 4) [(fv 1, .ctor ciNode [l, a, b] [])] glBody =
            (callDecl Pg1 k glName [l] >>= fun w3 => evalCode Pg1 (k + 1)
              [(fv 3, w3), (fv 2, l), (fv 1, .ctor ciNode [l, a, b] [])] (.return (fv 3))) := rfl
        rw [e] at h
        cases hc : callDecl Pg1 k glName [l] with
        | ok w3 =>
          rw [hc] at h
          have := gl_ret k l w3 hl hc
          subst this
          have e2 : evalCode Pg1 (k + 1) [(fv 3, lf), (fv 2, l), (fv 1, .ctor ciNode [l, a, b] [])]
              (.return (fv 3)) = .ok lf := rfl
          simp only [PureVeir.Res.bind_ok, e2] at h
          cases h; rfl
        | stuck => rw [hc] at h; cases h
        | timeout => rw [hc] at h; cases h

theorem spine_fc {v : IVal} (h : Spine v) : IVal.FirstClass v := by
  cases h <;> trivial

theorem gl_srcok : ∀ (n : Nat) (v : IVal), Spine v → SrcOK R1 Pg1 glName n [(fv 1, v)] glBody
  | 0, _, _ => trivial
  | n + 1, v, hv => by
    unfold glBody
    simp only [SrcOK, Cases.discr, Cases.alts]
    cases hv with
    | leaf =>
      have hf : IEnv.find? [(fv 1, lf)] (fv 1) = some lf := rfl
      rw [hf]
      refine ⟨NoKinds.noBit, fun w hw => .inl ⟨_, _, _, (Option.some.inj hw).symm, NoKinds.plain _⟩, fun t code ht hc => ?_⟩
      simp only [Option.bind_some, lf, tagOf, Option.some.injEq] at ht
      subst ht
      have ha : altForTag [Alt.ctorAlt ciNode glAlt, Alt.default (Code.return (fv 1))] ciLeaf.cidx =
          some (.return (fv 1)) := rfl
      rw [ha] at hc; cases hc
      cases n with
      | zero => trivial
      | succ n => simp only [SrcOK]; intro u hu; rw [hf] at hu; cases hu; trivial
    | node l a b hl =>
      have hf : IEnv.find? [(fv 1, IVal.ctor ciNode [l, a, b] [])] (fv 1) =
          some (.ctor ciNode [l, a, b] []) := rfl
      rw [hf]
      refine ⟨NoKinds.noBit, fun w hw => .inl ⟨_, _, _, (Option.some.inj hw).symm, NoKinds.plain _⟩, fun t code ht hc => ?_⟩
      simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
      subst ht
      have ha : altForTag [Alt.ctorAlt ciNode glAlt, Alt.default (Code.return (fv 1))] ciNode.cidx =
          some glAlt := rfl
      rw [ha] at hc; cases hc
      unfold glAlt
      cases n with
      | zero => trivial
      | succ n =>
      simp only [SrcOK, letX, LetFC, FvarOK]
      refine ⟨fc_of_find rfl trivial, NoKinds.varPlain _ _, (fun _ hn => by cases hn), fun w1 h1 => ?_⟩
      have hw1 : w1 = l := by
        cases n with
        | zero => cases h1
        | succ n =>
          have e : evalLet Pg1 (n + 1) [(fv 1, IVal.ctor ciNode [l, a, b] [])] (.oproj 0 (fv 1)) =
              .ok l := rfl
          rw [e] at h1; cases h1; rfl
      subst hw1
      cases n with
      | zero => trivial
      | succ n =>
      simp only [SrcOK]
      refine ⟨fun x hx => ?_, trivial, fun args hargs _ vs hvs dd body hd hb => ?_, fun w3 h3 => ?_⟩
      · simp at hx; subst hx; exact fc_of_find rfl (spine_fc hl)
      · cases hargs
        have e : argVals [(fv 2, w1), (fv 1, IVal.ctor ciNode [w1, a, b] [])] #[.fvar (fv 2)] =
            .ok [w1] := rfl
        rw [e] at hvs; cases hvs
        simp only [Pg1, if_pos] at hd; cases hd
        cases hb
        exact gl_srcok n w1 hl
      · have hw3 : w3 = lf := by
          cases n with
          | zero => cases h3
          | succ n =>
            exact gl_ret n w1 w3 hl (by
              have e : evalLet Pg1 (n + 1) [(fv 2, w1), (fv 1, IVal.ctor ciNode [w1, a, b] [])]
                  (.fap glName #[.fvar (fv 2)]) = callDecl Pg1 n glName [w1] := rfl
              rw [← e]; exact h3)
        subst hw3
        cases n with
        | zero => trivial
        | succ n =>
          simp only [SrcOK]
          intro u hu
          have e : IEnv.find? [(fv 3, lf), (fv 2, w1), (fv 1, IVal.ctor ciNode [w1, a, b] [])] (fv 3) =
              some lf := rfl
          rw [e] at hu; cases hu; trivial
termination_by n => n

/-- The hypothesis on the source run is satisfiable: two iterations. -/
example : callDecl Pg1 20 glName [.ctor ciNode [.ctor ciNode [lf, lf, lf] [], lf, lf] []] = .ok lf := rfl

theorem gl_rar : ∀ g ar, Pg1.arity? g = some ar → R1.arity g = ar := by
  intro g ar h
  by_cases hg : g = glName
  · subst hg; simp [IProg.arity?, Pg1, goLeft] at h; simp [R1, ← h]
  · simp [IProg.arity?, Pg1, hg] at h

/-- Non-vacuity: `compileDecl` succeeds on `goLeft` (loop mode), and for every tree whose
    left spine ends in a leaf, every fuel at which the λpure call returns, and every memory in
    whose global objects are present, permanent and with distinct bases (`GlobalsOK`), the
    compiled function (entry block, `br ^loop`, the dispatch, the self tail call as `br ^loop(l)`)
    fails or returns a value realising the λpure result, which is the leaf. -/
theorem goLeft_sim : ∃ fn ms', PureVeir.Compiler.compileDecl Pg1 {} goLeft = .ok (fn, ms') ∧
    ∀ (m : MemoryState) (a0 : RuntimeValue) (v w : IVal) (kf : Nat), HeapInv m → Spine v →
      Rv R1 m .obj v a0 → GlobalsOK m → callDecl Pg1 kf glName [v] = .ok w → ∀ f,
      w = lf ∧ OkOrFail (runFuncCFG Tm callA f fn #[a0] m) fun res => Extends m res.1 ∧
        HeapInv res.1 ∧ ∃ rv, res.2 = #[rv] ∧ Rv R1 res.1 .obj w rv := by
  obtain ⟨fn, ms', hc⟩ := compileDecl_okL (Pg := Pg1) (ms := {}) (d := goLeft) rfl gl_codeOK (fun _ _ => rfl)
    gl_selfTail gl_params rfl gl_scoped
  refine ⟨fn, ms', hc, fun m a0 v w kf hinv hsp hrel hpm hsrc f => ⟨gl_ret kf v w hsp hsrc, ?_⟩⟩
  exact compileDecl_loop_correct (T := Tm) (call := callA) (R := R1) (pa := default) rfl
    (fun a m => by simp [callA]) (sg := .signless) rfl rfl rfl rfl rfl gl_codeOK (fun _ _ => rfl) gl_selfTail (show Pg1.decl? glName = some goLeft by simp [Pg1])
    gl_params rfl hc (vs := [v]) (args := [a0]) (kf := kf) rfl rfl
    (fun j h1 h2 => by match j, h1 with | 0, _ => exact hrel) hinv hsrc (gl_srcok kf v hsp)
    (fun g d hd k _ m vs args w _ hrl hcd => by
      obtain ⟨rfl, rfl⟩ := gl_sig_inv hd
      refine Or.inl ⟨none, ?_⟩
      unfold callA
      split
      · obtain ⟨j, -, hvl, -⟩ := callDecl_inv' (show Pg1.decl? glName = some goLeft by simp [Pg1]) rfl hcd
        have hl1 : args.length = 1 := by rw [← hrl.1, hvl]; rfl
        match args, hl1 with
        | [a], _ =>
          obtain ⟨P, rfl⟩ := rv_obj_addr (hrl.2 0 (by rw [hvl]; decide) (by simp))
          rfl
      · rfl)
    (fun g d ps rt' hd k _ => by
      rcases hd with hd | hp
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := gl_sigT_inv hd
        exact callSpecT_callA_obj1
      · exact callSpecT_noPrim hp.1 rfl _ _ _)
    (fun k _ m g us v w c x _ _ _ _ _ _ => Or.inl ⟨none, by unfold callA; split <;> rfl⟩)
    gl_rar (fun g d hd => rfl) (fun g d hd => by simp only [R1]; split <;> omega) (papMem_of_globalsOK hpm) f

end PureVeirTest.SimLoopNonVacuity
