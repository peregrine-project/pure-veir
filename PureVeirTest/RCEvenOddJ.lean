import PureVeir
import PureVeirTest.RCUnreachEx

/-!
# Mutual recursion from the pass

The `even`/`odd` on unary naturals (`even x := cases x | z => true | s => odd x.0`, `odd` with
`false` and `even`), here derived from the pass: the source bodies have the source judgment `SrcLJ`
under the specifications of the group (`eoSrc_frag`, one lemma for both, budget
`2 · lnDepth x + 1`); `rcDecl_fragJ` gives the group's hypothesis `KnotDeclJ` for the pass's output
(`knotDeclJ_even`, `knotDeclJ_odd`), and `callSpecC_knot_groupJ` both specifications at every level
of the knot (`callSpecC_knot_evenOddJ`). At `x = z` the `s` alternative, not taken, is derived at
the stand-in environment `[(x, s z)]`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.RCKnotAdd

namespace PureVeirTest.RCEvenOddJ

def evS : Decl .impure := mkD evN xE (eoPreBody xE nE rE tE ciT odN)
def odS : Decl .impure := mkD odN xO (eoPreBody xO nO rO tO ciF evN)
def PS : IProg := IProg.ofDecls [evS, odS]
def PgS : IProg := RC.rcProg PS true
def CE : RC.Ctx := RC.declCtx PS evS true
def CO : RC.Ctx := RC.declCtx PS odS true

/-- The budget: two units per level and one. -/
def BfEO : List IVal → Nat
  | [x] => 2 * lnDepth x + 1
  | _ => 0

theorem ce_facts : CE.isObj nE = true ∧ CE.isObj rE = true ∧ CE.isObj tE = true ∧
    CE.params odN = some [true] := by decide +kernel
theorem co_facts : CO.isObj nO = true ∧ CO.isObj rO = true ∧ CO.isObj tO = true ∧
    CO.params evN = some [true] := by decide +kernel
theorem ce_params : ((declParams evS).all fun z => CE.isObj z) = true := by decide +kernel
theorem co_params : ((declParams odS).all fun z => CO.isObj z) = true := by decide +kernel
theorem ce_live : ((RC.live CE (eoPreBody xE nE rE tE ciT odN)).all fun z =>
    (declParams evS).contains z) = true := by decide +kernel
theorem co_live : ((RC.live CO (eoPreBody xO nO rO tO ciF evN)).all fun z =>
    (declParams odS).contains z) = true := by decide +kernel

theorem sigE : SigT PgS evN (RC.rcDecl PS evS true) [.obj] .obj := ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩
theorem sigO : SigT PgS odN (RC.rcDecl PS odS true) [.obj] .obj := ⟨rfl, ⟨_, rfl⟩, rfl, rfl⟩

variable {R : RtCtx} [NoKinds R] {c : Veir.CallOracle}

theorem src_tags (x n r t : FVarId) (base : CtorInfo) (other : Name) : ∀ (j k : Nat),
    ((#[.ctorAlt ciZ (.let (eoT t base) (.return t)) rfl,
      .ctorAlt ciS (.let (eoN n x) (.let (eoR r n other) (.return r))) rfl] :
      Array (Alt .impure))[j]?.bind ctorTag?) = some k → k < 2 ^ 64 := by
  intro j k h
  rcases j with _ | _ | j
  · simp [ctorTag?, ciZ] at h; omega
  · simp [ctorTag?, ciS] at h; omega
  · simp at h

/-- The `z` alternative: `let t := base; return t`. -/
theorem altZ_src {C : RC.Ctx} {env : PureVeir.Compiler.Env} {ρ : IEnv} {t : FVarId}
    {base : CtorInfo} {B : Nat} (ht0 : env.vars[t]? = none) (hCt : C.isObj t = true)
    (hb : (base.size == 0 && base.usize == 0 && base.ssize == 0) = true) (hc : base.cidx < 2 ^ 63)
    (hB : 1 ≤ B) :
    SrcLJ R PgS c C [] env ρ B (.let (eoT t base) (.return t)) := by
  have hsz : base.size = 0 := by simp at hb; exact hb.1.1
  refine .ctor0 C [] env ρ B (eoT t base) _ base #[] rfl rfl (by simp [hsz]) hb hc ht0 hCt hB
    fun r' => .ret _ _ _ _ _ t r' (.ctor base [] []) (by simp [ctorEnv, eoT])
      (by simp [IEnv.find?_cons, eoT]) trivial

/-- The `s` alternative: `let n := x.0; let r := other n; return r`, under `other`'s
    specification, for `x` bound to `s vn`. -/
theorem altS_src {C : RC.Ctx} {env : PureVeir.Compiler.Env} {ρ : IEnv} {x n r : FVarId}
    {other : Name} {fo : Decl .impure} {q : String} {vn : IVal} {B : Nat}
    (hx : env.vars[x]? = some (q, .obj)) (hn0 : env.vars[n]? = none) (hr0 : env.vars[r]? = none)
    (hrn : (n == r) = false) (hCn : C.isObj n = true) (hCr : C.isObj r = true)
    (hCp : C.params other = some [true]) (hvx : ρ.find? x = some (.ctor ciS [vn] []))
    (hvn : IsLN vn) (hB : BfEO [vn] + 2 ≤ B) (hsig : SigT PgS other fo [.obj] .obj)
    (hspec : CallSpecC R PgS c other 1 BfEO eoPre) :
    SrcLJ R PgS c C [] env ρ B (.let (eoN n x) (.let (eoR r n other) (.return r))) := by
  refine .oproj C [] env ρ B (eoN n x) _ 0 x q ciS [vn] [] vn rfl rfl hx hvx (by decide) rfl hvn.firstClass hn0
    hCn (by omega) fun r₁ => ?_
  have e1 : ({ env with vars := env.vars.insert (eoN n x).fvarId (r₁, .obj) } :
      PureVeir.Compiler.Env).vars[n]? = some (r₁, .obj) := by simp [eoN]
  have hr0' : ({ env with vars := env.vars.insert (eoN n x).fvarId (r₁, .obj) } :
      PureVeir.Compiler.Env).vars[(eoR r n other).fvarId]? = none := by
    simp [eoN, eoR, Std.HashMap.getElem?_insert, hrn, hr0]
  have hρn : IEnv.find? (((eoN n x).fvarId, vn) :: ρ) n = some vn := by
    rw [IEnv.find?_cons]; simp [eoN]
  refine .call _ _ _ _ [n] (B - 1) BfEO eoPre 0 (eoR r n other) _ other #[.fvar n] [vn] fo [.obj]
    [true] rfl rfl rfl (.cons ⟨hρn, hvn.firstClass⟩ .nil)
    (fun z hz => by simp at hz; subst hz; exact ⟨r₁, e1⟩) hsig (by simp) rfl hCp (by simp) hspec
    ⟨vn, rfl, hvn⟩ hr0' (by simpa [eoR] using hCr) (by simp [BfEO] at hB ⊢; omega) fun r₂ w hw => ?_
  exact .ret _ _ _ _ 0 (eoR r n other).fvarId r₂ w (by simp [eoR]) (by simp [IEnv.find?_cons]) hw

/-- `altS_src` with `SrcLJ.callR` (the continuation for the call's results only). -/
theorem altS_srcR {C : RC.Ctx} {env : PureVeir.Compiler.Env} {ρ : IEnv} {x n r : FVarId}
    {other : Name} {fo : Decl .impure} {q : String} {vn : IVal} {B : Nat}
    (hx : env.vars[x]? = some (q, .obj)) (hn0 : env.vars[n]? = none) (hr0 : env.vars[r]? = none)
    (hrn : (n == r) = false) (hCn : C.isObj n = true) (hCr : C.isObj r = true)
    (hCp : C.params other = some [true]) (hvx : ρ.find? x = some (.ctor ciS [vn] []))
    (hvn : IsLN vn) (hB : BfEO [vn] + 2 ≤ B) (hsig : SigT PgS other fo [.obj] .obj)
    (hspec : CallSpecC R PgS c other 1 BfEO eoPre) :
    SrcLJ R PgS c C [] env ρ B (.let (eoN n x) (.let (eoR r n other) (.return r))) := by
  refine .oproj C [] env ρ B (eoN n x) _ 0 x q ciS [vn] [] vn rfl rfl hx hvx (by decide) rfl hvn.firstClass hn0
    hCn (by omega) fun r₁ => ?_
  have e1 : ({ env with vars := env.vars.insert (eoN n x).fvarId (r₁, .obj) } :
      PureVeir.Compiler.Env).vars[n]? = some (r₁, .obj) := by simp [eoN]
  have hr0' : ({ env with vars := env.vars.insert (eoN n x).fvarId (r₁, .obj) } :
      PureVeir.Compiler.Env).vars[(eoR r n other).fvarId]? = none := by
    simp [eoN, eoR, Std.HashMap.getElem?_insert, hrn, hr0]
  have hρn : IEnv.find? (((eoN n x).fvarId, vn) :: ρ) n = some vn := by
    rw [IEnv.find?_cons]; simp [eoN]
  refine .callR _ _ _ _ [n] (B - 1) BfEO eoPre 0 (eoR r n other) _ other #[.fvar n] [vn] fo [.obj]
    [true] rfl rfl rfl (.cons ⟨hρn, hvn.firstClass⟩ .nil)
    (fun z hz => by simp at hz; subst hz; exact ⟨r₁, e1⟩) hsig (by simp) rfl hCp (by simp) hspec
    ⟨vn, rfl, hvn⟩ hr0' (by simpa [eoR] using hCr) (by simp [BfEO] at hB ⊢; omega) fun r₂ w hw _ => ?_
  exact .ret _ _ _ _ 0 (eoR r n other).fvarId r₂ w (by simp [eoR]) (by simp [IEnv.find?_cons]) hw

/-- **The source body of `even` or `odd` has the source judgment** under `other`'s specification,
    for every unary natural `vx`, budget `BfEO [vx]`. -/
theorem eoSrc_frag {C : RC.Ctx} {env : PureVeir.Compiler.Env} {x n r t : FVarId} {base : CtorInfo}
    {other : Name} {fo : Decl .impure} {q : String} {vx : IVal}
    (hx : env.vars[x]? = some (q, .obj)) (hn0 : env.vars[n]? = none) (hr0 : env.vars[r]? = none)
    (ht0 : env.vars[t]? = none) (hrn : (n == r) = false)
    (hCn : C.isObj n = true) (hCr : C.isObj r = true) (hCt : C.isObj t = true)
    (hCp : C.params other = some [true])
    (hb : (base.size == 0 && base.usize == 0 && base.ssize == 0) = true) (hc : base.cidx < 2 ^ 63)
    (hsig : SigT PgS other fo [.obj] .obj) (hspec : CallSpecC R PgS c other 1 BfEO eoPre)
    (hv : IsLN vx) :
    SrcLJ R PgS c C [] env [(x, vx)] (BfEO [vx]) (eoPreBody x n r t base other) := by
  have hρ : ∀ v, IEnv.find? [(x, v)] x = some v := fun v => by simp [IEnv.find?_cons]
  cases hv with
  | z =>
    refine .cases C [] env _ _ _ q ciZ [] [] (.let (eoT t base) (.return t))
      (fun j => if j = 1 then [(x, .ctor ciS [.ctor ciZ [] []] [])] else [(x, .ctor ciZ [] [])])
      (fun j => if j = 1 then BfEO [.ctor ciS [.ctor ciZ [] []] []] else BfEO [.ctor ciZ [] []])
      (fun _ => []) hx (hρ _) (src_tags x n r t base other) rfl
      (altZ_src ht0 hCt hb hc (by simp [BfEO])) ?_
    intro j hj _
    rcases j with _ | _ | j
    · exact altZ_src ht0 hCt hb hc (by simp [BfEO])
    · exact altS_src hx hn0 hr0 hrn hCn hCr hCp (hρ _) IsLN.z (by simp [BfEO, lnDepth]) hsig hspec
    · have : j + 1 + 1 < 2 := hj
      omega
  | @s vn hvn =>
    refine .cases C [] env _ _ _ q ciS [vn] [] (.let (eoN n x) (.let (eoR r n other) (.return r)))
      (fun _ => [(x, .ctor ciS [vn] [])]) (fun _ => BfEO [.ctor ciS [vn] []]) (fun _ => []) hx (hρ _)
      (src_tags x n r t base other) rfl
      (altS_src hx hn0 hr0 hrn hCn hCr hCp (hρ _) hvn (by simp [BfEO, lnDepth]; omega) hsig hspec) ?_
    intro j hj _
    rcases j with _ | _ | j
    · exact altZ_src ht0 hCt hb hc (by simp [BfEO])
    · exact altS_src hx hn0 hr0 hrn hCn hCr hCp (hρ _) hvn (by simp [BfEO, lnDepth]; omega) hsig hspec
    · have : j + 1 + 1 < 2 := hj
      omega

/-- `eoSrc_frag` with `SrcLJ.casesT`: only the taken alternative is derived. -/
theorem eoSrc_fragT {C : RC.Ctx} {env : PureVeir.Compiler.Env} {x n r t : FVarId} {base : CtorInfo}
    {other : Name} {fo : Decl .impure} {q : String} {vx : IVal}
    (hx : env.vars[x]? = some (q, .obj)) (hn0 : env.vars[n]? = none) (hr0 : env.vars[r]? = none)
    (ht0 : env.vars[t]? = none) (hrn : (n == r) = false)
    (hCn : C.isObj n = true) (hCr : C.isObj r = true) (hCt : C.isObj t = true)
    (hCp : C.params other = some [true])
    (hb : (base.size == 0 && base.usize == 0 && base.ssize == 0) = true) (hc : base.cidx < 2 ^ 63)
    (hsig : SigT PgS other fo [.obj] .obj) (hspec : CallSpecC R PgS c other 1 BfEO eoPre)
    (hv : IsLN vx) :
    SrcLJ R PgS c C [] env [(x, vx)] (BfEO [vx]) (eoPreBody x n r t base other) := by
  have hρ : ∀ v, IEnv.find? [(x, v)] x = some v := fun v => by simp [IEnv.find?_cons]
  cases hv with
  | z =>
    exact .casesT C [] env _ _ _ q ciZ [] [] (.let (eoT t base) (.return t)) hx (hρ _)
      (src_tags x n r t base other) rfl (altZ_src ht0 hCt hb hc (by simp [BfEO]))
  | @s vn hvn =>
    exact .casesT C [] env _ _ _ q ciS [vn] [] (.let (eoN n x) (.let (eoR r n other) (.return r))) hx
      (hρ _) (src_tags x n r t base other) rfl
      (altS_src hx hn0 hr0 hrn hCn hCr hCp (hρ _) hvn (by simp [BfEO, lnDepth]; omega) hsig hspec)

/-! ## A source derivation from an evaluation (`srcLJ_of_evalD`)

A body without calls, `cases x | z => return x | s => let n := x.0; return n`, in a program
without declarations: the hypotheses of `srcLJ_of_evalD` on the callees hold vacuously, and its
derivation follows the evaluation at `x = s z` with the budget `costCode` (one projection). -/

def P0 : IProg := { decl? := fun _ => none, prim? := fun _ => none }

def body0 : Code .impure :=
  .cases (.mk `tobj (.const `tobj []) xE #[.ctorAlt ciZ (.return xE) rfl,
    .ctorAlt ciS (.let (eoN nE xE) (.return nE)) rfl])

def env0 : PureVeir.Compiler.Env := { vars := (∅ : Std.HashMap FVarId (String × RTy)).insert xE ("x0", .obj) }

def v1 : IVal := .ctor ciS [.ctor ciZ [] []] []

theorem body0_eval : evalCode P0 3 [(xE, v1)] body0 = .ok (.ctor ciZ [] []) := by rfl

theorem body0_cost : costCode P0 3 [(xE, v1)] body0 = 1 := by rfl

def alts0 : Array (Alt .impure) :=
  #[.ctorAlt ciZ (.return xE) rfl, .ctorAlt ciS (.let (eoN nE xE) (.return nE)) rfl]

theorem body0_tags : ∀ (j k : Nat), (alts0[j]?.bind ctorTag?) = some k → k < 2 ^ 64 := by
  intro j k h
  rcases j with _ | _ | j
  · simp [alts0, ctorTag?, ciZ] at h; omega
  · simp [alts0, ctorTag?, ciS] at h; omega
  · simp [alts0] at h

theorem env0_n : env0.vars[nE]? = none := by
  simp [env0, Std.HashMap.getElem?_insert, nE, xE]

theorem body0_dsyn : DSyn P0 CE env0 body0 := by
  refine .cases _ _ body0_tags ?_
  show ∀ a ∈ alts0.toList, DSyn P0 CE env0 a.getCode
  intro a ha
  simp only [alts0, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact .ret _ _
  · exact .oproj _ (eoN nE xE) _ 0 xE rfl rfl env0_n ce_facts.1 fun r => .ret _ _

theorem body0_inv : EnvInv env0 [(xE, v1)] := by
  intro x v h
  rw [IEnv.find?_cons] at h
  by_cases hx : xE = x
  · subst hx
    simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
    subst h
    refine ⟨.ctor _ _ _ (by decide) ?_, "x0", by simp [env0]⟩
    intro o ho
    simp only [List.mem_singleton] at ho
    subst ho
    exact .ctor _ _ _ (by decide) (fun _ h => by cases h)
  · simp [beq_false_of_ne hx, IEnv.find?] at h

/-- **The derivation of `body0` from its evaluation** (`srcLJ_of_evalD`), budget `1`. -/
theorem body0_srcLJ (R : RtCtx) [NoKinds R] (c : Veir.CallOracle) :
    SrcLJ R P0 c CE [] env0 [(xE, v1)] 1 body0 := by
  rw [← body0_cost]
  exact srcLJ_of_evalD (Pre := fun _ _ => True) (fun _ _ _ _ _ _ h => absurd h.1 (by simp [P0]))
    (fun _ _ _ h => absurd h.1 (by simp [P0])) (fun _ _ _ _ _ _ _ _ _ => trivial) 3 env0 _ body0 _
    body0_dsyn body0_inv body0_eval

/-- The pass's output, in the form of `rcDecl_eq`. -/
def evD : Decl .impure := { evS with value := .code (altTail CE (declParams evS) (eoPreBody xE nE rE tE ciT odN)) }
def odD : Decl .impure := { odS with value := .code (altTail CO (declParams odS) (eoPreBody xO nO rO tO ciF evN)) }

theorem hdE : PgS.decl? evN = some evD := by
  rw [show PgS.decl? evN = some (RC.rcDecl PS evS true) from rfl,
    rcDecl_eq rfl (List.all_eq_true.1 ce_params)]
  rfl

theorem hdO : PgS.decl? odN = some odD := by
  rw [show PgS.decl? odN = some (RC.rcDecl PS odS true) from rfl,
    rcDecl_eq rfl (List.all_eq_true.1 co_params)]
  rfl

theorem evD_self : hasSelfTail evD.name (altTail CE (declParams evS) (eoPreBody xE nE rE tE ciT odN)) =
    false := by decide +kernel
theorem odD_self : hasSelfTail odD.name (altTail CO (declParams odS) (eoPreBody xO nO rO tO ciF evN)) =
    false := by decide +kernel

theorem env1 (x : FVarId) (k : Nat) :
    ({ vars := foldVars ((mkD evN x (.return x)).params.toList.zip
      (((List.range' k 1).map (nm "x")).zip [RTy.obj])) ∅ } : PureVeir.Compiler.Env).vars =
      (∅ : Std.HashMap FVarId (String × RTy)).insert x (nm "x" k, .obj) := rfl

open Veir in
theorem knotDeclJ_even {T : MTy → TypeAttr} {N : Bool} {fns : List (ByteArray × Nat × MFunc)}
    {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc} {fuel : Nat}
    (hc : PureVeir.Compiler.compileDecl PgS ms evD N = .ok (fn, ms'))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr evN))) =
      some (sym (mangle (nameStr evN)), fuel, fn)) :
    KnotDeclJ T R PgS N fns [evN, odN] (fun _ => 1) (fun _ => BfEO) (fun _ => eoPre) evN := by
  obtain ⟨h1, h2, h3, h4⟩ := eo_syms evN (.inl symE)
  refine ⟨evD, fn, _, [.obj], ms, ms', fuel, hdE, rfl, rfl, by simp, rfl, evD_self, eo_nodup _ _ _, hc,
    hf, h1, h2, h3, h4, rfl, ?_⟩
  intro c hspecs Tx vs _ _ hpre k
  obtain ⟨v, rfl, hv⟩ := hpre
  obtain ⟨hCn, hCr, hCt, hCp⟩ := ce_facts
  have hM : (paramEnv evS [.obj] k).vars =
      (∅ : Std.HashMap FVarId (String × RTy)).insert xE (nm "x" k, .obj) := rfl
  have hxn : (xE == nE) = false := by decide
  have hxr : (xE == rE) = false := by decide
  have hxt : (xE == tE) = false := by decide
  exact rcDecl_fragJ (P := PS) (d := evS) (b := eoPreBody xE nE rE tE ciT odN) rfl (by simp)
    (eo_nodup _ _ _) (List.all_eq_true.1 ce_params)
    (fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 ce_live z hz))
    (eoSrc_frag (q := nm "x" k) (by rw [hM]; simp) (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxn])
      (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxr])
      (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxt]) (by decide) hCn hCr hCt hCp
      (by decide) (by decide) sigO (hspecs odN (by simp)) hv)

open Veir in
theorem knotDeclJ_odd {T : MTy → TypeAttr} {N : Bool} {fns : List (ByteArray × Nat × MFunc)}
    {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc} {fuel : Nat}
    (hc : PureVeir.Compiler.compileDecl PgS ms odD N = .ok (fn, ms'))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr odN))) =
      some (sym (mangle (nameStr odN)), fuel, fn)) :
    KnotDeclJ T R PgS N fns [evN, odN] (fun _ => 1) (fun _ => BfEO) (fun _ => eoPre) odN := by
  obtain ⟨h1, h2, h3, h4⟩ := eo_syms odN (.inr symO)
  refine ⟨odD, fn, _, [.obj], ms, ms', fuel, hdO, rfl, rfl, by simp, rfl, odD_self, eo_nodup _ _ _, hc,
    hf, h1, h2, h3, h4, rfl, ?_⟩
  intro c hspecs Tx vs _ _ hpre k
  obtain ⟨v, rfl, hv⟩ := hpre
  obtain ⟨hCn, hCr, hCt, hCp⟩ := co_facts
  have hM : (paramEnv odS [.obj] k).vars =
      (∅ : Std.HashMap FVarId (String × RTy)).insert xO (nm "x" k, .obj) := rfl
  have hxn : (xO == nO) = false := by decide
  have hxr : (xO == rO) = false := by decide
  have hxt : (xO == tO) = false := by decide
  exact rcDecl_fragJ (P := PS) (d := odS) (b := eoPreBody xO nO rO tO ciF evN) rfl (by simp)
    (eo_nodup _ _ _) (List.all_eq_true.1 co_params)
    (fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 co_live z hz))
    (eoSrc_frag (q := nm "x" k) (by rw [hM]; simp) (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxn])
      (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxr])
      (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxt]) (by decide) hCn hCr hCt hCp
      (by decide) (by decide) sigE (hspecs evN (by simp)) hv)

-- `compileDecl` emits functions for the pass's output.
#guard [evD, odD].all fun d => match PureVeir.Compiler.compileDecl PgS {} d false with
  | .ok _ => true
  | .error _ => false

open Veir in
/-- **`even` and `odd` from the pass satisfy their specifications at every level of the knot**
    (mutual recursion, `callSpecC_knot_groupJ`), budget `2 · lnDepth x + 1`, precondition `eoPre`;
    the group's hypothesis from the pass (`rcDecl_fragJ` of `eoSrc_frag`). -/
theorem callSpecC_knot_evenOddJ [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat) {N : Bool}
    {msE msE' msO msO' : PureVeir.Compiler.ModState} {fnE fnO : MFunc}
    (hcE : PureVeir.Compiler.compileDecl PgS msE evD N = .ok (fnE, msE'))
    (hcO : PureVeir.Compiler.compileDecl PgS msO odD N = .ok (fnO, msO')) (hN : N = false)
    (fuelE fuelO : Nat) :
    ∀ n, ∀ g ∈ [evN, odN], CallSpecC R PgS (knotRC T fi [(sym (mangle (nameStr evN)), fuelE, fnE),
      (sym (mangle (nameStr odN)), fuelO, fnO)] n) g 1 BfEO eoPre := by
  refine callSpecC_knot_groupJ (N := N) hT8 hT hT16 hT64 hTp fi _ [evN, odN] (fun _ => 1)
    (fun _ => BfEO) (fun _ => eoPre) hN ?_
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact knotDeclJ_even (fuel := fuelE) hcE (by simp)
  · refine knotDeclJ_odd (fuel := fuelO) hcO ?_
    rw [symE, symO]
    have hne : (sym "PureVeirTest.RCKnotAdd.even" == sym "PureVeirTest.RCKnotAdd.odd") = false := by
      decide
    simp [List.find?, hne]

open Veir in
/-- `knotDeclJ_of_src` (the generic form of `knotDeclJ_even`) applies to `even`: its hypotheses
    are the facts of the source declaration, `compileDecl`'s success and the source judgment. -/
theorem knotDeclJ_even_of_src {T : MTy → TypeAttr} {N : Bool} {fns : List (ByteArray × Nat × MFunc)}
    {ms ms' : PureVeir.Compiler.ModState} {fn : MFunc} {fuel : Nat}
    (hc : PureVeir.Compiler.compileDecl PgS ms (RC.rcDecl PS evS true) N = .ok (fn, ms'))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr evN))) =
      some (sym (mangle (nameStr evN)), fuel, fn)) :
    KnotDeclJ T R PgS N fns [evN, odN] (fun _ => 1) (fun _ => BfEO) (fun _ => eoPre) evN := by
  obtain ⟨h1, h2, h3, h4⟩ := eo_syms evN (.inl symE)
  obtain ⟨hCn, hCr, hCt, hCp⟩ := ce_facts
  refine knotDeclJ_of_src (P := PS) (d := evS) (b := eoPreBody xE nE rE tE ciT odN) (tys := [.obj])
    rfl rfl rfl (by simp) rfl (eo_nodup _ _ _) (List.all_eq_true.1 ce_params)
    (fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 ce_live z hz)) evD_self hc hf h1 h2 h3 h4
    rfl ?_
  intro c hspecs vs _ _ hpre k
  obtain ⟨v, rfl, hv⟩ := hpre
  have hM : (paramEnv evS [.obj] k).vars =
      (∅ : Std.HashMap FVarId (String × RTy)).insert xE (nm "x" k, .obj) := rfl
  have hxn : (xE == nE) = false := by decide
  have hxr : (xE == rE) = false := by decide
  have hxt : (xE == tE) = false := by decide
  exact eoSrc_frag (q := nm "x" k) (by rw [hM]; simp) (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxn])
    (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxr])
    (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxt]) (by decide) hCn hCr hCt hCp
    (by decide) (by decide) sigO (hspecs odN (by simp)) hv

/-! ## The whole program from the evaluation (`callSpecC_knot_evalD`)

`even` and `odd` are in the fragment `DSyn` (`cases`, a nullary constructor, a projection, a
call). `callSpecC_knot_evalD` gives both specifications at every level of the knot with the
budget `costF PS` of the evaluation and the precondition "the call returns, on constructor
values": no source derivation, budget or precondition is supplied. -/

theorem PS_primErase : RCPass.PrimErase PS := ⟨fun _ _ _ h => by simp [PS, IProg.ofDecls] at h⟩

theorem eraseRC_eoPreBody (x n r t : FVarId) (base : CtorInfo) (other : Name) :
    RC.eraseRC (eoPreBody x n r t base other) = eoPreBody x n r t base other := by
  simp [eoPreBody, RC.eraseRC, eoT, eoN, eoR, Cases.updateAlts]
  show Array.map (fun x => RC.altWith x (RC.eraseRC x.getCode)) #[_, _] = _
  simp [RC.altWith, RC.eraseRC, Alt.getCode]

theorem PS_noRC : RCPass.NoRC PS := by
  intro f d h
  obtain ⟨hm, -⟩ := IProg.ofDecls_decl h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp only [RCPass.eraseDecl, evS, odS, mkD, eraseRC_eoPreBody]

theorem eo_hgs : ∀ f fd ps, SigT PgS f fd ps .obj → f ∈ [evN, odN] ∧ (fun _ => 1) f = ps.length := by
  intro f fd ps hs
  obtain ⟨hd, -, hps, -⟩ := hs
  cases h : PS.decl? f with
  | none =>
    have : PgS.decl? f = none := by show (PS.decl? f).map _ = none; rw [h]; rfl
    rw [this] at hd; cases hd
  | some d' =>
    have e : PgS.decl? f = some (RC.rcDecl PS d' true) := by show (PS.decl? f).map _ = _; rw [h]; rfl
    rw [e] at hd
    cases hd
    obtain ⟨hm, hn⟩ := IProg.ofDecls_decl h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rw [sigE.2.2.1] at hps; cases hps; subst hn; exact ⟨by simp [evS, mkD], rfl⟩
    · rw [sigO.2.2.1] at hps; cases hps; subst hn; exact ⟨by simp [odS, mkD], rfl⟩

theorem eo_dsyn {C : RC.Ctx} {x n r t : FVarId} {base : CtorInfo} {other : Name} {fo : Decl .impure}
    {env : PureVeir.Compiler.Env}
    (hn0 : env.vars[n]? = none) (hr0 : env.vars[r]? = none) (ht0 : env.vars[t]? = none)
    (hrn : (n == r) = false) (hCn : C.isObj n = true) (hCr : C.isObj r = true) (hCt : C.isObj t = true)
    (hCp : C.params other = some [true]) (hb : base.size = 0 ∧ base.usize = 0 ∧ base.ssize = 0)
    (hc : base.cidx < 245) (hsig : SigT PgS other fo [.obj] .obj) :
    DSyn PgS C env (eoPreBody x n r t base other) := by
  refine .cases _ _ (src_tags x n r t base other) ?_
  show ∀ a ∈ (#[.ctorAlt ciZ (.let (eoT t base) (.return t)) rfl,
    .ctorAlt ciS (.let (eoN n x) (.let (eoR r n other) (.return r))) rfl] : Array (Alt .impure)).toList,
    DSyn PgS C env a.getCode
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact .ctor0 _ (eoT t base) _ base #[] rfl rfl rfl hb.1 hb.2.1 hb.2.2 hc ht0 hCt fun _ => .ret _ _
  · refine .oproj _ (eoN n x) _ 0 x rfl rfl hn0 hCn fun r₁ => ?_
    refine .call _ (eoR r n other) _ other #[.fvar n] [n] fo [.obj] [true] rfl rfl rfl hsig (by simp) rfl
      hCp (by simp) ?_ hCr fun _ => .ret _ _
    simp [eoN, eoR, Std.HashMap.getElem?_insert, hrn, hr0]

theorem rcDecl_evS : RC.rcDecl PS evS true = evD := by
  rw [rcDecl_eq rfl (List.all_eq_true.1 ce_params)]; rfl

theorem rcDecl_odS : RC.rcDecl PS odS true = odD := by
  rw [rcDecl_eq rfl (List.all_eq_true.1 co_params)]; rfl

open Veir in
/-- **`even` and `odd` through the knot from their evaluation** (`callSpecC_knot_evalD`): the same
    hypotheses as `callSpecC_knot_evenOddJ` (the compilation runs), budget `costF PS`. -/
theorem callSpecC_knot_evenOdd_evalD [OvfRt] {T : MTy → TypeAttr} {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat) {N : Bool}
    {msE msE' msO msO' : PureVeir.Compiler.ModState} {fnE fnO : MFunc}
    (hcE : PureVeir.Compiler.compileDecl PgS msE evD N = .ok (fnE, msE'))
    (hcO : PureVeir.Compiler.compileDecl PgS msO odD N = .ok (fnO, msO')) (hN : N = false)
    (fuelE fuelO : Nat) :
    ∀ n, ∀ g ∈ [evN, odN], CallSpecC R PgS (knotRC T fi [(sym (mangle (nameStr evN)), fuelE, fnE),
      (sym (mangle (nameStr odN)), fuelO, fnO)] n) g 1 (costF PS g)
      (fun vs => (∃ n w, callDecl PS n g vs = .ok w) ∧ ∀ v ∈ vs, CVal v) := by
  refine callSpecC_knot_evalD hT8 hT hT16 hT64 hTp fi hN PS_primErase PS_noRC _ [evN, odN] (fun _ => 1)
    eo_hgs ?_
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  have hxn : (xE == nE) = false := by decide
  have hxr : (xE == rE) = false := by decide
  have hxt : (xE == tE) = false := by decide
  have hyn : (xO == nO) = false := by decide
  have hyr : (xO == rO) = false := by decide
  have hyt : (xO == tO) = false := by decide
  rcases hg with rfl | rfl
  · obtain ⟨h1, h2, h3, h4⟩ := eo_syms evN (.inl symE)
    obtain ⟨hCn, hCr, hCt, hCp⟩ := ce_facts
    refine ⟨evS, _, [.obj], fnE, msE, msE', fuelE, rfl, rfl, rfl, by simp, rfl, eo_nodup _ _ _,
      List.all_eq_true.1 ce_params, fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 ce_live z hz),
      evD_self, by rw [rcDecl_evS]; exact hcE, by simp, h1, h2, h3, h4, rfl, fun k => ?_⟩
    have hM : (paramEnv evS [.obj] k).vars =
        (∅ : Std.HashMap FVarId (String × RTy)).insert xE (nm "x" k, .obj) := rfl
    exact eo_dsyn (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxn])
      (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxr]) (by rw [hM]; simp [Std.HashMap.getElem?_insert, hxt])
      (by decide) hCn hCr hCt hCp ⟨rfl, rfl, rfl⟩ (by decide) sigO
  · obtain ⟨h1, h2, h3, h4⟩ := eo_syms odN (.inr symO)
    obtain ⟨hCn, hCr, hCt, hCp⟩ := co_facts
    refine ⟨odS, _, [.obj], fnO, msO, msO', fuelO, rfl, rfl, rfl, by simp, rfl, eo_nodup _ _ _,
      List.all_eq_true.1 co_params, fun z hz => List.contains_iff_mem.1 (List.all_eq_true.1 co_live z hz),
      odD_self, by rw [rcDecl_odS]; exact hcO, ?_, h1, h2, h3, h4, rfl, fun k => ?_⟩
    · rw [symE, symO]
      have hne : (sym "PureVeirTest.RCKnotAdd.even" == sym "PureVeirTest.RCKnotAdd.odd") = false := by
        decide
      simp [List.find?, hne]
    · have hM : (paramEnv odS [.obj] k).vars =
          (∅ : Std.HashMap FVarId (String × RTy)).insert xO (nm "x" k, .obj) := rfl
      exact eo_dsyn (by rw [hM]; simp [Std.HashMap.getElem?_insert, hyn])
        (by rw [hM]; simp [Std.HashMap.getElem?_insert, hyr]) (by rw [hM]; simp [Std.HashMap.getElem?_insert, hyt])
        (by decide) hCn hCr hCt hCp ⟨rfl, rfl, rfl⟩ (by decide) sigE

end PureVeirTest.RCEvenOddJ
