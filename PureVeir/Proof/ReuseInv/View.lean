module

public import PureVeir.Proof.RCBorrowCall
public import PureVeir.Proof.RCApp
public import PureVeir.Theory.Frame
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The generalised view relation of the post-condition

The owned-only post-condition (`CntPost`) requires the final view to extend the start view
(`Extends M m₀`: every byte of every live heap object of `M` unchanged). A reuse in place writes
into an object of the start view (`reuse_not_extends`), so no code with a reuse meets it. The
generalisation here keeps only what a caller uses of `Extends`: the object records, the global
symbols, and the values related at the references held by the callers.

* `RCVal v`: the values of the owned-only fragments (constructor tags below `245`, no scalar fields,
  numbers below `2^63`, closures of such values).
* `ExtendsV R T M m`: the heap objects of `M` and the global symbols are unchanged, and every
  `RCVal` value related on `M` at an address of `T` is related on `m`. An update in place of an
  object that no reference of `T` reaches keeps it.
* `Extends.toV`: the owned-only relation is a case. Composition: `ExtendsV.ext_left`, `ExtendsV.ext_right`,
  `ExtendsV.trans`, `ExtendsV.mono_T`; `GlobalsOK.extV`.
* `CntPostV`: the owned-only post-condition with `Extends M m₀` replaced by `ExtendsV R Tx M m₀`
  (`Tx`: the references of the callers). `CntPost.toV`, `CntPostE.toV`.
* `CallSpecCV`, `CallSpecCBV`, `ApplySpecCV`: the owned-only, the borrowing and the closure-counting callee
  specifications with the generalised view relation; `CallSpecC.toV`, `CallSpecCB.toV`,
  `ApplySpecC.toV`: every specification of the old form is one of the new form.
* `RObj.noJp`: a related value contains no join point (for the frame lemma of the λpure
  interpreter, `PureVeir.Theory.Frame`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The values of the fragments -/

mutual
/-- The values of the owned-only fragments: constructors with tags below `245` and object fields only,
    numbers below `2^63` (boxes), closures of such values. -/
def RCVal : IVal → Prop
  | .erased => True
  | .num n => n < 2 ^ 63
  | .str _ => False
  | .ctor i os sc => i.cidx < 245 ∧ i.usize = 0 ∧ i.ssize = 0 ∧ sc = [] ∧ RCVals os
  | .pap _ us => RCVals us
  | .jp .. => False
/-- `RCVal` of every element. -/
def RCVals : List IVal → Prop
  | [] => True
  | v :: vs => RCVal v ∧ RCVals vs
end

theorem RCVals_iff : ∀ (vs : List IVal), RCVals vs ↔ ∀ v ∈ vs, RCVal v
  | [] => by simp [RCVals]
  | v :: vs => by rw [RCVals, RCVals_iff vs]; simp

/-! ## The generalised view relation -/

/-- **The view relation of the generalised post-condition**: the heap objects of `M` and the
    global symbols are those of `m`, and every value of the fragments related on `M` at an
    address of `T` (the references held by the callers) is related on `m`. -/
structure ExtendsV (R : RtCtx) (T : List Nat) (M m : MemoryState) : Prop where
  objects : ∀ (i : Nat) (o : MemoryObject), M.objects[i]? = some o → o.frame = none →
    m.objects[i]? = some o
  globalAt : ∀ (p : Pointer) (s : ByteArray), M.globalAt? p = some s → m.globalAt? p = some s
  globals : m.globals = M.globals
  vals : ∀ (v : IVal) (a : Nat), a ∈ T → RCVal v → RObj R M v a → RObj R m v a

section
variable {R : RtCtx} {T T' : List Nat} {M m m₁ m₂ : MemoryState}

/-- The owned-only view relation is a case of the generalised one. -/
theorem Extends.toV (he : Extends M m) (R : RtCtx) (T : List Nat) : ExtendsV R T M m :=
  ⟨he.objects, he.globalAt, he.globals, fun v a _ _ h => RObj_mono_ext he v a h⟩

theorem ExtendsV.refl (R : RtCtx) (T : List Nat) (m : MemoryState) : ExtendsV R T m m :=
  (Extends.refl m).toV R T

theorem ExtendsV.ext_left (h1 : Extends M m₁) (h2 : ExtendsV R T m₁ m₂) : ExtendsV R T M m₂ :=
  ⟨fun i o hi hf => h2.objects i o (h1.objects i o hi hf) hf,
    fun p s h => h2.globalAt p s (h1.globalAt p s h), h2.globals.trans h1.globals,
    fun v a ha hv h => h2.vals v a ha hv (RObj_mono_ext h1 v a h)⟩

theorem ExtendsV.ext_right (h1 : ExtendsV R T M m₁) (h2 : Extends m₁ m₂) : ExtendsV R T M m₂ :=
  ⟨fun i o hi hf => h2.objects i o (h1.objects i o hi hf) hf,
    fun p s h => h2.globalAt p s (h1.globalAt p s h), h2.globals.trans h1.globals,
    fun v a ha hv h => RObj_mono_ext h2 v a (h1.vals v a ha hv h)⟩

/-- Fewer protected references. -/
theorem ExtendsV.mono_T (h : ExtendsV R T' M m) (hT : ∀ a ∈ T, a ∈ T') : ExtendsV R T M m :=
  ⟨h.objects, h.globalAt, h.globals, fun v a ha hv hr => h.vals v a (hT a ha) hv hr⟩

/-- Composition: the second step protects (at least) the references of the first. -/
theorem ExtendsV.trans (h1 : ExtendsV R T M m₁) (hT : ∀ a ∈ T, a ∈ T') (h2 : ExtendsV R T' m₁ m₂) :
    ExtendsV R T M m₂ :=
  ⟨fun i o hi hf => h2.objects i o (h1.objects i o hi hf) hf,
    fun p s h => h2.globalAt p s (h1.globalAt p s h), h2.globals.trans h1.globals,
    fun v a ha hv h => h2.vals v a (hT a ha) hv (h1.vals v a ha hv h)⟩

end

/-- The global objects stay in place under a relation that keeps the heap objects and the global
    symbols. -/
theorem GlobalsOK.of_objects {m m' : MemoryState} (h : GlobalsOK m)
    (hobj : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → o.frame = none →
      m'.objects[i]? = some o)
    (hg : m'.globals = m.globals) : GlobalsOK m' := by
  have h1 : ∀ (s : ByteArray) (i : Nat), m'.globals[s]? = some i →
      ∃ o : MemoryObject, m.objects[i]? = some o ∧ o.frame = none ∧ m'.objects[i]? = some o := by
    intro s i hi
    rw [hg] at hi
    obtain ⟨o, ho, hf⟩ := h.1 s i hi
    exact ⟨o, ho, hf, hobj i o ho hf⟩
  refine ⟨fun s i hi => ?_, fun s i o s' i' o' hi ho hi' ho' hb => ?_⟩
  · obtain ⟨o, -, hf, ho'⟩ := h1 s i hi
    exact ⟨o, ho', hf⟩
  · obtain ⟨o₁, ho₁, -, ho₁'⟩ := h1 s i hi
    obtain ⟨o₂, ho₂, -, ho₂'⟩ := h1 s' i' hi'
    have e1 : o = o₁ := by rw [ho₁'] at ho; exact (Option.some.inj ho).symm
    have e2 : o' = o₂ := by rw [ho₂'] at ho'; exact (Option.some.inj ho').symm
    rw [hg] at hi hi'
    exact h.2 s i o₁ s' i' o₂ hi ho₁ hi' ho₂ (by rw [← e1, ← e2]; exact hb)

theorem GlobalsOK.extV {R : RtCtx} {T : List Nat} {m m' : MemoryState} (h : GlobalsOK m)
    (he : ExtendsV R T m m') : GlobalsOK m' :=
  h.of_objects he.objects he.globals

/-! ## The generalised post-condition -/

/-- **The generalised post-condition of code** with λpure result `w`: the owned-only `CntPost` with the
    view relation `ExtendsV R Tx M m₀` (the values at the callers' references `Tx` stay related)
    in place of `Extends M m₀`. -/
def CntPostV (R : RtCtx) (M : MemoryState) (U : List CEnt) (Tx : List Nat) (Bk : Nat) (w : IVal) :
    RuntimeValue → MemoryState → Prop :=
  fun rv m => ∃ p, rv = .addr (.val ⟨UInt64.ofNat p⟩) ∧ p < 2 ^ 64 ∧
    CMem U (fun m₀ => Rv R m₀ .obj w rv ∧ ExtendsV R Tx M m₀) (p :: Tx) [] Bk m

/-- The generalised post-condition with the universe existential. -/
def CntPostVE (R : RtCtx) (M : MemoryState) (Tx : List Nat) (Bk : Nat) (w : IVal) :
    RuntimeValue → MemoryState → Prop :=
  fun rv m => ∃ U, CntPostV R M U Tx Bk w rv m

/-- **The owned-only post-condition implies the generalised one.** -/
theorem CntPost.toV {R : RtCtx} {M : MemoryState} {U : List CEnt} {Tx : List Nat} {Bk : Nat}
    {w : IVal} {rv : RuntimeValue} {m : MemoryState} (h : CntPost R M U Tx Bk w rv m) :
    CntPostV R M U Tx Bk w rv m := by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, h3.imp fun m₀ hm => ⟨hm.1, hm.2.toV R Tx⟩⟩

theorem CntPostE.toV {R : RtCtx} {M : MemoryState} {Tx : List Nat} {Bk : Nat} {w : IVal}
    {rv : RuntimeValue} {m : MemoryState} (h : CntPostE R M Tx Bk w rv m) :
    CntPostVE R M Tx Bk w rv m := by
  obtain ⟨U, h⟩ := h
  exact ⟨U, h.toV⟩

theorem CntPostV.budget {R : RtCtx} {M : MemoryState} {U : List CEnt} {Tx : List Nat} {B B' : Nat}
    {w : IVal} {rv : RuntimeValue} {m : MemoryState} (h : CntPostV R M U Tx B w rv m) (hB : B' ≤ B) :
    CntPostV R M U Tx B' w rv m := by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, h3.budget hB⟩

/-- A post-condition on a later start view: the step from `M` to `M'` protects the callers'
    references `Tx`. -/
theorem CntPostV.restart {R : RtCtx} {M M' : MemoryState} {U : List CEnt} {Tx : List Nat}
    {Bk : Nat} {w : IVal} {rv : RuntimeValue} {m : MemoryState} (h : CntPostV R M' U Tx Bk w rv m)
    (hM : ExtendsV R Tx M M') : CntPostV R M U Tx Bk w rv m := by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, h3.imp fun m₀ hm => ⟨hm.1, hM.trans (fun a ha => ha) hm.2⟩⟩

theorem CntPostVE.restart {R : RtCtx} {M M' : MemoryState} {Tx : List Nat} {Bk : Nat} {w : IVal}
    {rv : RuntimeValue} {m : MemoryState} (h : CntPostVE R M' Tx Bk w rv m)
    (hM : ExtendsV R Tx M M') : CntPostVE R M Tx Bk w rv m := by
  obtain ⟨U, h⟩ := h
  exact ⟨U, h.restart hM⟩

/-! ## The generalised callee specifications -/

variable {call : CallOracle}

/-- **The owned-only callee specification with the generalised view relation** (`CallSpecC` with
    `ExtendsV R Tx m₀ m₀'` for `Extends m₀ m₀'`): the callee may update in place the objects that
    no reference of the caller `Tx` reaches. -/
structure CallSpecCV (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (n : Nat)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
      (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = n →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → CHeap U m G (as ++ Tx) → CClosed G (as ++ Tx) →
    total G (as ++ Tx) + (Bf vs + k) < 2 ^ 32 → Pre vs →
    OkOrFail (call (sym (mangle (nameStr f)))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ ExtendsV R Tx m₀ m₀' ∧
          RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- **Every the owned-only development callee specification is one of the generalised form.** -/
theorem CallSpecC.toV {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CallSpecC R Pg call f n Bf Pre) : CallSpecCV R Pg call f n Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre => ?_⟩
  refine (h.spec U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr, hp, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr, hp, U', m₀', D', G', hv', hinv', hext.toV R Tx, hrw, hch', hcl', hbud'⟩

/-- **The borrowing callee specification with the generalised view relation.** The borrowed
    arguments are among the caller's references `Tx`, so they are protected. -/
structure CallSpecCBV (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (fl : List Bool)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
      (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = fl.length →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → (∀ a ∈ selF fl as, a % 2 = 1 ∨ a ∈ Tx) →
    CHeap U m G (selT fl as ++ Tx) → CClosed G (selT fl as ++ Tx) →
    total G (selT fl as ++ Tx) + (Bf vs + k) < 2 ^ 32 → Pre vs →
    OkOrFail (call (sym (mangle (nameStr f)))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ ExtendsV R Tx m₀ m₀' ∧
          RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- **Every the borrowing development callee specification is one of the generalised form.** -/
theorem CallSpecCB.toV {R : RtCtx} {Pg : IProg} {f : Name} {fl : List Bool} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CallSpecCB R Pg call f fl Bf Pre) :
    CallSpecCBV R Pg call f fl Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hsel hch hcl hbud hpre => ?_⟩
  refine (h.spec U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hsel hch hcl hbud hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr, hp, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr, hp, U', m₀', D', G', hv', hinv', hext.toV R Tx, hrw, hch', hcl', hbud'⟩

/-- The generalised specification with all parameters owned is the generalised the owned-only development one. -/
theorem CallSpecCV.toB {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CallSpecCV R Pg call f n Bf Pre) :
    CallSpecCBV R Pg call f (List.replicate n true) Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has _ hch hcl hbud hpre => ?_⟩
  have hn' : as.length = n := by simpa using hn
  rw [selT_replicate' hn'] at hch hcl hbud
  exact h.spec U G as Tx vs k m m₀ D hv hinv hgl hvl hn' hrel has hch hcl hbud hpre

/-- **The closure-counting specification of `pg_apply_1` with the generalised view relation.** -/
structure ApplySpecCV (R : RtCtx) (Pg : IProg) (call : CallOracle) (Bf : IVal → IVal → Nat)
    (Pre : IVal → IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (c x : Nat) (Tx : List Nat) (vc vx : IVal) (k : Nat)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ →
    RObj R m₀ vc c → RObj R m₀ vx x → c < 2 ^ 64 → x < 2 ^ 64 →
    CHeap U m G (c :: x :: Tx) → CClosed G (c :: x :: Tx) →
    total G (c :: x :: Tx) + (Bf vc vx + k) < 2 ^ 32 → Pre vc vx →
    OkOrFail (call (sym "pg_apply_1")
        #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat x⟩)] m)
      fun r => ∃ w, (∃ n, applyVal Pg n vc [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ ExtendsV R Tx m₀ m₀' ∧
          RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- **Every the closure-counting development application specification is one of the generalised form.** -/
theorem ApplySpecC.toV {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat} {Pre : IVal → IVal → Prop}
    (h : ApplySpecC R Pg call Bf Pre) : ApplySpecCV R Pg call Bf Pre := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  refine (h.spec U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr, hp, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr, hp, U', m₀', D', G', hv', hinv', hext.toV R Tx, hrw, hch', hcl', hbud'⟩

/-! ## Related values have no join points -/

mutual
theorem RObj.noJp {R : RtCtx} [NoKinds R] {m : MemoryState} : ∀ (v : IVal) (a : Nat), RObj R m v a → NoJp v
  | .erased, _, _ => .erased
  | .num n, _, _ => .num n
  | .str _, _, h => by rw [RObj] at h; exact h.elim
  | .ctor i os sc, _, h => by
    rw [RObj_ctorN] at h
    rcases h with ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, h4, -⟩
    · exact .ctor i [] sc .nil
    · exact .ctor i os sc (RFields.noJp os _ h4)
  | .pap f us, _, h => by
    rw [RObj] at h
    exact .pap f us (RFields.noJp us _ h.2.1)
  | .jp .., _, h => by rw [RObj] at h; exact h.elim
theorem RFields.noJp {R : RtCtx} [NoKinds R] {m : MemoryState} : ∀ (vs : List IVal) (a : Nat),
    RFields R m vs a → NoJps vs
  | [], _, _ => .nil
  | v :: vs, a, h => by
    rw [RFields] at h
    obtain ⟨⟨q, -, hr⟩, hs⟩ := h
    exact .cons (RObj.noJp v q hr) (RFields.noJp vs _ hs)
end

end PureVeir.Proof
