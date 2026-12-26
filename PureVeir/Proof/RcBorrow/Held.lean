module

public import PureVeir.Proof.RcLive.Mem
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# References held by the caller

A borrowed parameter of a function is a box or a reference that the caller keeps; a borrowed
projection is a field of such an object. `Held G T a`: the address `a` is reached from the references
`T` through the fields of the counted objects `G`. For the heap `G0` and the caller's references `T0`
at the entry of the function, `Held G0 T0` does not change during the run of its body, and
`Held.current`: as long as the references `T0` are kept, everything that was held at the entry is
held in the current heap. So it is referenced, and not freed.

The proof needs that an object keeps its fields: `same_ws`, from the view of the entry state, which
the current view extends.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The address `a` is a box, or is reached from the references `T` through fields of `G`. -/
inductive Held (G : List CEnt) (T : List Nat) : Nat → Prop
  | odd (a : Nat) : a % 2 = 1 → Held G T a
  | root (a : Nat) : a ∈ T → Held G T a
  | field (e : CEnt) (w : Nat) : e ∈ G → Held G T e.a → w ∈ e.ws → Held G T w

theorem Held.mono_T {G : List CEnt} {T T' : List Nat} (hT : ∀ a ∈ T, a ∈ T') {a : Nat}
    (h : Held G T a) : Held G T' a := by
  induction h with
  | odd a h => exact .odd a h
  | root a h => exact .root a (hT a h)
  | field e w he _ hw ih => exact .field e w he ih hw

/-- A held address is a reference of the counted heap. -/
theorem Held.ref {G : List CEnt} {T : List Nat} {a : Nat} (h : Held G T a) :
    a % 2 = 1 ∨ a ∈ T ++ G.flatMap CEnt.ws := by
  cases h with
  | odd _ h => exact .inl h
  | root _ h => exact .inr (List.mem_append_left _ h)
  | field e _ he _ hw => exact .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hw⟩))

/-! ## An object keeps its fields -/

/-- An object that is live in `m` is in the view, with its base and size. -/
theorem objAt_view {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m) {i a s : Nat}
    (ho : ObjAt m i a s) : ObjAt m₀ i a s := by
  obtain ⟨o, hoi, hl, hf, hb, hs, hlt⟩ := ho
  have hi : i < m₀.objects.size := by rw [← hv.size]; exact (Array.getElem?_eq_some_iff.mp hoi).1
  have h1 := hv.objects i hi
  rw [hoi, Option.some.injEq] at h1
  unfold killIf at h1
  split at h1
  · rw [h1] at hl; cases hl
  · exact ⟨m₀.objects[i], Array.getElem?_eq_getElem hi, h1 ▸ hl, h1 ▸ hf, h1 ▸ hb, h1 ▸ hs, hlt⟩

/-- The fields of a counted object are those of the object at the same address in an earlier state
    whose view the current view extends. -/
theorem same_ws {U₀ U : List CEnt} {D₀ D : List Nat} {M ms m₀ m : MemoryState} {e g : CEnt} {n₀ n : Nat}
    (hv₀ : CountViewD (U₀.map CEnt.a) D₀ M ms) (hU₀ : UDisj U₀) (he : e ∈ U₀) (hce : CAny ms e n₀)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) (hg : g ∈ U) (hcg : CAny m g n)
    (hx : Extends M m₀) (ha : e.a = g.a) : e.ws = g.ws := by
  have hoM := objAt_view hv₀ hce.obj
  obtain ⟨o, hoi, hol, hof, hob, hos, holt⟩ := hoM
  have hoi' := hx.objects _ _ hoi hof
  -- the object of `g` is the object of `e`
  have hidx : e.i = g.i := by
    by_cases hne : e.i = g.i
    · exact hne
    · exfalso
      have hi : e.i < m₀.objects.size := (Array.getElem?_eq_some_iff.mp hoi').1
      have h1 := hv.objects e.i hi
      have h2 : m₀.objects[e.i] = o := by
        rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hoi'; exact hoi'
      have hb : (killIf D e.i m₀.objects[e.i]).base = o.base := by
        unfold killIf; split <;> simp [h2]
      have hs : (killIf D e.i m₀.objects[e.i]).size = o.size := by
        unfold killIf; split <;> simp [h2]
      have h8 := hce.size
      have h8' := hcg.size
      have := hcg.excl e.i _ h1 hne (by rw [hs]; omega)
      rw [hb, hs, hob, hos] at this
      omega
  have hsz : e.s = g.s := by
    obtain ⟨o', ho'i, -, -, -, ho's, -⟩ := objAt_view hv hcg.obj
    rw [← hidx, hoi'] at ho'i
    cases ho'i
    omega
  have hbyte : ∀ b, e.a + 6 ≤ b → b < e.a + e.s →
      ms.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b) := by
    intro b h1 h2
    have e1 := hv₀.bytes b (by omega) fun c hc => by
      have := hU₀.rcAvoid he (b := b) (k := 1) h1 (by omega) c hc; omega
    have e2 := hx.bytes b ⟨o, Array.mem_of_getElem? hoi, hol, hof, by omega, by omega, by omega⟩
    have e3 := hv.bytes b (by omega) fun c hc => by
      have := hU.rcAvoid hg (b := b) (k := 1) (by omega) (by omega) c hc; omega
    rw [← e1, ← e2, e3]
  have hval : ∀ {b k v : Nat}, BytesVal ms b k v → e.a + 6 ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v := by
    intro b k v h h1 h2
    refine ⟨h.1, fun j hj => ?_⟩
    have hjk : j < k := by simpa using hj
    rw [← hbyte (b + j) (by omega) (by omega)]
    exact h.2 j hj
  have h8 := hce.size
  rcases hce with c | c <;> rcases hcg with c' | c'
  · have hl := (hval c.other (by omega) (by omega)).byte_unique (ha ▸ c'.other)
    have hcs := c.size
    refine List.ext_getElem hl fun k h1 h2 => ?_
    have hf := hval (c.fields k h1) (by omega) (by omega)
    have hf' := c'.fields k h2
    have hc's := c'.size
    rw [ha] at hf
    have p1 : PtrAt m (g.a + 8 + 8 * k) e.ws[k] := c'.obj.scalarAt (by omega) (by omega) hf
    have p2 : PtrAt m (g.a + 8 + 8 * k) g.ws[k] := c'.obj.scalarAt (by omega) (by omega) hf'
    exact p1.unique p2
  · obtain ⟨t, ht, htv⟩ := c.tag
    have := (hval htv (by omega) (by omega)).byte_unique (ha ▸ c'.tag)
    omega
  · obtain ⟨t, ht, htv⟩ := c'.tag
    have := (hval c.tag (by omega) (by omega)).byte_unique (ha ▸ htv)
    omega
  · have hcs := c.size
    have hl := (hval c.nfix (by unfold cloNumFixedOff; omega) (by unfold cloNumFixedOff; omega)).unique2 (ha ▸ c'.nfix)
    refine List.ext_getElem hl fun k h1 h2 => ?_
    have hf := hval (c.fields k h1) (by unfold cloObjOff; omega) (by unfold cloObjOff; omega)
    have hf' := c'.fields k h2
    have hc's := c'.size
    rw [ha] at hf
    have p1 : PtrAt m (g.a + cloObjOff k) e.ws[k] :=
      c'.obj.scalarAt (by unfold cloObjOff; omega) (by unfold cloObjOff; omega) hf
    have p2 : PtrAt m (g.a + cloObjOff k) g.ws[k] :=
      c'.obj.scalarAt (by unfold cloObjOff; omega) (by unfold cloObjOff; omega) hf'
    exact p1.unique p2

/-! ## The entry state of a function -/

/-- `M` is the view of a state with the counted objects `G₀`, in which every address held from `T₀`
    is a box or an object of `G₀`. -/
def EntryOK (M : MemoryState) (G₀ : List CEnt) (T₀ : List Nat) : Prop :=
  ∃ (U : List CEnt) (D : List Nat) (ms : MemoryState) (T : List Nat),
    CountViewD (U.map CEnt.a) D M ms ∧ UDisj U ∧ (∀ e ∈ G₀, e ∈ U) ∧
    (∀ e ∈ G₀, ∃ n, CAny ms e n) ∧ CClosed G₀ T ∧ ∀ a ∈ T₀, a ∈ T

theorem EntryOK.of_cHeap [LiveB] {U G : List CEnt} {D T T₀ : List Nat} {M ms : MemoryState}
    (hv : CountViewD (U.map CEnt.a) D M ms) (hch : CHeap U ms G T) (hcl : CClosed G T)
    (hT : ∀ a ∈ T₀, a ∈ T) : EntryOK M G T₀ :=
  ⟨U, D, ms, T, hv, hch.udisj, hch.sub, fun e he => ⟨_, hch.obj e he⟩, hcl, hT⟩

/-- **What was held at the entry is held now**, from any part `T'` of the references that contains
    the caller's references. -/
theorem Held.current [LiveB] {M m₀ m : MemoryState} {G₀ U G : List CEnt} {T₀ D T T' : List Nat}
    (hE : EntryOK M G₀ T₀) (hv : CountViewD (U.map CEnt.a) D m₀ m) (hx : Extends M m₀)
    (hch : CHeap U m G T) (hcl : CClosed G T) (hT : ∀ a ∈ T₀, a ∈ T') (hT' : ∀ a ∈ T', a ∈ T) {a : Nat}
    (h : Held G₀ T₀ a) : Held G T' a := by
  obtain ⟨U₀, D₀, ms, -, hv₀, hU₀, hsub, hobj, -, -⟩ := hE
  induction h with
  | odd a h => exact .odd a h
  | root a h => exact .root a (hT a h)
  | field e w he _ hw ih =>
    obtain ⟨n₀, hce⟩ := hobj e he
    have hmem : e.a ∈ G.map CEnt.a := by
      have h2 := hce.even
      rcases (ih.mono_T hT').ref with h | h
      · omega
      · rcases hcl _ h with h | h
        · omega
        · exact h
    obtain ⟨g, hg, hga⟩ := List.mem_map.mp hmem
    have := same_ws hv₀ hU₀ (hsub e he) hce hv hch.udisj (hch.sub g hg) (hch.obj g hg) hx hga.symm
    exact .field g w hg (hga ▸ ih) (this ▸ hw)

/-- **A field of a held object is held**: read in the current heap, held at the entry. -/
theorem Held.proj [LiveB] {M m₀ m : MemoryState} {G₀ U G : List CEnt} {T₀ D T : List Nat}
    (hE : EntryOK M G₀ T₀) (hv : CountViewD (U.map CEnt.a) D m₀ m) (hx : Extends M m₀)
    (hch : CHeap U m G T) {g : CEnt} (hg : g ∈ G) (h : Held G₀ T₀ g.a) {w : Nat} (hw : w ∈ g.ws) :
    Held G₀ T₀ w := by
  obtain ⟨U₀, D₀, ms, T₁, hv₀, hU₀, hsub, hobj, hcl, hT⟩ := hE
  have h2 := (hch.obj g hg).even
  have hmem : g.a ∈ G₀.map CEnt.a := by
    rcases (h.mono_T hT).ref with h | h
    · omega
    · rcases hcl _ h with h | h
      · omega
      · exact h
  obtain ⟨e, he, hea⟩ := List.mem_map.mp hmem
  obtain ⟨n₀, hce⟩ := hobj e he
  have := same_ws hv₀ hU₀ (hsub e he) hce hv hch.udisj (hch.sub g hg) (hch.obj g hg) hx hea
  exact .field e w he (hea ▸ h) (this ▸ hw)

/-! ## The relation of the variables with borrowed variables -/

/-- The borrowed variables `Y` of the declaration (parameters and projections), the counted heap `G0`
    and the caller's references `T0` at its entry. -/
class BorB where
  Y : List FVarId
  G0 : List CEnt
  T0 : List Nat

/-- `VarState` in which the borrowed variables hold addresses held by the caller. -/
structure VarState [BorB] (R : RtCtx) (m : MemoryState) (env : Compiler.Env) (ρ : IEnv) (regs : Regs) :
    Prop where
  old : PureVeir.Proof.VarState R m env ρ regs
  held : ∀ y ∈ BorB.Y, ∀ a, VarAddr env regs y a → Held BorB.G0 BorB.T0 a

variable [BorB]

/-- So that the texts of the rules, which apply `VarState` to a variable, stay as they are. -/
instance {R : RtCtx} {m : MemoryState} {env : Compiler.Env} {ρ : IEnv} {regs : Regs} :
    CoeFun (VarState R m env ρ regs) (fun _ => ∀ x v, ρ.find? x = some v → IVal.FirstClass v →
      ∃ s t rv, env.vars[x]? = some (s, t) ∧ regs s = some rv ∧ Rv R m t v rv) :=
  ⟨fun h => h.old⟩

/-- An object variable bound to a value holds an address. -/
theorem VarState.addr {R : RtCtx} {m : MemoryState} {env : Compiler.Env} {ρ : IEnv} {regs : Regs}
    (h : VarState R m env ρ regs) {y : FVarId} {q : String} {v : IVal}
    (hq : env.vars[y]? = some (q, .obj)) (hv : ρ.find? y = some v) (hfc : IVal.FirstClass v) :
    ∃ a, VarAddr env regs y a := by
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := h.old y v hv hfc
  rw [hq] at hs; cases hs
  unfold Rv at hrel
  split at hrel
  · rename_i p _
    exact ⟨p.address.toNat, q, hq, by simpa using hr, p.address.toNat_lt⟩
  · rename_i h; cases h
  · rename_i h; cases h
  · exact hrel.elim

theorem VarState.mono {R : RtCtx} {m m' : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {regs regs' : Regs} {n : Nat} (h : VarState R m env ρ regs) (hn : NamesBelow env n)
    (he : Extends m m') (ha : AgreeBelow n regs regs') : VarState R m' env ρ regs' := by
  refine ⟨h.old.mono hn he ha, fun y hy a ⟨q, h1, h2, h3⟩ => h.held y hy a ⟨q, h1, ?_, h3⟩⟩
  rw [← ha q (hn y q .obj h1)]; exact h2

/-- `let x := e`, where a borrowed `x` holds an address held by the caller. -/
theorem varState_letY {R : RtCtx} {m m' : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {regs regs' : Regs} {n : Nat} {x : FVarId} {v : IVal} {r : String} {bt : RTy}
    {rv : RuntimeValue}
    (h : VarState R m env ρ regs) (hn : NamesBelow env n) (he : Extends m m')
    (ha : AgreeBelow n regs regs') (hr : regs' r = some rv) (hrel : Rv R m' bt v rv)
    (hY : x ∈ BorB.Y → ∀ a, a < 2 ^ 64 → rv = .addr (.val ⟨UInt64.ofNat a⟩) → Held BorB.G0 BorB.T0 a) :
    VarState R m' { env with vars := env.vars.insert x (r, bt) } ((x, v) :: ρ) regs' := by
  refine ⟨varState_let h.old hn he ha hr hrel, fun y hy a ⟨q, h1, h2, h3⟩ => ?_⟩
  simp only [Std.HashMap.getElem?_insert] at h1
  split at h1
  · rename_i hxy
    have : x = y := by simpa using hxy
    subst this
    cases h1
    rw [hr] at h2
    exact hY hy a h3 (Option.some.inj h2)
  · exact h.held y hy a ⟨q, h1, by rw [← ha q (hn y q .obj h1)]; exact h2, h3⟩

/-- `let x := e` for a variable `x` that is not borrowed. -/
theorem varState_let {R : RtCtx} {m m' : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {regs regs' : Regs} {n : Nat} {x : FVarId} {v : IVal} {r : String} {bt : RTy}
    {rv : RuntimeValue}
    (h : VarState R m env ρ regs) (hn : NamesBelow env n) (he : Extends m m')
    (ha : AgreeBelow n regs regs') (hr : regs' r = some rv) (hrel : Rv R m' bt v rv)
    (hyY : x ∉ BorB.Y := by assumption) :
    VarState R m' { env with vars := env.vars.insert x (r, bt) } ((x, v) :: ρ) regs' :=
  varState_letY h hn he ha hr hrel fun h => absurd h hyY

/-- The relation of the variables on a view, with borrowed variables. -/
def VS (R : RtCtx) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv) (regs : Regs)
    (m₀ : MemoryState) : Prop :=
  VarState R m₀ env ρ regs ∧ Extends M m₀ ∧ GlobalsOK M

theorem VS.mono {R : RtCtx} {M m m' : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {regs regs' : Regs} {n : Nat} (h : VS R M env ρ regs m) (hn : NamesBelow env n)
    (he : Extends m m') (ha : AgreeBelow n regs regs') : VS R M env ρ regs' m' :=
  ⟨h.1.mono hn he ha, h.2.1.trans he, h.2.2⟩

theorem VS.papMem {R : RtCtx} {M m₀ : MemoryState} {env : Compiler.Env} {ρ : IEnv} {regs : Regs}
    (h : VS R M env ρ regs m₀) (Pg : IProg) : PapMem R Pg m₀ :=
  papMem_of_globalsOK (h.2.2.ext h.2.1)

end PureVeir.Proof.RcMain.Live.Bor
