module

public import PureVeir.WeakForm.Code
public import PureVeir.WeakForm.Foot
import all Veir.Interpreter.Memory

/-!
# The weak form of back-end correctness below λpure: what to cite

A source `L` is an application structure with the results of its main program (`RunStr`). The passes from `L` down to λpure
are one morphism `m : RunMor L (pureRun P main)`. Two theorems say what the emitted program does with a result of `L`, which may be
a function that a client applies later:

* `emitted_weak`: the emitter without counts. No object is freed.
* `emitted_weak_counted`: the counting pass and the emitter with counts. The client holds references and has a budget.

Each has three parts: the code of `main` is there; a run of `main` that succeeds returns a pointer that represents the
result of the source; and the application (`pg_apply_1`) of a pointer that represents `f` to one that represents `a`, in each
memory where they do, represents the result of `f` on `a` if it succeeds. Representations are kept in later memories
(`Rep.later`, `CVal.later`), so the third part can be used on the result of the second, and again on its own result. Without counts
a client can also write to and free the objects that the pointer does not reach (`Rep.keepsOn`).

## Limits

* **Partial correctness.** Each statement is about a run that succeeds. No statement says that a run returns: it can fail since the
  memory, the fuel or the nesting bound is used up, or since a guard of the model does not hold. For a given program and client,
  `clientRuns_of_clientB` (`Client.lean`) gives runs with counts that succeed, from a check that `decide_cbv` evaluates; see
  `ExampleRun.lean`, also for the route without counts, and `ExampleNum.lean`.
* **No reflection.** If the source has no result, nothing is said about the target, and the target can return there: the word 1
  represents the erased value, the number 0 and each constructor of index 0 without fields (`memMor_not_reflects`; `ex_stuck` in
  `Example.lean`). If the source has a result, each result of the target represents it: these are the theorems here.
* **No λ□ side in this tree.** The passes from λ□ to λpure are in the repository `lean-to-lambdabox`, with their own copy of the
  definitions of λpure. Here they are the argument `m`. No theorem of this tree gives an `m` from λ□.
* **The budget with counts is for the whole run.** `costF` and `PapBudget` add up the references that the run adds, also those that it
  drops again. They do not bound the references that exist at one time. A world has room for less than `2^32` references, so
  `emitted_weak_counted` says nothing about a program that makes more than about `2^32` allocations and calls with arguments, even if it
  uses little memory. The same holds for one application.
* **Writes by a client with counts.** A write in place to an object of the view gives no later world. The client then has to show
  `CVal` for the closure in its new world. The footprint lemma here is only for the route without counts.
* **The model.** The runs are those of the models `knotCall2` and `knotRC`. Without counts, `knotCall2_le` carries a run that succeeds
  to VeIR's interpreter, under the link premises of `MainHyps2`. With counts the link is proved only for programs that
  return a number (`rcCnt_link_loopT`), not for `knotRC` and a returned function.
* **The premises on the code.** With `LinkedCode` or `CntLinked` the code is there, so an empty list of functions does
  not satisfy them (`LinkedCode.not_nil`). The parts on runs use only `Linked`. That a run gets to the end is not in the premises.
* **Computed checks.** The checks that call the emitter (`emitB`, `compB`) do not reduce in the kernel, since the hash function of its
  maps is opaque. For a given program `decide_cbv` proves them, by rewriting. `ExampleRun.lean` does it for one program, and proves
  that its runs and those of a client succeed.
-/

@[expose] public section

namespace PureVeir.WeakForm

open Veir Veir.Data Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof

/-! ## Without counts -/

section
variable {T : MTy → TypeAttr} {R : RtCtx} {P : IProg} {fns : List MFunc} {main : Name} {L : RunStr.{0}}

/-- In the memory `mem` the pointer `p` represents the source value `f`, through the passes `m`. -/
def Rep (R : RtCtx) (m : RunMor L (pureRun P main)) (mem : MemoryState) (f : L.str.V) (p : Pointer) : Prop :=
  ∃ g, m.γ f g ∧ RObj R mem g p.address.toNat

theorem Rep.later {m : RunMor L (pureRun P main)} {mem mem' : MemoryState} {f : L.str.V} {p : Pointer} (h : Rep R m mem f p)
    (he : Extends mem mem') : Rep R m mem' f p :=
  let ⟨g, h1, h2⟩ := h
  ⟨g, h1, RObj_mono_ext he _ _ h2⟩

/-- A client can write to and free the objects that `p` does not reach. `hx`: the scalar fields of the represented values lie inside
    their objects. `hN`: no number objects, true by definition for `rtOf`. -/
theorem Rep.keepsOn [NoKinds R] (hN : R.nat = NatRep.none) {m : RunMor L (pureRun P main)} {mem mem' : MemoryState} {f : L.str.V}
    {p : Pointer} (hx : ∀ g, m.γ f g → XVal R g) (h : Rep R m mem f p)
    (hk : KeepsOn (Footprint mem p.address.toNat) mem mem') : Rep R m mem' f p :=
  let ⟨g, h1, h2⟩ := h
  ⟨g, h1, RObj_keepsOn hN (hx g h1) hk h2⟩

/-- **The weak form without counts.**

* `m`: the passes from the source down to λpure. The front end meets it, for λ□ outside this tree.
* `H`: the emitted program. `Linked` has the types of the target (true for the types that the emitter prints), the
  agreement of the runtime context `R` with the program (true by definition for `rtOf`), arities below `2^16` (`arB`), and that the
  functions found are the compiled declarations (`knotLinked2_of_checks`, from `InFragment`, `namesB2` and `closB`).
  `LinkedCode` adds that the functions are there (`linkedCode_of_checks`, from `reachB` and `emitB`). All are computed checks on
  the program.
* `hsig`: `main` is a declaration with code, without parameters, that returns an object. By `rfl` for a given program.
* `HeapInv` of the start memory of each run: the start memory of a module has it (`ofModule_ok`), and each run that succeeds
  keeps it. The client keeps it if it allocates by the runtime.
* `Rep` of closure and argument in the memory of the application: the client meets it. The closure has it from the second part,
  and it stays by `Rep.later` or `Rep.keepsOn`. The argument has it if the client builds it by the layout of the runtime, or
  gets it from an earlier run. -/
theorem emitted_weak (m : RunMor L (pureRun P main)) (H : LinkedCode T R P fns main) {d : Decl .impure}
    (hsig : SigT P main d [] .obj) :
    -- the code of `main` is there, and the emitter made it from `main`
    (∃ fn ms ms', fns.find? (fun fn => sym fn.name == sym (mangle (nameStr main))) = some fn ∧
      Compiler.compileDecl P ms d false R.bitTag = .ok (fn, ms')) ∧
    -- the program
    (∀ {f : L.str.V}, L.Res f → ∀ {k : Nat} {m₀ m₁ : MemoryState} {rs : Array RuntimeValue}, HeapInv m₀ →
      knotCall2 T R P fns k (sym (mangle (nameStr main))) #[] m₀ = .ok (m₁, rs) →
      Extends m₀ m₁ ∧ HeapInv m₁ ∧ ∃ p : Pointer, rs = #[.addr (.val p)] ∧ Rep R m m₁ f p) ∧
    -- an application by a client
    (∀ {f a r : L.str.V}, L.str.app f a r → ∀ {k : Nat} {m₀ m₁ : MemoryState} {c x : Pointer} {rs : Array RuntimeValue},
      HeapInv m₀ → Rep R m m₀ f c → Rep R m m₀ a x →
      knotCall2 T R P fns k (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m₀ = .ok (m₁, rs) →
      Extends m₀ m₁ ∧ HeapInv m₁ ∧ ∃ p : Pointer, rs = #[.addr (.val p)] ∧ Rep R m m₁ r p) := by
  refine ⟨H.compiled .main hsig.1, fun hf k m₀ m₁ rs h₀ hrun => ?_, fun happ k m₀ m₁ c x rs h₀ hc hx hrun => ?_⟩
  · obtain ⟨_, -, h⟩ := (m.compK (knotRun H.toLinked hsig k)).run hf ⟨m₀, h₀⟩
    rcases h with ⟨_, h⟩ | ⟨_, h, he, h₁, p, hp, -, hγ⟩ <;> rw [hrun] at h <;> cases h
    exact ⟨he, h₁, p, hp, hγ⟩
  · obtain ⟨_, -, h⟩ := (m.compK (knotRun H.toLinked hsig k)).compat (w := ⟨m₀, h₀⟩) hc hx happ
    rcases h with ⟨_, h⟩ | ⟨_, h, he, h₁, p, hp, -, hγ⟩ <;> rw [hrun] at h <;> cases h
    exact ⟨he, h₁, p, hp, hγ⟩
end

/-! ## With counts -/

section
open PureVeir.Proof.RcMain (CValP compC fueled progC arC tableC)
open PureVeir.Proof.RcMain.Free (NumM LiveB NumRt knotRC rtF)
variable [NumM] [LiveB]

/-- In the world `w` the word `p` represents the λpure value `v`, whose closures are all of declarations in `Cs`. -/
def CVal (ds : List (Decl .impure)) (Cs : List Name) (w : CW) (v : IVal) (p : Nat) : Prop :=
  CValP Cs (arC ds) v ∧ p < 2 ^ 64 ∧ RObj (rtF ds) w.view v p

theorem CVal.later {ds : List (Decl .impure)} {Cs : List Name} {w w' : CW} {v : IVal} {p : Nat} (h : CVal ds Cs w v p)
    (he : Extends w.view w'.view) : CVal ds Cs w' v p := ⟨h.1, h.2.1, RObj_mono_ext he _ _ h.2.2⟩

variable [NumRt] {T : MTy → TypeAttr} {ds : List (Decl .impure)} {Cs Bs : List Name} {main : Name} {L : RunStr.{0}}

/-- **The weak form with counts.** A world `w : CW` is a memory `w.m` with a well-formed counted heap, the references `w.T` that the
client holds, and room for `w.b` more references in the 32-bit counts. `CW.start` gives one for each well-formed memory.

* `m`: the passes from the source down to λpure, before the counting pass. The front end meets it.
* `H`: see the fields of `CntLinked`. The types of the target: true for the types that the emitter prints. `frag`, `tags`,
  `big`, `mem`, `ar`: checks on the program that the kernel evaluates. `comp`: the emitter returns on each declaration, by
  `decide_cbv`. `rt`: the runtime meets it (`rtCnt_cntRuntime` for the functions of the number runtime, given its kernels).
* `w.b = costF … + k`: the budget of `main`. The client meets it: the cost is a number that the source evaluation determines,
  and `k` is what is left.
* `w.T = c :: x :: Tx`: the client holds a reference to the closure and one to the argument, and the call consumes both. To
  apply a closure twice, the client first adds a reference (`pg_inc`).
* `w.b = PapBudget … g b + k`: the budget of the application. It depends on the λpure values `g` and `b` of closure and argument. At
  `2^32` and above there is no such world, so then nothing is said. -/
theorem emitted_weak_counted (m : RunMor L (pureRun (progC ds) main)) (H : CntLinked T ds Cs Bs main) (fi fuel n : Nat) :
    -- the code of each declaration is there, and the emitter made it from the declaration after the counting pass
    (∀ d ∈ ds, ∃ fn, compC (progC ds) d = some fn ∧
      (fueled fuel (tableC ds Cs Bs)).find? (fun q => q.1 == sym (mangle (nameStr d.name))) =
        some (sym (mangle (nameStr d.name)), fuel, fn)) ∧
    -- the program
    (∀ {f : L.str.V}, L.Res f → ∀ {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue},
      w.b = costF (progC ds) main [] + k →
      knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr main))) #[] w.m = .ok r →
      ∃ (w' : CW) (p : Nat) (v : IVal), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
        Extends w.view w'.view ∧ m.γ f v ∧ CVal ds Cs w' v p) ∧
    -- an application by a client
    (∀ {f a y : L.str.V}, L.str.app f a y → ∀ {g b : IVal}, m.γ f g → m.γ a b →
      ∀ {w : CW} {c x k : Nat} {Tx : List Nat} {r : MemoryState × Array RuntimeValue}, CVal ds Cs w g c → CVal ds Cs w b x →
      w.T = c :: x :: Tx → w.b = PapBudget (arC ds) (costF (progC ds)) g b + k →
      knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym "pg_apply_1")
        #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat x⟩)] w.m = .ok r →
      ∃ (w' : CW) (p : Nat) (v : IVal), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
        Extends w.view w'.view ∧ m.γ y v ∧ CVal ds Cs w' v p) := by
  refine ⟨fun d hd => cnt_code H.frag H.comp fuel hd, fun hf w k r hk hrun => ?_,
    fun happ g b hg hb w c x k Tx r hc hx hT hk hrun => ?_⟩
  · obtain ⟨v, hv, hγ⟩ := m.run hf
    obtain ⟨_, rfl, h⟩ := (H.run fi fuel n).run hv w
    rcases h k hk with ⟨_, h⟩ | ⟨_, h, w', p, h1, h2, h3, h4, h5, h6⟩ <;> rw [hrun] at h <;> cases h
    exact ⟨w', p, v, h1, h2, h3, h4, h5, hγ, h6⟩
  · obtain ⟨v, hv, hγ⟩ := m.compat hg hb happ
    obtain ⟨_, rfl, h⟩ := (H.run fi fuel n).compat hc hx hv
    rcases h Tx k hT hk with ⟨_, h⟩ | ⟨_, h, w', p, h1, h2, h3, h4, h5, h6⟩ <;> rw [hrun] at h <;> cases h
    exact ⟨w', p, v, h1, h2, h3, h4, h5, hγ, h6⟩
end

end PureVeir.WeakForm
