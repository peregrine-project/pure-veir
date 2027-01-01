module

public import PureVeir.Proof.Used.Module
public import PureVeir.Proof.RcEval.Kern
public import PureVeir.Proof.RcNumAlloc.Defs
public import PureVeir.Proof.Arena.LinkA
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Calls

/-!
# The whole module over the externals of its part

The end theorems speak of the whole module: its functions have their shapes, and its externals meet their contracts. What is
compiled and linked is the part `M'`. `whole K D M M'` has the functions of the whole module `M`; an external with a name in
`K` is that of `M'`, except that it fails if it would change the table of the global symbols, and an external outside `K` is
its model (`modelExt`). So the contracts are asked of the externals of `M'` only.

* `whole_ok`: a run of `whole K D M M'` that returns is a run of `M'`.
* `whole_rc`, `whole_num`, `whole_ar`: the handlers of the allocators.
* `whole_runs`, `whole_eval`: the contracts of the kernels, from those of the kernels of `M'` with names in `K`
  (`keptO`); `keptO_runs`, `keptO_eval`: without such a name nothing is asked.

With these an end theorem for the module `M` is one for `M'` (`Used/End.lean`).
-/

@[expose] public section

namespace PureVeir.Proof.Used

open Veir Veir.Data PureVeir.Proof PureVeir.Compiler
open PureVeir.Proof.Mpn PureVeir.Proof.RcEval

variable {ctx ctx' : WfIRContext OpCode} {K : List ByteArray}

/-- A handler. -/
abbrev Hdl := Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)

/-- The handler changes no global symbol. -/
def Keeps (g : Hdl) : Prop := ∀ a m r, g a m = .ok r → r.1.globals = m.globals

open Classical in
/-- `g`, which fails if it would change the table of the global symbols. -/
noncomputable def keepG (g : Hdl) : Hdl := fun a m =>
  match g a m with
  | .ok r => if r.1.globals = m.globals then .ok r else .fail none
  | .fail o => .fail o
  | .ub o => .ub o

theorem keepG_iff {g : Hdl} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue} :
    keepG g a m = .ok r ↔ g a m = .ok r ∧ r.1.globals = m.globals := by
  grind only [keepG]

theorem keepG_id {g : Hdl} (h : Keeps g) : keepG g = g := by
  funext a m
  unfold keepG
  cases e : g a m with
  | ok r => simp only [h a m r e, ite_true]
  | fail o => rfl
  | ub o => rfl

/-- A contract that keeps the globals holds with the check. -/
theorem keepG_run {g : Hdl} {a : Array RuntimeValue} {m : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (g a m) Q) (hQ : ∀ r, Q r → r.1.globals = m.globals) : OkOrFail (keepG g a m) Q := by
  rcases h with ⟨e, he⟩ | ⟨r, he, hq⟩
  · exact .inl ⟨e, by unfold keepG; rw [he]⟩
  · exact .inr ⟨r, keepG_iff.mpr ⟨he, hQ r hq⟩, hq⟩

theorem keepG_ret {g : Hdl} {a : Array RuntimeValue} {m : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (g a m) Q) (hQ : ∀ r, Q r → r.1.globals = m.globals) {r : MemoryState × Array RuntimeValue}
    (hr : g a m = .ok r) : keepG g a m = .ok r := by
  rcases h with ⟨e, he⟩ | ⟨r', he, hq⟩
  · rw [hr] at he; cases he
  · rw [hr] at he; cases he
    exact keepG_iff.mpr ⟨hr, hQ r hq⟩

/-! ## The handlers of the allocators change no global symbol -/

theorem keeps_alloc : Keeps pgAlloc := fun a m r h => by
  unfold pgAlloc at h
  split at h
  · obtain ⟨⟨m1, p⟩, ha, h⟩ := Interp.bind_eq_ok h
    cases h; exact (gpres_alloc ha).1
  · cases h
  · cases h

theorem keeps_free : Keeps pgFreeModel := fun a m r h => by
  unfold pgFreeModel at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

theorem keeps_raFree (T : MTy → TypeAttr) : Keeps (Arena.raFree T) := fun a m r h => by
  unfold Arena.raFree at h
  split at h
  · obtain ⟨s, -, h⟩ := Interp.bind_eq_ok h
    split at h
    · split at h
      · cases h; rfl
      · obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
        obtain ⟨m1, h1, h⟩ := Interp.bind_eq_ok h
        obtain ⟨m2, h2, h⟩ := Interp.bind_eq_ok h
        cases h
        exact (gpres_store h2).1.trans (gpres_store h1).1
    · cases h
    · cases h
  · cases h
  · cases h

theorem keeps_raAlloc (T : MTy → TypeAttr) : Keeps (raAlloc T Arena.slowFail) := fun a m r h => by
  have hs : ∀ {a m}, Arena.slowFail a m = .ok r → r.1.globals = m.globals := fun h => by cases h
  unfold raAlloc at h
  split at h
  · split at h
    · unfold raFast at h
      split at h
      · cases h
      · obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
        split at h
        · split at h
          · cases h
          · split at h
            · unfold raBump at h
              split at h
              · cases h
              · obtain ⟨p, -, h⟩ := Interp.bind_eq_ok h
                split at h
                · cases h
                · obtain ⟨e, -, h⟩ := Interp.bind_eq_ok h
                  split at h
                  · dsimp only at h
                    split at h
                    · cases h
                    · split at h
                      · obtain ⟨m1, h1, h⟩ := Interp.bind_eq_ok h
                        cases h; exact (gpres_store h1).1
                      · exact hs h
                  · cases h
            · unfold raPop at h
              split at h
              · cases h
              · obtain ⟨nx, -, h⟩ := Interp.bind_eq_ok h
                obtain ⟨m1, h1, h⟩ := Interp.bind_eq_ok h
                cases h; exact (gpres_store h1).1
        · cases h
    · exact hs h
  · exact hs h

/-! ## The whole module -/

/-- **The functions of `M` over the externals of `M'`**, with the externals `D` for the names outside `K`. -/
noncomputable def whole (K : List ByteArray) (D : ByteArray → Option Hdl) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') :
    ModuleEnv ctx :=
  { M with externals := fun s => if s ∈ K then (M'.externals s).map keepG else D s }

variable {D : ByteArray → Option Hdl} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'}

theorem whole_below : ExtBelow K (whole K D M M') M' := fun s hs _ a m r h => by
  unfold extO at h ⊢
  simp only [whole, ite_eq_left hs] at h
  cases e : M'.externals s with
  | none => rw [e] at h; cases h
  | some g => rw [e] at h; exact keepG_iff.mp h

/-- **A run of the whole module that returns is a run of its part.** -/
theorem whole_ok {n : Nat} (h : usedB K n M M' = true) {s : ByteArray} (hs : s ∈ K) {a : Array RuntimeValue}
    {m : MemoryState} (hm : GIn K m) {r : MemoryState × Array RuntimeValue}
    (hr : interpretSym (whole K D M M') s a m = .ok r) : interpretSym M' s a m = .ok r :=
  used_ok (M := whole K D M M') h whole_below hs hm hr

/-- A name without a function runs its external. -/
theorem interpretSym_ext {M : ModuleEnv ctx} {s : ByteArray} (hf : M.functions[s]? = none) :
    interpretSym M s = extO M s := by
  funext a m
  rw [interpretSym.eq_1 M, hf]
  unfold extO
  cases M.externals s <;> rfl

/-- The handler of `s` is `g`, if `M'` has the handler `g` when `s` is kept, and `D` has it when `s` is left out. -/
theorem whole_ext {s : ByteArray} {g : Hdl} (hf : M.functions[s]? = none) (hg : Keeps g)
    (h1 : s ∈ K → M'.externals s = some g) (h2 : s ∉ K → D s = some g) (a : Array RuntimeValue) (m : MemoryState) :
    interpretSym (whole K D M M') s a m = g a m := by
  refine interpretSym_eq_external (whole K D M M') hf ?_ a m
  by_cases hs : s ∈ K
  · simp only [whole, ite_eq_left hs, h1 hs, Option.map_some, keepG_id hg]
  · simp only [whole, ite_eq_right hs, h2 hs]

/-- The models of the externals that are left out. -/
noncomputable def modelExt (al fr : Hdl) (s : ByteArray) : Option Hdl :=
  if s = sym "pg_alloc" then some al else if s = sym "pg_free" then some fr else
  if s = sym "pg_num_alloc" then some pgAlloc else if s = sym "pg_num_free" then some pgFreeModel else
  some (keepG (kernelOracle s))

/-- The module `M` has no function with the name of an external of the runtime. -/
def extsB (M : ModuleEnv ctx) : Bool :=
  ("pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames).all fun n => (M.functions[sym n]?).isNone

/-- The part `M'` has the handler `g` for `n`, if it keeps `n`. -/
def KeptExt (K : List ByteArray) (M' : ModuleEnv ctx') (n : String) (g : Hdl) : Prop :=
  sym n ∈ K → M'.externals (sym n) = some g

theorem extsB_none (h : extsB M = true) {n : String}
    (hn : n ∈ "pg_alloc" :: "pg_free" :: "pg_num_alloc" :: "pg_num_free" :: kernelNames) : M.functions[sym n]? = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h n hn)

theorem whole_rc (h : extsB M = true) (h1 : KeptExt K M' "pg_alloc" pgAlloc) (h2 : KeptExt K M' "pg_free" pgFreeModel) :
    RcLink.RcHandlers (whole K (modelExt pgAlloc pgFreeModel) M M') :=
  ⟨whole_ext (extsB_none h (by simp)) keeps_alloc h1 fun _ => by simp [modelExt],
    whole_ext (extsB_none h (by simp)) keeps_free h2 fun _ => by
      simp [modelExt, sym_ne (show "pg_free" ≠ "pg_alloc" by decide)]⟩

theorem whole_ar {T : MTy → TypeAttr} (h : extsB M = true) (h1 : KeptExt K M' "pg_alloc" (raAlloc T Arena.slowFail))
    (h2 : KeptExt K M' "pg_free" (Arena.raFree T)) :
    Arena.ArHandlers (whole K (modelExt (raAlloc T Arena.slowFail) (Arena.raFree T)) M M') T :=
  ⟨whole_ext (extsB_none h (by simp)) (keeps_raAlloc T) h1 fun _ => by simp [modelExt],
    whole_ext (extsB_none h (by simp)) (keeps_raFree T) h2 fun _ => by
      simp [modelExt, sym_ne (show "pg_free" ≠ "pg_alloc" by decide)]⟩

theorem whole_num {al fr : Hdl} (h : extsB M = true) (h1 : KeptExt K M' "pg_num_alloc" pgAlloc)
    (h2 : KeptExt K M' "pg_num_free" pgFreeModel) : NumAlloc.NumHandlers (whole K (modelExt al fr) M M') :=
  ⟨whole_ext (extsB_none h (by simp)) keeps_alloc h1 fun _ => by
      simp [modelExt, sym_ne (show "pg_num_alloc" ≠ "pg_alloc" by decide),
        sym_ne (show "pg_num_alloc" ≠ "pg_free" by decide)],
    whole_ext (extsB_none h (by simp)) keeps_free h2 fun _ => by
      simp [modelExt, sym_ne (show "pg_num_free" ≠ "pg_alloc" by decide),
        sym_ne (show "pg_num_free" ≠ "pg_free" by decide), sym_ne (show "pg_num_free" ≠ "pg_num_alloc" by decide)]⟩

/-! ## The kernels -/

/-- `c` at the names of `K`, the models of the kernels elsewhere. -/
def keptO (K : List ByteArray) (c : CallOracle) : CallOracle := fun s => if s ∈ K then c s else kernelOracle s

/-- What `EvalKernels` says, of an oracle. -/
structure KernelsRet (c : CallOracle) (B : Nat) : Prop where
  runs : KernelRuns c
  add : LinReturns B (c (sym addName))
  sub : LinReturns B (c (sym subName))
  mul : MulReturns B (c (sym mulName))
  shift : ShiftReturns B (c (sym shiftName))
  bit : ∀ o : BitOp, BitReturns B (c (sym o.kern))

/-- The contracts of the kernels hold with the check of the globals. -/
theorem kernelRuns_keepG {c : CallOracle} (h : KernelRuns c) : KernelRuns fun s => keepG (c s) where
  add := fun m rp ap bp as bs n hp => keepG_run (h.add m rp ap bp as bs n hp) fun _ ⟨_, w, _⟩ => w.globals
  sub := fun m rp ap bp as bs n hp => keepG_run (h.sub m rp ap bp as bs n hp) fun _ ⟨_, w, _⟩ => w.globals
  mul := fun m rp up vp us vs hp => keepG_run (h.mul m rp up vp us vs hp) fun _ ⟨_, _, w, _⟩ => w.globals
  and := fun m rp ap bp as bs n hp => keepG_run (h.and m rp ap bp as bs n hp) fun _ ⟨_, _, w, _⟩ => w.globals
  ior := fun m rp ap bp as bs n hp => keepG_run (h.ior m rp ap bp as bs n hp) fun _ ⟨_, _, w, _⟩ => w.globals
  xor := fun m rp ap bp as bs n hp => keepG_run (h.xor m rp ap bp as bs n hp) fun _ ⟨_, _, w, _⟩ => w.globals
  shift := fun m rp up us sh lo hp => keepG_run (h.shift m rp up us sh lo hp) fun _ ⟨_, _, w, _⟩ => w.globals

theorem kernelsRet_keepG {c : CallOracle} {B : Nat} (h : KernelsRet c B) : KernelsRet (fun s => keepG (c s)) B where
  runs := kernelRuns_keepG h.runs
  add := fun m rp ap bp as bs n hb hp =>
    (h.add m rp ap bp as bs n hb hp).imp fun _ => keepG_ret (h.runs.add m rp ap bp as bs n hp) fun _ ⟨_, w, _⟩ => w.globals
  sub := fun m rp ap bp as bs n hb hp =>
    (h.sub m rp ap bp as bs n hb hp).imp fun _ => keepG_ret (h.runs.sub m rp ap bp as bs n hp) fun _ ⟨_, w, _⟩ => w.globals
  mul := fun m rp up vp us vs hb hp => (h.mul m rp up vp us vs hb hp).imp fun _ => Exists.imp fun _ =>
    keepG_ret (h.runs.mul m rp up vp us vs hp) fun _ ⟨_, _, w, _⟩ => w.globals
  shift := fun m rp up us sh lo hb hp => (h.shift m rp up us sh lo hb hp).imp fun _ => Exists.imp fun _ =>
    keepG_ret (h.runs.shift m rp up us sh lo hp) fun _ ⟨_, _, w, _⟩ => w.globals
  bit := fun o m rp ap bp as bs n hb hp => (h.bit o m rp ap bp as bs n hb hp).imp fun _ => Exists.imp fun _ =>
    keepG_ret (kernelRuns_bit h.runs o m rp ap bp as bs n hp) fun _ ⟨_, _, w, _⟩ => w.globals

/-- An external of the whole module that is no function of an allocator: that of the part `M'`, if the part keeps the name,
    else the model of a kernel, with the check of the globals. -/
theorem whole_other {al fr : Hdl} {k : Nat} (hu : usedB K k M M' = true) {n : String} (hf : M.functions[sym n]? = none)
    (hne : n ≠ "pg_alloc" ∧ n ≠ "pg_free" ∧ n ≠ "pg_num_alloc" ∧ n ≠ "pg_num_free") :
    interpretSym (whole K (modelExt al fr) M M') (sym n) = keepG (keptO K (interpretSym M') (sym n)) := by
  rw [interpretSym_ext (M := whole K (modelExt al fr) M M') hf]
  unfold keptO
  by_cases hs : sym n ∈ K
  · rw [ite_eq_left hs, interpretSym_ext ((fun_iff hu hs).mp hf)]
    funext a m
    unfold extO keepG
    simp only [whole, ite_eq_left hs]
    cases M'.externals (sym n) with
    | none => rfl
    | some g => rfl
  · rw [ite_eq_right hs]
    obtain ⟨h1, h2, h3, h4⟩ := hne
    funext a m
    unfold extO
    simp only [whole, ite_eq_right hs, modelExt, ite_eq_right (sym_ne h1), ite_eq_right (sym_ne h2),
      ite_eq_right (sym_ne h3), ite_eq_right (sym_ne h4)]

/-- The kernels of the whole module: those of the part `M'` that it keeps, else the models, with the check of the globals. -/
theorem whole_kernel {al fr : Hdl} {k : Nat} (hu : usedB K k M M' = true) (h : extsB M = true) {n : String}
    (hn : n ∈ kernelNames) :
    interpretSym (whole K (modelExt al fr) M M') (sym n) = keepG (keptO K (interpretSym M') (sym n)) :=
  whole_other hu (extsB_none h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ hn))))) ((show ∀ n ∈ kernelNames,
      n ≠ "pg_alloc" ∧ n ≠ "pg_free" ∧ n ≠ "pg_num_alloc" ∧ n ≠ "pg_num_free" by decide) n hn)

theorem kernelsRet_congr {c c' : CallOracle} {B : Nat} (e : ∀ n ∈ kernelNames, c' (sym n) = c (sym n))
    (h : KernelsRet c B) : KernelsRet c' B := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun o => ?_⟩
  · rw [e _ (by simp [kernelNames])]; exact h.runs.add
  · rw [e _ (by simp [kernelNames])]; exact h.runs.sub
  · rw [e _ (by simp [kernelNames])]; exact h.runs.mul
  · rw [e _ (by simp [kernelNames])]; exact h.runs.and
  · rw [e _ (by simp [kernelNames])]; exact h.runs.ior
  · rw [e _ (by simp [kernelNames])]; exact h.runs.xor
  · rw [e _ (by simp [kernelNames])]; exact h.runs.shift
  · rw [e _ (by simp [kernelNames])]; exact h.add
  · rw [e _ (by simp [kernelNames])]; exact h.sub
  · rw [e _ (by simp [kernelNames])]; exact h.mul
  · rw [e _ (by simp [kernelNames])]; exact h.shift
  · rw [e _ (by cases o <;> simp [kernelNames, BitOp.kern])]; exact h.bit o

theorem kernelRuns_congr {c c' : CallOracle} (e : ∀ n ∈ kernelNames, c' (sym n) = c (sym n))
    (h : KernelRuns c) : KernelRuns c' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e _ (by simp [kernelNames])]; exact h.add
  · rw [e _ (by simp [kernelNames])]; exact h.sub
  · rw [e _ (by simp [kernelNames])]; exact h.mul
  · rw [e _ (by simp [kernelNames])]; exact h.and
  · rw [e _ (by simp [kernelNames])]; exact h.ior
  · rw [e _ (by simp [kernelNames])]; exact h.xor
  · rw [e _ (by simp [kernelNames])]; exact h.shift

/-- **The contracts of the kernels of the whole module**, from those of the kernels that the part keeps. -/
theorem whole_runs {al fr : Hdl} {k : Nat} (hu : usedB K k M M' = true) (h : extsB M = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) : KernelRuns (interpretSym (whole K (modelExt al fr) M M')) :=
  kernelRuns_congr (fun _ hn => whole_kernel hu h hn) (kernelRuns_keepG hK)

/-- The same for kernels that return in memories below `B`. -/
theorem whole_eval {al fr : Hdl} {k B : Nat} (hu : usedB K k M M' = true) (h : extsB M = true)
    (hK : KernelsRet (keptO K (interpretSym M')) B) : EvalKernels (whole K (modelExt al fr) M M') B :=
  have h := kernelsRet_congr (c' := interpretSym (whole K (modelExt al fr) M M')) (fun _ hn => whole_kernel hu h hn)
    (kernelsRet_keepG hK)
  ⟨h.runs, h.add, h.sub, h.mul, h.shift, h.bit⟩

/-- The models of the kernels return in every memory. -/
theorem kernelOracle_ret (B : Nat) : KernelsRet kernelOracle B := by
  have h := kernelOracle_models
  obtain ⟨-, -, e0, -, e1, e2, e3, e4⟩ := kernelOracle_eqs
  -- a run that stores words and returns a word
  have st : ∀ {m m' rp ws x rv}, storeRet m rp ws (.int 64 x) = .ok (m', #[rv]) → ∃ x, rv = .int 64 x := fun hr => by
    unfold storeRet at hr
    obtain ⟨m1, -, h2⟩ := Interp.bind_eq_ok hr
    cases h2
    exact ⟨_, rfl⟩
  have key : ∀ (g : Nat → Nat → Nat) a m, (∃ m' rv, linearK (bitK g) a m = .ok (m', #[rv])) →
      ∃ m' x, linearK (bitK g) a m = .ok (m', #[.int 64 x]) := by
    rintro g a m ⟨m', rv, h1⟩
    have hr := h1
    unfold linearK at hr
    split at hr
    · obtain ⟨x, rfl⟩ := st hr; exact ⟨_, _, h1⟩
    · cases hr
  refine ⟨h.runs, ?_, ?_, ?_, ?_, ?_⟩
  · intro m rp ap bp as bs n _ hp
    obtain ⟨m', rs, cy, h1, -⟩ := h.add m rp ap bp as bs n hp
    exact ⟨_, h1⟩
  · intro m rp ap bp as bs n _ hp
    obtain ⟨m', rs, cy, h1, -⟩ := h.sub m rp ap bp as bs n hp
    exact ⟨_, h1⟩
  · intro m rp up vp us vs _ hp
    obtain ⟨m', ps, rv, h1, -⟩ := h.mul m rp up vp us vs hp
    have hr := h1
    rw [e0] at hr
    unfold mulK at hr
    split at hr
    · obtain ⟨x, rfl⟩ := st hr; exact ⟨_, _, h1⟩
    · cases hr
  · intro m rp up us sh lo _ hp
    obtain ⟨m', rs, rv, h1, -⟩ := h.shift m rp up us sh lo hp
    have hr := h1
    rw [e4] at hr
    unfold shiftK at hr
    split at hr
    · obtain ⟨x, rfl⟩ := st hr; exact ⟨_, _, h1⟩
    · cases hr
  · intro o m rp ap bp as bs n _ hp
    cases o
    · obtain ⟨m', rv, h1, -⟩ := h.and m rp ap bp as bs n hp
      simp only [BitOp.kern]; rw [e1] at h1 ⊢; exact key _ _ _ ⟨_, _, h1⟩
    · obtain ⟨m', rv, h1, -⟩ := h.ior m rp ap bp as bs n hp
      simp only [BitOp.kern]; rw [e2] at h1 ⊢; exact key _ _ _ ⟨_, _, h1⟩
    · obtain ⟨m', rv, h1, -⟩ := h.xor m rp ap bp as bs n hp
      simp only [BitOp.kern]; rw [e3] at h1 ⊢; exact key _ _ _ ⟨_, _, h1⟩

/-- The part keeps no kernel. -/
def noKernelB (K : List ByteArray) : Bool := kernelNames.all fun n => decide (sym n ∉ K)

/-- **If the part keeps no kernel, nothing is asked of the kernels.** -/
theorem keptO_eval (h : noKernelB K = true) (c : CallOracle) (B : Nat) : KernelsRet (keptO K c) B :=
  kernelsRet_congr (fun n hn => by
    unfold keptO; rw [ite_eq_right (of_decide_eq_true (List.all_eq_true.mp h n hn))]) (kernelOracle_ret B)

theorem keptO_runs (h : noKernelB K = true) (c : CallOracle) : KernelRuns (keptO K c) := (keptO_eval h c 0).runs

end PureVeir.Proof.Used
