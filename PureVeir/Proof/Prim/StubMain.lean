module

public import PureVeir.Proof.Prim.StubBody
import PureVeir.Proof.RcNumRt.Mul
import all Veir.Interpreter.Memory

/-!
# The stub meets the contract of its entry, for every signature

`S : StubSig` is a signature with `S.okB = true`, `f` a function on Lean values, `k` the symbol of a
kernel that computes `f` on the set `dom`, on the memories of a run: `S.KernelSpec k dom f (guardOracle call)`.
`c x := clampArgs S.args x` are the arguments that the kernel gets (each count at most its bound).

* `stub_run`: if `dom (c x)`, every run of the stub fails (an allocation or the kernel failed) or ends in
  `S.Post`: the result is `f (c x)`, and every object that existed, its count included, is unchanged.
* `stub_total`: if the heap and the stack have room (`Space`) and the kernel returns, the stub returns.
* `stub_funContract`, `stubEntry_ok`: the route without counts. The stub meets `funContract`, and it is
  the function of an entry of a table of primitives whose contract speaks of the kernel only. The contract
  of the entry is `KernelSpec` at the oracle of the module, on all memories: an external kernel meets it;
  for a kernel that is a function of the module use `stub_funContract`, or the entry with
  `correctT_ds_guard` (`Guarded.lean`), which takes the contracts on the memories of a run.
* **The domain in the entry** (`domSem`): the entry stands for the function `x ↦ f (c x)` where `dom (c x)`
  holds, and has no meaning elsewhere. If the bounds of the counts imply `dom`, the function is total
  (`domSem_total`), and `TableFits.calls` asks of the Lean definition of the primitive only that it computes
  this function: the definition has to take the minimum with the bound itself, or not return above it. If
  the bounds do not imply `dom`, `TableFits.calls` asks that the Lean definition returns at no `x` with
  `¬ dom (c x)`. This is about the definition, for all arguments, and not about the calls in the program
  (`calls_outside_false`, `PureVeirTest/Prim/StubContract.lean`): a caller that stays in the domain does
  not help, and neither does a test in the definition that returns a default value outside of `dom`. So
  for a kernel with a domain use counts with bounds.
* `flatKernel_call_fails`: a kernel with `FlatKernel` returns no value, and a call operation of the emitter
  fails on it. So `FlatKernel` at the oracle of the module is not a usable premise: with it the contract of
  the stub would hold only because the stub always fails. `kernelSpec_of_flat` is the corrected form: the
  oracle at the kernel is `regRet E`, the call that leaves an unspecified word in the result register.
  `kernelSpec_of_flatSep` is the same for a kernel whose inputs must not overlap, and `S.apart`.

The route with counts and freeing is in `StubCnt.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.Prim

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Mpn (argPtr argWord guardOracle)
open PureVeir.Proof.Mpn.Cnt (Own)

variable {T : MTy → TypeAttr} {call : CallOracle} {S : StubSig} {name k : String}
  {dom : StubArgs S.args → Prop} {f : StubArgs S.args → S.res.repr.α}

/-! ## The frame of the call -/

theorem run_fn {F : Nat} {args : List RuntimeValue} {r : Regs} {m : MemoryState}
    (hb : bindArgs (params S.args 0) args = some r) :
    runFuncCFG T call (F + 1) (S.fn name k) args.toArray m =
      (execOps T call (S.ops k) (r, Mpn.enter m) >>= fun s =>
        match s.1 S.retArg.1 with
        | some rv => .ok (s.2.popFrame m.depth, #[rv])
        | none => .fail none) := by
  simp only [runFuncCFG, StubSig.fn, hb, runFrom]
  show (execOps T call (S.ops k) (r, Mpn.enter m) >>= _ >>= _) = _
  rw [Interp.bind_assoc']
  congr 1
  funext s
  obtain ⟨r', m'⟩ := s
  dsimp only
  cases r' S.retArg.1 <;> rfl

theorem ArgsAt.mono {m m' : MemoryState} (he : Extends m m') : ∀ {ts : List WTy} {x : StubArgs ts}
    {args : List RuntimeValue}, ArgsAt m ts x args → ArgsAt m' ts x args
  | [], _, [], _ => trivial
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, _ :: _, h => ⟨h.1.mono he, ArgsAt.mono he h.2⟩

/-- The run of the function: the block in a new frame, then the return. -/
theorem stub_okIf {P : Prop} (hS : S.okB = true)
    (hT : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hfr : S.buffered = true → S.rc = true → ∀ a m, call (sym "pg_free") a m = pgFreeModel a m)
    {m : MemoryState} {sp : Nat} {fr : KFrame}
    (hk : ∀ m', Own (Mpn.enter m) m' (bufL S (Mpn.enter m)) → S.KernelAt k dom f call m')
    (ht : P → ∀ m', Own (Mpn.enter m) m' (bufL S (Mpn.enter m)) → StackRoom sp fr m' → ∀ dst x vs, dom x →
      S.KernelPre m' dst x vs → ∃ r, call (sym k) (S.dstArg dst ++ vs).toArray m' = .ok r)
    (hinv : HeapInv m) (hroom : P → Space sp fr m S.need) {args : List RuntimeValue} {x : StubArgs S.args}
    (hd : dom (clampArgs S.args x)) (hx : ArgsAt m S.args x args) (F : Nat) :
    OkIf P (runFuncCFG T call (F + 1) (S.fn name k) args.toArray m) fun r =>
      ∃ m', r.1 = m'.popFrame m.depth ∧ S.Post (Mpn.enter m) (f (clampArgs S.args x)) (m', r.2) := by
  obtain ⟨r, h1, h2⟩ := params_bind S.args 0 x args hx
  rw [run_fn h1]
  have hx' : ArgsAt (Mpn.enter m) S.args x args := hx.mono (extends_depth m _)
  obtain ⟨sg, hT64⟩ := hT 64
  refine (stub_body (P := P) hT64 hS hal hfr hk ht (heapInv_depth hinv _)
    (fun hp => (hroom hp).congr rfl rfl) hd hx' h2).bind ?_
  rintro ⟨r', m'⟩ ⟨rv, h3, h4⟩
  simp only at h3 h4 ⊢
  rw [h3]
  exact .ok ⟨m', rfl, h4⟩

theorem objAt_ext {m m' : MemoryState} (he : Extends m m') {i a s : Nat} (h : ObjAt m i a s) :
    ObjAt m' i a s := by
  obtain ⟨o, h1, h2, h3, h4⟩ := h; exact ⟨o, he.objects i o h1 h3, h2, h3, h4⟩

theorem out_ext : ∀ {t : WTy} {m m' : MemoryState} {d : Nat} {y : t.repr.α} {u : RuntimeValue},
    t.isArr = false → t.Out m d y u → t.Out m' d y u := fun h => out_word' _ h

/-- The result is still there in an extension of the memory. -/
theorem StubSig.ResAt.ext {m m₁ m₂ : MemoryState} (he : Extends m₁ m₂) {ws : List UInt64}
    {y : S.res.repr.α} {rv : RuntimeValue} (h : S.ResAt m m₁ ws y rv) : S.ResAt m m₂ ws y rv := by
  unfold StubSig.ResAt at *
  by_cases hr : S.res.isArr = true
  · rw [ite_eq_left hr] at h ⊢
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨a, h1, h2, h3, objAt_ext he h4, h5.mono he, h6.mono he⟩
  · rw [ite_eq_right hr] at h ⊢
    exact out_ext (by simpa using hr) h

/-- The postcondition after the return. -/
theorem StubSig.Post.ret {m m' : MemoryState} {y : S.res.repr.α} {rs : Array RuntimeValue} (hn : NLA m)
    (h : S.Post (Mpn.enter m) y (m', rs)) : S.Post m y (m'.popFrame m.depth, rs) := by
  obtain ⟨h1, ⟨rv, h2, h3⟩, h4⟩ := h
  refine ⟨h1.ret hn, ⟨rv, h2, h3.ext (extends_popFrame _ _)⟩, fun hm hw => ?_⟩
  obtain ⟨o, h5, h6, h7⟩ := h4 hm hw
  exact ⟨o, (extends_popFrame m' m.depth).objects _ o h5
    (h1.new _ o h5 (by show m.objects.size ≤ m.objects.size + _; omega)).1, h6, h7⟩

/-- **Every run of the stub** whose kernel is called in its domain fails or ends in `S.Post`. -/
theorem stub_run (hS : S.okB = true)
    (hT : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hfr : S.buffered = true → S.rc = true → ∀ a m, call (sym "pg_free") a m = pgFreeModel a m)
    (hk : S.KernelSpec k dom f (guardOracle call)) {m : MemoryState} {x : StubArgs S.args}
    {args : List RuntimeValue} (hinv : HeapInv m) (hn : NLA m) (hd : dom (clampArgs S.args x))
    (ha : ArgsAt m S.args x args) (F : Nat) :
    OkOrFail (runFuncCFG T call F (S.fn name k) args.toArray m) (S.Post m (f (clampArgs S.args x))) := by
  cases F with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ F =>
    refine ((stub_okIf (P := False) (sp := 0) (fr := ⟨0, 0, []⟩) hS hT hal hfr
      (fun m' ho => StubSig.kernelSpec_guard.mp hk m' ho.heap (ho.nla hn.depth_succ)) (fun h => h.elim) hinv
      (fun h => h.elim) hd ha F).mono ?_).okOrFail
    rintro ⟨m₂, rs⟩ ⟨m', rfl, h⟩
    exact h.ret hn

/-- **The stub returns** when the kernel returns and there is room (`Space`): `S.need` bytes on the heap, and the
    regions `fr` of the kernel (its frame on the stack, its code and constants) outside of the live objects and
    of these bytes, at the stack pointer `sp (m.depth + 1)` that the stub has at the call. -/
theorem stub_total (hS : S.okB = true)
    (hT : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hfr : S.buffered = true → S.rc = true → ∀ a m, call (sym "pg_free") a m = pgFreeModel a m)
    {sp : Nat → Nat} {fr : KFrame} (hk : S.KernelSpec k dom f (guardOracle call))
    (ht : S.KernelTotal k dom sp fr call) {m : MemoryState}
    {x : StubArgs S.args} {args : List RuntimeValue} (hinv : HeapInv m) (hn : NLA m)
    (hd : dom (clampArgs S.args x)) (ha : ArgsAt m S.args x args) (hr : Space (sp (m.depth + 1)) fr m S.need)
    (F : Nat) :
    ∃ r, runFuncCFG T call (F + 1) (S.fn name k) args.toArray m = .ok r ∧
      S.Post m (f (clampArgs S.args x)) r := by
  refine ((stub_okIf (P := True) hS hT hal hfr
    (fun m' ho => StubSig.kernelSpec_guard.mp hk m' ho.heap (ho.nla hn.depth_succ))
    (fun _ m' ho hs => ht m' ho.heap (ho.nla hn.depth_succ) (by rw [ho.depth]; exact hs)) hinv
    (fun _ => hr) hd ha F).mono ?_).total trivial
  rintro ⟨m₂, rs⟩ ⟨m', rfl, h⟩
  exact h.ret hn

/-! ## Without counts -/

theorem rv_word {R : RtCtx} {m : MemoryState} {c : UInt64} {rv : RuntimeValue} :
    Rv R m (.u 64) (.num c.toNat) rv ↔ rv = argWord c.toNat := by
  constructor
  · intro h
    match rv, h with
    | .int w' (.val z), h =>
      obtain ⟨rfl, hz⟩ := h
      unfold argWord
      congr 2
      exact BitVec.eq_of_toNat_eq (by rw [hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.toNat_lt])
  · rintro rfl
    exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.toNat_lt]⟩

/-- **The arguments of the persistent route** are as the stub needs them. -/
theorem argsAt_of_rv {R : RtCtx} [NoKinds R] {m : MemoryState} : ∀ {ts : List WTy} {x : StubArgs ts}
    {args : List RuntimeValue}, (∀ t ∈ ts, t.isArr = true → 0 < t.len) →
    (∀ nm n, WTy.arr nm n ∈ ts → ∀ k, k < n → R.width nm (8 * k) = 8) →
    RvListT R m ((ts.map WTy.repr).map (·.rt)) (Args.vals _ x) args → ArgsAt m ts x args
  | [], _, [], _, _, _ => trivial
  | [], _, _ :: _, _, _, h => absurd (show 0 = _ + 1 from h.1) (by omega)
  | _ :: _, _, [], _, _, h => absurd (show _ + 1 = 0 from h.1) (by omega)
  | t :: ts, x, v :: vs, hl, hw, h => by
    have h : RvListT R m (t.repr.rt :: (ts.map WTy.repr).map (·.rt))
      (t.repr.val x.1 :: Args.vals (ts.map WTy.repr) x.2) (v :: vs) := h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, argsAt_of_rv (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      (fun nm n hm => hw nm n (List.mem_cons_of_mem _ hm))
      ⟨by simpa using h1, by simpa using h2, fun j a b c =>
        h3 (j + 1) (Nat.succ_lt_succ a) (Nat.succ_lt_succ b) (Nat.succ_lt_succ c)⟩⟩
    have h0 := h3 0 (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    simp only [List.getElem_cons_zero] at h0
    cases t with
    | word => exact rv_word.mp h0
    | count _ => exact rv_word.mp h0
    | arr nm n =>
      match v, h0 with
      | .addr (.val p), h0 =>
        exact ⟨p.address.toNat, by simp [argPtr, Mpn.ptrAt_self],
          ((robj_arr (hl _ List.mem_cons_self rfl) (hw nm n List.mem_cons_self) x.1).mp h0).2⟩

theorem argPtr_rv {R : RtCtx} {m : MemoryState} {v : IVal} {a : Nat} (ha : a < 2 ^ 64) :
    Rv R m .obj v (argPtr a) ↔ RObj R m v a := by
  show RObj R m v (ptrAt a).address.toNat ↔ _
  rw [ptrAt_address ha]

/-- An array object with the persistent header represents the array. -/
theorem rv_of_arr {R : RtCtx} [NoKinds R] {m : MemoryState} {a : Nat} (h16 : a % 16 = 0)
    (hw : WordAt m a (headerWord 0 0)) : ∀ {t : WTy} {y : t.repr.α}, t.isArr = true → 0 < t.len →
    (∀ nm n, t = .arr nm n → ∀ k, k < n → R.width nm (8 * k) = 8) → ArrAt m a (t.words y) →
    RObj R m (t.repr.val y) a
  | .word, _, h, _, _, _ => by cases h
  | .count _, _, h, _, _, _ => by cases h
  | .arr nm n, y, _, hl, hwd, h =>
    (robj_arr hl (hwd nm n rfl) y).mpr ⟨⟨by omega, by omega, hw, by omega⟩, h⟩

theorem rt_of_arr : ∀ {t : WTy}, t.isArr = true → t.repr.rt = .obj
  | .word, h => by cases h
  | .count _, h => by cases h
  | .arr _ _, _ => rfl

theorem rv_of_out {R : RtCtx} {m m' : MemoryState} {d : Nat} : ∀ {t : WTy} {y : t.repr.α}
    {u : RuntimeValue}, t.isArr = false → t.Out m d y u → Rv R m' t.repr.rt (t.repr.val y) u
  | .word, _, _, _, h => rv_word.mpr h
  | .count _, _, _, _, h => rv_word.mpr h
  | .arr _ _, _, _, h, _ => by cases h

/-- The result on the persistent route is a value. -/
theorem StubSig.ResAt.rv {R : RtCtx} [NoKinds R] (hS : S.okB = true) (hrc : S.rc = false)
    (hw : S.Widths R) {m m' : MemoryState} {y : S.res.repr.α} {rv : RuntimeValue}
    (h : S.ResAt m m' (S.res.words y) y rv) : Rv R m' S.res.repr.rt (S.res.repr.val y) rv := by
  unfold StubSig.ResAt at h
  by_cases hr : S.res.isArr = true
  · rw [ite_eq_left hr] at h
    obtain ⟨a, rfl, h16, -, ho, hh, hA⟩ := h
    have hh' : WordAt m' a (headerWord 0 0) := by
      unfold StubSig.hdr at hh; rw [hrc] at hh; exact hh
    have hlt := hA.lt
    rw [rt_of_arr hr]
    exact (argPtr_rv (by omega)).mpr (rv_of_arr h16 hh' hr (S.okB_res hS hr).1
      (fun nm n he => hw nm n (.inr he)) hA)
  · rw [ite_eq_right hr] at h
    exact rv_of_out (by simpa using hr) h

theorem argsAt_sig {R : RtCtx} [NoKinds R] (hS : S.okB = true) (hw : S.Widths R) {m : MemoryState}
    {x : StubArgs S.args} {args : List RuntimeValue}
    (h : RvListT R m ((S.args.map WTy.repr).map (·.rt)) (Args.vals _ x) args) : ArgsAt m S.args x args :=
  argsAt_of_rv (fun _ ht hr => (S.okB_args hS ht hr).1) (fun nm n hm => hw nm n (.inl hm)) h

/-- **The stub meets `funContract`**, on the memories of a run (`guardOracle`: no live object of a deeper
    frame): `E` runs the stub at the symbol `s`, up to the operation that a failure reports. -/
theorem stub_funContract {R : RtCtx} [NoKinds R] (hS : S.okB = true) (hrc : S.rc = false)
    (hw : S.Widths R) (hT : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hk : S.KernelSpec k dom f (guardOracle call))
    (hd : ∀ x, dom (clampArgs S.args x)) {s : String} {E : CallOracle}
    (hE : ∀ a m, NLA m → ∃ F, Interp.Agree (E (sym s) a m) (runFuncCFG T call F (S.fn name k) a m)) :
    funContract s (S.args.map WTy.repr) S.res.repr (fun x => f (clampArgs S.args x)) R (guardOracle E) := by
  intro m x args hinv hrl
  refine Mpn.okOrFail_guard.mpr fun hn => ?_
  obtain ⟨F, hF⟩ := hE args.toArray m hn
  refine .of_agree hF ((stub_run hS hT hal (fun _ h => by rw [hrc] at h; cases h) hk hinv hn
    (hd x) (argsAt_sig hS hw hrl) F).mono ?_)
  rintro r ⟨h1, ⟨rv, h2, h3⟩, -⟩
  exact ⟨h1.rt.rt, rv, h2, h3.rv hS hrc hw⟩

open Classical in
/-- **The meaning of the entry**: the function `f` at the arguments that the kernel gets, if they are in the
    domain of the kernel; no meaning elsewhere. -/
noncomputable def domSem (S : StubSig) (dom : StubArgs S.args → Prop) (f : StubArgs S.args → S.res.repr.α)
    (vs : List IVal) : Option IVal :=
  (Args.dec (S.args.map WTy.repr) vs).bind fun x =>
    if dom (clampArgs S.args x) then some (S.res.repr.val (f (clampArgs S.args x))) else none

theorem domSem_eq_some {vs : List IVal} {w : IVal} : domSem S dom f vs = some w ↔
    ∃ x, Args.vals (S.args.map WTy.repr) x = vs ∧ dom (clampArgs S.args x) ∧
      S.res.repr.val (f (clampArgs S.args x)) = w := by
  unfold domSem
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, h1, h2⟩
    split at h2
    · next h => exact ⟨x, Args.vals_dec _ vs x h1, h, by simpa using h2⟩
    · cases h2
  · rintro ⟨x, rfl, h, rfl⟩
    exact ⟨x, Args.dec_vals _ x, by rw [ite_eq_left h]⟩

/-- **No premise for a program**: if the bounds of the counts imply the domain, the meaning of the entry is a
    total function of the Lean values, the one that `funContract` and `stub_funContract` have. -/
theorem domSem_total (hd : ∀ x, dom (clampArgs S.args x)) :
    domSem S dom f = semOf (S.args.map WTy.repr) S.res.repr fun x => f (clampArgs S.args x) := by
  funext vs
  unfold domSem semOf
  cases Args.dec (S.args.map WTy.repr) vs with
  | none => rfl
  | some x => simp only [Option.bind_some, Option.map_some, ite_eq_left (hd x)]

/-- The count that the kernel gets is at most the bound: what a domain `x.count ≤ b` asks for. -/
theorem clamp_count_le (b w : UInt64) : UInt64.toNat (WTy.clamp (.count b) w) ≤ b.toNat := by
  show UInt64.toNat (if w.toNat ≤ b.toNat then w else b) ≤ _
  split
  · assumption
  · exact Nat.le_refl _

/-- Up to the bound the kernel gets the count itself. -/
theorem clamp_count_eq {b w : UInt64} (h : w.toNat ≤ b.toNat) : WTy.clamp (.count b) w = w := ite_eq_left h

/-- The entry of a table of primitives: the Lean function `g` is replaced by the stub of `k`. -/
noncomputable def stubEntry (g : Name) (S : StubSig) (k : String) (dom : StubArgs S.args → Prop)
    (f : StubArgs S.args → S.res.repr.α) : Entry where
  name := g
  ps := (S.args.map WTy.repr).map (·.rt)
  rt := S.res.repr.rt
  sem := domSem S dom f
  impl := S.fn (mangle (nameStr g)) k
  exts := [S.kernelDecl k]
  contract := fun _ E => S.KernelSpec k dom f E

/-- **The stub is an entry**, for every signature without counts and every domain. The contract is
    `KernelSpec`: no theorem for a single kernel is left. -/
theorem stubEntry_ok (R : RtCtx) [NoKinds R] (g : Name) (hS : S.okB = true) (hrc : S.rc = false)
    (hw : S.Widths R) : EntryOK R (stubEntry g S k dom f) where
  name := rfl
  ret := by show S.res.mty = S.res.repr.rt.mty; cases S.res <;> rfl
  stable := fun _ _ h hc m hinv dst x vs hd hp =>
    h k (List.mem_singleton.mpr rfl) _ _ _ (hc m hinv dst x vs hd hp)
  run := fun T hT call _ hal hc F m vs args w hinv hrl hs => by
    obtain ⟨x, hx, hd, rfl⟩ := domSem_eq_some.mp hs
    subst hx
    cases F with
    | zero => exact .inl (runFuncCFG_zero T call _ _ m)
    | succ F =>
      refine ((stub_okIf (P := False) (sp := 0) (fr := ⟨0, 0, []⟩) (name := mangle (nameStr g)) hS hT hal
        (fun _ h => by rw [hrc] at h; cases h) (fun m' ho => hc m' ho.heap) (fun h => h.elim) hinv
        (fun h => h.elim) hd (argsAt_sig hS hw hrl) F).mono ?_).okOrFail
      rintro ⟨m₂, rs⟩ ⟨m', rfl, h1, ⟨rv, h2, h3⟩, -⟩
      exact ⟨((extends_depth m _).trans h1.ext).trans (extends_popFrame _ _), heapInv_popFrame h1.heap _,
        rv, h2, (h3.ext (extends_popFrame _ _)).rv hS hrc hw⟩

/-! ## `FlatKernel` -/

/-- **A call of a kernel with `FlatKernel` does not succeed** in the emitter's semantics: it returns no
    value, and `MOp.call` needs one. -/
theorem flatKernel_call_fails {s : String} {n : Nat} {lens : List Nat}
    {g : List (List UInt64) → Vector UInt64 n} {E : CallOracle} (h : FlatKernel s n lens g E)
    {m : MemoryState} {dst : UInt64} {srcs : List UInt64} {ins : List (List UInt64)} (hinv : HeapInv m)
    (hd : HeapHolds m dst.toNat (8 * n)) (hl : ins.map List.length = lens) (hs : srcs.length = ins.length)
    (hi : ∀ i (h : i < ins.length) (h' : i < srcs.length), FlatAt m srcs[i].toNat ins[i] ∧
      (srcs[i].toNat + 8 * ins[i].length ≤ dst.toNat ∨ dst.toNat + 8 * n ≤ srcs[i].toNat))
    {r : String} {t : MTy} {as : List MArg} {regs : Regs}
    (ha : as.mapM (fun a => regs a.1) = some ((dst :: srcs).map fun p => .addr (.val ⟨p⟩))) :
    ∃ op, execOp T E (.call r t s as) (regs, m) = .fail op := by
  rcases h m dst srcs ins hinv hd hl hs hi with ⟨op, h1⟩ | ⟨a, h1, h2, -⟩
  · exact ⟨op, by simp only [execOp, ha, h1]; rfl⟩
  · obtain ⟨m', rs⟩ := a
    simp only at h2; subst h2
    exact ⟨none, by simp only [execOp, ha, h1]; rfl⟩

theorem kInsAt_bufs {m : MemoryState} {dst len : Nat} : ∀ {ins : List (List UInt64)}
    {vs : List RuntimeValue}, KInsAt m dst len (ins.map KIn.buf) vs →
    ∃ srcs : List UInt64, vs = srcs.map (fun p => .addr (.val ⟨p⟩)) ∧ srcs.length = ins.length ∧
      ∀ i (h : i < ins.length) (h' : i < srcs.length), FlatAt m srcs[i].toNat ins[i] ∧
        Mpn.Apart srcs[i].toNat (8 * ins[i].length) dst len
  | [], [], _ => ⟨[], rfl, rfl, fun i h => absurd h (by simp)⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | ws :: ins, v :: vs, h => by
    obtain ⟨⟨a, rfl, hh, hf, hap⟩, h2⟩ := h
    obtain ⟨srcs, rfl, hl, hs⟩ := kInsAt_bufs h2
    have ha : (UInt64.ofNat a).toNat = a := by
      have := hh.lt
      simp only [UInt64.toNat_ofNat']; omega
    refine ⟨UInt64.ofNat a :: srcs, rfl, by simp [hl], fun i h1 h2 => ?_⟩
    cases i with
    | zero => simp only [List.getElem_cons_zero, ha]; exact ⟨hf, hap⟩
    | succ i => simpa using hs i (by simpa using h1) (by simpa using h2)

theorem out_of_flat : ∀ (t : WTy) {m : MemoryState} {d : Nat} {y : t.repr.α} {u : RuntimeValue},
    t.isArr = true → FlatAt m d (t.words y) → t.Out m d y u
  | .word, _, _, _, _, h, _ => by cases h
  | .count _, _, _, _, _, h, _ => by cases h
  | .arr _ _, _, _, _, _, _, h => h

/-- What `FlatKernel` states of a run, as the clause of `KernelAt` for `regRet`. -/
theorem kernelAt_of_flat {s : String} {E : CallOracle} (harr : S.res.isArr = true) {m : MemoryState} {dst : Nat}
    {srcs : List UInt64} {y : S.res.repr.α} (hd : (UInt64.ofNat dst).toNat = dst)
    (key : OkOrFail (E (sym s) ((UInt64.ofNat dst :: srcs).map fun p => .addr (.val ⟨p⟩)).toArray m) fun r =>
      r.2 = #[] ∧ FlatAt r.1 (UInt64.ofNat dst).toNat (S.res.words y) ∧
      r.1.objects = m.objects ∧ r.1.globals = m.globals ∧
      ∀ a : Nat, a < 2 ^ 64 → (a < (UInt64.ofNat dst).toNat ∨ (UInt64.ofNat dst).toNat + 8 * S.res.len ≤ a) →
        r.1.byte (UInt64.ofNat a) = m.byte (UInt64.ofNat a)) :
    OkOrFail (regRet E (sym s) (S.dstArg dst ++ srcs.map fun p => RuntimeValue.addr (.val ⟨p⟩)).toArray m) fun r =>
      Mpn.Writes m r.1 dst (8 * S.res.len) ∧ ∃ u, r.2 = #[u] ∧ S.res.Out r.1 dst y u := by
  have hargs : (S.dstArg dst ++ srcs.map fun p => RuntimeValue.addr (.val ⟨p⟩)) =
      (UInt64.ofNat dst :: srcs).map fun p => RuntimeValue.addr (.val ⟨p⟩) := by
    simp [StubSig.dstArg, harr, argPtr, ptrAt]
  rw [hargs]
  rcases key with ⟨op, e⟩ | ⟨⟨m', rs⟩, e, hr, hf, ho, hg, hb⟩
  · exact .inl ⟨op, by simp only [regRet, e]⟩
  · simp only at hr; subst hr
    rw [hd] at hf hb
    exact .inr ⟨({ m' with depth := m.depth, heapLimit := m.heapLimit }, #[.int 64 .poison]),
      by simp only [regRet, e]; rfl, ⟨ho, hg, rfl, rfl, hb⟩, _, rfl, out_of_flat _ harr hf⟩

/-- `FlatKernel` for a kernel whose inputs must not overlap: the last premise is new. A kernel with the
    condition `AbiLayout.Regions` of VeriHax and two inputs gives this, and not `FlatKernel`. -/
def FlatKernelSep (s : String) (n : Nat) (lens : List Nat)
    (f : List (List UInt64) → Vector UInt64 n) (E : CallOracle) : Prop :=
  ∀ (m : MemoryState) (dst : UInt64) (srcs : List UInt64) (ins : List (List UInt64)),
    HeapInv m → HeapHolds m dst.toNat (8 * n) →
    ins.map List.length = lens → srcs.length = ins.length →
    (∀ i (h : i < ins.length) (h' : i < srcs.length), FlatAt m srcs[i].toNat ins[i] ∧
      (srcs[i].toNat + 8 * ins[i].length ≤ dst.toNat ∨ dst.toNat + 8 * n ≤ srcs[i].toNat)) →
    (∀ i j (h : i < ins.length) (h' : i < srcs.length) (g : j < ins.length) (g' : j < srcs.length), i < j →
      Mpn.Apart srcs[i].toNat (8 * ins[i].length) srcs[j].toNat (8 * ins[j].length)) →
    OkOrFail (E (sym s) ((dst :: srcs).map fun p => .addr (.val ⟨p⟩)).toArray m) fun r =>
      r.2 = #[] ∧ FlatAt r.1 dst.toNat (f ins).toList ∧
      r.1.objects = m.objects ∧ r.1.globals = m.globals ∧
      ∀ a : Nat, a < 2 ^ 64 → (a < dst.toNat ∨ dst.toNat + 8 * n ≤ a) →
        r.1.byte (UInt64.ofNat a) = m.byte (UInt64.ofNat a)

theorem kSep_bufs {ins : List (List UInt64)} {srcs : List UInt64}
    (h : KSep (ins.map KIn.buf) (srcs.map fun p => .addr (.val ⟨p⟩))) (i j : Nat) (hi : i < ins.length)
    (hi' : i < srcs.length) (hj : j < ins.length) (hj' : j < srcs.length) (hij : i < j) :
    Mpn.Apart srcs[i].toNat (8 * ins[i].length) srcs[j].toNat (8 * ins[j].length) := by
  have h1 := List.pairwise_iff_getElem.mp h i j (by simp; omega) (by simp; omega) hij
  simp only [List.getElem_zip, List.getElem_map] at h1
  obtain ⟨a, b, h2, h3, h4, h5, h6⟩ := h1
  have key : ∀ (p : UInt64) (c : Nat), c < 2 ^ 64 → RuntimeValue.addr (.val ⟨p⟩) = argPtr c → p.toNat = c :=
    fun p c hc h => by
      refine argPtr_inj p.toNat_lt hc ?_
      rw [← h]; simp [argPtr, ptrAt]
  rw [key _ a (by omega) h2, key _ b (by omega) h3]
  exact h6

/-- **`FlatKernelSep` gives the contract that the stub needs when `S.apart`**: with copies (`sep`), and without
    copies if the kernel reads at most one buffer. `hin` has the limits that `kernelSpec_of_flat` states: a
    signature with a word or a count that goes to the kernel does not meet it, and one with an update in
    place meets it only if `f` ignores that argument. For such a kernel (a chain with a count) prove
    `KernelSpec` itself. -/
theorem kernelSpec_of_flatSep {s : String} {lens : List Nat}
    {g : List (List UInt64) → Vector UInt64 S.res.len} {E : CallOracle}
    (h : FlatKernelSep s S.res.len lens g E) (hm : S.apart = true) (harr : S.res.isArr = true)
    (hin : ∀ x, dom x → ∃ ins : List (List UInt64), S.inputs x = ins.map KIn.buf ∧
      ins.map List.length = lens ∧ S.res.words (f x) = (g ins).toList) : S.KernelSpec s dom f (regRet E) := by
  rintro m hinv dst x vs hdx ⟨hd, hk, -, hsep⟩
  obtain ⟨ins, h1, h2, h3⟩ := hin x hdx
  have hsep := hsep hm
  rw [h1] at hk hsep
  obtain ⟨srcs, rfl, hl, hs⟩ := kInsAt_bufs hk
  have hd := hd harr
  have hdt : (UInt64.ofNat dst).toNat = dst := by
    have := hd.lt
    simp only [UInt64.toNat_ofNat']; omega
  refine kernelAt_of_flat harr hdt ?_
  rw [h3]
  exact h m (UInt64.ofNat dst) srcs ins hinv (by rw [hdt]; exact hd) h2 hl
    (fun i a b => by rw [hdt]; exact hs i a b) (kSep_bufs hsep)

/-- **`FlatKernel` gives the contract that the stub needs**, for the call that leaves an unspecified word in
    the result register. `hin`: the inputs of the kernel are buffers of the lengths `lens`, and `f` is the
    function of the kernel on them. For `Mode.direct` these are the arrays among the arguments; for
    `Mode.join` there is one buffer, with all words. `hin` excludes a signature with an unboxed word that
    goes to the kernel, and `Mode.inPlace j` unless `f` ignores the argument `j`: `FlatKernel` has no word
    operand and does not read its result buffer. -/
theorem kernelSpec_of_flat {s : String} {lens : List Nat}
    {g : List (List UInt64) → Vector UInt64 S.res.len} {E : CallOracle}
    (h : FlatKernel s S.res.len lens g E) (harr : S.res.isArr = true)
    (hin : ∀ x, dom x → ∃ ins : List (List UInt64), S.inputs x = ins.map KIn.buf ∧
      ins.map List.length = lens ∧ S.res.words (f x) = (g ins).toList) : S.KernelSpec s dom f (regRet E) := by
  rintro m hinv dst x vs hdx ⟨hd, hk, -⟩
  obtain ⟨ins, h1, h2, h3⟩ := hin x hdx
  rw [h1] at hk
  obtain ⟨srcs, rfl, hl, hs⟩ := kInsAt_bufs hk
  have hd := hd harr
  have hdt : (UInt64.ofNat dst).toNat = dst := by
    have := hd.lt
    simp only [UInt64.toNat_ofNat']; omega
  refine kernelAt_of_flat harr hdt ?_
  rw [h3]
  exact h m (UInt64.ofNat dst) srcs ins hinv (by rw [hdt]; exact hd) h2 hl
    (fun i a b => by rw [hdt]; exact hs i a b)

end PureVeir.Proof.Prim
