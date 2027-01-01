module

public import PureVeir.Proof.Prim.StubMain
import PureVeir.Proof.RcNumRt.Mul
import all Veir.Interpreter.Memory

/-!
# The stub on the counted heap: the route with counts and freeing

* `stub_counted`: a result that is an array is a new counted object with one reference; the counted heap
  before the call, with every count in it, is still there.
* `stub_counted_word`: with a word as result the counted heap is as before.
* `argsAt_of_held`: the arguments of these theorems from the persistent view `m₀` of the memory: references
  that the caller holds, or that a counted object holds.

Both theorems have the premise that the arguments that the kernel gets, `clampArgs S.args x`, are in its
domain, and include `S.Post`, so the buffer of the copies is freed, and overwritten first with
`wipe`. `argsAt_of_held` is for counted objects; for a persistent array give `ArgsAt` directly.
-/

@[expose] public section

namespace PureVeir.Proof.Prim

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Mpn (argPtr argWord guardOracle Filled Writes)
open PureVeir.Proof.Mpn.Cnt (Own Fresh)
open PureVeir.Proof.RcMain.Free (NumM LiveB RankM CHeapX CAny idxs self_mem_idxs)

variable {T : MTy → TypeAttr} {call : CallOracle} {S : StubSig} {name k : String}
  {dom : StubArgs S.args → Prop} {f : StubArgs S.args → S.res.repr.α}

variable [NumM] [LiveB] [RankM] {U G : List CEnt} {Tk D : List Nat} {m₀ m : MemoryState}

/-! ## The arguments -/

/-- The references among the arguments are held by the caller: in `Tk` or in a counted object. -/
def Held (G : List CEnt) (Tk : List Nat) (args : List RuntimeValue) : Prop :=
  ∀ p : Pointer, .addr (.val p) ∈ args → p.address.toNat ∈ Tk ++ G.flatMap CEnt.ws

/-- An array of the view, at a counted object, is an array of the memory. -/
theorem arr_of_counted {R : RtCtx} [NoKinds R] (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hch : RcMain.Free.CHeap U m G Tk) {g : CEnt} (hg : g ∈ G) {nm : Name} {n : Nat} (hn : 0 < n)
    (hw : ∀ k, k < n → R.width nm (8 * k) = 8) {ws : Vector UInt64 n}
    (h : RObj R m₀ ((wordsR nm n).val ws) g.a) : ArrAt m g.a ws.toList := by
  have hc := hch.obj g hg
  have hsz : arrBytes n ≤ g.s := by
    have hh := ((robj_arr hn hw ws).mp h).2.holds
    rw [show ws.toList.length = n from ws.length_toList] at hh
    obtain ⟨o, ho, -, -, h1, h2, -⟩ := hh
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
    have h3 := hv.objects i hi
    have hb : (killIf D i m₀.objects[i]).base = m₀.objects[i].base := by unfold killIf; split <;> rfl
    have hs : (killIf D i m₀.objects[i]).size = m₀.objects[i].size := by unfold killIf; split <;> rfl
    unfold arrBytes at h2 ⊢
    by_cases hig : i = g.i
    · subst hig
      obtain ⟨o', h4, -, -, h5, h6, -⟩ := hc.obj
      rw [h3] at h4; cases h4
      rw [hb] at h5; rw [hs] at h6; omega
    · have h4 := hc.excl i _ h3 hig (by rw [hs]; omega)
      rw [hb, hs] at h4
      have := hch.udisj.size g (hch.sub g hg); omega
  refine arr_of_view hv hn hw h (hc.obj.holds (Nat.le_refl _) (by omega)) fun c hcU => ?_
  unfold arrBytes at hsz ⊢
  have := hch.udisj.rcAvoid (hch.sub g hg) (b := g.a + 8) (k := 8 * n) (by omega) (by omega) c hcU
  omega

/-- **The arguments of the counted route** are as the stub needs them, when the caller holds them. -/
theorem argsAt_of_held {R : RtCtx} [NoKinds R] (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hch : RcMain.Free.CHeap U m G Tk) (hcl : CClosed G Tk) : ∀ {ts : List WTy} {x : StubArgs ts}
    {args : List RuntimeValue}, (∀ t ∈ ts, t.isArr = true → 0 < t.len) →
    (∀ nm n, WTy.arr nm n ∈ ts → ∀ k, k < n → R.width nm (8 * k) = 8) →
    RvListT R m₀ ((ts.map WTy.repr).map (·.rt)) (Args.vals _ x) args → Held G Tk args → ArgsAt m ts x args
  | [], _, [], _, _, _, _ => trivial
  | [], _, _ :: _, _, _, h, _ => absurd (show 0 = _ + 1 from h.1) (by omega)
  | _ :: _, _, [], _, _, h, _ => absurd (show _ + 1 = 0 from h.1) (by omega)
  | t :: ts, x, v :: vs, hl, hw, h, hh => by
    have h : RvListT R m₀ (t.repr.rt :: (ts.map WTy.repr).map (·.rt))
      (t.repr.val x.1 :: Args.vals (ts.map WTy.repr) x.2) (v :: vs) := h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, argsAt_of_held hv hch hcl (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      (fun nm n hm => hw nm n (List.mem_cons_of_mem _ hm))
      ⟨by simpa using h1, by simpa using h2, fun j a b c =>
        h3 (j + 1) (Nat.succ_lt_succ a) (Nat.succ_lt_succ b) (Nat.succ_lt_succ c)⟩
      fun p hp => hh p (List.mem_cons_of_mem _ hp)⟩
    have h0 := h3 0 (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    simp only [List.getElem_cons_zero] at h0
    cases t with
    | word => exact rv_word.mp h0
    | count _ => exact rv_word.mp h0
    | arr nm n =>
      match v, h0, hh with
      | .addr (.val p), h0, hh =>
        have hn := hl _ List.mem_cons_self rfl
        have hwd := hw nm n List.mem_cons_self
        have he : p.address.toNat % 2 = 0 := ((robj_arr hn hwd x.1).mp h0).1.2.2.2
        obtain ⟨g, hg, hga⟩ := List.mem_map.mp ((hcl _ (hh p List.mem_cons_self)).resolve_left (by omega))
        refine ⟨p.address.toNat, by simp [argPtr, Mpn.ptrAt_self], ?_⟩
        have h0 : RObj R m₀ ((wordsR nm n).val x.1) p.address.toNat := h0
        rw [← hga] at h0 ⊢
        exact arr_of_counted hv hch hg hn hwd h0

/-! ## The new object -/

omit [NumM] [LiveB] [RankM] in
/-- The object of the result is a counted object with count 1. -/
theorem cObj_new {m' : MemoryState} {L : List Nat} {a n : Nat} (ho : Own m m' L) (h16 : a % 16 = 0)
    (h64 : 65536 ≤ a) (hO : ObjAt m' m.objects.size a (arrBytes n))
    (hh : WordAt m' a (RC.initWord 0 0 (arrBytes n))) : CObj m' (arrEnt a m.objects.size n) 1 := by
  have hlt := (Mpn.Cnt.objAt_holds hO).lt
  unfold arrBytes at hlt
  have hb : ∀ j, j < 8 → m'.byte (UInt64.ofNat (a + j)) =
      ⟨UInt8.ofNat (RC.initWord 0 0 (arrBytes n) / 2 ^ (8 * j)), 0⟩ := fun j hj => by
    have := hh.2.2 j (by simpa using hj)
    rwa [leBytes_getElem] at this
  have hi := fun j hj => initWord_byte (t := 0) (o := 0) (s := arrBytes n) (j := j) (by omega) (by omega) hj
  refine ⟨by simp only [arrEnt]; omega, by simp only [arrEnt]; omega, by simp [arrEnt]; omega,
    by simp [arrEnt], by simp [arrEnt, arrBytes], hO, ho.uniq hO (Nat.le_refl _) (by unfold arrBytes; omega),
    ⟨by decide, fun j hj => ?_⟩, ⟨0, by omega, by decide, fun j hj => ?_⟩, ⟨by simp [arrEnt], fun j hj => ?_⟩,
    fun k hk => absurd hk (by simp [arrEnt]), ho.excl hO (Nat.le_refl _)⟩
  · have hj : j < 4 := by simpa using hj
    rw [leBytes_getElem]
    exact (hb j (by omega)).trans (by rw [(hi j (by omega)).1 hj])
  · have hj : j < 1 := by simpa using hj
    obtain rfl : j = 0 := by omega
    rw [leBytes_getElem]
    exact (hb 7 (by omega)).trans (by rw [(hi 7 (by omega)).2.2.2 rfl])
  · have hj : j < 1 := by simpa using hj
    obtain rfl : j = 0 := by omega
    rw [leBytes_getElem]
    exact (hb 6 (by omega)).trans (by rw [(hi 6 (by omega)).2.2.1 rfl]; simp [arrEnt])

omit [NumM] [LiveB] [RankM] in
/-- A store into bytes that are outside every object of `m₀` keeps an extension of `m₀`. -/
theorem extends_writes {m₁ m₂ : MemoryState} {b len : Nat} (he : Extends m₀ m₁) (hw : Writes m₁ m₂ b len)
    (hf : ∀ c, HeapHolds m₀ c 1 → c < b ∨ b + len ≤ c) : Extends m₀ m₂ := by
  refine ⟨fun i o h1 h2 => by rw [hw.objects]; exact he.objects i o h1 h2, fun c hc => ?_, fun p s hp => ?_,
    hw.globals.trans he.globals⟩
  · have := hc.lt
    rw [hw.bytes c (by omega) (hf c hc)]; exact he.bytes c hc
  · rw [globalAt?_of_bases hw.globals (fun _ i _ => by rw [hw.objects]) p]; exact he.globalAt p s hp

/-! ## The theorems -/

/-- **The stub on the counted heap, array result.** `m₀` is the persistent view of the memory `m`. The run
    fails, or it returns the address `p` of a new object, the entry `e` with the one reference `p`; the
    counted heap `G` with its references `Tk` is still there, so every count in it is as before (the
    arguments are borrowed); and `e` represents the value of `f` at the arguments that the kernel gets. -/
theorem stub_counted {R : RtCtx} [NoKinds R] (hS : S.okB = true) (hrc : S.rc = true)
    (harr : S.res.isArr = true) (hw : S.Widths R)
    (hT : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hfr : ∀ a m, call (sym "pg_free") a m = pgFreeModel a m)
    (hk : S.KernelSpec k dom f (guardOracle call)) {x : StubArgs S.args} {args : List RuntimeValue}
    (hn : NLA m) (hinv : HeapInv m₀) (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hch : RcMain.Free.CHeap U m G Tk) (hcl : CClosed G Tk) (hd : dom (clampArgs S.args x))
    (ha : ArgsAt m S.args x args) (F : Nat) :
    OkOrFail (runFuncCFG T call F (S.fn name k) args.toArray m) fun r =>
      S.Post m (f (clampArgs S.args x)) r ∧ NLA r.1 ∧ ∃ p D' m₀', let e := arrEnt p m.objects.size S.res.len
        r.2 = #[argPtr p] ∧ CountViewD ((e :: U).map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧
        RcMain.Free.CHeap (e :: U) r.1 (e :: G) (p :: Tk) ∧ CClosed (e :: G) (p :: Tk) ∧
        RcMain.Free.total (e :: G) (p :: Tk) = RcMain.Free.total G Tk + 1 ∧
        RObj R m₀' (S.res.repr.val (f (clampArgs S.args x))) p := by
  have hinvm := hv.heapInv hinv
  refine (stub_run hS hT hal (fun _ _ => hfr) hk hinvm hn hd ha F).mono ?_
  rintro ⟨m', rs⟩ hP
  refine ⟨hP, ?_⟩
  obtain ⟨ho, ⟨rv, hrs, hR⟩, -⟩ := hP
  simp only at ho hrs hR
  subst hrs
  unfold StubSig.ResAt at hR
  rw [ite_eq_left harr] at hR
  obtain ⟨a, rfl, h16, h64, hO, hh, hA⟩ := hR
  rw [ite_eq_left harr, hrc] at ho
  have ho : Own m m' [m.objects.size] := ho.sub (by simp)
  have hh : WordAt m' a (RC.initWord 0 0 (arrBytes S.res.len)) := by
    unfold StubSig.hdr at hh; rw [hrc] at hh; exact hh
  have hlt := hA.lt
  rw [WTy.words_length] at hlt
  unfold arrBytes at hlt
  refine ⟨ho.nla hn, a, ?_⟩
  -- every entry lies below the new object
  have hpast : ∀ o ∈ m.objects, o.base.toNat + o.size < a := by
    obtain ⟨o', h1, -, -, h2, -⟩ := id hO
    intro o hom
    have := ho.grow.past _ o' h1 (Nat.le_refl _) o hom; omega
  have hbel := hch.below hpast
  -- the counted heap
  obtain ⟨c1, c2, c3⟩ := CHeapX.addAny (Lf := []) (e := arrEnt a m.objects.size S.res.len) (Tk := Tk)
    (hch.growX (X' := [m.objects.size]) ho.grow (by simp)
      (fun _ j o h1 h2 _ h4 => (ho.new j o h1 h2).2 h4)) hcl rfl
    (.inl (cObj_new ho h16 h64 hO hh)) hbel rfl (fun _ => h16)
  -- the view
  have hC : ∀ c ∈ U.map CEnt.a, c + 6 ≤ a := fun c hc => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    have := (hbel g hg).1; have := hch.udisj.size g hg; omega
  obtain ⟨m₁, D', v1, v2, v3⟩ := hv.grow hinv ho.heap (hch.ulim hinvm) ho.grow
  have hh1 : HeapHolds m₁ a (arrBytes S.res.len) := v1.heapHolds_up (Mpn.Cnt.objAt_holds hO)
  obtain ⟨m₂, hst, hF⟩ := (Filled.start (n := 1) (LiveHolds.of_heapHolds
    (hh1.sub (Nat.le_refl _) (by unfold arrBytes; omega)))).snoc v2 (w := headerWord 0 0) (by simp)
    (headerWord_lt' (by omega) (by omega))
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hst
  have hW : Writes m₁ m₂ a 8 := hF.writes
  have hA1 : ArrAt m₁ a (S.res.words (f (clampArgs S.args x))) := by
    refine ⟨by rw [WTy.words_length]; exact hh1, fun j hj => v1.scalarAt_up (hA.words j hj) fun c hc => ?_⟩
    have := hC c hc; omega
  refine ⟨D', m₂, rfl, v1.switch_hdr (P := a) (by omega) (by omega) (by omega) (BytesVal.of_scalarAt hh) hst,
    hW.heapInv v2, extends_writes v3 hW fun c hc => ?_, c1, c2, c3, ?_⟩
  · -- an object of the view is an object of the memory
    obtain ⟨o, hom, -, -, h1, h2, -⟩ := hc
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hom
    have h3 := hpast _ (Array.mem_of_getElem? (hv.objects i hi))
    have hb : (killIf D i m₀.objects[i]).base = m₀.objects[i].base := by unfold killIf; split <;> rfl
    have hs : (killIf D i m₀.objects[i]).size = m₀.objects[i].size := by unfold killIf; split <;> rfl
    rw [hb, hs] at h3; omega
  · have hw0 : WordAt m₂ a (headerWord 0 0) := by
      have := Mpn.LimbsAt.word (m := m₂) (a := a) (ls := [] ++ [headerWord 0 0])
        ⟨by simpa using hW.heapHolds (hh1.sub (Nat.le_refl _) (by unfold arrBytes; omega)), hF.limbs, hF.bytes⟩
        (k := 0) (by simp)
      simpa using this
    exact rv_of_arr h16 hw0 harr (S.okB_res hS harr).1 (fun nm n he => hw nm n (.inr he))
      (hA1.writes hW (.inr (by omega)))

/-- **The stub on the counted heap, word result**: the counted heap is as before. -/
theorem stub_counted_word {R : RtCtx} [NoKinds R] (hS : S.okB = true) (hrc : S.rc = true)
    (harr : S.res.isArr = false)
    (hT : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hfr : ∀ a m, call (sym "pg_free") a m = pgFreeModel a m)
    (hk : S.KernelSpec k dom f (guardOracle call)) {x : StubArgs S.args} {args : List RuntimeValue}
    (hn : NLA m) (hinv : HeapInv m₀) (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hch : RcMain.Free.CHeap U m G Tk) (hd : dom (clampArgs S.args x)) (ha : ArgsAt m S.args x args)
    (F : Nat) :
    OkOrFail (runFuncCFG T call F (S.fn name k) args.toArray m) fun r =>
      S.Post m (f (clampArgs S.args x)) r ∧ NLA r.1 ∧ ∃ rv D' m₀', r.2 = #[rv] ∧
        Rv R m₀' S.res.repr.rt (S.res.repr.val (f (clampArgs S.args x))) rv ∧ CountViewD (U.map CEnt.a) D' m₀' r.1 ∧
        HeapInv m₀' ∧ Extends m₀ m₀' ∧ RcMain.Free.CHeap U r.1 G Tk := by
  have hinvm := hv.heapInv hinv
  refine (stub_run hS hT hal (fun _ _ => hfr) hk hinvm hn hd ha F).mono ?_
  rintro ⟨m', rs⟩ hP
  refine ⟨hP, ?_⟩
  obtain ⟨ho, ⟨rv, hrs, hR⟩, -⟩ := hP
  simp only at ho hrs hR
  subst hrs
  unfold StubSig.ResAt at hR
  rw [harr] at hR
  rw [harr, hrc] at ho
  have ho : Own m m' [] := ho.sub (by simp)
  obtain ⟨m₁, D', v1, v2, v3⟩ := hv.grow hinv ho.heap (hch.ulim hinvm) ho.grow
  exact ⟨ho.nla hn, rv, D', m₁, rfl, rv_of_out harr hR, v1, v2, v3,
    hch.growX ho.grow (fun _ h => h) fun _ j o h1 h2 _ h4 => (ho.new j o h1 h2).2 h4⟩

end PureVeir.Proof.Prim
