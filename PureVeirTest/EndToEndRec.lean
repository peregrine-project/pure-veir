import PureVeirTest.EndToEnd
import PureVeirTest.SrcCheckNonVacuity

/-!
# An end-to-end run of an allocating program

`More.joinShared_t`: `joinShared 1 1 n1` with `n1 = s z`, where `joinShared` calls the recursive
`add` twice; the result is the unary 4, built by five allocations. The model run with the guard
`GlobalsOK ∧ ArgsFitM` (`knotCallS`, which is the model of the main theorem for programs that pass
`srcProgB`) is executed symbolically on the emitted functions (`litRec`; that `compileProg` emits
them is checked by `#eval`), with the straight-line simulation memory lemmas along the run: allocation (`alloc_ctor_spec`),
the stores into the fresh object (`llvmStore_i64_ok`, `llvmStore_ptr_ok`), the loads of the tag
byte and of the field (`llvmLoad_i8_of_scalarAt`, `llvmLoad_ptr_of_wordAt`). It terminates from
every memory with its global objects, the heap invariant and room for the five objects, so part
(ii) of the main theorem applies (`rec_end_to_end`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data

namespace PureVeirTest.EndToEndRec

open PureVeirTest.SimNonVacuity PureVeirTest.MainNonVacuity

def litRec : List MFunc :=
[{ name := "PureVeirTest.Regress.lcnf.More.n1._closed_0",
   params := [],
   ret := MTy.ptr,
   blocks := [{ label := "entry",
                args := [],
                ops := #[MOp.const "c0" (MTy.i 64) 1,
                         MOp.cast
                           "v1"
                           "inttoptr"
                           (MTy.i 64)
                           (MTy.ptr)
                           "c0",
                         MOp.const "c2" (MTy.i 64) 16,
                         MOp.call
                           "o3"
                           (MTy.ptr)
                           "pg_alloc"
                           [("c2", MTy.i 64)],
                         MOp.const "c4" (MTy.i 64) 72339069014638592,
                         MOp.store "c4" (MTy.i 64) "o3",
                         MOp.gep "a5" "o3" 8,
                         MOp.store "v1" (MTy.ptr) "a5"],
                term := MTerm.ret ("o3", MTy.ptr) }] },
 { name := "PureVeirTest.Regress.lcnf.More.joinShared_t",
   params := [],
   ret := MTy.ptr,
   blocks := [{ label := "entry",
                args := [],
                ops := #[MOp.call
                           "v0"
                           (MTy.ptr)
                           "PureVeirTest.Regress.lcnf.More.joinShared_t._closed_0"
                           []],
                term := MTerm.ret ("v0", MTy.ptr) }] },
 { name := "PureVeirTest.Regress.lcnf.More.n1",
   params := [],
   ret := MTy.ptr,
   blocks := [{ label := "entry",
                args := [],
                ops := #[MOp.call
                           "v0"
                           (MTy.ptr)
                           "PureVeirTest.Regress.lcnf.More.n1._closed_0"
                           []],
                term := MTerm.ret ("v0", MTy.ptr) }] },
 { name := "PureVeirTest.Regress.lcnf.More.add",
   params := [MTy.ptr, MTy.ptr],
   ret := MTy.ptr,
   blocks := [{ label := "entry",
                args := [("x0", MTy.ptr), ("x1", MTy.ptr)],
                ops := #[MOp.cast
                           "v2"
                           "ptrtoint"
                           (MTy.ptr)
                           (MTy.i 64)
                           "x0",
                         MOp.const "c3" (MTy.i 64) 1,
                         MOp.binop "v4" "and" (MTy.i 64) "v2" "c3",
                         MOp.icmp "v5" 0 (MTy.i 64) "v4" "c3"],
                term := MTerm.condBr "v5" "sc6" [] "ob7" [] },
              { label := "sc6",
                args := [],
                ops := #[MOp.binop "v9" "lshr" (MTy.i 64) "v2" "c3"],
                term := MTerm.br "tag8" [("v9", MTy.i 64)] },
              { label := "ob7",
                args := [],
                ops := #[MOp.gep "a10" "x0" 7,
                         MOp.load "v11" (MTy.i 8) "a10",
                         MOp.cast
                           "v12"
                           "zext"
                           (MTy.i 8)
                           (MTy.i 64)
                           "v11"],
                term := MTerm.br "tag8" [("v12", MTy.i 64)] },
              { label := "tag8",
                args := [("t13", MTy.i 64)],
                ops := #[],
                term := MTerm.switch
                          "t13"
                          (MTy.i 64)
                          "dflt16"
                          [(0, "alt14"), (1, "alt15")] },
              { label := "alt14",
                args := [],
                ops := #[],
                term := MTerm.ret ("x1", MTy.ptr) },
              { label := "alt15",
                args := [],
                ops := #[MOp.gep "a17" "x0" 8,
                         MOp.load "v18" (MTy.ptr) "a17",
                         MOp.call
                           "v19"
                           (MTy.ptr)
                           "PureVeirTest.Regress.lcnf.More.add"
                           [("v18", MTy.ptr), ("x1", MTy.ptr)],
                         MOp.const "c20" (MTy.i 64) 16,
                         MOp.call
                           "o21"
                           (MTy.ptr)
                           "pg_alloc"
                           [("c20", MTy.i 64)],
                         MOp.const "c22" (MTy.i 64) 72339069014638592,
                         MOp.store "c22" (MTy.i 64) "o21",
                         MOp.gep "a23" "o21" 8,
                         MOp.store "v19" (MTy.ptr) "a23"],
                term := MTerm.ret ("o21", MTy.ptr) },
              { label := "dflt16", args := [], ops := #[], term := MTerm.unreachable }] },
 { name := "PureVeirTest.Regress.lcnf.More.joinShared_t._closed_0",
   params := [],
   ret := MTy.ptr,
   blocks := [{ label := "entry",
                args := [],
                ops := #[MOp.call
                           "v0"
                           (MTy.ptr)
                           "PureVeirTest.Regress.lcnf.More.n1"
                           [],
                         MOp.const "c1" (MTy.i 8) 1,
                         MOp.const "c2" (MTy.i 8) 1,
                         MOp.call
                           "v3"
                           (MTy.ptr)
                           "PureVeirTest.Regress.lcnf.More.joinShared"
                           [("c2", MTy.i 8),
                            ("c2", MTy.i 8),
                            ("v0", MTy.ptr)]],
                term := MTerm.ret ("v3", MTy.ptr) }] },
 { name := "PureVeirTest.Regress.lcnf.More.joinShared",
   params := [MTy.i 8, MTy.i 8, MTy.ptr],
   ret := MTy.ptr,
   blocks := [{ label := "entry",
                args := [("x0", MTy.i 8),
                         ("x1", MTy.i 8),
                         ("x2", MTy.ptr)],
                ops := #[MOp.call
                           "v3"
                           (MTy.ptr)
                           "PureVeirTest.Regress.lcnf.More.n1"
                           [],
                         MOp.call
                           "v4"
                           (MTy.ptr)
                           "PureVeirTest.Regress.lcnf.More.add"
                           [("x2", MTy.ptr), ("v3", MTy.ptr)]],
                term := MTerm.switch
                          "x0"
                          (MTy.i 8)
                          "dflt7"
                          [(0, "alt5"), (1, "alt6")] },
              { label := "alt5",
                args := [],
                ops := #[],
                term := MTerm.ret ("v4", MTy.ptr) },
              { label := "alt6",
                args := [],
                ops := #[],
                term := MTerm.switch
                          "x1"
                          (MTy.i 8)
                          "dflt10"
                          [(0, "alt8"), (1, "alt9")] },
              { label := "alt8",
                args := [],
                ops := #[],
                term := MTerm.ret ("v4", MTy.ptr) },
              { label := "alt9",
                args := [],
                ops := #[MOp.call
                           "v11"
                           (MTy.ptr)
                           "PureVeirTest.Regress.lcnf.More.add"
                           [("v4", MTy.ptr), ("v4", MTy.ptr)]],
                term := MTerm.ret ("v11", MTy.ptr) },
              { label := "dflt10", args := [], ops := #[], term := MTerm.unreachable },
              { label := "dflt7", args := [], ops := #[], term := MTerm.unreachable }] }]

/-- info: true -/
#guard_msgs in
#eval decide (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec) = litRec)

theorem rec_sym : mangle (nameStr rootRec) = "PureVeirTest.Regress.lcnf.More.joinShared_t" := by
  decide +kernel

/-! ## Room for allocations -/

def Room (m : MemoryState) (n : Nat) : Prop := m.nextBase + n ≤ m.heapLimit ∧ m.nextBase + n ≤ 2 ^ 64

theorem nextBase_objects {m m' : MemoryState} (h : m'.objects = m.objects) :
    m'.nextBase = m.nextBase := by
  rw [nextBase_eq, nextBase_eq, h]

theorem nextBase_depth (m : MemoryState) (d : Nat) :
    ({ m with depth := d } : MemoryState).nextBase = m.nextBase := nextBase_objects rfl

theorem nextBase_popFrame (m : MemoryState) (d : Nat) : (m.popFrame d).nextBase = m.nextBase := by
  rw [nextBase_eq, nextBase_eq]
  simp only [MemoryState.popFrame, Array.toList_map, List.foldl_map]
  have e : ∀ y : MemoryObject, (if y.frame = some (d + 1) then { y with live := false } else y).base = y.base ∧
      (if y.frame = some (d + 1) then { y with live := false } else y).size = y.size := by
    intro y; split <;> exact ⟨rfl, rfl⟩
  simp only [(e _).1, (e _).2]

theorem alloc16_ok {m : MemoryState} (h : Room m 17) :
    ∃ m' p, m.alloc (UInt64.ofNat 16) none = .ok (m', p) := by
  have h16 : (UInt64.ofNat 16).toNat = 16 := rfl
  unfold MemoryState.alloc
  rw [ite_eq_right (by rw [h16]; unfold Room at h; omega)]
  exact ⟨_, _, rfl⟩

theorem alloc16_nextBase {m m' : MemoryState} {p : Pointer}
    (h : m.alloc (UInt64.ofNat 16) none = .ok (m', p)) :
    m'.nextBase ≤ m.nextBase + 32 ∧ m'.heapLimit = m.heapLimit := by
  have h16 : (UInt64.ofNat 16).toNat = 16 := rfl
  unfold MemoryState.alloc at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hc
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, rfl⟩
    rw [h16] at hc
    have hb : m.nextBase.toUInt64.toNat = m.nextBase := by
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    rw [nextBase_eq, nextBase_eq m]
    simp only [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil, hb, h16]
    have hF := roundUp_ge (m.objects.toList.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1))
      MemoryState.arenaSize.toNat)
    rw [← nextBase_eq] at hF ⊢
    omega

/-! ## The allocation of a successor cell -/

theorem knotCallS_alloc (fns : List MFunc) (k : Nat) :
    ∀ a m, knotCallS Tm fns k (sym "pg_alloc") a m = pgAlloc a m := by
  intro a m; cases k <;> simp [knotCallS]

theorem ptrAt_self (p : Pointer) : p = ptrAt p.address.toNat := by
  show p = ⟨UInt64.ofNat p.address.toNat⟩; simp

/-- The six operations that allocate `LN.s x` and initialise it (from `add` and `n1._closed_0`):
    they run, and the fresh object realises the successor of the value of `x`. -/
theorem alloc_block {c : CallOracle} (hc : ∀ a m, c (sym "pg_alloc") a m = pgAlloc a m)
    (R : RtCtx) [NoKinds R] (regs : Regs) (m : MemoryState) (cN oN hN aN xN : String)
    (h1 : oN ≠ cN) (h2 : hN ≠ oN) (h3 : aN ≠ hN) (h4 : aN ≠ oN) (h5 : xN ≠ aN) (h6 : xN ≠ hN)
    (h7 : xN ≠ oN) (h8 : xN ≠ cN) (h9 : hN ≠ cN) (h10 : aN ≠ cN)
    {q : Pointer} {vq : IVal} (hx : regs xN = some (.addr (.val q)))
    (hrel : RObj R m vq q.address.toNat) (hinv : HeapInv m) (hroom : Room m 17) :
    ∃ (regs' : Regs) (m' : MemoryState) (p : Pointer), execOps Tm c
        [.const cN (.i 64) 16, .call oN .ptr "pg_alloc" [(cN, .i 64)],
         .const hN (.i 64) 72339069014638592, .store hN (.i 64) oN, .gep aN oN 8,
         .store xN .ptr aN] (regs, m) = .ok (regs', m') ∧
      regs' oN = some (.addr (.val p)) ∧ (∀ t, t ≠ cN → t ≠ oN → t ≠ hN → t ≠ aN → regs' t = regs t) ∧
      Extends m m' ∧ HeapInv m' ∧ RObj R m' (.ctor lnS [vq] []) p.address.toNat ∧
      m'.nextBase ≤ m.nextBase + 32 ∧ m'.heapLimit = m.heapLimit := by
  obtain ⟨m2, p, ha⟩ := alloc16_ok hroom
  have hhold := alloc_heapHolds ha
  have h16 : (UInt64.ofNat 16).toNat = 16 := rfl
  rw [h16] at hhold
  obtain ⟨-, hinv2⟩ := extends_alloc hinv ha
  have hp0 : p.address.toNat ≠ 0 := hinv2.base_pos hhold (by omega)
  have hlive := LiveHolds.of_heapHolds hhold
  obtain ⟨m3, hs3⟩ := llvmStore_i64_ok (hlive.sub (Nat.le_refl _) (by omega)) hp0
    (BitVec.ofInt 64 72339069014638592)
  have hhold3 : HeapHolds m3 p.address.toNat 16 := hhold.of_llvmStore hs3
  have hlt := hhold.lt
  obtain ⟨m4, hs4⟩ := llvmStore_ptr_ok ((LiveHolds.of_heapHolds hhold3).sub (a' := p.address.toNat + 8)
    (by omega) (by omega)) (by omega) q
  have hcall : c (sym "pg_alloc") #[.int 64 (.val 16#64)] m = .ok (m2, #[.addr (.val p)]) := by
    rw [hc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, pgAlloc_eq, ha]; rfl
  have hgep : gepSem (.val p) 8 = .val (ptrAt (p.address.toNat + 8)) := gepSem_lit p 8
  have hpp := ptrAt_self p
  have halloc : allocCtor m lnS [q] = .ok (m4, p) := by
    simp only [allocCtor, storeWords]
    rw [show (UInt64.ofNat (ctorBytes lnS.size lnS.usize lnS.ssize)) = UInt64.ofNat 16 from rfl, ha]
    simp only [Interp.bind_ok]
    rw [show BitVec.ofNat 64 (headerWord lnS.cidx lnS.size) = BitVec.ofInt 64 72339069014638592 by decide]
    conv => lhs; rw [hpp]
    rw [hs3]
    simp only [Interp.bind_ok, show p.address.toNat + ctorObjOff 0 = p.address.toNat + 8 from rfl,
      ← hpp]
    rw [hs4]; rfl
  obtain ⟨he, hinv4, hrv⟩ := alloc_ctor_spec (R := R) (vs := [vq]) hinv (by decide) (by decide)
    (by decide) rfl rfl (fun k hk1 hk2 => by
      match k, hk1 with
      | 0, _ => exact hrel) halloc (by decide)
  obtain ⟨hnb, hlim⟩ := alloc16_nextBase ha
  have ho3 := (MemoryState.llvmStore_objects hs3).1
  have ho4 := (MemoryState.llvmStore_objects hs4).1
  have hl3 := (MemoryState.llvmStore_objects hs3).2.2.1
  have hl4 := (MemoryState.llvmStore_objects hs4).2.2.1
  have hs3' : m2.llvmStore p (.int 64 (.val 72339069014638592#64)) = .ok m3 := by
    rw [hpp]; exact hs3
  refine ⟨(((regs.set cN (.int 64 (.val (BitVec.ofInt 64 16)))).set oN (.addr (.val p))).set hN
      (.int 64 (.val (BitVec.ofInt 64 72339069014638592)))).set aN (.addr (gepSem (.val p) 8)),
    m4, p, ?_, ?_, ?_, he, hinv4, hrv, ?_, ?_⟩
  · simp [execOps_cons, execOps_nil, execOp, Regs.set_other _ _ h1, Regs.set_other _ _ h2,
      Regs.set_other _ _ h3, Regs.set_other _ _ h4, Regs.set_other _ _ h5, Regs.set_other _ _ h6,
      Regs.set_other _ _ h7, Regs.set_other _ _ h8, Regs.set_other _ _ h9, Regs.set_other _ _ h10,
      Regs.set_other _ _ (Ne.symm h1), Regs.set_other _ _ (Ne.symm h2),
      Regs.set_other _ _ (Ne.symm h3), Regs.set_other _ _ (Ne.symm h4), Regs.set_other _ _ (Ne.symm h5),
      Regs.set_other _ _ (Ne.symm h6), Regs.set_other _ _ (Ne.symm h7), Regs.set_other _ _ (Ne.symm h8),
      Regs.set_other _ _ (Ne.symm h9), Regs.set_other _ _ (Ne.symm h10),
      hx, hcall, hs3', hgep, hs4, Interp.bind_ok]
  · rw [Regs.set_other _ _ (Ne.symm h4), Regs.set_other _ _ (Ne.symm h2), Regs.set_same]
  · intro t t1 t2 t3 t4
    rw [Regs.set_other _ _ t4, Regs.set_other _ _ t3, Regs.set_other _ _ t2, Regs.set_other _ _ t1]
  · rw [nextBase_objects ho4, nextBase_objects ho3]; exact hnb
  · rw [hl4, hl3]; exact hlim

/-! ## `add`: the dispatch on the tag -/

def addTag : MBlock :=
  { label := "tag8", args := [("t13", .i 64)], ops := #[],
    term := .switch "t13" (.i 64) "dflt16" [(0, "alt14"), (1, "alt15")] }

def addAlt14 : MBlock := { label := "alt14", args := [], ops := #[], term := .ret ("x1", .ptr) }

def addAlt15Ops : List MOp :=
  [.gep "a17" "x0" 8, .load "v18" .ptr "a17",
   .call "v19" .ptr "PureVeirTest.Regress.lcnf.More.add" [("v18", .ptr), ("x1", .ptr)],
   .const "c20" (.i 64) 16, .call "o21" .ptr "pg_alloc" [("c20", .i 64)],
   .const "c22" (.i 64) 72339069014638592, .store "c22" (.i 64) "o21", .gep "a23" "o21" 8,
   .store "v19" .ptr "a23"]

def addAlt15 : MBlock :=
  { label := "alt15", args := [], ops := addAlt15Ops.toArray, term := .ret ("o21", .ptr) }

def addBlocks : List MBlock :=
  [{ label := "entry", args := [("x0", .ptr), ("x1", .ptr)], ops := (tagOps "x0" 2).toArray,
     term := .condBr "v5" "sc6" [] "ob7" [] },
   scBlock 2, obBlock "x0" 2, addTag, addAlt14, addAlt15,
   { label := "dflt16", args := [], ops := #[], term := .unreachable }]

def addFn : MFunc :=
  { name := "PureVeirTest.Regress.lcnf.More.add", params := [.ptr, .ptr], ret := .ptr,
    blocks := addBlocks }

def addS : String := "PureVeirTest.Regress.lcnf.More.add"

theorem litRec_add : litRec.find? (fun fn => sym fn.name == sym addS) = some addFn := by decide

theorem runFrom_switch01 {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {f : Nat}
    {ops : List MOp} {v ld la lb : String} {regs regs₁ regs₂ : Regs}
    {m m₁ : MemoryState} {b : MBlock} {x : BitVec 64} {t : Nat}
    (hops : execOps T call ops (regs, m) = .ok (regs₁, m₁))
    (hv : regs₁ v = some (.int 64 (.val x))) (hx : x = BitVec.ofNat 64 t) (ht : t = 0 ∨ t = 1)
    (he : Enter bs (if t = 0 then la else lb) regs₁ [] b regs₂) :
    runFrom T call bs (f + 1) ops (.switch v (.i 64) ld [(0, la), (1, lb)]) regs m =
      runFrom T call bs f b.ops.toList b.term regs₂ m₁ := by
  rcases ht with rfl | rfl
  · simp only [ite_true] at he
    simp only [runFrom, hops, Interp.bind_ok, Regs.int_of hv, hx, List.find?_cons, beq_self_eq_true,
      Option.map_some, Option.getD_some, List.mapM_nil, Option.pure_def, he.1, he.2, cond_true]
  · simp only [show (1 = 0) = False from by decide, ite_false] at he
    have h01 : (BitVec.ofNat 64 0 == BitVec.ofNat 64 1) = false := by decide
    simp only [runFrom, hops, Interp.bind_ok, Regs.int_of hv, hx, List.find?_cons, beq_self_eq_true, h01,
      Option.map_some, Option.getD_some, List.mapM_nil, Option.pure_def, he.1, he.2, cond_true, cond_false]

theorem tagRegs_two (regs : Regs) (a : BitVec 64) : tagRegs regs 2 a =
    (((regs.set "v2" (.int 64 (.val a))).set "c3" (cInt 64 1)).set
      "v4" (.int 64 (.val (a &&& BitVec.ofInt 64 1)))).set "v5"
      (.int 1 (.val (BitVec.ofBool (a &&& BitVec.ofInt 64 1 == BitVec.ofInt 64 1)))) := rfl

theorem scBlock_two : scBlock 2 =
    { label := "sc6", args := [], ops := #[.binop "v9" "lshr" (.i 64) "v2" "c3"],
      term := .br "tag8" [("v9", .i 64)] } := rfl

theorem obBlock_two : obBlock "x0" 2 =
    { label := "ob7", args := [],
      ops := #[.gep "a10" "x0" ((7 : Nat) : Int), .load "v11" (.i 8) "a10",
        .cast "v12" "zext" (.i 8) (.i 64) "v11"],
      term := .br "tag8" [("v12", .i 64)] } := rfl

/-- From the entry of `add` through the tag computation to the alternative of the tag `t`. -/
theorem add_dispatch {call : CallOracle} {regs : Regs} {m : MemoryState} {P : Pointer} {t : Nat}
    (f : Nat) (hp : regs "x0" = some (.addr (.val P))) (htag : TagAt m P.address.toNat t)
    (ht : t = 0 ∨ t = 1) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "x1" = regs "x1" ∧
      runFrom Tm call addBlocks (f + 3) (tagOps "x0" 2) (.condBr "v5" "sc6" [] "ob7" []) regs m =
        runFrom Tm call addBlocks f (if t = 0 then addAlt14 else addAlt15).ops.toList
          (if t = 0 then addAlt14 else addAlt15).term regs' m := by
  have hex := tagOps_exec (T := Tm) (call := call) (m := m) (n := 2) hp
  have hlt := P.address.toNat_lt
  have hEnter : ∀ r, Enter addBlocks (if t = 0 then "alt14" else "alt15") r []
      (if t = 0 then addAlt14 else addAlt15) r :=
    fun r => ⟨by rcases ht with rfl | rfl <;> rfl, by rcases ht with rfl | rfl <;> rfl⟩
  rcases htag with ⟨hk, hq⟩ | ⟨hq2, hq0, hsa⟩
  · -- a box word: the low bit is 1
    have hodd : (P.address.toBitVec &&& 1#64) = 1#64 := and_one_eq.mpr (by
      simp only [UInt64.toNat_toBitVec]; rw [hq, boxWord]; omega)
    let r1 := tagRegs regs 2 P.address.toBitVec
    let x := P.address.toBitVec >>> (1#64)
    let r2 := r1.set "v9" (.int 64 (.val x))
    let r3 := r2.set "t13" (.int 64 (.val x))
    refine ⟨r3, by simp [r3, r2, r1, tagRegs_two, Regs.set], by simp [r3, r2, r1, tagRegs_two, Regs.set], ?_⟩
    have e1 : execOps Tm call (scBlock 2).ops.toList (r1, m) = .ok (r2, m) := by
      simp only [scBlock_two, r1, r2, x, tagRegs_two, execOps_cons, execOps_nil, execOp, Regs.int,
        Regs.set, dite_true, binopSem, LLVM.Int.lshr, Id.run,
        ofInt_one_64, Interp.bind_ok, List.toList_toArray]
      simp [execOps_nil]
    rw [runFrom_condBr hex (bit := 1) (by simp [tagRegs_two, ofInt_one_64, hodd])
      (b := scBlock 2) (regs₂ := r1) ⟨by decide, rfl⟩]
    show runFrom Tm call addBlocks (f + 1 + 1) (scBlock 2).ops.toList
      (.br "tag8" [("v9", .i 64)]) r1 m = _
    rw [runFrom_br e1 (vs := [.int 64 (.val x)]) (b := addTag) (regs₂ := r3)
      (by simp only [List.mapM_cons, List.mapM_nil, r2, Regs.set_same]; rfl) ⟨by decide, rfl⟩]
    refine runFrom_switch01 (t := t) (by rfl) (x := x) (by simp [r3]) ?_ ht (hEnter r3)
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat = P.address.toNat / 2 := by
      simp only [x]
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
      simp [Nat.shiftRight_eq_div_pow]
    rw [BitVec.toNat_ofNat, hx, hq, boxWord]
    omega
  · -- an object: the low bit is 0, the tag is the header byte 7
    have hk8 : t < 2 ^ 8 := by have := hsa.1; simpa using this
    have hb7 : P.address.toNat + 7 < 2 ^ 64 := by have := hsa.2.1.lt; simp at this; omega
    have heven : ¬ (P.address.toBitVec &&& 1#64) = 1#64 := fun h => by
      have := and_one_eq.mp h; simp only [UInt64.toNat_toBitVec] at this; omega
    let r1 := tagRegs regs 2 P.address.toBitVec
    let y : BitVec 64 := (BitVec.ofNat 8 t).zeroExtend 64
    let r2 := ((r1.set "a10" (.addr (.val (gepPtr P ((7 : Nat) : Int))))).set
      "v11" (.int 8 (.val (BitVec.ofNat 8 t)))).set "v12" (.int 64 (.val y))
    let r3 := r2.set "t13" (.int 64 (.val y))
    refine ⟨r3, by simp [r3, r2, r1, tagRegs_two, Regs.set], by simp [r3, r2, r1, tagRegs_two, Regs.set], ?_⟩
    have hr1p : r1 "x0" = some (.addr (.val P)) := by simp [r1, tagRegs_two, Regs.set, hp]
    have e1 : execOps Tm call (obBlock "x0" 2).ops.toList (r1, m) = .ok (r2, m) := by
      have hload : m.llvmLoad (gepPtr P ((7 : Nat) : Int)) (Tm (.i 8)) =
          .ok (.int 8 (.val (BitVec.ofNat 8 t))) := by
        rw [gepPtr_eq hb7]; exact llvmLoad_i8_of_scalarAt hsa (by omega) rfl
      simp only [obBlock_two, List.toList_toArray, execOps_cons, execOps_nil, execOp, hr1p, gepSem_val,
        Interp.bind_ok, Regs.set_same, hload]
      simp only [Interp.pure_eq, Interp.bind_ok, execOps_cons, execOps_nil, execOp, Regs.set_same,
        castSem, LLVM.Int.zext, Id.run]
      simp only [Nat.lt_irrefl, and_self, Nat.reduceLT, dite_true, Bool.false_and, Bool.false_eq_true, ite_false,
        Interp.bind_ok, r2, y]
      rfl
    have hb0 : BitVec.ofBool (P.address.toBitVec &&& 1#64 == 1#64) = 0#1 := by
      have : (P.address.toBitVec &&& 1#64 == 1#64) = false := by simpa using heven
      rw [this]; rfl
    rw [runFrom_condBr hex (bit := 0) (by simp [tagRegs_two, ofInt_one_64, hb0])
      (b := obBlock "x0" 2) (regs₂ := r1) ⟨by decide, rfl⟩]
    show runFrom Tm call addBlocks (f + 1 + 1) (obBlock "x0" 2).ops.toList
      (.br "tag8" [("v12", .i 64)]) r1 m = _
    rw [runFrom_br e1 (vs := [.int 64 (.val y)]) (b := addTag) (regs₂ := r3)
      (by simp only [List.mapM_cons, List.mapM_nil, r2, Regs.set_same]; rfl) ⟨by decide, rfl⟩]
    refine runFrom_switch01 (t := t) (by rfl) (x := y) (by simp [r3]) ?_ ht (hEnter r3)
    apply BitVec.eq_of_toNat_eq
    simp only [y, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth]
    omega

/-! ## `add` -/

/-- The unary numbers of `LN`. -/
def un : Nat → IVal
  | 0 => .ctor lnZ [] []
  | n + 1 => .ctor lnS [un n] []

/-- `add a b`: `a` successors on `b`. -/
def addU : Nat → IVal → IVal
  | 0, v => v
  | n + 1, v => .ctor lnS [addU n v] []

theorem runFrom_ret {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {f : Nat}
    {ops : List MOp} {v : String} {ty : MTy} {regs regs' : Regs} {m m' : MemoryState} {rv : RuntimeValue}
    (h : execOps T call ops (regs, m) = .ok (regs', m')) (hv : regs' v = some rv) :
    runFrom T call bs (f + 1) ops (.ret (v, ty)) regs m = .ok (rv, m') := by
  simp only [runFrom, h, Interp.bind_ok, hv]

theorem conf_ptr (p : LLVM.Ptr) : (RuntimeValue.addr p).Conforms (Tm .ptr) := conforms_addrT rfl p

theorem fit_add (p q : LLVM.Ptr) : ArgsFitM Tm addFn #[.addr p, .addr q] :=
  ⟨rfl, fun j h1 h2 => match j, h1 with
    | 0, _ => conf_ptr _
    | 1, _ => conf_ptr _⟩

theorem rsConform_ptr (p : LLVM.Ptr) : RsConform Tm .ptr #[.addr p] := by
  intro rv hrv; simp at hrv; subst hrv; exact conf_ptr _

open Classical in
theorem knotCallS_add (k : Nat) (P Q : LLVM.Ptr) (m : MemoryState) (hg : GlobalsOK m) :
    knotCallS Tm litRec (k + 1) (sym addS) #[.addr P, .addr Q] m =
      match runFuncCFG Tm (knotCallS Tm litRec k) k addFn #[.addr P, .addr Q] m with
      | .ok (m', rs) => if RsConform Tm addFn.ret rs then .ok (m', rs) else .fail none
      | x => x := by
  rw [knotCallS]
  simp only
  rw [if_neg (by decide), litRec_add]
  simp only
  rw [if_pos ⟨hg, fit_add P Q⟩]
  rfl

theorem runFuncCFG_add (c : CallOracle) (k : Nat) (P Q : LLVM.Ptr) (m : MemoryState) :
    runFuncCFG Tm c k addFn #[.addr P, .addr Q] m =
      (do let (rv, m') ← runFrom Tm c addBlocks k (tagOps "x0" 2) (.condBr "v5" "sc6" [] "ob7" [])
            (Regs.set (Regs.set (fun _ => none) "x1" (.addr Q)) "x0" (.addr P))
            { m with depth := m.depth + 1 }
          return (m'.popFrame m.depth, #[rv])) := by
  simp only [runFuncCFG, addFn, addBlocks, bindArgs, Option.map_some]

theorem globalsOK_depth' {m : MemoryState} (h : GlobalsOK m) (d : Nat) :
    GlobalsOK ({ m with depth := d } : MemoryState) := h.mono (extends_depth m d)

theorem add_run (R : RtCtx) [NoKinds R] : ∀ (a k : Nat), a + 5 ≤ k → ∀ (m : MemoryState) (P Q : Pointer) (vb : IVal),
    HeapInv m → GlobalsOK m → RObj R m (un a) P.address.toNat → RObj R m vb Q.address.toNat →
    Room m (32 * a + 17) →
    ∃ (m' : MemoryState) (P' : Pointer), knotCallS Tm litRec k (sym addS) #[.addr (.val P), .addr (.val Q)] m =
        .ok (m', #[.addr (.val P')]) ∧ Extends m m' ∧ HeapInv m' ∧ GlobalsOK m' ∧
      RObj R m' (addU a vb) P'.address.toNat ∧ m'.nextBase ≤ m.nextBase + 32 * a ∧
      m'.heapLimit = m.heapLimit := by
  intro a
  induction a with
  | zero =>
    intro k hk m P Q vb hinv hg hP hQ hroom
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨f, rfl⟩ : ∃ f, k = f + 4 := ⟨k - 4, by omega⟩
    let md : MemoryState := { m with depth := m.depth + 1 }
    have hed : Extends m md := extends_depth m _
    have htag : TagAt md P.address.toNat 0 :=
      tagAt_of_rv (i := lnZ) (os := []) (sc := []) (heapInv_depth hinv _) (RObj_mono_ext hed _ _ hP)
    obtain ⟨regs', -, hx1, hrun⟩ := add_dispatch (call := knotCallS Tm litRec (f + 4)) (f + 1)
      (regs := Regs.set (Regs.set (fun _ => none) "x1" (.addr (.val Q))) "x0" (.addr (.val P)))
      (by simp [Regs.set]) htag (.inl rfl)
    have hx1' : regs' "x1" = some (.addr (.val Q)) := by rw [hx1]; simp [Regs.set]
    have hret : runFrom Tm (knotCallS Tm litRec (f + 4)) addBlocks (f + 1) addAlt14.ops.toList
        addAlt14.term regs' md = .ok (.addr (.val Q), md) :=
      runFrom_ret (ops := []) rfl hx1'
    refine ⟨md.popFrame m.depth, Q, ?_, hed.trans (extends_popFrame _ _),
      heapInv_popFrame (heapInv_depth hinv _) _, (globalsOK_depth' hg _).mono (extends_popFrame _ _),
      RObj_mono_ext (hed.trans (extends_popFrame _ _)) _ _ hQ, ?_, rfl⟩
    · rw [knotCallS_add _ _ _ _ hg, runFuncCFG_add]
      rw [show f + 4 = f + 1 + 3 from rfl, hrun]
      simp only [ite_true, hret, Interp.bind_ok, Interp.pure_eq]
      rw [if_pos (show RsConform Tm addFn.ret _ from rsConform_ptr _)]
    · rw [nextBase_popFrame, nextBase_depth]; omega
  | succ a ih =>
    intro k hk m P Q vb hinv hg hP hQ hroom
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨f, rfl⟩ : ∃ f, k = f + 4 := ⟨k - 4, by omega⟩
    let md : MemoryState := { m with depth := m.depth + 1 }
    have hed : Extends m md := extends_depth m _
    have hinvd : HeapInv md := heapInv_depth hinv _
    have hgd : GlobalsOK md := globalsOK_depth' hg _
    have hPd := RObj_mono_ext hed _ _ hP
    have htag : TagAt md P.address.toNat 1 :=
      tagAt_of_rv (i := lnS) (os := [un a]) (sc := []) hinvd hPd
    -- the field of the successor
    have hP' := hPd
    simp only [un] at hP'
    rw [RObj_ctorN] at hP'
    rcases hP' with ⟨h0, -⟩ | ⟨-, hhold, -, hfields, -⟩
    · exact absurd h0 (by decide)
    rw [RFields] at hfields
    obtain ⟨⟨q, hpq, hq⟩, -⟩ := hfields
    have hP8 : P.address.toNat + ctorObjOff 0 = P.address.toNat + 8 := rfl
    rw [hP8] at hpq
    have hqlt : q < 2 ^ 64 := by have := hpq.1; simpa using this
    have hp8 : P.address.toNat + 8 ≠ 0 := by omega
    have hload : md.llvmLoad (ptrAt (P.address.toNat + 8)) (Tm .ptr) =
        .ok (.addr (.val ⟨UInt64.ofNat q⟩)) := llvmLoad_ptr_of_wordAt hpq hp8 rfl
    have hqn : (⟨UInt64.ofNat q⟩ : Pointer).address.toNat = q := UInt64.toNat_ofNat_of_lt' hqlt
    -- the recursive call
    have hroomd : Room md (32 * a + 17) := by
      unfold Room at hroom ⊢; rw [nextBase_depth]; exact ⟨by simp [md]; omega, by omega⟩
    obtain ⟨m1, P1, hcall, he1, hinv1, hg1, hr1, hnb1, hl1⟩ := ih (f + 4) (by omega) md ⟨UInt64.ofNat q⟩ Q vb
      hinvd hgd (by rw [hqn]; exact hq) (RObj_mono_ext hed _ _ hQ) hroomd
    -- the dispatch
    obtain ⟨regs', hx0, hx1, hrun⟩ := add_dispatch (call := knotCallS Tm litRec (f + 4)) (f + 1)
      (regs := Regs.set (Regs.set (fun _ => none) "x1" (.addr (.val Q))) "x0" (.addr (.val P)))
      (by simp [Regs.set]) htag (.inr rfl)
    have hx0' : regs' "x0" = some (.addr (.val P)) := by rw [hx0]; simp [Regs.set]
    have hx1' : regs' "x1" = some (.addr (.val Q)) := by rw [hx1]; simp [Regs.set]
    let regs2 := ((regs'.set "a17" (.addr (gepSem (.val P) 8))).set "v18"
      (.addr (.val ⟨UInt64.ofNat q⟩))).set "v19" (.addr (.val P1))
    have hfirst : execOps Tm (knotCallS Tm litRec (f + 4))
        [.gep "a17" "x0" 8, .load "v18" .ptr "a17",
         .call "v19" .ptr "PureVeirTest.Regress.lcnf.More.add" [("v18", .ptr), ("x1", .ptr)]]
        (regs', md) = .ok (regs2, m1) := by
      have hgep : gepSem (.val P) 8 = .val (ptrAt (P.address.toNat + 8)) := gepSem_lit P 8
      simp only [execOps_cons, execOps_nil, execOp, hx0', Interp.bind_ok, Regs.set_same, hgep, hload,
        Interp.pure_eq]
      simp only [List.mapM_cons, List.mapM_nil, Regs.set_same,
        Regs.set_other _ _ (show ("x1" : String) ≠ "v18" by decide),
        Regs.set_other _ _ (show ("x1" : String) ≠ "a17" by decide), hx1']
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [show (sym "PureVeirTest.Regress.lcnf.More.add") = sym addS from rfl, hcall]
      simp only [Interp.bind_ok, Array.toList, List.toList_toArray]
      simp only [regs2, hgep]
      rfl
    -- the allocation of the successor
    have hmd : md.nextBase = m.nextBase := nextBase_depth m _
    have hml : md.heapLimit = m.heapLimit := rfl
    have hroom1 : Room m1 17 := by
      unfold Room at hroom ⊢; rw [hl1, hml]; exact ⟨by omega, by omega⟩
    obtain ⟨regs3, m4, P', halloc, ho21, -, he4, hinv4, hr4, hnb4, hl4⟩ :=
      alloc_block (knotCallS_alloc litRec (f + 4)) R regs2 m1 "c20" "o21" "c22" "a23" "v19"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by simp [regs2]) hr1 hinv1 hroom1
    have hops : execOps Tm (knotCallS Tm litRec (f + 4)) addAlt15.ops.toList (regs', md) =
        .ok (regs3, m4) := by
      have : addAlt15.ops.toList = [.gep "a17" "x0" 8, .load "v18" .ptr "a17",
         .call "v19" .ptr "PureVeirTest.Regress.lcnf.More.add" [("v18", .ptr), ("x1", .ptr)]] ++
          [.const "c20" (.i 64) 16, .call "o21" .ptr "pg_alloc" [("c20", .i 64)],
           .const "c22" (.i 64) 72339069014638592, .store "c22" (.i 64) "o21", .gep "a23" "o21" 8,
           .store "v19" .ptr "a23"] := rfl
      rw [this, execOps_append, hfirst, Interp.bind_ok, halloc]
    have hret : runFrom Tm (knotCallS Tm litRec (f + 4)) addBlocks (f + 1) addAlt15.ops.toList
        addAlt15.term regs' md = .ok (.addr (.val P'), m4) := runFrom_ret hops ho21
    have hext : Extends m m4 := (hed.trans he1).trans he4
    refine ⟨m4.popFrame m.depth, P', ?_, hext.trans (extends_popFrame _ _), heapInv_popFrame hinv4 _,
      hg.mono (hext.trans (extends_popFrame _ _)), RObj_mono_ext (extends_popFrame _ _) _ _ hr4, ?_, ?_⟩
    · rw [knotCallS_add _ _ _ _ hg, runFuncCFG_add]
      rw [show f + 4 = f + 1 + 3 from rfl, hrun]
      simp only [show ((1 : Nat) = 0) = False from by decide, ite_false, hret, Interp.bind_ok,
        Interp.pure_eq]
      rw [if_pos (show RsConform Tm addFn.ret _ from rsConform_ptr _)]
    · rw [nextBase_popFrame]
      omega
    · show m4.heapLimit = m.heapLimit
      rw [hl4, hl1]

/-! ## The other functions -/

open Classical in
theorem knotCallS_fn (k : Nat) (s : String) (fn : MFunc)
    (hf : litRec.find? (fun fn => sym fn.name == sym s) = some fn) (hs : sym s ≠ sym "pg_alloc")
    (a : Array RuntimeValue) (m : MemoryState) (hg : GlobalsOK m) (hfit : ArgsFitM Tm fn a) :
    knotCallS Tm litRec (k + 1) (sym s) a m =
      match runFuncCFG Tm (knotCallS Tm litRec k) k fn a m with
      | .ok (m', rs) => if RsConform Tm fn.ret rs then .ok (m', rs) else .fail none
      | x => x := by
  rw [knotCallS]
  simp only
  rw [if_neg hs, hf]
  simp only
  rw [if_pos ⟨hg, hfit⟩]
  rfl

def n1cS : String := "PureVeirTest.Regress.lcnf.More.n1._closed_0"
def n1S : String := "PureVeirTest.Regress.lcnf.More.n1"
def jsS : String := "PureVeirTest.Regress.lcnf.More.joinShared"
def jscS : String := "PureVeirTest.Regress.lcnf.More.joinShared_t._closed_0"
def jstS : String := "PureVeirTest.Regress.lcnf.More.joinShared_t"

theorem find_n1c : litRec.find? (fun fn => sym fn.name == sym n1cS) = some litRec[0] := by decide
theorem find_jst : litRec.find? (fun fn => sym fn.name == sym jstS) = some litRec[1] := by decide
theorem find_n1 : litRec.find? (fun fn => sym fn.name == sym n1S) = some litRec[2] := by decide
theorem find_jsc : litRec.find? (fun fn => sym fn.name == sym jscS) = some litRec[4] := by decide
theorem find_js : litRec.find? (fun fn => sym fn.name == sym jsS) = some litRec[5] := by decide

theorem fit_nil (fn : MFunc) (h : fn.params = []) : ArgsFitM Tm fn #[] :=
  ⟨by rw [h]; rfl, fun j h1 _ => absurd h1 (by simp)⟩

theorem conf_i8 (v : BitVec 8) : (RuntimeValue.int 8 (.val v)).Conforms (Tm (.i 8)) :=
  conforms_int ⟨_, rfl⟩ _

theorem fit_js (x y : BitVec 8) (p : LLVM.Ptr) :
    ArgsFitM Tm litRec[5] #[.int 8 (.val x), .int 8 (.val y), .addr p] :=
  ⟨rfl, fun j h1 h2 => match j, h1 with
    | 0, _ => conf_i8 _
    | 1, _ => conf_i8 _
    | 2, _ => conf_ptr _⟩

/-- Successful run of a function with result type `ptr`, from the result of `runFuncCFG`. -/
theorem knotCallS_ok {k : Nat} {s : String} {fn : MFunc}
    (hf : litRec.find? (fun fn => sym fn.name == sym s) = some fn) (hs : sym s ≠ sym "pg_alloc")
    (hret : fn.ret = .ptr) {a : Array RuntimeValue} {m m' : MemoryState} {p : LLVM.Ptr}
    (hg : GlobalsOK m) (hfit : ArgsFitM Tm fn a)
    (h : runFuncCFG Tm (knotCallS Tm litRec k) k fn a m = .ok (m', #[.addr p])) :
    knotCallS Tm litRec (k + 1) (sym s) a m = .ok (m', #[.addr p]) := by
  rw [knotCallS_fn k s fn hf hs a m hg hfit, h]
  simp only
  rw [if_pos (by rw [hret]; exact rsConform_ptr p)]

theorem runFuncCFG_first {c : CallOracle} {k : Nat} {fn : MFunc} {b : MBlock} {rest : List MBlock}
    {a : Array RuntimeValue} {m : MemoryState} {regs : Regs} {rv : RuntimeValue} {m' : MemoryState}
    (hb : fn.blocks = b :: rest) (ha : bindArgs b.args a.toList = some regs)
    (h : runFrom Tm c fn.blocks k b.ops.toList b.term regs { m with depth := m.depth + 1 } = .ok (rv, m')) :
    runFuncCFG Tm c k fn a m = .ok (m'.popFrame m.depth, #[rv]) := by
  unfold runFuncCFG
  rw [hb]
  simp only
  rw [ha]
  simp only
  rw [← hb, h]
  rfl

/-- `n1._closed_0`: the allocation of `s z`. -/
theorem run_n1c (R : RtCtx) [NoKinds R] (k : Nat) (m : MemoryState) (hinv : HeapInv m) (hg : GlobalsOK m)
    (hroom : Room m 17) :
    ∃ (m' : MemoryState) (P : Pointer), knotCallS Tm litRec (k + 2) (sym n1cS) #[] m =
        .ok (m', #[.addr (.val P)]) ∧ Extends m m' ∧ HeapInv m' ∧ GlobalsOK m' ∧
      RObj R m' (un 1) P.address.toNat ∧ m'.nextBase ≤ m.nextBase + 32 ∧ m'.heapLimit = m.heapLimit := by
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hed : Extends m md := extends_depth m _
  let q : Pointer := md.decode (UInt64.ofBitVec (BitVec.ofInt 64 1))
  have hq : q.address.toNat = 1 := rfl
  let regs1 : Regs := Regs.set (Regs.set (fun _ => none) "c0" (.int 64 (.val (BitVec.ofInt 64 1)))) "v1"
    (.addr (.val q))
  have hroomd : Room md 17 := by
    unfold Room at hroom ⊢; rw [nextBase_depth]; exact hroom
  obtain ⟨regs3, m4, P, halloc, ho3, -, he4, hinv4, hr4, hnb4, hl4⟩ :=
    alloc_block (knotCallS_alloc litRec (k + 1)) R regs1 md "c2" "o3" "c4" "a5" "v1"
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (q := q) (by simp [regs1]) (vq := un 0)
      (by rw [hq]; simp [un, RObj_ctorN, boxWord, lnZ])
      (heapInv_depth hinv _) hroomd
  let b0 := litRec[0].blocks.head!
  have hb0 : litRec[0].blocks = [b0] := rfl
  have hops : execOps Tm (knotCallS Tm litRec (k + 1)) b0.ops.toList
      ((fun _ => none), md) = .ok (regs3, m4) := by
    have : b0.ops.toList =
        [.const "c0" (.i 64) 1, .cast "v1" "inttoptr" (.i 64) .ptr "c0"] ++
        [.const "c2" (.i 64) 16, .call "o3" .ptr "pg_alloc" [("c2", .i 64)],
         .const "c4" (.i 64) 72339069014638592, .store "c4" (.i 64) "o3", .gep "a5" "o3" 8,
         .store "v1" .ptr "a5"] := rfl
    rw [this, execOps_append]
    have h1 : execOps Tm (knotCallS Tm litRec (k + 1))
        [.const "c0" (.i 64) 1, .cast "v1" "inttoptr" (.i 64) .ptr "c0"] ((fun _ => none), md) =
        .ok (regs1, md) := by
      simp only [execOps_cons, execOps_nil, execOp, Regs.set_same, castSem, Interp.bind_ok, dite_true,
        MemoryState.ptrFromInt]
      rfl
    rw [h1, Interp.bind_ok, halloc]
  refine ⟨m4.popFrame m.depth, P, ?_, (hed.trans he4).trans (extends_popFrame _ _),
    heapInv_popFrame hinv4 _, hg.mono ((hed.trans he4).trans (extends_popFrame _ _)),
    RObj_mono_ext (extends_popFrame _ _) _ _ hr4, ?_, ?_⟩
  · refine knotCallS_ok find_n1c (by decide) rfl hg (fit_nil _ rfl) ?_
    exact runFuncCFG_first hb0 rfl (runFrom_ret (f := k) hops ho3)
  · rw [nextBase_popFrame]; rw [nextBase_depth] at hnb4; exact hnb4
  · rw [show (m4.popFrame m.depth).heapLimit = m4.heapLimit from rfl, hl4]

theorem exec_call {c : CallOracle} {r : String} {ty : MTy} {f : String} {args : List MArg}
    {regs : Regs} {m m' : MemoryState} {vs : List RuntimeValue} {rv : RuntimeValue}
    (hargs : args.mapM (fun a => regs a.1) = some vs) (hc : c (sym f) vs.toArray m = .ok (m', #[rv])) :
    execOp Tm c (.call r ty f args) (regs, m) = .ok (regs.set r rv, m') := by
  simp only [execOp, hargs, hc, Interp.bind_ok]
  rfl

/-- `n1`: the call of `n1._closed_0`. -/
theorem run_n1 (R : RtCtx) [NoKinds R] (k : Nat) (m : MemoryState) (hinv : HeapInv m) (hg : GlobalsOK m)
    (hroom : Room m 17) :
    ∃ (m' : MemoryState) (P : Pointer), knotCallS Tm litRec (k + 3) (sym n1S) #[] m =
        .ok (m', #[.addr (.val P)]) ∧ Extends m m' ∧ HeapInv m' ∧ GlobalsOK m' ∧
      RObj R m' (un 1) P.address.toNat ∧ m'.nextBase ≤ m.nextBase + 32 ∧ m'.heapLimit = m.heapLimit := by
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hed : Extends m md := extends_depth m _
  have hroomd : Room md 17 := by
    unfold Room at hroom ⊢; rw [nextBase_depth]; exact hroom
  obtain ⟨m1, P, hc, he1, hinv1, hg1, hr1, hnb1, hl1⟩ := run_n1c R k md (heapInv_depth hinv _)
    (globalsOK_depth' hg _) hroomd
  have hops : execOps Tm (knotCallS Tm litRec (k + 2)) (litRec[2].blocks.head!).ops.toList
      ((fun _ => none), md) = .ok (Regs.set (fun _ => none) "v0" (.addr (.val P)), m1) := by
    show execOps Tm _ [.call "v0" .ptr n1cS []] _ = _
    rw [execOps_cons, exec_call (vs := []) rfl hc, Interp.bind_ok]; rfl
  refine ⟨m1.popFrame m.depth, P, ?_, (hed.trans he1).trans (extends_popFrame _ _),
    heapInv_popFrame hinv1 _, hg.mono ((hed.trans he1).trans (extends_popFrame _ _)),
    RObj_mono_ext (extends_popFrame _ _) _ _ hr1, ?_, ?_⟩
  · refine knotCallS_ok find_n1 (by decide) rfl hg (fit_nil _ rfl) ?_
    exact runFuncCFG_first (b := litRec[2].blocks.head!) (rest := []) rfl rfl
      (runFrom_ret (f := k + 1) hops (by simp))
  · rw [nextBase_popFrame]; rw [nextBase_depth] at hnb1; exact hnb1
  · rw [show (m1.popFrame m.depth).heapLimit = m1.heapLimit from rfl, hl1]

theorem runFrom_switchW {T : MTy → TypeAttr} {call : CallOracle} {bs : List MBlock} {f w : Nat}
    {ops : List MOp} {v ld l : String} {cases : List (Nat × String)} {regs regs₁ regs₂ : Regs}
    {m m₁ : MemoryState} {b : MBlock} {x : BitVec w}
    (hops : execOps T call ops (regs, m) = .ok (regs₁, m₁))
    (hv : regs₁ v = some (.int w (.val x)))
    (hl : ((cases.find? fun c => BitVec.ofNat w c.1 == x).map (·.2)).getD ld = l)
    (he : Enter bs l regs₁ [] b regs₂) :
    runFrom T call bs (f + 1) ops (.switch v (.i w) ld cases) regs m =
      runFrom T call bs f b.ops.toList b.term regs₂ m₁ := by
  simp only [runFrom, hops, Interp.bind_ok, Regs.int_of hv, hl, List.mapM_nil, Option.pure_def,
    he.1, he.2]

theorem un_two : addU 1 (un 1) = un 2 := rfl
theorem un_four : addU 2 (un 2) = un 4 := rfl

/-- `joinShared 1 1 p` with `p` realising `s z`: `n1`, `add p n1`, and `add` of that with itself. -/
theorem run_js (R : RtCtx) [NoKinds R] (k : Nat) (m : MemoryState) (P : Pointer) (hinv : HeapInv m)
    (hg : GlobalsOK m) (hP : RObj R m (un 1) P.address.toNat) (hroom : Room m 160) :
    ∃ (m' : MemoryState) (P' : Pointer),
      knotCallS Tm litRec (k + 8) (sym jsS) #[.int 8 (.val 1#8), .int 8 (.val 1#8), .addr (.val P)] m =
        .ok (m', #[.addr (.val P')]) ∧ Extends m m' ∧ HeapInv m' ∧ GlobalsOK m' ∧
      RObj R m' (un 4) P'.address.toNat ∧ m'.nextBase ≤ m.nextBase + 128 ∧ m'.heapLimit = m.heapLimit := by
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hed : Extends m md := extends_depth m _
  have hmd : md.nextBase = m.nextBase := nextBase_depth m _
  have hml : md.heapLimit = m.heapLimit := rfl
  -- n1
  obtain ⟨m1, P1, hc1, he1, hinv1, hg1, hr1, hnb1, hl1⟩ := run_n1 R (k + 4) md (heapInv_depth hinv _)
    (globalsOK_depth' hg _) (by unfold Room at hroom ⊢; rw [hmd, hml]; omega)
  -- add p n1
  obtain ⟨m2, P2, hc2, he2, hinv2, hg2, hr2, hnb2, hl2⟩ := add_run R 1 (k + 7) (by omega) m1 P P1 (un 1)
    hinv1 hg1 (RObj_mono_ext (hed.trans he1) _ _ hP) hr1
    (by unfold Room at hroom ⊢; rw [hl1, hml]; omega)
  rw [un_two] at hr2
  -- add v4 v4
  obtain ⟨m3, P3, hc3, he3, hinv3, hg3, hr3, hnb3, hl3⟩ := add_run R 2 (k + 7) (by omega) m2 P2 P2 (un 2)
    hinv2 hg2 hr2 hr2 (by unfold Room at hroom ⊢; rw [hl2, hl1, hml]; omega)
  rw [un_four] at hr3
  let regs0 : Regs := Regs.set (Regs.set (Regs.set (fun _ => none) "x2" (.addr (.val P))) "x1"
    (.int 8 (.val 1#8))) "x0" (.int 8 (.val 1#8))
  let regs1 : Regs := (regs0.set "v3" (.addr (.val P1))).set "v4" (.addr (.val P2))
  have hops1 : execOps Tm (knotCallS Tm litRec (k + 7)) (litRec[5].blocks.head!).ops.toList
      (regs0, md) = .ok (regs1, m2) := by
    show execOps Tm _ [.call "v3" .ptr n1S [], .call "v4" .ptr addS [("x2", .ptr), ("v3", .ptr)]] _ = _
    rw [execOps_cons, exec_call (vs := []) rfl hc1, Interp.bind_ok, execOps_cons,
      exec_call (vs := [.addr (.val P), .addr (.val P1)]) (by simp [regs0, Regs.set]) hc2, Interp.bind_ok]
    rfl
  have hops3 : execOps Tm (knotCallS Tm litRec (k + 7)) [.call "v11" .ptr addS [("v4", .ptr), ("v4", .ptr)]]
      (regs1, m2) = .ok (regs1.set "v11" (.addr (.val P3)), m3) := by
    rw [execOps_cons, exec_call (vs := [.addr (.val P2), .addr (.val P2)]) (by simp [regs1, Regs.set]) hc3,
      Interp.bind_ok]
    rfl
  have hrun : runFrom Tm (knotCallS Tm litRec (k + 7)) litRec[5].blocks (k + 7)
      (litRec[5].blocks.head!).ops.toList (litRec[5].blocks.head!).term regs0 md =
      .ok (.addr (.val P3), m3) := by
    show runFrom _ _ _ (k + 6 + 1) _ (.switch "x0" (.i 8) "dflt7" [(0, "alt5"), (1, "alt6")]) _ _ = _
    rw [runFrom_switchW hops1 (x := 1#8) (by simp [regs1, regs0, Regs.set]) (l := "alt6") (by decide)
      ⟨rfl, rfl⟩]
    show runFrom _ _ _ (k + 5 + 1) [] (.switch "x1" (.i 8) "dflt10" [(0, "alt8"), (1, "alt9")]) _ _ = _
    rw [runFrom_switchW (ops := []) rfl (x := 1#8) (by simp [regs1, regs0, Regs.set]) (l := "alt9")
      (by decide) ⟨rfl, rfl⟩]
    exact runFrom_ret (f := k + 4) hops3 (by simp)
  have hext : Extends m m3 := ((hed.trans he1).trans he2).trans he3
  refine ⟨m3.popFrame m.depth, P3, ?_, hext.trans (extends_popFrame _ _), heapInv_popFrame hinv3 _,
    hg.mono (hext.trans (extends_popFrame _ _)), RObj_mono_ext (extends_popFrame _ _) _ _ hr3, ?_, ?_⟩
  · exact knotCallS_ok find_js (by decide) rfl hg (fit_js _ _ _)
      (runFuncCFG_first (b := litRec[5].blocks.head!) rfl rfl hrun)
  · rw [nextBase_popFrame]; omega
  · rw [show (m3.popFrame m.depth).heapLimit = m3.heapLimit from rfl, hl3, hl2, hl1]

theorem exec_const {c : CallOracle} {r : String} {w : Nat} {v : Int} {regs : Regs} {m : MemoryState} :
    execOp Tm c (.const r (.i w) v) (regs, m) = .ok (regs.set r (.int w (.val (BitVec.ofInt w v))), m) :=
  rfl

/-- `joinShared_t._closed_0`: `joinShared 1 1 n1`. -/
theorem run_jsc (R : RtCtx) [NoKinds R] (k : Nat) (m : MemoryState) (hinv : HeapInv m) (hg : GlobalsOK m)
    (hroom : Room m 200) :
    ∃ (m' : MemoryState) (P' : Pointer), knotCallS Tm litRec (k + 9) (sym jscS) #[] m =
        .ok (m', #[.addr (.val P')]) ∧ Extends m m' ∧ HeapInv m' ∧ GlobalsOK m' ∧
      RObj R m' (un 4) P'.address.toNat ∧ m'.nextBase ≤ m.nextBase + 160 ∧ m'.heapLimit = m.heapLimit := by
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hed : Extends m md := extends_depth m _
  have hmd : md.nextBase = m.nextBase := nextBase_depth m _
  have hml : md.heapLimit = m.heapLimit := rfl
  obtain ⟨m1, P1, hc1, he1, hinv1, hg1, hr1, hnb1, hl1⟩ := run_n1 R (k + 5) md (heapInv_depth hinv _)
    (globalsOK_depth' hg _) (by unfold Room at hroom ⊢; rw [hmd, hml]; omega)
  obtain ⟨m2, P2, hc2, he2, hinv2, hg2, hr2, hnb2, hl2⟩ := run_js R k m1 P1 hinv1 hg1 hr1
    (by unfold Room at hroom ⊢; rw [hl1, hml]; omega)
  let regs1 : Regs := ((Regs.set (fun _ => none) "v0" (.addr (.val P1))).set "c1"
    (.int 8 (.val (BitVec.ofInt 8 1)))).set "c2" (.int 8 (.val (BitVec.ofInt 8 1)))
  have hops : execOps Tm (knotCallS Tm litRec (k + 8)) (litRec[4].blocks.head!).ops.toList
      ((fun _ => none), md) = .ok (regs1.set "v3" (.addr (.val P2)), m2) := by
    show execOps Tm _ [.call "v0" .ptr n1S [], .const "c1" (.i 8) 1, .const "c2" (.i 8) 1,
      .call "v3" .ptr jsS [("c2", .i 8), ("c2", .i 8), ("v0", .ptr)]] _ = _
    rw [execOps_cons, exec_call (vs := []) rfl hc1, Interp.bind_ok, execOps_cons, exec_const,
      Interp.bind_ok, execOps_cons, exec_const, Interp.bind_ok, execOps_cons,
      exec_call (vs := [.int 8 (.val 1#8), .int 8 (.val 1#8), .addr (.val P1)])
      (by simp [Regs.set]) hc2, Interp.bind_ok]
    rfl
  have hext : Extends m m2 := (hed.trans he1).trans he2
  refine ⟨m2.popFrame m.depth, P2, ?_, hext.trans (extends_popFrame _ _), heapInv_popFrame hinv2 _,
    hg.mono (hext.trans (extends_popFrame _ _)), RObj_mono_ext (extends_popFrame _ _) _ _ hr2, ?_, ?_⟩
  · exact knotCallS_ok find_jsc (by decide) rfl hg (fit_nil _ rfl)
      (runFuncCFG_first (b := litRec[4].blocks.head!) (rest := []) rfl rfl
        (runFrom_ret (f := k + 7) hops (by simp)))
  · rw [nextBase_popFrame]; omega
  · rw [show (m2.popFrame m.depth).heapLimit = m2.heapLimit from rfl, hl2, hl1]

/-- `joinShared_t`: the root. -/
theorem run_jst (R : RtCtx) [NoKinds R] (k : Nat) (m : MemoryState) (hinv : HeapInv m) (hg : GlobalsOK m)
    (hroom : Room m 200) :
    ∃ (m' : MemoryState) (P' : Pointer), knotCallS Tm litRec (k + 10) (sym jstS) #[] m =
        .ok (m', #[.addr (.val P')]) ∧ RObj R m' (un 4) P'.address.toNat := by
  let md : MemoryState := { m with depth := m.depth + 1 }
  have hmd : md.nextBase = m.nextBase := nextBase_depth m _
  have hml : md.heapLimit = m.heapLimit := rfl
  obtain ⟨m1, P1, hc1, -, -, -, hr1, -, -⟩ := run_jsc R k md (heapInv_depth hinv _)
    (globalsOK_depth' hg _) (by unfold Room at hroom ⊢; rw [hmd, hml]; omega)
  have hops : execOps Tm (knotCallS Tm litRec (k + 9)) (litRec[1].blocks.head!).ops.toList
      ((fun _ => none), md) = .ok (Regs.set (fun _ => none) "v0" (.addr (.val P1)), m1) := by
    show execOps Tm _ [.call "v0" .ptr jscS []] _ = _
    rw [execOps_cons, exec_call (vs := []) rfl hc1, Interp.bind_ok]; rfl
  exact ⟨m1.popFrame m.depth, P1, knotCallS_ok find_jst (by decide) rfl hg (fit_nil _ rfl)
      (runFuncCFG_first (b := litRec[1].blocks.head!) (rest := []) rfl rfl
        (runFrom_ret (f := k + 8) hops (by simp))),
    RObj_mono_ext (extends_popFrame _ _) _ _ hr1⟩

/-! ## End to end -/

open PureVeirTest.VeirCheck in
/-- The room for the five objects at VeIR's start memory of the parsed module, heap limit `2^20`. -/
def checkRoom (C : Compiled) (l : Nat) : String :=
  match parseModule C.module.print with
  | .ok (ctx, mop) =>
    let M := moduleEnv ctx mop
    let m := MemoryState.ofModule M l
    s!"nextBase {m.nextBase}, heapLimit {m.heapLimit}, Room 200: {decide (m.nextBase + 200 ≤ m.heapLimit ∧ m.nextBase + 200 ≤ 2 ^ 64)}"
  | .error e => s!"parse/verify: {e.take 200}"

/-- info: "nextBase 65648, heapLimit 1048576, Room 200: true" -/
#guard_msgs in
#eval checkRoom (compiled dsRec rootRec) (2 ^ 20)

open PureVeirTest.VeirCheck in
/-- **End to end for `More.joinShared_t`, a program that allocates.** For the module environment
    of a parsed module that passes the checks and whose emitted functions are `litRec` (`#eval`
    above), with room for five objects at VeIR's start memory, VeIR's interpretation of
    `joinShared_t` returns, and its value realises the λpure result, the unary 4. -/
theorem rec_end_to_end {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hroom : Room (MemoryState.ofModule (moduleEnv ctx mop) l) 200)
    (hsh : shapesB (moduleEnv ctx mop) Tm
      (tyOf (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)))
      (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)) = true)
    (hpa : ((moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (hfns : declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec) = litRec) :
    ∃ r, interpretSym (moduleEnv ctx mop) (sym (mangle (nameStr rootRec))) #[]
        (MemoryState.ofModule (moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsRec (compiled dsRec rootRec).widths) r.1 .obj
        (.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnS [.ctor lnZ [] []] []] []] []] []) rv := by
  have hb : (MemoryState.ofModule (moduleEnv ctx mop) l).nextBase < 2 ^ 64 := by
    have := hroom.2; omega
  obtain ⟨hinv, hg⟩ := ofModule_ok _ l hb
  obtain ⟨m', P', hrun, -⟩ := run_jst (rtOf dsRec (compiled dsRec rootRec).widths) 0 _ hinv hg hroom
  have := PureVeirTest.SrcCheckNonVacuity.recS_correct l hb
    PureVeirTest.SrcCheckNonVacuity.rec_names hsh hpa 10 _ (by rw [hfns, rec_sym]; exact hrun)
  exact ⟨_, this⟩

/-- `isRed_end_to_end` with `namesB` and the symbol of the root discharged in the kernel. -/
theorem isRed_end_to_end' {ctx : WfIRContext OpCode} {mop : OperationPtr} (l : Nat)
    (hb : (MemoryState.ofModule (PureVeirTest.VeirCheck.moduleEnv ctx mop) l).nextBase < 2 ^ 64)
    (hsh : shapesB (PureVeirTest.VeirCheck.moduleEnv ctx mop) Tm
      (tyOf (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)))
      (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)) = true)
    (hpa : ((PureVeirTest.VeirCheck.moduleEnv ctx mop).functions[sym "pg_alloc"]?).isNone = true)
    (hfns : declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall) = PureVeirTest.EndToEnd.litCall) :
    ∃ r, interpretSym (PureVeirTest.VeirCheck.moduleEnv ctx mop) (sym (mangle (nameStr rootCall))) #[]
        (MemoryState.ofModule (PureVeirTest.VeirCheck.moduleEnv ctx mop) l) = .ok r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv (rtOf dsCall (compiled dsCall rootCall).widths) r.1 (.u 8) (.num 0) rv :=
  PureVeirTest.EndToEnd.isRed_end_to_end l hb PureVeirTest.SrcCheckNonVacuity.call_names hsh hpa hfns
    (by decide +kernel)

end PureVeirTest.EndToEndRec
