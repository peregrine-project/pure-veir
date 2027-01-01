module

public import PureVeir.Proof.ArrMain.New
public import PureVeir.Proof.ArrMain.BytRuns
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all PureVeir.Semantics.Builtins

/-!
# The entries of the table meet their contract

* `MemBase`: the functions below the array functions;
* **`entryOK`**: the emitted code of each entry of `memCalls` meets `MemFnOK`, from the contracts of the functions that it
  calls. The runs are in `Reads.lean`, `Updates.lean` and `New.lean`; here are the arguments and the meaning.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR CntBound)

attribute [local instance] rankAny

variable [NumM] [LiveB] {R : RtCtx} {K U G : List CEnt} {D Tx : List Nat} {m₀ m : MemoryState}
  {T : MTy → TypeAttr} {E : CallOracle}

/-- **The functions below the array functions**: the plain allocator in the world `wo`, `pg_inc` and `pg_dec`. -/
structure MemBase (wo : Arena.W) (E : CallOracle) : Prop where
  alloc : ∀ a m, E (sym "pg_alloc") a m = pgAlloc a (Arena.padO wo m)
  free : FreeOK E
  inc : IncOK E
  dec : DecOK E

/-! ## Arguments and results -/

omit [NumM] [LiveB] in
theorem robj_arg {v : IVal} {a : Nat} (h : Rv R.arrs m₀ .obj v (argOf .obj a)) (ha : a < 2 ^ 64) : RObj R.arrs m₀ v a := by
  have h1 : RObj R.arrs m₀ v (UInt64.ofNat a).toNat := h
  rwa [UInt64.toNat_ofNat_of_lt' ha] at h1

/-- The result of an entry is an object. -/
theorem retOK [CntBound] {k : Nat} {w : IVal} {x : Interp (MemoryState × Array RuntimeValue)}
    (h : OkOrFail x fun r => ∃ p, r.2 = #[wptr p] ∧ ObjRet R K G Tx m₀ k w p r.1) :
    OkOrFail x (MemRet R K G Tx m₀ k .obj w) := by
  refine h.mono ?_
  rintro r ⟨p, hr, hp, U', D', m₀', G', h1, h2, h3, h4⟩
  refine ⟨p, hr, hp, U', D', m₀', G', h1, h2, ?_, h4⟩
  show RObj R.arrs m₀' w (UInt64.ofNat p).toNat
  rw [UInt64.toNat_ofNat_of_lt' hp]; exact h3

theorem arrLen_eq {v : IVal} {xs : List IVal} (h : arrOfI? v = some xs) : arrLen v = xs.length := by simp [arrLen, h]

theorem length2 {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem length3 {α : Type} {l : List α} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

theorem length4 {α : Type} {l : List α} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem length5 {α : Type} {l : List α} (h : l.length = 5) : ∃ a b c d e, l = [a, b, c, d, e] := by
  match l, h with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩

/-! ## The meanings -/

theorem res_size {v0 va w : IVal} (h : primRes ``Array.size [v0, va] = some w) :
    ∃ xs, arrOfI? va = some xs ∧ w = .num xs.length := by
  simp only [primRes, impurePrims, arrayPrimsI, Option.orElse, List.length_cons, List.length_nil, ite_true] at h
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨xs, hx, rfl⟩

theorem res_get {v0 va vi v3 w : IVal} (h : primRes ``Array.getInternal [v0, va, vi, v3] = some w) :
    ∃ xs j, arrOfI? va = some xs ∧ vi = .num j ∧ ∃ hj : j < xs.length, w = xs[j] := by
  simp only [primRes, impurePrims, arrayPrimsI, Option.orElse, List.length_cons, List.length_nil, ite_true] at h
  split at h
  · rename_i heq
    cases heq
    obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨xs, _, hx, rfl, hj, rfl⟩
  · cases h

theorem res_uget {v0 va vi v3 w : IVal} (h : primRes ``Array.uget [v0, va, vi, v3] = some w) :
    ∃ xs j, arrOfI? va = some xs ∧ vi = .num j ∧ ∃ hj : j < xs.length, w = xs[j] := res_get h

theorem res_getB {v0 vd va vi w : IVal} (h : primRes ``Array.get!Internal [v0, vd, va, vi] = some w) :
    ∃ xs j, arrOfI? va = some xs ∧ vi = .num j ∧ w = xs[j]?.getD vd := by
  simp only [primRes, impurePrims, arrayPrimsI, Option.orElse, List.length_cons, List.length_nil, ite_true] at h
  split at h
  · rename_i heq
    cases heq
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨xs, _, hx, rfl, rfl⟩
  · cases h

theorem res_set {v0 va vi vv v4 w : IVal} (h : primRes ``Array.set [v0, va, vi, vv, v4] = some w) :
    ∃ xs j, arrOfI? va = some xs ∧ vi = .num j ∧ w = Impure.arrI (xs.set j vv) := by
  simp only [primRes, impurePrims, arrayPrimsI, Option.orElse, List.length_cons, List.length_nil, ite_true] at h
  split at h
  · rename_i heq
    cases heq
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨xs, _, hx, rfl, rfl⟩
  · cases h

theorem res_uset {v0 va vi vv v4 w : IVal} (h : primRes ``Array.uset [v0, va, vi, vv, v4] = some w) :
    ∃ xs j, arrOfI? va = some xs ∧ vi = .num j ∧ w = Impure.arrI (xs.set j vv) := res_set h

theorem res_setB {v0 va vi vv w : IVal} (h : primRes ``Array.set! [v0, va, vi, vv] = some w) :
    ∃ xs j, arrOfI? va = some xs ∧ vi = .num j ∧ w = Impure.arrI (xs.set j vv) := by
  simp only [primRes, impurePrims, arrayPrimsI, Option.orElse, List.length_cons, List.length_nil, ite_true] at h
  split at h
  · rename_i heq
    cases heq
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨xs, _, hx, rfl, rfl⟩
  · cases h

theorem res_push {v0 va vv w : IVal} (h : primRes ``Array.push [v0, va, vv] = some w) :
    ∃ xs, arrOfI? va = some xs ∧ w = Impure.arrI (xs ++ [vv]) := by
  simp only [primRes, impurePrims, arrayPrimsI, Option.orElse, List.length_cons, List.length_nil, ite_true] at h
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨xs, hx, rfl⟩

theorem res_pop {v0 va w : IVal} (h : primRes ``Array.pop [v0, va] = some w) :
    ∃ xs, arrOfI? va = some xs ∧ w = Impure.arrI xs.dropLast := by
  simp only [primRes, impurePrims, arrayPrimsI, Option.orElse, List.length_cons, List.length_nil, ite_true] at h
  obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨xs, hx, rfl⟩

theorem res_repl {v0 vi vv w : IVal} (h : primRes ``Array.replicate [v0, vi, vv] = some w) :
    ∃ j, vi = .num j ∧ w = Impure.arrI (List.replicate j vv) := by
  simp only [primRes, impurePrims, arrayPrimsI, Option.orElse, List.length_cons, List.length_nil, ite_true] at h
  split at h
  · rename_i heq
    cases heq; cases h
    exact ⟨_, rfl, rfl⟩
  · cases h

theorem res_empty {v0 vi w : IVal} (h : primRes ``Array.mkEmpty [v0, vi] = some w) : w = Impure.arrI [] := by
  simp only [primRes, impurePrims, arrayPrimsI, Option.orElse, List.length_cons, List.length_nil, ite_true] at h
  exact (Option.some.inj h).symm

/-! ## The entries -/

/-- The code of each entry on arrays meets its contract. -/
theorem entryOK_arr [HasArr] [CntR R] [CntBound] {wo : Arena.W} (hT : RcLink.TOK T) (hE : MemBase wo E) (hX : ExclOK R E)
    (F : Nat) {call : CallOracle} {e : MemCall} (he : e ∈ arrMCalls)
    (hc : ∀ a m, call (sym (mangle (nameStr e.name))) a m = runFuncCFG T E F e.code a m) : MemFnOK R call e := by
  refine ⟨fun K U G as Tx vs w k m m₀ D hS hl1 hl2 hv hsv hlt hH hp hk => ?_⟩
  rw [hc]
  simp only [arrMCalls, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- size
    obtain ⟨x0, a, rfl⟩ := length2 hl2
    obtain ⟨v0, va, rfl⟩ := length2 hl1
    obtain ⟨xs, hx, rfl⟩ := res_size hp
    simp only [memCost, List.map_cons, List.sum_cons] at hk
    exact retOK (run_size hT hS hx (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (hH 1 (by simp) (by simp) (by simp) rfl rfl) (show total G Tx + (1 + k) < _ from by
        have : total G Tx = total G (selT [false, false] [x0, a] ++ Tx) := rfl
        omega) _)
  · -- getInternal
    obtain ⟨x0, a, i, x3, rfl⟩ := length4 hl2
    obtain ⟨v0, va, vi, v3, rfl⟩ := length4 hl1
    obtain ⟨xs, j, hx, rfl, hj, rfl⟩ := res_get hp
    simp only [memCost, List.map_cons, List.sum_cons] at hk
    exact retOK (run_get hT hE.inc hS hx (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (hH 1 (by simp) (by simp) (by simp) rfl rfl) (robj_arg (hv 2 (by simp) (by simp) (by simp)) (hlt i (by simp)))
      (hlt i (by simp)) hj (show total G Tx + (1 + k) < _ from by
        have : total G Tx = total G (selT [false, false, false, false] [x0, a, i, x3] ++ Tx) := rfl
        omega) _)
  · -- get!Internal
    obtain ⟨x0, d, a, i, rfl⟩ := length4 hl2
    obtain ⟨v0, vd, va, vi, rfl⟩ := length4 hl1
    obtain ⟨xs, j, hx, rfl, rfl⟩ := res_getB hp
    simp only [memCost, List.map_cons, List.sum_cons] at hk
    exact retOK (run_getB hT hE.inc hS hx (robj_arg (hv 2 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (hH 2 (by simp) (by simp) (by simp) rfl rfl) (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt d (by simp)))
      (hH 1 (by simp) (by simp) (by simp) rfl rfl) (hlt d (by simp))
      (robj_arg (hv 3 (by simp) (by simp) (by simp)) (hlt i (by simp))) (hlt i (by simp))
      (show total G Tx + (1 + k) < _ from by
        have : total G Tx = total G (selT [false, false, false, false] [x0, d, a, i] ++ Tx) := rfl
        omega) _)
  · -- uget
    obtain ⟨x0, a, i, x3, rfl⟩ := length4 hl2
    obtain ⟨v0, va, vi, v3, rfl⟩ := length4 hl1
    obtain ⟨xs, j, hx, rfl, hj, rfl⟩ := res_uget hp
    simp only [memCost, List.map_cons, List.sum_cons] at hk
    have hij : i = j := by
      have h1 : (BitVec.ofNat 64 i).toNat = j := (hv 2 (by simp) (by simp) (by simp)).2
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt i (by simp))] at h1
    subst hij
    exact retOK (run_uget hT hE.inc hS hx (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (hH 1 (by simp) (by simp) (by simp) rfl rfl) hj (show total G Tx + (1 + k) < _ from by
        have : total G Tx = total G (selT [false, false, false, false] [x0, a, i, x3] ++ Tx) := rfl
        omega) _)
  · -- set
    obtain ⟨x0, a, i, v, x4, rfl⟩ := length5 hl2
    obtain ⟨v0, va, vi, vv, v4, rfl⟩ := length5 hl1
    obtain ⟨xs, j, hx, rfl, rfl⟩ := res_set hp
    simp only [memCost, List.map_cons, List.sum_cons, arrLen_eq hx] at hk
    exact retOK (run_set5 hT hX hE.dec hS hx (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (robj_arg (hv 3 (by simp) (by simp) (by simp)) (hlt v (by simp))) (hsv va (by simp)) (hsv vv (by simp))
      (hlt a (by simp)) (hlt v (by simp)) (robj_arg (hv 2 (by simp) (by simp) (by simp)) (hlt i (by simp)))
      (hlt i (by simp)) (show total G (a :: v :: Tx) + (xs.length + k) < _ from by
        have : total G (a :: v :: Tx) = total G (selT [false, true, false, true, false] [x0, a, i, v, x4] ++ Tx) := rfl
        omega) _)
  · -- set!
    obtain ⟨x0, a, i, v, rfl⟩ := length4 hl2
    obtain ⟨v0, va, vi, vv, rfl⟩ := length4 hl1
    obtain ⟨xs, j, hx, rfl, rfl⟩ := res_setB hp
    simp only [memCost, List.map_cons, List.sum_cons, arrLen_eq hx] at hk
    exact retOK (run_set4 hT hX hE.dec hS hx (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (robj_arg (hv 3 (by simp) (by simp) (by simp)) (hlt v (by simp))) (hsv va (by simp)) (hsv vv (by simp))
      (hlt a (by simp)) (hlt v (by simp)) (robj_arg (hv 2 (by simp) (by simp) (by simp)) (hlt i (by simp)))
      (hlt i (by simp)) (show total G (a :: v :: Tx) + (xs.length + k) < _ from by
        have : total G (a :: v :: Tx) = total G (selT [false, true, false, true] [x0, a, i, v] ++ Tx) := rfl
        omega) _)
  · -- uset
    obtain ⟨x0, a, i, v, x4, rfl⟩ := length5 hl2
    obtain ⟨v0, va, vi, vv, v4, rfl⟩ := length5 hl1
    obtain ⟨xs, j, hx, rfl, rfl⟩ := res_uset hp
    simp only [memCost, List.map_cons, List.sum_cons, arrLen_eq hx] at hk
    have hij : i = j := by
      have h1 : (BitVec.ofNat 64 i).toNat = j := (hv 2 (by simp) (by simp) (by simp)).2
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt i (by simp))] at h1
    subst hij
    exact retOK (run_uset hT hX hE.dec hS hx (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (robj_arg (hv 3 (by simp) (by simp) (by simp)) (hlt v (by simp))) (hsv va (by simp)) (hsv vv (by simp))
      (hlt a (by simp)) (hlt v (by simp)) (hlt i (by simp)) (show total G (a :: v :: Tx) + (xs.length + k) < _ from by
        have : total G (a :: v :: Tx) = total G (selT [false, true, false, true, false] [x0, a, i, v, x4] ++ Tx) := rfl
        omega) _)
  · -- push
    obtain ⟨x0, a, v, rfl⟩ := length3 hl2
    obtain ⟨v0, va, vv, rfl⟩ := length3 hl1
    obtain ⟨xs, hx, rfl⟩ := res_push hp
    simp only [memCost, List.map_cons, List.sum_cons, arrLen_eq hx] at hk
    exact retOK (run_push hT hX hS hx (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (robj_arg (hv 2 (by simp) (by simp) (by simp)) (hlt v (by simp))) (hsv va (by simp)) (hsv vv (by simp))
      (hlt a (by simp)) (hlt v (by simp)) (show total G (a :: v :: Tx) + (xs.length + k) < _ from by
        have : total G (a :: v :: Tx) = total G (selT [false, true, true] [x0, a, v] ++ Tx) := rfl
        omega) _)
  · -- pop
    obtain ⟨x0, a, rfl⟩ := length2 hl2
    obtain ⟨v0, va, rfl⟩ := length2 hl1
    obtain ⟨xs, hx, rfl⟩ := res_pop hp
    simp only [memCost, List.map_cons, List.sum_cons, arrLen_eq hx] at hk
    exact retOK (run_pop hT hX hE.dec hS hx (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (hsv va (by simp)) (hlt a (by simp)) (show total G (a :: Tx) + (xs.length + k) < _ from by
        have : total G (a :: Tx) = total G (selT [false, true] [x0, a] ++ Tx) := rfl
        omega) _)
  · -- replicate
    obtain ⟨x0, i, v, rfl⟩ := length3 hl2
    obtain ⟨v0, vi, vv, rfl⟩ := length3 hl1
    obtain ⟨j, rfl, rfl⟩ := res_repl hp
    simp only [memCost, List.map_cons, List.sum_cons, arrLen_eq (arrOfI?_arrI _), List.length_replicate] at hk
    exact retOK (run_repl hE.alloc hE.inc hE.dec hS (robj_arg (hv 2 (by simp) (by simp) (by simp)) (hlt v (by simp)))
      (hsv vv (by simp)) (hlt v (by simp)) (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt i (by simp)))
      (hlt i (by simp)) (show total G (v :: Tx) + (j + k) < _ from by
        have : total G (v :: Tx) = total G (selT [false, false, true] [x0, i, v] ++ Tx) := rfl
        omega) _)
  · -- mkEmpty
    obtain ⟨x0, i, rfl⟩ := length2 hl2
    obtain ⟨v0, vi, rfl⟩ := length2 hl1
    obtain rfl := res_empty hp
    simp only [memCost, List.map_cons, List.sum_cons] at hk
    exact retOK (run_empty hE.alloc hS (hlt i (by simp)) (show total G Tx + (1 + k) < _ from by
        have : total G Tx = total G (selT [false, false] [x0, i] ++ Tx) := rfl
        omega) _)
  · -- emptyWithCapacity
    obtain ⟨x0, i, rfl⟩ := length2 hl2
    obtain ⟨v0, vi, rfl⟩ := length2 hl1
    obtain rfl := res_empty hp
    simp only [memCost, List.map_cons, List.sum_cons] at hk
    exact retOK (run_empty hE.alloc hS (hlt i (by simp)) (show total G Tx + (1 + k) < _ from by
        have : total G Tx = total G (selT [false, false] [x0, i] ++ Tx) := rfl
        omega) _)

/-- The code of each entry on byte arrays meets its contract. -/
theorem entryOK_byt [HasArr] [CntR R] [CntBound] {wo : Arena.W} (hT : RcLink.TOK T) (hE : MemBase wo E) (hX : ExclB E)
    (F : Nat) {call : CallOracle} {e : MemCall} (he : e ∈ bytCalls)
    (hc : ∀ a m, call (sym (mangle (nameStr e.name))) a m = runFuncCFG T E F e.code a m) : MemFnOK R call e := by
  refine ⟨fun K U G as Tx vs w k m m₀ D hS hl1 hl2 hv hsv hlt hH hp hk => ?_⟩
  rw [hc]
  replace hk : total G (selT e.fl as ++ Tx) + (1 + k) < CntBound.W := by
    have : 1 ≤ memCost vs w := Nat.le_add_right _ _
    omega
  simp only [bytCalls, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- size
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl2
    obtain ⟨va, rfl⟩ := List.length_eq_one_iff.mp hl1
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 ((ArrF.primRes_byt (by simp [bytNames]) rfl).1 hp)
    exact retOK (run_bsize hT hS hx (robj_arg (hv 0 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (hH 0 (by simp) (by simp) (by simp) rfl rfl) hk _)
  · -- get!
    obtain ⟨a, i, rfl⟩ := length2 hl2
    obtain ⟨va, vi, rfl⟩ := length2 hl1
    replace hp := (ArrF.primRes_byt (by simp [bytNames]) rfl).1 hp
    split at hp <;> try (cases hp; done)
    rename_i heq
    cases heq
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact retOK (run_bget hT hS hx (robj_arg (hv 0 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (hH 0 (by simp) (by simp) (by simp) rfl rfl) (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt i (by simp)))
      (hlt i (by simp)) hk _)
  · -- set!
    obtain ⟨a, i, v, rfl⟩ := length3 hl2
    obtain ⟨va, vi, vv, rfl⟩ := length3 hl1
    replace hp := (ArrF.primRes_byt (by simp [bytNames]) rfl).1 hp
    split at hp <;> try (cases hp; done)
    rename_i heq
    cases heq
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact retOK (run_bset hT hE.alloc hX hS hx (robj_arg (hv 0 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt i (by simp))) (hlt i (by simp))
      (robj_arg (hv 2 (by simp) (by simp) (by simp)) (hlt v (by simp))) (hlt v (by simp)) hk _)
  · -- push
    obtain ⟨a, v, rfl⟩ := length2 hl2
    obtain ⟨va, vv, rfl⟩ := length2 hl1
    replace hp := (ArrF.primRes_byt (by simp [bytNames]) rfl).1 hp
    split at hp <;> try (cases hp; done)
    rename_i heq
    cases heq
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact retOK (run_bpush hT hE.alloc hX hS hx (robj_arg (hv 0 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt v (by simp))) (hlt v (by simp)) hk _)
  · -- emptyWithCapacity
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hl2
    obtain ⟨vi, rfl⟩ := List.length_eq_one_iff.mp hl1
    replace hp := (ArrF.primRes_byt (by simp [bytNames]) rfl).1 hp
    split at hp <;> try (cases hp; done)
    cases hp
    exact retOK (run_bempty hE.alloc hS (hlt i (by simp)) hk _)
  · -- append
    obtain ⟨a, b, rfl⟩ := length2 hl2
    obtain ⟨va, vb, rfl⟩ := length2 hl1
    obtain ⟨xs, hx, hp⟩ := Option.bind_eq_some_iff.1 ((ArrF.primRes_byt (by simp [bytNames]) rfl).1 hp)
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact retOK (run_bappend hT hX hS hx (robj_arg (hv 0 (by simp) (by simp) (by simp)) (hlt a (by simp))) hy
      (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt b (by simp))) (hH 1 (by simp) (by simp) (by simp) rfl rfl) hk _)
  · -- extract
    obtain ⟨a, p, q, rfl⟩ := length3 hl2
    obtain ⟨va, vi, vj, rfl⟩ := length3 hl1
    replace hp := (ArrF.primRes_byt (by simp [bytNames]) rfl).1 hp
    split at hp <;> try (cases hp; done)
    rename_i heq
    cases heq
    obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact retOK (run_bextract hT hE.alloc hS hx (robj_arg (hv 0 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (hH 0 (by simp) (by simp) (by simp) rfl rfl) (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt p (by simp)))
      (hlt p (by simp)) (robj_arg (hv 2 (by simp) (by simp) (by simp)) (hlt q (by simp))) (hlt q (by simp)) hk _)
  · -- decEq
    obtain ⟨a, b, rfl⟩ := length2 hl2
    obtain ⟨va, vb, rfl⟩ := length2 hl1
    obtain ⟨xs, hx, hp⟩ := Option.bind_eq_some_iff.1 ((ArrF.primRes_byt (by simp [bytNames]) rfl).1 hp)
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact retOK (run_bdecEq hT hS hx (robj_arg (hv 0 (by simp) (by simp) (by simp)) (hlt a (by simp)))
      (hH 0 (by simp) (by simp) (by simp) rfl rfl) hy (robj_arg (hv 1 (by simp) (by simp) (by simp)) (hlt b (by simp)))
      (hH 1 (by simp) (by simp) (by simp) rfl rfl) hk _)

/-- **The code of each entry meets its contract**, from the contracts of the functions that it calls, for every fuel. -/
theorem entryOK [HasArr] [CntR R] [CntBound] {wo : Arena.W} (hT : RcLink.TOK T) (hE : MemBase wo E) (hX : ExclOK R E)
    (hY : ExclB E) (F : Nat) {call : CallOracle} {e : MemCall} (he : e ∈ memCalls)
    (hc : ∀ a m, call (sym (mangle (nameStr e.name))) a m = runFuncCFG T E F e.code a m) : MemFnOK R call e :=
  (List.mem_append.1 he).elim (fun he => entryOK_arr hT hE hX F he hc) fun he => entryOK_byt hT hE hY F he hc

end PureVeir.Proof.RcMain.Free.Arr
