module

public import PureVeir.Proof.StrFront.Ops
import all PureVeir.Compiler.StrSrc
import all PureVeir.Semantics.Builtins
import all Init.Data.ByteArray.Basic

/-!
# The operations on byte arrays are Lean's

`baI a` is the value of the byte array `a` of Lean. For each operation of `bytePrimsI`: its result on such values is the value
of the result of Lean's operation. `ByteArray.copySlice` is `copyN_eq` (`Utf8.lean`).
-/

@[expose] public section

namespace PureVeir.Proof.StrFront

open PureVeir.Impure PureVeir.Compiler

/-- The builtin `f` returns `r` for the arguments `vs`. -/
def BytRet (f : Lean.Name) (vs : List IVal) (r : IVal) : Prop := ∃ g, bytePrimsI f = some (vs.length, g) ∧ g vs = some r

abbrev bL (a : ByteArray) : List Nat := a.data.toList.map (·.toNat)

theorem by_baI (a : ByteArray) : bytesOfI? (baI a) = some (bL a) := PureVeir.Proof.RcMain.ArrF.bytesOfI?_bytesI _

theorem ba_size (a : ByteArray) : BytRet ``ByteArray.size [baI a] (.num a.size) :=
  ⟨_, rfl, by simp only [by_baI, Option.map_some, bL, List.length_map, Array.length_toList]; rfl⟩

theorem ba_get (a : ByteArray) (i : Nat) : BytRet ``ByteArray.get! [baI a, .num i] (.num (a.get! i).toNat) := by
  refine ⟨_, rfl, ?_⟩
  simp only [by_baI, Option.map_some, bL, List.getElem?_map, Array.getElem?_toList, ByteArray.get!]
  rw [getElem!_def]
  cases a.data[i]? <;> rfl

theorem ba_set (a : ByteArray) (i : Nat) (b : UInt8) :
    BytRet ``ByteArray.set! [baI a, .num i, .num b.toNat] (baI (a.set! i b)) := by
  refine ⟨_, rfl, ?_⟩
  simp only [by_baI, Option.map_some, Nat.mod_eq_of_lt b.toNat_lt]
  simp [baI, bL, ByteArray.set!, List.map_set]

theorem ba_push (a : ByteArray) (b : UInt8) : BytRet ``ByteArray.push [baI a, .num b.toNat] (baI (a.push b)) := by
  refine ⟨_, rfl, ?_⟩
  simp only [by_baI, Option.map_some, Nat.mod_eq_of_lt b.toNat_lt]
  simp [baI, bL, ByteArray.push]

theorem ba_empty (n : Nat) : BytRet ``ByteArray.emptyWithCapacity [.num n] (baI (ByteArray.emptyWithCapacity n)) :=
  ⟨_, rfl, rfl⟩

theorem ba_append (a b : ByteArray) : BytRet ``ByteArray.append [baI a, baI b] (baI (a ++ b)) := by
  refine ⟨_, rfl, ?_⟩
  simp only [by_baI, Option.map_some, Option.bind_some]
  simp [baI, bL]

theorem ba_extract (a : ByteArray) (i j : Nat) :
    BytRet ``ByteArray.extract [baI a, .num i, .num j] (baI (a.extract i j)) := by
  refine ⟨_, rfl, ?_⟩
  simp only [by_baI, Option.map_some]
  simp [baI, bL, List.extract_eq_take_drop]

theorem bL_inj {a b : ByteArray} : bL a = bL b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := toNat_inj h
  cases a; cases b
  exact congrArg _ (Array.toList_inj.1 this)

theorem ba_decEq (a b : ByteArray) : BytRet ``ByteArray.decEq [baI a, baI b] (boolI (decide (a = b))) := by
  refine ⟨_, rfl, ?_⟩
  simp only [by_baI, Option.map_some, Option.bind_some]
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl, beq_self_eq_true]
  · rw [decide_eq_false h, beq_eq_false_iff_ne.2 fun h' => h (bL_inj.1 h')]

end PureVeir.Proof.StrFront
