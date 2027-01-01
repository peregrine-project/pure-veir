module

public import PureVeir.Proof.StrFront.Prims
import all PureVeir.Compiler.StrSrc
import all PureVeir.Compiler.ArrUSize
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# The tables of the pass are right

`OpOK f f'`: the builtin `f` of the source with strings and the name `f'` of the new program compute the same.
**`opTab_ok`**, **`cmpTab_ok`**: this holds for each line of the two tables.
-/

@[expose] public section

namespace PureVeir.Proof.StrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

variable [BRep]

/-- The pass on values keeps a byte array. -/
class BKeep : Prop where
  sV_mkB : ∀ (π : LitMap) (bs : List Nat), sV π (mkB bs) = mkB bs
  rd_sV : ∀ {π : LitMap} {v : IVal} {bs : List Nat}, rdB v = some bs → rdB (sV π v) = some bs
export BKeep (sV_mkB rd_sV)

variable [BKeep]

/-- The operations on strings, with the byte arrays of `BRep`. -/
def strT : Name → Option (Nat × (List IVal → Option IVal)) := strPrimsG rdB mkB
/-- The builtins of the source that the two tables have. -/
def srcT (f : Name) : Option (Nat × (List IVal → Option IVal)) := (strT f).orElse fun _ => srcPrims f

/-- The name `f'` computes the builtin `f`. -/
def OpOK (f f' : Name) : Prop := ∃ ar g, srcT f = some (ar, g) ∧ ∀ Q, FnsS Q → Q.arity? f' = some ar ∧
  ∀ π vs w, vs.length = ar → g vs = some w → Call Q f' (vs.map (sV π)) (sV π w)

theorem srcS_str {f : Name} {p : Nat × (List IVal → Option IVal)} (h : strT f = some p) : srcT f = some p := by
  rw [srcT, h]; rfl
theorem srcS_imp {f : Name} {p : Nat × (List IVal → Option IVal)} (h : strT f = none) (hu : f ≠ ``Array.usize)
    (hp : impurePrims false f = some p) : srcT f = some p := by
  rw [srcT, h, srcPrims, ite_eq_right hu, hp]; rfl

variable {Q : IProg}

theorem FnsS.ar (hQ : FnsS Q) {f : Name} {ar : Nat} {b : Bd} (h : (f, ar, b) ∈ strFns) : Q.arity? f = some ar := by
  unfold IProg.arity?
  rw [hQ.fns _ h]
  simp [bdDecl]
theorem FnsS.arB (hQ : FnsS Q) {f : Name} (hf : f ∈ baseNs) {p : Nat × (List IVal → Option IVal)}
    (hp : baseP f = some p) : Q.arity? f = some p.1 := by
  unfold IProg.arity?
  rw [(hQ.base f hf).1]
  simp only [(hQ.base f hf).2, hp, Option.map_some]

/-! ## Operations on strings -/

/-- An operation that becomes the function with the body `b`. -/
theorem OpOK.fn {f f' : Name} {ar : Nat} {b : Bd} {g : List IVal → Option IVal} (hm : (f', ar, b) ∈ strFns)
    (hp : srcT f = some (ar, g))
    (h : ∀ Q, FnsS Q → ∀ π vs w, g vs = some w → EvB Q (vs.map (sV π)) b (sV π w)) : OpOK f f' :=
  ⟨ar, g, hp, fun Q hQ => ⟨hQ.ar hm, fun π vs w hl hw => hQ.f hm (by rw [List.length_map]; exact hl) (h Q hQ π vs w hw)⟩⟩

/-- An operation that becomes the builtin `f'`. -/
theorem OpOK.bi {f f' : Name} {ar : Nat} {g g' : List IVal → Option IVal} (hm : f' ∈ baseNs)
    (hb : baseP f' = some (ar, g')) (hp : srcT f = some (ar, g))
    (h : ∀ Q, FnsS Q → ∀ π vs w, g vs = some w → Call Q f' (vs.map (sV π)) (sV π w)) : OpOK f f' :=
  ⟨ar, g, hp, fun Q hQ => ⟨hQ.arB hm hb, fun π vs w _ hw => h Q hQ π vs w hw⟩⟩

/-- The bytes of the new value of a string. -/
theorem by_str (π : LitMap) (s : String) : By (sV π (.str s)) (bytesS s) := by rw [sV_str]; exact by_mkB _
theorem sV_strB (π : LitMap) (s : String) : sV π (.str s) = mkB (bytesS s) := sV_str s

/-- The function of a name in `strFns`. -/
local macro "fm" : term => `((by repeat first | exact List.Mem.head _ | apply List.Mem.tail))
local macro "bm" : term => `((by simp [baseNs]))
/-- The cases of the arguments. -/
local macro "args" h:ident : tactic =>
  `(tactic| (try simp only at $h:ident) <;> (split at $h:ident <;> first | (cases $h:ident; done) | skip))

theorem op_size : OpOK ``String.utf8ByteSize ``ByteArray.size := .bi bm rfl (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_num, bytesS_size]; exact c_size hQ (by_str _ _)
theorem op_append : OpOK ``String.append ``ByteArray.append := .bi bm rfl (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_strB, bytesS_append]; exact c_append hQ (by_str _ _) (by_str _ _)
theorem op_decEq : OpOK ``String.decEq ``ByteArray.decEq := .bi bm rfl (srcS_imp rfl (by simp) rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_boolI, bytesS_beq]; exact c_bdecEq hQ (by_str _ _) (by_str _ _)

theorem op_push : OpOK ``String.push (strN ``String.push) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; split at h <;> cases h
  rename_i hc
  have hl := char_lt (Char.ofNat ‹Nat›)
  rw [ofNat_toNat hc] at hl
  rw [sV_strB, bytesS_push, ofNat_toNat hc]
  simp only [List.map_cons, List.map_nil, sV_num]
  exact strPush_ev hQ (by_str _ _) hl
theorem op_get : OpOK ``String.Pos.Raw.get (strN ``String.Pos.Raw.get) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_num, get_bytes]; simp only [List.map_cons, List.map_nil, sV_num]
  exact strGet_ev hQ (by_str _ _) _ []
theorem op_next : OpOK ``String.Pos.Raw.next (strN ``String.Pos.Raw.next) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_num, next_bytes]; simp only [List.map_cons, List.map_nil, sV_num]
  exact strNext_ev hQ (by_str _ _) _ []
theorem op_decode : OpOK ``String.decodeChar (strN ``String.decodeChar) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; split at h <;> cases h
  rw [sV_num, (decode_bytes ‹_›).1]; simp only [List.map_cons, List.map_nil, sV_num]
  exact strGet_ev hQ (by_str _ _) _ [_]
theorem op_posNext : OpOK ``String.Pos.next (strN ``String.Pos.next) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; split at h
  · split at h <;> cases h
    rw [sV_num, posNext_bytes]; simp only [List.map_cons, List.map_nil, sV_num]
    exact strNext_ev hQ (by_str _ _) _ [_]
  · cases h
theorem op_atEnd : OpOK ``String.Pos.Raw.atEnd (strN ``String.Pos.Raw.atEnd) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_boolI, atEnd_bytes]; simp only [List.map_cons, List.map_nil, sV_num]
  exact strAtEnd_ev hQ (by_str _ _) _
theorem op_extract : OpOK ``String.Pos.Raw.extract (strN ``String.Pos.Raw.extract) :=
  .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
    args h; cases h
    rw [sV_strB, extract_bytes]; simp only [List.map_cons, List.map_nil, sV_num]
    exact strExtract_ev hQ (by_str _ _) _ _
theorem op_length : OpOK ``String.length (strN ``String.length) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_num, length_bytes]; exact strLen_ev hQ (by_str _ _)

/-- The characters of a list are the same in the new program. -/
theorem chars_sV {π : LitMap} : ∀ (cs : List Char) {l : IVal}, charsOfI? l = some cs → charsOfI? (sV π l) = some cs
  | [], l, h => by
    unfold charsOfI? at h
    split at h
    · rw [sV_ctor, List.map_nil, charsOfI?]; exact h
    · split at h
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; cases h
      · cases h
    · cases h
  | c :: cs, l, h => by
    unfold charsOfI? at h
    split at h
    · split at h <;> cases h
    · split at h
      · obtain ⟨ds, h1, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        rw [sV_ctor, List.map_cons, List.map_cons, List.map_nil, sV_num, charsOfI?, ite_eq_left ‹_›, chars_sV cs h1]; rfl
      · cases h
    · cases h

theorem op_ofList : OpOK ``String.ofList (strN ``String.ofList) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h
  obtain ⟨cs, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [sV_strB, bytesS_ofList]; exact strOfList_ev hQ (chars_sV cs h1)

/-- The three names of the decimal digits. -/
theorem op_digits {f : Name} (hp : srcT f = some (1, fun | [.num n] => some (.str (Nat.repr n)) | _ => none)) :
    OpOK f (strN ``Nat.repr) := by
  have hm : (strN ``Nat.repr, 1, Bd.natRepr) ∈ strFns := fm
  refine ⟨_, _, hp, fun Q hQ => ⟨hQ.ar hm, fun π vs w _ h => ?_⟩⟩
  args h; cases h
  rw [sV_strB]; simp only [List.map_cons, List.map_nil, sV_num]
  exact c_natRepr hQ _

theorem op_lt : OpOK ``String.decidableLT (strN ``String.decidableLT) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_boolI, decide_eq_decide.2 (lt_bytes _ _)]; exact strLt_ev hQ (by_str _ _) (by_str _ _)
theorem op_hash : OpOK ``String.hash (strN ``String.hash) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_num]; exact strHash_ev hQ (by_str _ _)
theorem op_bytes : OpOK ``String.toByteArray (strN ``String.toByteArray) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_mkB]; exact .ret (.v (by rw [List.map_cons, sV_str]; rfl))

theorem op_copySlice : OpOK ``ByteArray.copySlice (strN ``ByteArray.copySlice) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h
  obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [sV_mkB]; simp only [List.map_cons, List.map_nil, sV_num]
  exact copySlice_ev hQ (rd_sV hx) (rd_sV hy) _ _ _ _
theorem op_bget : OpOK ``ByteArray.get (strN ``ByteArray.get) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h
  obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
  have hw : sV π w = w := by obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact sV_num _
  rw [hw]; simp only [List.map_cons, List.map_nil, sV_num]
  exact bget_ev hQ (rd_sV hx) h _
theorem op_bset : OpOK ``ByteArray.set (strN ``ByteArray.set) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h
  obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> cases h
  rw [sV_mkB]; simp only [List.map_cons, List.map_nil, sV_num]
  exact bset_ev hQ (rd_sV hx) _ _ _

theorem op_posExtract : OpOK ``String.extract ``ByteArray.extract := .bi bm rfl (srcS_str rfl) fun Q hQ π vs w h => by
  args h; split at h
  · split at h <;> cases h
    rw [sV_strB, posExtract_bytes]; simp only [List.map_cons, List.map_nil, sV_num]
    exact c_extract hQ (by_str _ _) _ _
  · cases h
theorem op_byte : OpOK ``String.getUTF8Byte (strN ``ByteArray.get) :=
  .fn (b := .ret (Bd.byte (.v 0) (.v 1))) fm (srcS_str rfl) fun Q hQ π vs w h => by
    args h; split at h <;> cases h
    rw [sV_num, byte_bytes]; simp only [List.map_cons, List.map_nil, sV_num]
    exact .ret (.o2 (.v rfl) (.v rfl) (c_get hQ (by_str _ _) _))
theorem op_posSet : OpOK ``String.Pos.set (strN ``String.Pos.set) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; split at h
  · split at h
    · split at h <;> cases h
      rename_i hv hn hc
      have hl := char_lt (Char.ofNat ‹Nat›)
      rw [ofNat_toNat hc] at hl
      rw [sV_strB, posSet_bytes, ofNat_toNat hc]; simp only [List.map_cons, List.map_nil, sV_num]
      exact posSet_ev hQ (by_str _ _) (pos_lt hv hn) hl _
    · cases h
  · cases h
theorem op_memcmp : OpOK ``String.Slice.Pattern.Internal.memcmpStr (strN ``String.Slice.Pattern.Internal.memcmpStr) :=
  .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
    args h; split at h
    · split at h <;> cases h
      rw [sV_boolI, memcmp_bytes]; simp only [List.map_cons, List.map_nil, sV_num]
      exact memcmp_ev hQ (by_str _ _) (by_str _ _) _ _ _ _ _
    · cases h
theorem op_compare : OpOK ``String.compare (strN ``String.compare) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_num, compare_bytes]; exact strCompare_ev hQ (by_str _ _) (by_str _ _)

/-- Lean's definition of `panicCore`. -/
theorem panicCore_eq {α : Type} [Inhabited α] (m : String) : (panicCore m : α) = default := rfl
theorem op_panic : OpOK ``panicCore (strN ``panicCore) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  exact .ret (.v rfl)
theorem op_append' : OpOK ``String.Internal.append ``ByteArray.append := .bi bm rfl (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  rw [sV_strB, bytesS_append]; exact c_append hQ (by_str _ _) (by_str _ _)

/-- Lean's definition of `Array.propagateMark`. -/
theorem propagateMark_eq {α β : Type} (xs : Array α) (ys : Array β) : Array.propagateMark xs ys = ys := rfl
theorem op_mark : OpOK ``Array.propagateMark (strN ``Array.propagateMark) := .fn fm (srcS_str rfl) fun Q hQ π vs w h => by
  args h; cases h
  exact .ret (.v rfl)

/-- The conversions with a proof as second argument give their first argument. -/
theorem op_ofNatLT {f : Name} (hp : srcT f = some (2, fun | [.num n, _] => some (.num n) | _ => none)) :
    OpOK f (strN ``Char.ofNatAux) :=
  .fn (b := .ret (.v 0)) fm hp fun Q hQ π vs w h => by
    args h; cases h
    exact .ret (.v (by simp))
theorem impurePrims_ofNatAux : impurePrims false ``Char.ofNatAux =
    some (2, (ofMono (2, fun | [.nat n, _] => some (.nat n) | _ => none)).2) := by
  have h0 : arrayPrimsI ``Char.ofNatAux = none := rfl
  have h1 : miscPrimsI ``Char.ofNatAux = none := rfl
  have h2 : v436PrimsI ``Char.ofNatAux = none := rfl
  have h3 : Mono.monoNatPrims false ``Char.ofNatAux = none := rfl
  have h4 : Mono.uintPrims ``Char.ofNatAux = none := by simp [Mono.uintPrims, Mono.uintTypes]
  have h5 : Mono.arrayPrims ``Char.ofNatAux = none := rfl
  have h6 : Mono.intPrims ``Char.ofNatAux = none := rfl
  have h7 : Mono.charPrims ``Char.ofNatAux = some (2, fun | [.nat n, _] => some (.nat n) | _ => none) := rfl
  simp only [impurePrims, h0, h1, h2, Mono.monoPrims, h3, h4, h5, h6, h7, Option.orElse, Option.map_some]
  rfl
theorem op_ofNatAux : OpOK ``Char.ofNatAux (strN ``Char.ofNatAux) :=
  .fn (ar := 2) (b := .ret (.v 0)) (g := (ofMono (2, fun | [.nat n, _] => some (.nat n) | _ => none)).2) fm
      (srcS_imp rfl (by simp) impurePrims_ofNatAux) fun Q hQ π vs w h => by
    obtain ⟨us, x, h1, h2, h3⟩ := ArrFront.USz.mono_inv h
    simp only at h2
    split at h2 <;> cases h2
    cases h3
    match vs, h1 with
    | v :: vs, h1 =>
      rw [List.mapM_cons] at h1
      obtain ⟨n, k1, h1⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨ms, k2, h1⟩ := Option.bind_eq_some_iff.1 h1
      cases h1
      rw [ArrFront.USz.toMono?_nat k1]
      exact .ret (.v (by simp))

/-- A conversion from a bit vector, which is a number, is the identity. -/
theorem op_ofBitVec {f : Name} (h1 : strT f = none) (h2 : f ≠ ``Array.usize) (h3 : arrayPrimsI f = none)
    (h4 : miscPrimsI f = none) (h5 : v436PrimsI f = none) (h6 : Mono.monoNatPrims false f = none) (h7 : Mono.uintPrims f = none)
    (h8 : Mono.arrayPrims f = none) (h9 : Mono.intPrims f = none)
    (h : Mono.charPrims f = some (1, fun | [.nat n] => some (.nat n) | _ => none)) : OpOK f (strN ``UInt32.ofBitVec) := by
  have hp : impurePrims false f = some (1, (ofMono (1, fun | [.nat n] => some (.nat n) | _ => none)).2) := by
    simp only [impurePrims, h3, h4, h5, Mono.monoPrims, h6, h7, h8, h9, h, Option.orElse, Option.map_some]
    rfl
  refine .fn (b := .ret (.v 0)) fm (srcS_imp h1 h2 hp) fun Q hQ π vs w h => ?_
  obtain ⟨us, x, k1, k2, k3⟩ := ArrFront.USz.mono_inv h
  simp only at k2
  split at k2 <;> cases k2
  cases k3
  rw [ArrFront.USz.mapM_nats (l := [_]) k1]
  exact .ret (.v (by simp))

/-! ## Operations on words -/

/-- The names of the operations on words are builtins on words. -/
theorem word_src {ty : Name} {w : Nat} (h : (ty, w) ∈ wordTys) : ∀ e ∈ wordOps w, ∀ p, Mono.uintOp ty w e.1 = some p →
    srcT (.str ty e.1) = some (ofMono p) := by
  have key : ∀ (ty : Name) (w : Nat), (∀ s, Mono.uintPrims (.str ty s) = Mono.uintOp ty w s) →
      (∀ e ∈ wordOps w, strT (.str ty e.1) = none ∧ Name.str ty e.1 ≠ ``Array.usize ∧ arrayPrimsI (.str ty e.1) = none ∧
        miscPrimsI (.str ty e.1) = none ∧ v436PrimsI (.str ty e.1) = none ∧ Mono.monoNatPrims false (.str ty e.1) = none) →
      ∀ e ∈ wordOps w, ∀ p, Mono.uintOp ty w e.1 = some p → srcT (.str ty e.1) = some (ofMono p) := by
    intro ty w h1 h2 e he p hp
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h2 e he
    exact srcS_imp a0 a1 (impurePrims_uint a2 a3 a4 a5 ((h1 _).trans hp))
  simp only [wordTys, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine key _ _ (fun s => ?_) ?_
  all_goals first
    | (simp [Mono.uintPrims, Mono.uintTypes]; done)
    | (simp only [wordOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
       and_intros <;> first | rfl | simp)

theorem nums_sV (π : LitMap) (ns : List Nat) : (ns.map IVal.num).map (sV π) = ns.map .num := by simp [Function.comp_def]

theorem wordTys_two {e : Name × Nat} (h : e ∈ wordTys) : 2 ≤ e.2 := by
  have := System.Platform.numBits_eq
  simp only [wordTys, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp only <;> omega

theorem word_def (ty : Name) (w : Nat) : ∀ e ∈ wordOps w, ∃ p, Mono.uintOp ty w e.1 = some p := by
  simp only [wordOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> exact ⟨_, rfl⟩

theorem word_ok : ∀ e ∈ wordFns, OpOK e.1 (strN e.1) := by
  intro e he
  have hm : (strN e.1, e.2) ∈ strFns := by
    simp only [strFns, List.mem_append]; exact .inr (List.mem_map.2 ⟨e, he, rfl⟩)
  simp only [wordFns, List.mem_flatMap, List.mem_map] at he
  obtain ⟨⟨ty, w⟩, h1, ⟨op, ar, b⟩, h2, rfl⟩ := he
  have key := fun Q (hQ : FnsS Q) => word_ev hQ (ty := ty) (wordTys_two h1) _ h2
  cases hp : Mono.uintOp ty w op with
  | none => obtain ⟨p, h⟩ := word_def ty w _ h2; rw [hp] at h; cases h
  | some p =>
    refine ⟨p.1, _, word_src h1 _ h2 p hp, fun Q hQ => ?_⟩
    obtain ⟨p', hp', hl, h⟩ := key Q hQ
    simp only at hp' hl h
    rw [hp] at hp'; cases hp'
    refine ⟨by rw [hl]; exact hQ.ar hm, fun π vs r hl' hr => ?_⟩
    obtain ⟨⟨ns, rfl⟩, ⟨n, rfl⟩, h⟩ := h vs r hr
    rw [nums_sV, sV_num]
    exact hQ.f hm (hl'.trans hl) h

local macro "obv" : term =>
  `(op_ofBitVec rfl (by simp) rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]) rfl rfl rfl)

/-- **Each line of `opTab` is right.** -/
theorem opTab_ok : ∀ e ∈ opTab, OpOK e.1 e.2 := by
  intro e he
  simp only [opTab, List.map_append, List.mem_append] at he
  rcases he with he | he | he
  · revert e
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨op_size, op_append, op_decEq, op_digits (srcS_str rfl), op_digits (srcS_str rfl), op_ofNatLT (srcS_str rfl),
      op_ofNatLT (srcS_str rfl), op_ofNatLT (srcS_str rfl), op_ofNatLT (srcS_str rfl), obv, obv, obv, op_posExtract, op_byte, op_append'⟩
  · revert e
    simp only [strOps, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨op_push, op_get, op_next, op_decode, op_posNext, op_atEnd, op_extract, op_length, op_ofList, op_digits (srcS_str rfl),
      op_lt, op_hash, op_copySlice, op_bget, op_bset, op_ofNatAux, op_bytes, obv, op_mark, op_posSet, op_memcmp, op_compare, op_panic⟩
  · obtain ⟨e', h, rfl⟩ := List.mem_map.1 he
    exact word_ok e' h

/-! ## Comparisons -/

/-- The builtin `f` is a comparison of numbers, and the builtin `f'` of the new program gives the same. -/
def CmpOK (f f' : Name) : Prop := f' ∈ cmpNs ∧ ∃ g, srcT f = some (2, g) ∧ ∀ Q, FnsS Q → ∀ vs w, g vs = some w →
  ∃ a b c, vs = [.num a, .num b] ∧ w = boolI c ∧ Call Q f' vs w

theorem cmp_nat {f : Name} (hf : f ∈ cmpNs) {h : Nat → Nat → Val} {c : Nat → Nat → Bool}
    (hp : Mono.monoNatPrims false f = some (2, fun vs => ((nat2 h).2 vs).map
      fun | .ctor ``Decidable.intro [_, b, _] => b | v => v))
    (hs : ∀ p, Mono.monoNatPrims false f = some p → srcT f = some (ofMono p))
    (hc : ∀ a b, h a b = boolV (c a b) ∨ h a b = decV (c a b))
    (hcall : ∀ Q, FnsS Q → ∀ a b, Call Q f [.num a, .num b] (boolI (c a b))) : CmpOK f f := by
  refine ⟨hf, _, hs _ hp, fun Q hQ vs w hw => ?_⟩
  obtain ⟨us, x, h1, h2, h3⟩ := ArrFront.USz.mono_inv (b := (2, _)) hw
  obtain ⟨y, h2, hx⟩ := Option.map_eq_some_iff.1 h2
  simp only [nat2] at h2
  split at h2 <;> first | (cases h2; done) | skip
  rw [← Option.some.inj h2] at hx
  subst hx
  have hv := ArrFront.USz.mapM_nats (l := [_, _]) h1
  subst hv
  rename_i a b _
  have : w = boolI (c a b) := by
    rcases hc a b with e | e <;> rw [e] at h3 <;> generalize c a b = d at h3 ⊢ <;> cases d <;>
      simp [boolV, decV, ofMono?, boolI] at h3 ⊢ <;> exact h3.symm
  subst this
  exact ⟨a, b, _, rfl, rfl, hcall Q hQ a b⟩

theorem cmp_word {ty : Name} {w : Nat} (h : (ty, w) ∈ wordTys) : CmpOK (.str ty "decEq") ``Nat.decEq ∧
    CmpOK (.str ty "decLt") ``Nat.decLt ∧ CmpOK (.str ty "decLe") ``Nat.decLe := by
  have key : ∀ {f f' : Name} {c : Nat → Nat → Bool}, f' ∈ cmpNs → srcT f = some (ofMono (Mono.ub c)) →
      (∀ Q, FnsS Q → ∀ a b, Call Q f' [.num a, .num b] (boolI (c a b))) → CmpOK f f' := by
    intro f f' c hf hp hc
    refine ⟨hf, _, hp, fun Q hQ vs w hw => ?_⟩
    obtain ⟨a, b, rfl, rfl⟩ := ArrFront.USz.ub_inv hw
    exact ⟨a, b, _, rfl, rfl, hc Q hQ a b⟩
  have h1 : ∀ Q, FnsS Q → ∀ a b, Call Q ``Nat.decEq [.num a, .num b] (boolI (a == b)) := fun Q hQ a b => c_decEq hQ a b
  simp only [wordTys, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨key (by simp [cmpNs]) (srcS_imp rfl (by simp) (impurePrims_uint rfl rfl rfl rfl
          (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))) h1,
      key (by simp [cmpNs]) (srcS_imp rfl (by simp) (impurePrims_uint rfl rfl rfl rfl
          (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))) fun Q hQ a b => c_decLt hQ a b,
      key (by simp [cmpNs]) (srcS_imp rfl (by simp) (impurePrims_uint rfl rfl rfl rfl
          (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))) fun Q hQ a b => c_decLe hQ a b⟩

/-- **Each line of `cmpTab` is right.** -/
theorem cmpTab_ok : ∀ e ∈ cmpTab, CmpOK e.1 e.2 := by
  intro e he
  simp only [cmpTab, List.mem_append, List.mem_flatMap] at he
  rcases he with he | ⟨⟨ty, w⟩, h, he⟩
  · revert e
    simp only [cmpNs, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨cmp_nat (c := fun a b => a == b) (by simp [cmpNs]) rfl ?_ (fun _ _ => .inr rfl) fun Q hQ a b => c_decEq hQ a b,
      cmp_nat (c := fun a b => decide (a < b)) (by simp [cmpNs]) rfl ?_ (fun _ _ => .inr rfl) fun Q hQ a b => c_decLt hQ a b,
      cmp_nat (c := fun a b => decide (a ≤ b)) (by simp [cmpNs]) rfl ?_ (fun _ _ => .inr rfl) fun Q hQ a b => c_decLe hQ a b,
      cmp_nat (c := fun a b => a == b) (by simp [cmpNs]) rfl ?_ (fun _ _ => .inl rfl) fun Q hQ a b => c_beq hQ a b,
      cmp_nat (c := fun a b => Nat.blt a b) (by simp [cmpNs]) rfl ?_ (fun _ _ => .inl rfl) fun Q hQ a b => c_blt hQ a b,
      cmp_nat (c := fun a b => Nat.ble a b) (by simp [cmpNs]) rfl ?_ (fun _ _ => .inl rfl) fun Q hQ a b => c_ble hQ a b⟩ <;>
      (intro p hp; exact srcS_imp rfl (by simp) (congrArg (Option.map ofMono) hp))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨h1, h2, h3⟩ := cmp_word h
    rcases he with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3

/-! ## Names that are in no table -/

/-- The operations on strings are in the table. -/
theorem strT_mem {f : Name} {p : Nat × (List IVal → Option IVal)} (h : strT f = some p) : f ∈ opTab.map (·.1) := by
  unfold strT strPrimsG at h
  split at h <;> first | (cases h; done) | (simp [opTab, strOps]; done)

omit [BRep] [BKeep] in
/-- The names of the operations on strings do not depend on the values of byte arrays. -/
theorem strPrimsG_none {rd rd' : IVal → Option (List Nat)} {mk mk' : List Nat → IVal} {f : Name}
    (h : strPrimsG rd mk f = none) : strPrimsG rd' mk' f = none := by
  have key : ∀ p, strPrimsG rd' mk' f = some p → (strPrimsG rd mk f).isSome = true := by
    intro p h
    unfold strPrimsG at h
    split at h <;> first | (cases h; done) | rfl
  cases h' : strPrimsG rd' mk' f with
  | none => rfl
  | some p => have := key p h'; rw [h] at this; cases this

/-- The names of the two tables. -/
def tabNs : List Name := cmpTab.map (·.1) ++ opTab.map (·.1)

omit [BRep] [BKeep] in
/-- The three cases of the name after the pass. -/
theorem strRen_cases (f : Name) :
    (∃ e ∈ cmpTab, e.1 = f ∧ ∀ box, strRen box f = if box then boxN e.2 else e.2) ∨
    (∃ e ∈ opTab, e.1 = f ∧ ∀ box, strRen box f = e.2) ∨
    (f ∉ tabNs ∧ ∀ box, strRen box f = f) := by
  unfold strRen
  cases h : cmpTab.find? (·.1 == f) with
  | some e => exact .inl ⟨e, List.mem_of_find?_eq_some h, beq_iff_eq.1 (List.find?_some (p := fun e : Name × Name => e.1 == f) h), fun _ => rfl⟩
  | none =>
    cases h' : opTab.find? (·.1 == f) with
    | some e => exact .inr (.inl ⟨e, List.mem_of_find?_eq_some h', beq_iff_eq.1 (List.find?_some (p := fun e : Name × Name => e.1 == f) h'), fun _ => rfl⟩)
    | none =>
      refine .inr (.inr ⟨fun hm => ?_, fun _ => rfl⟩)
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
        exact List.find?_eq_none.1 h e he (beq_self_eq_true _)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
        exact List.find?_eq_none.1 h' e he (beq_self_eq_true _)

/-- A name without a builtin keeps its name. -/
theorem strRen_self {f : Name} (h : srcT f = none) (box : Bool) : strRen box f = f := by
  rcases strRen_cases f with ⟨e, he, rfl, -⟩ | ⟨e, he, rfl, -⟩ | ⟨-, h'⟩
  · obtain ⟨-, g, hg, -⟩ := cmpTab_ok e he; rw [h] at hg; cases hg
  · obtain ⟨_, g, hg, -⟩ := opTab_ok e he; rw [h] at hg; cases hg
  · exact h' box

end PureVeir.Proof.StrFront
