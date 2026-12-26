module

public import PureVeir.Proof.RCOracle
public import PureVeir.Proof.RcMul.Model
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Recursive calls under the counted heap: the knot

`knotRC T fi fns n`: level `n` of a knot over the compiled functions `fns` (symbol, fuel,
function). Every level answers the runtime functions `pg_inc`, `pg_dec`, `pg_free`, `pg_alloc`
by its own least fixed point (`rcLim`), so the oracle hypotheses of the counted-heap theorems hold
at every level (`knotRC_rt`); level `n + 1` runs the compiled functions with level `n`
(`knotRC_succ_fn`), level `0` fails on them. `callSpecC_knot`: a recursive declaration whose body
is in `RCFragL` given its own specification satisfies its specification `CallSpecC` at every
level, by induction on the level.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr}

theorem rcLim_rt (T : MTy → TypeAttr) (fi : Nat) (E : CallOracle) :
    (∀ args m, rcLim T fi [] E (sym "pg_inc") args m = runFuncCFG T (rcLim T fi [] E) (fi + 4) incFnLit args m) ∧
    (∀ args m, rcLim T fi [] E (sym "pg_dec") args m = runFuncCFG T (rcLim T fi [] E) (fi + 6) decFnLit args m) ∧
    (∀ args m, rcLim T fi [] E (sym "pg_free") args m = pgFreeModel args m) ∧
    (∀ args m, rcLim T fi [] E (sym "pg_alloc") args m = pgAlloc args m) := by
  have h1 : sym "pg_dec" ≠ sym "pg_inc" := sym_ne (by decide)
  have h2 : sym "pg_free" ≠ sym "pg_inc" := sym_ne (by decide)
  have h3 : sym "pg_free" ≠ sym "pg_dec" := sym_ne (by decide)
  have h4 : sym "pg_alloc" ≠ sym "pg_inc" := sym_ne (by decide)
  have h5 : sym "pg_alloc" ≠ sym "pg_dec" := sym_ne (by decide)
  have h6 : sym "pg_alloc" ≠ sym "pg_free" := sym_ne (by decide)
  refine ⟨fun a m => ?_, fun a m => ?_, fun a m => ?_, fun a m => ?_⟩
  all_goals rw [← rcLim_fix]
  · simp [rcF]
  · simp [rcF, h1]
  · simp [rcF, h2, h3]
  · simp [rcF, h4, h5, h6]

theorem rcLim_other {fi : Nat} {E : CallOracle} {s : ByteArray} (hs1 : s ≠ sym "pg_inc")
    (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free") (hs4 : s ≠ sym "pg_alloc")
    (a : Array RuntimeValue) (m : MemoryState) : rcLim T fi [] E s a m = E s a m := by
  rw [← rcLim_fix]
  simp only [rcF, if_neg hs1, if_neg hs2, if_neg hs3, if_neg hs4]
  rfl

/-- The levels of the knot over the compiled functions `fns`. A symbol that is not in `fns` fails,
    except `lean_nat_overflow_mul`: it is answered by the linked function, a parameter (`OvfRt`), when
    its result is good (`ovfRt`: the box of a product below `2^63`, and only dead new objects). -/
noncomputable def knotRC [OvfRt] (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) :
    Nat → CallOracle
  | 0 => rcLim T fi [] (fun _ _ _ => .fail none)
  | n + 1 => rcLim T fi [] (fun s a m => match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (knotRC T fi fns n) q.2.1 q.2.2 a m
      | none => if s = sym "lean_nat_overflow_mul" then ovfRt a m else .fail none)

theorem knotRC_rt [OvfRt] (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    (∀ args m, knotRC T fi fns n (sym "pg_inc") args m =
      runFuncCFG T (knotRC T fi fns n) (fi + 4) incFnLit args m) ∧
    (∀ args m, knotRC T fi fns n (sym "pg_dec") args m =
      runFuncCFG T (knotRC T fi fns n) (fi + 6) decFnLit args m) ∧
    (∀ args m, knotRC T fi fns n (sym "pg_free") args m = pgFreeModel args m) ∧
    (∀ args m, knotRC T fi fns n (sym "pg_alloc") args m = pgAlloc args m) := by
  cases n with
  | zero => exact rcLim_rt T fi _
  | succ n => exact rcLim_rt T fi _

theorem knotRC_zero_fn [OvfRt] {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}
    (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free")
    (hs4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue) (m : MemoryState) :
    knotRC T fi fns 0 s a m = .fail none :=
  rcLim_other hs1 hs2 hs3 hs4 a m

theorem knotRC_succ_fn [OvfRt] {fi n : Nat} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}
    {q : ByteArray × Nat × MFunc} (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec")
    (hs3 : s ≠ sym "pg_free") (hs4 : s ≠ sym "pg_alloc") (hq : fns.find? (fun q => q.1 == s) = some q)
    (a : Array RuntimeValue) (m : MemoryState) :
    knotRC T fi fns (n + 1) s a m = runFuncCFG T (knotRC T fi fns n) q.2.1 q.2.2 a m := by
  show rcLim T fi [] _ s a m = _
  rw [rcLim_other hs1 hs2 hs3 hs4]
  simp only [hq]

/-- **The knot for a recursive declaration under the counted heap**: a declaration `f` with code
    (object parameters, distinct, no self tail call), compiled by `compileDecl` to `fn`, listed in
    `fns` with its fuel, whose body is in `RCFragL` with budget `Bf vs` for every input `vs` with
    `Pre vs` and every
    oracle that satisfies `f`'s specification (so the derivation may call `f`), satisfies its
    specification `CallSpecC` at every level of the knot. -/
theorem callSpecC_knot [OvfRt] {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecC R Pg c f fd.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragL R Pg c Tx { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body) :
    ∀ n, CallSpecC R Pg (knotRC T fi fns n) f fd.params.size Bf Pre := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ => by
      rw [knotRC_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
  | succ n ih =>
    obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
    exact callSpecC_of_decl (call := knotRC T fi fns n) hT8 hT hT16 hTp fi hi hde hfr hal hd hbody htys hobj
      hr hself hnd hc (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) (hF _ ih)

/-- **A recursive declaration under the counted heap, at every level of the knot**: the function
    that `compileDecl` emits, run with level `n` of the knot (its recursive calls answered by level
    `n - 1`, the runtime functions by level `n` itself), on arguments each holding one reference,
    returns an address related to the λpure result holding one reference, with the counting
    invariant for the caller's references (as `compileDecl_cntL_correct`). -/
theorem compileDecl_knot_correct [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecC R Pg c f fd.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragL R Pg c Tx { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body)
    (n : Nat) {U : List CEnt} {Tx : List Nat} {vs : List IVal}
    {as : List Nat} (hlen : vs.length = fd.params.size) (hlenA : as.length = fd.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    {Bk : Nat} (hb : total G (as ++ Tx) + (Bf vs + Bk) < 2 ^ 32) (hpre : Pre vs) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi fns n) f' fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams fd) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 := by
  obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
  exact compileDecl_cntL_correct (call := knotRC T fi fns n) hT8 hT hT16 hTp fi hi hde hfr hal hbody htys
    hobj hr hself hnd hc
    (hF _ (callSpecC_knot hT8 hT hT16 hTp fi hd hbody htys hobj hr hself hnd hc fns hf hn1 hn2 hn3 hn4 hF n)
      Tx vs hlen (firstClass_of_rel (by omega) hrel) hpre) hlen hlenA has hv hinv hgl hrel hch hcl hb f'

/-- A declaration of a group `gs` of (mutually) recursive declarations for the knot: compiled by
    `compileDecl` to a function listed in `fns`, its symbol not a runtime symbol, its arity `ar g`,
    and its body in `RCFragL` with budget `Bf g vs` for every input `vs` with `Pre g vs` and every
    oracle that satisfies the
    specifications of the whole group. -/
def KnotDecl (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (N : Bool)
    (fns : List (ByteArray × Nat × MFunc)) (gs : List Name) (ar : Name → Nat)
    (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (g : Name) : Prop :=
  ∃ (fd : Decl .impure) (fn : MFunc) (body : Code .impure) (tys : List RTy) (ms ms' : ModState)
    (fuel : Nat),
    Pg.decl? g = some fd ∧ fd.value = .code body ∧
    fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧ (∀ t ∈ tys, t = .obj) ∧
    rtyOf fd.type = .ok .obj ∧ hasSelfTail fd.name body = false ∧ (declParams fd).Nodup ∧
    Compiler.compileDecl Pg ms fd N = .ok (fn, ms') ∧
    fns.find? (fun q => q.1 == sym (mangle (nameStr g))) = some (sym (mangle (nameStr g)), fuel, fn) ∧
    sym (mangle (nameStr g)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr g)) ≠ sym "pg_dec" ∧
    sym (mangle (nameStr g)) ≠ sym "pg_free" ∧ sym (mangle (nameStr g)) ≠ sym "pg_alloc" ∧
    fd.params.size = ar g ∧
    ∀ c : CallOracle, (∀ g' ∈ gs, CallSpecC R Pg c g' (ar g') (Bf g') (Pre g')) →
      ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
        (∀ v ∈ vs, IVal.FirstClass v) → Pre g vs → ∀ k,
        RCFragL R Pg c Tx { vars := foldVars (fd.params.toList.zip
          (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
          (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf g vs) body

/-- **The knot for a group of mutually recursive declarations under the counted heap**: every
    declaration of the group satisfies its specification at every level of the knot. -/
theorem callSpecC_knot_group [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs : List Name)
    (ar : Name → Nat) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop)
    (hK : ∀ g ∈ gs, KnotDecl T R Pg N fns gs ar Bf Pre g) :
    ∀ n, ∀ g ∈ gs, CallSpecC R Pg (knotRC T fi fns n) g (ar g) (Bf g) (Pre g) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    obtain ⟨fd, fn, body, tys, ms, ms', fuel, -, -, -, -, -, -, -, -, -, hn1, hn2, hn3, hn4, -, -⟩ :=
      hK g hg
    exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ => by
      rw [knotRC_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
  | succ n ih =>
    intro g hg
    obtain ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
      hn3, hn4, har, hF⟩ := hK g hg
    obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
    rw [← har]
    exact callSpecC_of_decl (call := knotRC T fi fns n) hT8 hT hT16 hTp fi hi hde hfr hal hd hbody htys hobj
      hr hself hnd hc (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) (hF _ ih)

end PureVeir.Proof
