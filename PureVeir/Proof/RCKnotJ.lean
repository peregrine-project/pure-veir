module

public import PureVeir.Proof.RCJoin
public import PureVeir.Proof.RCKnot
public import PureVeir.Proof.RCPassJoin
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Recursion with join points under the counted heap

`callSpecC_of_decl`, `callSpecC_knot` and `compileDecl_knot_correct` for bodies in the
fragment with join points `RCFragJ` (no join point around the body): the same proofs with
`compileDecl_cntJ_correct` in place of `compileDecl_cntL_correct`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **`CallSpecC` from the declaration theorem**: a declaration `f` with code (object parameters,
    distinct, no self tail call), compiled by `compileDecl` to `fn` and called through an oracle
    that runs `fn`, whose body is in `RCFragL` with budget `Bf vs` for every input `vs` with
    `Pre vs`, satisfies `CallSpecC` with its arity, budget `Bf` and precondition `Pre`. The derivations of its body may use `CallSpecC` of
    other callees, so the specifications compose along a call graph without cycles (a recursive
    callee needs its own specification in its derivation, which this theorem does not give). -/
theorem callSpecC_of_declJ {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat} {call' : CallOracle}
    (hfn : ∀ args m, call' (sym (mangle (nameStr f))) args m = runFuncCFG T call fuel fn args m)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg call Tx [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body) :
    CallSpecC R Pg call' f fd.params.size Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre => ?_⟩
  rw [hfn]
  refine (compileDecl_cntJ_correct hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall hbody htys hobj hr hself hnd hc
    hN (hF Tx vs (by omega) (firstClass_of_rel hvl hrel) hpre) (by omega) hn has hv hinv hgl hrel hch hcl hbud
    fuel).mono ?_
  rintro r ⟨w, ⟨kf, hev⟩, rv, hr2, U', p, hp, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext⟩, hch', hcl',
    hb', -⟩
  have hrw' : RObj R m₀' w p := by
    subst hp
    have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
    have h0 : RObj R m₀' w (UInt64.ofNat p).toNat := hrw
    rwa [e] at h0
  refine ⟨w, ⟨kf + 1, ?_⟩, hrw'.firstClass, p, by rw [hr2, hp], hplt, U', m₀', D', G', hv', hinv',
    hext, hrw', hch', hcl', hb'⟩
  have hsz : (fd.params.size == vs.length) = true := by simp; omega
  simp only [callDecl, hd, hbody, hsz, ite_true]
  exact hev

/-- **The knot for a recursive declaration under the counted heap**: a declaration `f` with code
    (object parameters, distinct, no self tail call), compiled by `compileDecl` to `fn`, listed in
    `fns` with its fuel, whose body is in `RCFragL` with budget `Bf vs` for every input `vs` with
    `Pre vs` and every
    oracle that satisfies `f`'s specification (so the derivation may call `f`), satisfies its
    specification `CallSpecC` at every level of the knot. -/
theorem callSpecC_knotJ [OvfRt] {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecC R Pg c f fd.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg c Tx [] { vars := foldVars (fd.params.toList.zip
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
    exact callSpecC_of_declJ (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp fi hi hde hfr hal hd hbody htys hobj
      hr hself hnd hc hN (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) (hF _ ih)

/-- **The knot with the derivation for the knot's own levels**: `callSpecC_knotJ` whose hypothesis
    is needed only for the oracles `knotRC T fi fns n` (so that the derivation may use facts of
    those oracles beyond `f`'s specification, such as `ApplySpecC` for `pg_apply_1`). -/
theorem callSpecC_knotJA [OvfRt] {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ n, CallSpecC R Pg (knotRC T fi fns n) f fd.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg (knotRC T fi fns n) Tx [] { vars := foldVars (fd.params.toList.zip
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
    exact callSpecC_of_declJ (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp fi hi hde hfr hal hd hbody htys hobj
      hr hself hnd hc hN (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) (hF n ih)

/-- **A recursive declaration under the counted heap, at every level of the knot**: the function
    that `compileDecl` emits, run with level `n` of the knot (its recursive calls answered by level
    `n - 1`, the runtime functions by level `n` itself), on arguments each holding one reference,
    returns an address related to the λpure result holding one reference, with the counting
    invariant for the caller's references (as `compileDecl_cntJ_correct`). -/
theorem compileDecl_knot_correctJ [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecC R Pg c f fd.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg c Tx [] { vars := foldVars (fd.params.toList.zip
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
  exact compileDecl_cntJ_correct (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp fi hi hde hfr hal hbody htys
    hobj hr hself hnd hc hN
    (hF _ (callSpecC_knotJ hT8 hT hT16 hT64 hTp fi hd hbody htys hobj hr hself hnd hc hN fns hf hn1 hn2 hn3 hn4 hF n)
      Tx vs hlen (firstClass_of_rel (by omega) hrel) hpre) hlen hlenA has hv hinv hgl hrel hch hcl hb f'

/-- A declaration of a group `gs` of (mutually) recursive declarations for the knot: compiled by
    `compileDecl` to a function listed in `fns`, its symbol not a runtime symbol, its arity `ar g`,
    and its body in `RCFragJ` (no join point around it) with budget `Bf g vs` for every input `vs` with `Pre g vs` and every
    oracle that satisfies the
    specifications of the whole group. -/
def KnotDeclJ (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (N : Bool)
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
        RCFragJ R Pg c Tx [] { vars := foldVars (fd.params.toList.zip
          (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
          (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf g vs) body

/-- **The knot for a group of mutually recursive declarations with join points**: as
    `callSpecC_knot_group`, for bodies in `RCFragJ`. -/
theorem callSpecC_knot_groupJ [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs : List Name)
    (ar : Name → Nat) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop)
    (hN : N = false) (hK : ∀ g ∈ gs, KnotDeclJ T R Pg N fns gs ar Bf Pre g) :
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
    exact callSpecC_of_declJ (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp fi hi hde hfr hal hd hbody htys hobj
      hr hself hnd hc hN (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) (hF _ ih)

/-- **The group's hypothesis from the pass**: a declaration `d` of the source program `P`
    (object parameters, distinct, the body's live variables parameters), whose source body has the
    source judgment `SrcLJ` under the specifications of the group, gives `KnotDeclJ` for the
    pass's output `rcDecl P d true` in `rcProg P true` (compiled by `compileDecl`, listed in
    `fns`). With `callSpecC_knot_groupJ`: the pass's output of every declaration of the group
    satisfies its specification at every level of the knot. -/
theorem knotDeclJ_of_src {R : RtCtx} {P : IProg} {N : Bool} {fns : List (ByteArray × Nat × MFunc)}
    {gs : List Name} {ar : Name → Nat} {Bf : Name → List IVal → Nat} {Pre : Name → List IVal → Prop}
    {g : Name} {d : Decl .impure} {b : Code .impure} {tys : List RTy} {fn : MFunc}
    {ms ms' : ModState} {fuel : Nat}
    (hd : (RC.rcProg P true).decl? g = some (RC.rcDecl P d true)) (hb : d.value = .code b)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hnd : (declParams d).Nodup)
    (hC : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true)
    (hfv : ∀ z ∈ RC.live (RC.declCtx P d true) b, z ∈ declParams d)
    (hself : hasSelfTail d.name (altTail (RC.declCtx P d true) (declParams d) b) = false)
    (hc : Compiler.compileDecl (RC.rcProg P true) ms (RC.rcDecl P d true) N = .ok (fn, ms'))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr g))) = some (sym (mangle (nameStr g)), fuel, fn))
    (hn1 : sym (mangle (nameStr g)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr g)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr g)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr g)) ≠ sym "pg_alloc")
    (har : d.params.size = ar g)
    (hS : ∀ c : CallOracle, (∀ g' ∈ gs, CallSpecC R (RC.rcProg P true) c g' (ar g') (Bf g') (Pre g')) →
      ∀ (vs : List IVal), vs.length = d.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre g vs →
      ∀ k, SrcLJ R (RC.rcProg P true) c (RC.declCtx P d true) [] (paramEnv d tys k)
        (bindParams [] (declParams d) vs) (Bf g vs) b) :
    KnotDeclJ T R (RC.rcProg P true) N fns gs ar Bf Pre g := by
  have htl : tys.length = d.params.size := by
    simpa using mapM_rtyOf_length _ _ htys
  have e := rcDecl_eq (P := P) hb hC
  rw [e] at hd hc
  refine ⟨_, fn, altTail (RC.declCtx P d true) (declParams d) b, tys, ms, ms', fuel, hd, rfl, htys, hobj,
    hr, hself, hnd, hc, hf, hn1, hn2, hn3, hn4, har, ?_⟩
  intro c hspecs Tx vs hlen hfc hpre k
  exact rcDecl_fragJ (Tx := Tx) htl hobj hnd hC hfv (hS c hspecs vs hlen hfc hpre k)

/-! ## The specification of `pg_apply_1` in the knot -/

/-- **`ApplySpecC` of an oracle that fails at `pg_apply_1`** (partial correctness: a run that calls
    it fails). -/
theorem applySpecC_of_fail {R : RtCtx} {Pg : IProg} {Bf : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} (h : ∀ a m, ∃ op, call (sym "pg_apply_1") a m = .fail op) :
    ApplySpecC R Pg call Bf Pre :=
  ⟨fun _ _ c x _ _ _ _ m _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl (h _ m)⟩

/-- **`ApplySpecC` in a knot without `pg_apply_1`**: at every level, the knot over functions none
    of which has the symbol of `pg_apply_1` fails there, so the named hypothesis of the
    closure-application rule holds (for partial correctness; the open step is the knot with the
    emitted `pg_apply_1` among its functions). -/
theorem applySpecC_knot_none [OvfRt] {R : RtCtx} {Pg : IProg} {fi : Nat} {fns : List (ByteArray × Nat × MFunc)}
    {Bf : IVal → IVal → Nat} {Pre : IVal → IVal → Prop}
    (hfns : fns.find? (fun q => q.1 == sym "pg_apply_1") = none) :
    ∀ n, ApplySpecC R Pg (knotRC T fi fns n) Bf Pre := by
  intro n
  refine applySpecC_of_fail fun a m => ?_
  have hs1 : sym "pg_apply_1" ≠ sym "pg_inc" := sym_ne (by decide)
  have hs2 : sym "pg_apply_1" ≠ sym "pg_dec" := sym_ne (by decide)
  have hs3 : sym "pg_apply_1" ≠ sym "pg_free" := sym_ne (by decide)
  have hs4 : sym "pg_apply_1" ≠ sym "pg_alloc" := sym_ne (by decide)
  cases n with
  | zero => exact ⟨none, knotRC_zero_fn hs1 hs2 hs3 hs4 a m⟩
  | succ n =>
    refine ⟨none, ?_⟩
    show rcLim T fi [] _ (sym "pg_apply_1") a m = _
    rw [rcLim_other hs1 hs2 hs3 hs4]
    simp only [hfns]
    rw [ite_eq_right (sym_ne (by decide))]

end PureVeir.Proof
