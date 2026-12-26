module

public import PureVeir.Proof.RCBorrowFrag
public import PureVeir.Proof.RCKnot
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The knot with borrowed parameters

The owned-only knot (`PureVeir.Proof.RCKnot`: `callSpecC_knot`, `compileDecl_knot_correct`,
`callSpecC_knot_group`) for the callee specification with parameter flags `CallSpecCB` and the
fragment `RCFragB`: a (mutually) recursive declaration whose body is in `RCFragB` (owned
parameters owned, borrowed ones accessible) under its own specification satisfies `CallSpecCB` at
every level of the knot `knotRC`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr}

/-- **The knot for a recursive declaration under the counted heap**: a declaration `f` with code
    (object parameters, distinct, no self tail call), compiled by `compileDecl` to `fn`, listed in
    `fns` with its fuel, whose body is in `RCFragB` with budget `Bf vs` for every input `vs` with
    `Pre vs` and every
    oracle that satisfies `f`'s specification (so the derivation may call `f`), satisfies its
    specification `CallSpecC` at every level of the knot. -/
theorem callSpecCB_knot [OvfRt] {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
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
    {fl : List Bool} (hfl : fl.length = fd.params.size)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecCB R Pg c f fl Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragB R Pg c Tx { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) (selF fl (declParams fd)) (Bf vs)
        body) :
    ∀ n, CallSpecCB R Pg (knotRC T fi fns n) f fl Bf Pre := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [knotRC_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
  | succ n ih =>
    obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
    exact callSpecCB_of_decl (call := knotRC T fi fns n) hT8 hT hT16 hTp fi hi hde hfr hal hd hbody htys hobj
      hr hself hnd hc (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) hfl (hF _ ih)

/-- **A recursive declaration under the counted heap, at every level of the knot**: the function
    that `compileDecl` emits, run with level `n` of the knot (its recursive calls answered by level
    `n - 1`, the runtime functions by level `n` itself), on arguments each holding one reference,
    returns an address related to the λpure result holding one reference, with the counting
    invariant for the caller's references (as `compileDecl_cntB_correct`). -/
theorem compileDecl_knotB_correct [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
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
    {fl : List Bool} (hfl : fl.length = fd.params.size)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecCB R Pg c f fl Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragB R Pg c Tx { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) (selF fl (declParams fd)) (Bf vs)
        body)
    (n : Nat) {U : List CEnt} {Tx : List Nat} {vs : List IVal}
    {as : List Nat} (hlen : vs.length = fd.params.size) (hlenA : as.length = fd.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hbor : ∀ a ∈ selF fl as, a % 2 = 1 ∨ a ∈ Tx)
    (hch : CHeap U m G (selT fl as ++ Tx)) (hcl : CClosed G (selT fl as ++ Tx))
    {Bk : Nat} (hb : total G (selT fl as ++ Tx) + (Bf vs + Bk) < 2 ^ 32) (hpre : Pre vs) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi fns n) f' fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams fd) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 := by
  obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
  exact compileDecl_cntB_correct (call := knotRC T fi fns n) hT8 hT hT16 hTp fi hi hde hfr hal hbody htys
    hobj hr hself hnd hc
    (hF _ (callSpecCB_knot hT8 hT hT16 hTp fi hd hbody htys hobj hr hself hnd hc fns hf hn1 hn2 hn3 hn4 hfl hF n)
      Tx vs hlen (firstClass_of_rel (by omega) hrel) hpre) hlen hlenA has hv hinv hgl hrel hbor hch hcl hb f'

/-- A declaration of a group `gs` of (mutually) recursive declarations for the knot: compiled by
    `compileDecl` to a function listed in `fns`, its symbol not a runtime symbol, its parameter flags `fls g`,
    and its body in `RCFragB` with budget `Bf g vs` for every input `vs` with `Pre g vs` and every
    oracle that satisfies the
    specifications of the whole group. -/
def KnotDeclB (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (N : Bool)
    (fns : List (ByteArray × Nat × MFunc)) (gs : List Name) (fls : Name → List Bool)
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
    (fls g).length = fd.params.size ∧
    ∀ c : CallOracle, (∀ g' ∈ gs, CallSpecCB R Pg c g' (fls g') (Bf g') (Pre g')) →
      ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
        (∀ v ∈ vs, IVal.FirstClass v) → Pre g vs → ∀ k,
        RCFragB R Pg c Tx { vars := foldVars (fd.params.toList.zip
          (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
          (bindParams [] (declParams fd) vs) (selT (fls g) (declParams fd))
          (selF (fls g) (declParams fd)) (Bf g vs) body

/-- **The knot for a group of mutually recursive declarations under the counted heap**: every
    declaration of the group satisfies its specification at every level of the knot. -/
theorem callSpecCB_knot_group [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs : List Name)
    (fls : Name → List Bool) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop)
    (hK : ∀ g ∈ gs, KnotDeclB T R Pg N fns gs fls Bf Pre g) :
    ∀ n, ∀ g ∈ gs, CallSpecCB R Pg (knotRC T fi fns n) g (fls g) (Bf g) (Pre g) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    obtain ⟨fd, fn, body, tys, ms, ms', fuel, -, -, -, -, -, -, -, -, -, hn1, hn2, hn3, hn4, -, -⟩ :=
      hK g hg
    exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [knotRC_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
  | succ n ih =>
    intro g hg
    obtain ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
      hn3, hn4, har, hF⟩ := hK g hg
    obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
    exact callSpecCB_of_decl (call := knotRC T fi fns n) hT8 hT hT16 hTp fi hi hde hfr hal hd hbody htys hobj
      hr hself hnd hc (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) har (hF _ ih)


/-! ## The owned-only knot hypotheses are the borrowed knot's with all flags `true` -/

theorem declParams_length (fd : Decl .impure) : (declParams fd).length = fd.params.size := by
  simp [declParams]

/-- **The owned-only knot hypothesis gives the borrowed one with all parameters owned**: a body in
    `RCFragL` with all parameters owned under `CallSpecC` is in `RCFragB` with the flags all `true`
    under `CallSpecCB`. -/
theorem knotHF_toB {R : RtCtx} {Pg : IProg} {f : Name} {fd : Decl .impure} {body : Code .impure}
    {tys : List RTy} {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecC R Pg c f fd.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragL R Pg c Tx { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body) :
    ∀ c : CallOracle, CallSpecCB R Pg c f (List.replicate fd.params.size true) Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragB R Pg c Tx { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT (List.replicate fd.params.size true) (declParams fd))
        (selF (List.replicate fd.params.size true) (declParams fd)) (Bf vs) body := by
  intro c hc Tx vs hl hfc hpre k
  rw [selT_replicate' (declParams_length fd), selF_replicate]
  exact (hF c hc.toC Tx vs hl hfc hpre k).toB

/-- **The owned-only group hypothesis gives the borrowed one with all parameters owned.** -/
theorem KnotDecl.toB {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {N : Bool}
    {fns : List (ByteArray × Nat × MFunc)} {gs : List Name} {ar : Name → Nat}
    {Bf : Name → List IVal → Nat} {Pre : Name → List IVal → Prop} {g : Name}
    (h : KnotDecl T R Pg N fns gs ar Bf Pre g) :
    KnotDeclB T R Pg N fns gs (fun g => List.replicate (ar g) true) Bf Pre g := by
  obtain ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
    hn3, hn4, har, hF⟩ := h
  refine ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
    hn3, hn4, by simp [har], fun c hc Tx vs hl hfc hpre k => ?_⟩
  have e : List.replicate (ar g) true = List.replicate fd.params.size true := by rw [har]
  show RCFragB R Pg c Tx _ _ (selT (List.replicate (ar g) true) (declParams fd))
    (selF (List.replicate (ar g) true) (declParams fd)) _ body
  rw [e, selT_replicate' (declParams_length fd), selF_replicate]
  exact (hF c (fun g' hg' => (hc g' hg').toC) Tx vs hl hfc hpre k).toB

end PureVeir.Proof
