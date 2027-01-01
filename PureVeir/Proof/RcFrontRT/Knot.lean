module

public import PureVeir.Proof.RcFrontRT.Join
public import PureVeir.Proof.RcRet.PrimRun
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Compiler.Mlir
import all Lean.Compiler.LCNF.Basic

/-!
# The builtins and a declaration beside the tokens, for runs that return

`primSpecC_of`: the text of `RcRet.primSpecC_of` for a heap with the token objects `K`. `callSpecCB_of_declJ`: the
specification of a declaration from its body, for an oracle that returns what the emitted function returns.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok

open PureVeir.Proof.RcBig (enterF)
open PureVeir.Proof.RcBig.RcMain (rvList_nums)
open PureVeir.Proof.RcMain (natPrimsC primRes_num primRes_all_num primRes_shape)
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcLink (TOK)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof

attribute [local instance] rankAny

variable [NumM] [LiveB] [LimB]

/-- **A builtin whose emitted function the oracle runs meets `PrimSpecC`**, beside the tokens. -/
theorem primSpecC_of {R : RtCtx} (hR : R.nat = cntRep) {T : MTy → TypeAttr} (hT : TOK T) {call : CallOracle}
    (hC : RtCnt cntRep call) {Pg : IProg} {f : Name}
    (hf : f ∈ natPrimsC) (hp : Pg.prim? f = impurePrims false f) {ps : List RTy} {rt : RTy}
    (hfn : ∀ fn, primLit f = some fn →
      Passes T (ps.map RTy.mty) rt.mty (runFuncCFG T call 0 fn) (call (sym (mangle (nameStr f)))))
    (hs : PrimSig Pg f ps rt) : PrimSpecC R Pg call f ps rt := by
  intro K U G Tk D m m₀ vs args w c hv hinv hch hcl hbd hrm har hrl href hcall
  obtain ⟨k, hcall⟩ := hcall
  have hres := callDecl_prim hs.1 hp hcall
  obtain ⟨fn, hl, hspec⟩ := builtinRun (R := R) T hf hs.2.2
  have hty := PureVeir.Proof.Word.argsTy_of_rv (primRes_all_num hf hres) hrl
  obtain ⟨ns, rfl⟩ := primRes_shape hf hres
  obtain ⟨hnum', hmv⟩ := rvList_nums hrl
  rw [hR] at hnum' hmv
  have hG : ∀ x : Nat, (x % 2 = 1 ∨ x ∈ Tk ++ G.flatMap CEnt.ws) → x % 2 = 1 ∨ x ∈ G.map CEnt.a :=
    fun x hx => hx.elim .inl (hcl x)
  have hrl' := hmv m fun p a hp h => hch.toCHeapX.natObj hv (hG _ (href p hp)) h
  have hrun := hspec call (hR ▸ hC) 0 c m _ _ w (hv.heapInv hinv) har.nla hrm hrl' (fun x hx hrt => by
    obtain ⟨a, ha⟩ := hnum' x hx
    exact (hch.toCHeapX.numArg hcl hv hbd (href x hx) ha).imp fun _ => hrt) hres
  have hconf : ∀ r, BuiltinPost R rt w args.toArray c m r →
      Res1 T rt.mty r.2 := by
    rintro r ⟨m', -, -, rv, h1, h2⟩
    refine ⟨rv, h1, ?_⟩
    obtain ⟨n, rfl⟩ := primRes_num hf hres
    cases rt with
    | obj => match rv, h2 with
      | .addr p, _ => exact tokP hT _
    | u wd => match rv, h2 with
      | .int bw (.val x), h2 => obtain ⟨rfl, -⟩ := h2; exact tokI hT _ _
  refine (hfn fn hl args.toArray m _ (confL_args hT _ args hty) hconf hrun).mono ?_
  rintro r ⟨m', hr1, ⟨hcm, hrm', hnf⟩, rv, hr2, hrv⟩
  have hroom : Room LimB.lim c r.1 := by rw [hr1]; exact hrm'.popFrame _
  have harena : Arena LimB.base r.1 := by rw [hr1]; exact har.call hnf
  have hchE : CHeap K U (enterF m) G Tk := hch.frame (F := []) (DFrame.depth [] m _).base (by simp) (by simp)
  have hvE : CountViewD (U.map CEnt.a) D m₀ (enterF m) := hv.depth _
  have hpop : ∀ {U' G' : List CEnt} {T' : List Nat}, CHeap K U' m' G' T' → CHeap K U' r.1 G' T' := fun h => by
    rw [hr1]; exact h.frame (F := []) (DFrame.popFrame [] m' _).base (by simp) (by simp)
  obtain ⟨n, rfl⟩ := primRes_num hf hres
  cases rt with
  | obj =>
    match rv, hrv with
    | .addr (.val x), hrv =>
      have hrv' : NatObj cntRep m' x.address.toNat n := by
        rw [← hR]; simpa only [Rv, RObj] using hrv
      obtain ⟨U', D', m₀', G', hv', hinv₀', hext, hch', hcl', htot, hGG, hn'⟩ :=
        hchE.rtResult hcl hvE hinv hcm hr2 hrv' fun y hy => by
          have hy' : .addr (.val y) ∈ args := by simpa using hy
          exact ⟨href y hy', hnum' y hy'⟩
      refine ⟨U', D', m₀'.popFrame m.depth, G', _, hr2, by rw [hr1]; exact hv'.popFrame _,
        heapInv_popFrame hinv₀' _, hext.trans (extends_popFrame _ _), ?_, hGG,
        ⟨x.address.toNat, x.address.toNat_lt, by simp, hpop hch', hcl', htot⟩, hroom, harena⟩
      simp only [Rv, RObj]
      rw [hR]
      exact hn'.mono (extends_popFrame _ _)
  | u wd =>
    match rv, hrv with
    | .int bw (.val z), hrv =>
      obtain ⟨hinv', hq | ⟨y, hy, -⟩ | ⟨y, e, hy, -⟩⟩ := hcm
      · obtain ⟨hq, -⟩ := hq
        obtain ⟨m₀', D', hv', hinv₀', hext⟩ :=
          hvE.grow hinv hinv' (hchE.toCHeapX.ulim (hvE.heapInv hinv)) hq.grow
        exact ⟨U, D', m₀'.popFrame m.depth, G, _, hr2, by rw [hr1]; exact hv'.popFrame _,
          heapInv_popFrame hinv₀' _, hext.trans (extends_popFrame _ _), hrv, fun _ h => h,
          ⟨hpop (hchE.quiet hq), hcl, rfl⟩, hroom, harena⟩
      · rw [hr2] at hy; simp at hy
      · rw [hr2] at hy; simp at hy

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **`CallSpecCB` from the declaration theorem**: a declaration compiled by `compileDecl` to `fn`, called through an
    oracle that returns what `fn` returns. -/
theorem callSpecCB_of_declJ (hT : TOK T) [NoArr] (ho : NumM.old = false)
    (hinc : RunsAt T call "pg_inc" incFnLit) (hdec : RunsAt T call "pg_dec" decM) (hfree : FreeOK call)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] [CntR R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd false = .ok (fn, ms'))
    (hfn : ∀ a m r, runFuncCFG T call 0 fn a m = .ok r → call (sym (mangle (nameStr f))) a m = .ok r)
    {Bf : List IVal → Bud} {Pre : List IVal → Prop} {fl : List Bool} {Y : List FVarId}
    (hfl : fl.length = fd.params.size) (hY : ∀ y ∈ Y, y ∈ declParams fd → y ∈ selF fl (declParams fd))
    (hF : ∀ (vs : List IVal), vs.length = fd.params.size → Pre vs → ∀ k,
      RCFragJ R Pg call Y [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] [] [] (Bf vs) body) :
    CallSpecCB R Pg call f fl Bf Pre := by
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hTp⟩ := id hT.ptr
  refine ⟨fun K U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hbor hch hcl hbud hpre => ?_⟩
  obtain ⟨r, hrun, w, ⟨kf, hev⟩, rv, hr2, U', p, hp, hplt, m₀', D', G', K', hv', hinv', ⟨hrw, hext, rfl⟩, hch', hcl',
      hb', -⟩ :=
    compileDecl_cntJ_correct hT8 hT32 hT16 hTp ho hinc hdec hfree hal hbody htys hobj hr hself hnd hc
      (hF vs (by omega) hpre) hY (by omega) (by omega) has hv hinv hgl hrel hbor hch hcl hbud 0
  have hrw' : RObj R m₀' w p := by
    subst hp
    have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
    have h0 : RObj R m₀' w (UInt64.ofNat p).toNat := hrw
    rwa [e] at h0
  refine ⟨r, hfn _ _ _ hrun, w, ⟨kf + 1, ?_⟩, hrw'.firstClass, p, by rw [hr2, hp], hplt, U', m₀', D', G', hv', hinv',
    hext, hrw', hch', hcl', hb'⟩
  have hsz : (fd.params.size == vs.length) = true := by simp; omega
  simp only [callDecl, hd, hbody, hsz, ite_true]
  exact hev

end PureVeir.Proof.RcRet.Tok
