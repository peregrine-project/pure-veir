module

public import PureVeir.Proof.RcFrontRT.ApplyBase
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# `pg_apply_1` returns on a saturating application

`applySpecT_full`: a call of `pg_apply_1` on a closure `pap f us` and the last argument returns, if the code of `f` returns.
One budget pays for the stack array of the arguments (`cell (8 * (us.length + 1))` bytes), for one reference to each captured
argument (used if the closure is shared), and for the run of `f`.

The runs of the blocks are those of `RCApplyLit.lean` and `RCApplyCnt.lean`, at a fuel that suffices.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcNumR (KeepF FKept)

attribute [local instance] rankAny

variable {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB]

/-- The state when the argument array is in place: the closure `g` is still held, the array `oA` at `Ap` has its captured
    words and the argument `x`. -/
structure ApSt (R : RtCtx) (f : Name) (K U G : List CEnt) (g : CEnt) (x : Nat) (Tx : List Nat) (us : List IVal)
    (vx : IVal) (M : MemoryState) (lim base d : Nat) (B : Bud) (Ap : Pointer) (fp iA : Nat) (m₀ m : MemoryState) :
    Prop where
  view : ∃ D, CountViewD (U.map CEnt.a) D m₀ m
  inv : HeapInv m₀
  glob : GlobalsOK m₀
  keep : Keep G Tx M G m₀
  mem : g ∈ G
  len : g.ws.length = us.length
  tag : BytesVal m (g.a + 7) 1 245
  rel : ∀ j (h1 : j < (us ++ [vx]).length) (h2 : j < (g.ws ++ [x]).length), RObj R m₀ (us ++ [vx])[j] (g.ws ++ [x])[j]
  lt : ∀ a ∈ g.ws ++ [x], a < 2 ^ 64
  heap : CHeap K U m G (g.a :: x :: Tx)
  clos : CClosed G (g.a :: x :: Tx)
  fits : @Fits ⟨lim, d + 1⟩ G (g.a :: x :: Tx) (⟨us.length, 0⟩ + B) m
  arena : ArenaT base m
  dep : m.depth = d + 1
  obj : m.objects[iA]? = some { base := Ap.address, size := 8 * (us.length + 1), frame := some (d + 1) }
  top : Ap.address.toNat + 8 * (us.length + 1) < 2 ^ 64
  above : ∀ e ∈ U, e.a + 4 ≤ Ap.address.toNat
  bytes : ∀ i (hi : i < (g.ws ++ [x]).length), ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) =
    ⟨UInt8.ofNat ((g.ws ++ [x])[i] / 2 ^ (8 * j)), 0⟩
  code : m₀.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f)

/-- The post-condition of the run of `pg_apply_1` up to its return to the depth `d`. -/
def ApPost (L : LimB) (R : RtCtx) (Pg : IProg) (f : Name) (us : List IVal) (vx : IVal) (K G : List CEnt) (Tx : List Nat)
    (M : MemoryState) (k : Bud) (d : Nat) (a : RuntimeValue × MemoryState) : Prop :=
  ∃ w, (∃ n, applyVal Pg n (.pap f us) [vx] = .ok w) ∧ IVal.FirstClass w ∧
    @RetOK _ _ L R K G Tx M k w (a.2.popFrame d, #[a.1])

section
variable {lim base : Nat} {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Bud} {Pre : List IVal → Prop}
  {Sy : List ByteArray}

/-- **The block `call` and the return**: the closure is released, the references of the arguments are in the array. -/
theorem apCall_tail (hspec : ∀ b, CloSpecT ⟨lim, b⟩ R Pg call f (n + 1) Bf Pre Sy) (hkeep : KeepF call)
    (hPar : Pg.arity? f = some (n + 1))
    {K U G G₀ : List CEnt} {Tx ws : List Nat} {x : Nat} {us : List IVal} {vx : IVal} {k : Bud}
    {m₀ m₀' m3 : MemoryState} {D : List Nat} {fp : Nat} {Ap : Pointer} {regs : Regs} (fu : Nat) {d : Nat}
    (hlw : ws.length = n) (hlu : us.length = n)
    (hv : CountViewD (U.map CEnt.a) D m₀' m3) (hinv : HeapInv m₀') (hgl : GlobalsOK m₀') (hext : Keep G₀ Tx m₀ G m₀')
    (hrel : ∀ j (h1 : j < (us ++ [vx]).length) (h2 : j < (ws ++ [x]).length), RObj R m₀' (us ++ [vx])[j] (ws ++ [x])[j])
    (has : ∀ a ∈ ws ++ [x], a < 2 ^ 64)
    (hch : CHeap K U m3 G (ws ++ x :: Tx)) (hcl : CClosed G (ws ++ x :: Tx))
    (hfit : @Fits ⟨lim, d + 1⟩ G (ws ++ x :: Tx) (Bf (us ++ [vx]) + k) m3) (hpre : Pre (us ++ [vx]))
    (har : ArenaT base m3) (hd : m3.depth = d + 1)
    (hlive : LiveHolds m3 Ap.address.toNat (8 * (n + 1)))
    (hbytes : ∀ i (hi : i < (ws ++ [x]).length), ∀ j < 8,
      m3.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) = ⟨UInt8.ofNat ((ws ++ [x])[i] / 2 ^ (8 * j)), 0⟩)
    (hglob : m₀'.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f)) (hsy : SymIn Sy m₀)
    (h44 : regs "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩))) (h41 : regs "a41" = some (.addr (.val Ap))) :
    OkOrFail (PureVeir.Proof.runFrom T call applyRCLit.blocks (fu + 1) apCall.ops.toList apCall.term regs m3)
      (ApPost ⟨lim, base⟩ R Pg f us vx K G₀ Tx m₀ k d) := by
  have hga : m3.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f) := by rw [hv.globalAt hinv.1]; exact hglob
  obtain ⟨⟨m4, rs⟩, hr, w, hcd, hfc, p, hr2, hplt, U', m₀'', D', G', hv', hinv', hext', hrw, hch'', hcl'', hb'⟩ :=
    (hspec (d + 1)).spec K U G Ap (ws ++ [x]) Tx (us ++ [vx]) k m3 m₀' D hv hinv hgl (hsy.congr hext.globals) (by simp [hlw, hlu]) (by simp [hlw])
      hlive hbytes hrel has (by simpa using hch) (by simpa using hcl) (by simpa using hfit) hpre
  simp only at hr2 hv' hch'' hb'
  subst hr2
  have hk := hkeep _ _ _ _ hr har.here.nla
  have hP := DFrame.popFrame [] m4 d
  have hrf := @Fits.refs ⟨lim, d + 1⟩ _ _ _ _ hb'
  have hrm := @Fits.room ⟨lim, d + 1⟩ _ _ _ _ hb'
  refine ⟨_, apCall_run fu regs m3 m4 h44 h41 hga hr, w, ?_, hfc, p, rfl, hplt, U', m₀''.popFrame d, D', G',
    hv'.popFrame _, heapInv_popFrame hinv' _,
    hext.trans (hext'.ext hv' (fun e he => ⟨_, hch''.obj e he⟩) (extends_popFrame _ _)) fun _ h => h,
    RObj_mono_ext (extends_popFrame _ _) w p hrw, hch''.frame hP.base (by simp) (by simp), hcl'',
    @Fits.mk ⟨lim, base⟩ _ _ _ _ hrf (hP.room hrm) (har.ret hk hd)⟩
  obtain ⟨n', hn⟩ := hcd
  cases n' with
  | zero => rw [callDecl_zero] at hn; cases hn
  | succ n' =>
    refine ⟨n' + 2, ?_⟩
    rw [applyVal_pap_exact (P := Pg) (n := n') f us [vx] (n + 1) (by simp) hPar (by simp [hlu])]
    exact hn

variable {K U G : List CEnt} {g : CEnt} {x : Nat} {Tx : List Nat} {us : List IVal} {vx : IVal} {M : MemoryState}
  {d : Nat} {k : Bud} {Ap : Pointer} {fp iA : Nat} {m₀ m : MemoryState} {regs : Regs}

/-- **A unique closure**: `pg_free`; the captured references move into the array. -/
theorem apUnique (hspec : ∀ b, CloSpecT ⟨lim, b⟩ R Pg call f (n + 1) Bf Pre Sy) (hsy : SymIn Sy M) (hkeep : KeepF call)
    (hPar : Pg.arity? f = some (n + 1)) (hfree : FreeOK call) (hlu : us.length = n) (hpre : Pre (us ++ [vx]))
    (S : ApSt R f K U G g x Tx us vx M lim base d (Bf (us ++ [vx]) + k) Ap fp iA m₀ m)
    (h1 : refs G (g.a :: x :: Tx) g.a = 1) (fu : Nat)
    (h0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)))
    (h44 : regs "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩))) (h41 : regs "a41" = some (.addr (.val Ap))) :
    OkOrFail (PureVeir.Proof.runFrom T call applyRCLit.blocks (fu + 2) apFu.ops.toList apFu.term regs m)
      (ApPost ⟨lim, base⟩ R Pg f us vx K G Tx M k d) := by
  obtain ⟨⟨D, hv⟩, hinv, hgl, hk, hg, hlen, htag, hrel, hlt, hch, hcl, hfit, har, hd, hobj, htop, habv, hby, hcode⟩ := S
  have hcc := (hch.obj g hg).cClo_of_tag htag
  have hgU := hch.sub g hg
  have hgi : g.i ≠ iA := by
    obtain ⟨o, ho, -, hf, -⟩ := hcc.obj
    rintro rfl
    rw [ho] at hobj; cases hobj; cases hf
  have hpf := pgFree_at hcc.obj (by have := hcc.size; omega) hcc.uniq
  have hfr := hpf
  rw [← hfree.1] at hfr
  rw [show fu + 2 = (fu + 1) + 1 from rfl, apFu_run (fu + 1) regs m _ h0 hfr]
  have hK := DFrame.kill_at (m := m) g
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
  obtain ⟨hchd, hT0, hwsd, hne⟩ := hch.detach h1 (cClo_arrI hcc)
  obtain ⟨i3, hv3⟩ := hv.free hpf
  have hcl3 : CClosed (s ++ t) (g.ws ++ x :: Tx) := hcl.detach hT0 hwsd
  refine apCall_tail hspec hkeep hPar fu (by rw [hlen, hlu]) hlu hv3 hinv hgl
    (hk.sub (by intro a h; simp [h]) (by intro e he; rcases List.mem_append.mp he with h | h <;> simp [h]) hch.nodup
      (fun e he => (hch.obj e he).even) hcl3) hrel hlt (hchd.kill hgU hne) hcl3 ?_ hpre (har.frame hK.base rfl) hd ?_ hby hcode hsy
    (by simp [Regs.set, h44]) (by simp [Regs.set, h41])
  · letI : LimB := ⟨lim, d + 1⟩
    refine hfit.of hK (Nat.le_of_eq hd.symm) ?_ (by bomega)
    have hwl := wlen_of_none (cClo_arrI hcc)
    simp only [total, List.length_cons, List.length_append, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      Bud.add_r]
    omega
  · refine ⟨_, Array.mem_of_getElem? (i := iA) (by
      simp only [Array.getElem?_modify, hgi, ite_false]; exact hobj), rfl, Nat.le_refl _, by simp [hlu], by simp; omega⟩

/-- **The loop over the captured words of a shared closure**: `pg_inc` on the words `j …`, each paid by one reference. -/
theorem apLoop {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (hinc : RunsAt T call "pg_inc" incFnLit)
    (hg : g ∈ G) {Tk0 : List Nat} {B : Bud} {oA : MemoryObject} (hfA : oA.frame = some (d + 1))
    (hnf : g.ws.length < 65536) (hAbove : ∀ e ∈ U, e.a + 4 ≤ oA.base.toNat) :
    ∀ (j i : Nat) (regs : Regs) (Mk : MemoryState) (f : Nat), i + j = g.ws.length →
      (∃ D, CountViewD (U.map CEnt.a) D m₀ Mk) →
      CHeap K U Mk G ((g.ws.take i).reverse ++ Tk0) → CClosed G ((g.ws.take i).reverse ++ Tk0) →
      @Fits ⟨lim, d + 1⟩ G ((g.ws.take i).reverse ++ Tk0) (⟨j, 0⟩ + B) Mk → ArenaT base Mk →
      BytesVal Mk (g.a + 7) 1 245 → Mk.objects[iA]? = some oA → Mk.depth = d + 1 →
      regs "k47" = some (.int 64 (.val (BitVec.ofNat 64 i))) →
      regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 g.ws.length))) →
      (0 < j → regs "a16" = some (.addr (.val (ptrAt (g.a + 24))))) →
      ∃ regs' Mn, PureVeir.Proof.runFrom T call applyRCLit.blocks (f + 2 * j + 1) apFl.ops.toList apFl.term regs Mk =
          PureVeir.Proof.runFrom T call applyRCLit.blocks f apFdone.ops.toList apFdone.term regs' Mn ∧
        regs' "x0" = regs "x0" ∧ regs' "a41" = regs "a41" ∧ regs' "v44" = regs "v44" ∧
        (∃ D, CountViewD (U.map CEnt.a) D m₀ Mn) ∧ CHeap K U Mn G (g.ws.reverse ++ Tk0) ∧
        CClosed G (g.ws.reverse ++ Tk0) ∧ @Fits ⟨lim, d + 1⟩ G (g.ws.reverse ++ Tk0) B Mn ∧ ArenaT base Mn ∧
        BytesVal Mn (g.a + 7) 1 245 ∧ Mn.objects[iA]? = some oA ∧ Mn.depth = d + 1 ∧
        (∀ b, b < 2 ^ 64 → oA.base.toNat ≤ b → Mn.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b))
  | 0, i, regs, Mk, f, hij, hv, hch, hcl, hb, har, htag, hoA, hd, hk, h7, h16 => by
    obtain rfl : i = g.ws.length := by omega
    rw [List.take_of_length_le (Nat.le_refl _)] at hch hcl hb
    obtain ⟨regs', e0, e41, e44, hrun⟩ := apFl_exit (T := T) (call := call) f regs Mk hnf hk h7
    letI : LimB := ⟨lim, d + 1⟩
    exact ⟨regs', Mk, by rw [Nat.mul_zero, Nat.add_zero]; exact hrun, e0, e41, e44, hv, hch, hcl,
      hb.budget (by bomega), har, htag, hoA, hd, fun _ _ _ => rfl⟩
  | j + 1, i, regs, Mk, f, hij, ⟨D, hv⟩, hch, hcl, hb, har, htag, hoA, hd, hk, h7, h16 => by
    letI : LimB := ⟨lim, d + 1⟩
    have hkl : i < g.ws.length := by omega
    have hgU := hch.sub g hg
    have hcc := (hch.obj g hg).cClo_of_tag htag
    have hgs := hcc.size
    have hglt := hcc.lt
    have hfld := hcc.fields i hkl
    have hw : PtrAt Mk (g.a + 24 + 8 * i) g.ws[i] :=
      hcc.obj.scalarAt (b := g.a + 24 + 8 * i) (k := 8) (by omega) (by omega)
        (by unfold cloObjOff at hfld; rwa [show g.a + (24 + 8 * i) = g.a + 24 + 8 * i by omega] at hfld)
    have hwlt : g.ws[i] < 2 ^ 64 := by have := hfld.1; simpa using this
    have hmem : g.ws[i] ∈ ((g.ws.take i).reverse ++ Tk0) ++ G.flatMap CEnt.ws :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hkl⟩)
    obtain ⟨Mk', hrun, hch', hfr, hd', hobj', hby'⟩ := incCall_frames hT hinc hch hcl (.inr hmem)
      (by have := hb.refs; simp only [Bud.add_r] at this; omega) hwlt
    obtain ⟨D', hv'⟩ := hfr.base.view hv hch.sub
    have hpG : g.ws[i] % 2 = 1 ∨ g.ws[i] ∈ G.map CEnt.a := hcl _ hmem
    -- bytes away from the count words are kept
    have hkeep : ∀ b, b < 2 ^ 64 → (∀ e ∈ U, b < e.a ∨ e.a + 4 ≤ b) →
        Mk'.byte (UInt64.ofNat b) = Mk.byte (UInt64.ofNat b) := by
      intro b hb64 hbU
      apply hby' b hb64
      rcases hpG with hodd | hmem
      · exact .inl hodd
      · obtain ⟨e, he, hea⟩ := List.mem_map.mp hmem
        rw [← hea]; exact .inr (hbU e (hch.sub e he))
    have hgav : ∀ b, g.a + 6 ≤ b → b < g.a + g.s → ∀ e ∈ U, b < e.a ∨ e.a + 4 ≤ b := by
      intro b h1 h2 e he
      have := hch.udisj.rcAvoid hgU (b := b) (k := 1) h1 (by omega) e.a (List.mem_map.mpr ⟨e, he, rfl⟩)
      omega
    have htag' : BytesVal Mk' (g.a + 7) 1 245 :=
      htag.congr fun i hi => hkeep _ (by omega) (hgav _ (by omega) (by simp at hi; omega))
    have hoA' : Mk'.objects[iA]? = some oA := by
      rw [hobj', Array.getElem?_map, hoA, hd]; simp [hfA]
    obtain ⟨regs1, f0, f41, f44, f7, f16, fk, hstep⟩ :=
      apFl_step (T := T) hTp (f + 2 * j + 1) regs Mk Mk' (c := g.a) (by omega) hkl hnf hk h7 (h16 (Nat.succ_pos j)) hw hrun
    have hcl1 := hcl.cons hpG
    have hb1 : Fits G (g.ws[i] :: ((g.ws.take i).reverse ++ Tk0)) (⟨j, 0⟩ + B) Mk' :=
      hb.of hfr (by rw [hd', hd]; exact Nat.le_refl _) (by simp only [total, List.length_cons, Bud.add_r]; omega) (Nat.le_refl _)
    rw [← List.cons_append, ← take_succ_reverse hkl] at hch' hcl1 hb1
    obtain ⟨regs', Mn, hrun', e0, e41, e44, hvn, hchn, hcln, hbn, harn, htagn, hoAn, hdn, hbyn⟩ :=
      apLoop hT hTp hinc hg hfA hnf hAbove j (i + 1) regs1 Mk' f (by omega) ⟨D', hv'⟩ hch' hcl1 hb1
        (har.frame hfr.base hd') htag' hoA' (by rw [hd', hd]) fk (by rw [f7]; exact h7) (fun _ => by rw [f16]; exact h16 (Nat.succ_pos j))
    refine ⟨regs', Mn, ?_, by rw [e0, f0], by rw [e41, f41], by rw [e44, f44], hvn, hchn, hcln, hbn, harn, htagn, hoAn,
      hdn, fun b hb64 hbA => ?_⟩
    · rw [show f + 2 * (j + 1) + 1 = (f + 2 * j + 1) + 2 by omega, hstep]; exact hrun'
    · rw [hbyn b hb64 hbA, hkeep b hb64 fun e he => .inr (by have := hAbove e he; omega)]

/-- **A shared closure**: `pg_inc` on each captured word, then `pg_dec` of the closure. -/
theorem apShared (hspec : ∀ b, CloSpecT ⟨lim, b⟩ R Pg call f (n + 1) Bf Pre Sy) (hsy : SymIn Sy M) (hkeep : KeepF call)
    (hPar : Pg.arity? f = some (n + 1)) [NoArr] (ho : NumM.old = false) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (hinc : RunsAt T call "pg_inc" incFnLit)
    (hdec : RunsAt T call "pg_dec" decM) (hfree : FreeOK call) (hlu : us.length = n) (hn : n < 65536)
    (hpre : Pre (us ++ [vx])) (S : ApSt R f K U G g x Tx us vx M lim base d (Bf (us ++ [vx]) + k) Ap fp iA m₀ m)
    (h1 : refs G (g.a :: x :: Tx) g.a ≠ 1) (fu : Nat)
    (h0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)))
    (h44 : regs "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩))) (h41 : regs "a41" = some (.addr (.val Ap)))
    (h7 : regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 n))))
    (h16 : 0 < n → regs "a16" = some (.addr (.val (ptrAt (g.a + 24))))) :
    OkOrFail (PureVeir.Proof.runFrom T call applyRCLit.blocks (fu + 2 + 2 * n + 2) apFs.ops.toList apFs.term regs m)
      (ApPost ⟨lim, base⟩ R Pg f us vx K G Tx M k d) := by
  obtain ⟨hv, hinv, hgl, hk, hg, hlen, htag, hrel, hlt, hch, hcl, hfit, har, hd, hobj, htop, habv, hby, hcode⟩ := S
  letI : LimB := ⟨lim, d + 1⟩
  have hwn : g.ws.length = n := by rw [hlen, hlu]
  have hN := refs_cons_self G (x :: Tx) g.a
  obtain ⟨k', hk'⟩ : ∃ k', refs G (g.a :: x :: Tx) g.a = k' + 2 := ⟨refs G (g.a :: x :: Tx) g.a - 2, by omega⟩
  obtain ⟨r3, g0, g41, g44, g7, g16, gk, hrun3⟩ := apFs_enter (T := T) (call := call) (fu + 2 + 2 * n + 1) regs m
  rw [hrun3]
  obtain ⟨r4, Mn, hrun4, h0', h41', h44', ⟨Dn, hvn⟩, hchn, hcln, hbn, harn, htagn, hoAn, hdn, hbyn⟩ :=
    apLoop (B := Bf (us ++ [vx]) + k) (base := base) hT hTp hinc hg rfl (by omega) habv n 0 r3 m (fu + 2) (by omega) hv
      (by simpa using hch) (by simpa using hcl) (by simpa [hlu] using hfit) har htag hobj hd gk
      (by rw [g7, h7, hwn]) (fun h => by rw [g16, h16 h])
  rw [hrun4]
  have hcc := (hchn.obj g hg).cClo_of_tag htagn
  have hgs := hcc.size
  have hglt := hcc.lt
  have hcn : refs G (g.ws.reverse ++ g.a :: x :: Tx) g.a = refs G (g.a :: x :: Tx) g.a + g.ws.reverse.count g.a := by
    simp only [refs, List.count_append]; omega
  have hcntn : ScalarAt Mn g.a 4 ((k' + g.ws.reverse.count g.a) + 2) := by
    have hcA := hchn.obj g hg
    have := hcA.obj.scalarAt (by omega) (by have := hcA.size; omega) (hcA.count (.inr (cClo_arrI hcc)))
    rw [hcn, hk'] at this
    rwa [show k' + 2 + g.ws.reverse.count g.a = (k' + g.ws.reverse.count g.a) + 2 by omega] at this
  obtain ⟨m3, hcall3, hobjs3, hbytes3⟩ := decCall_frames ho hT8 hT hT16 hTp hdec (by omega) hcc.even hcc.ne0 hcntn
  rw [show fu + 2 = (fu + 1) + 1 by omega, apFdone_run (fu + 1) r4 Mn m3 (by rw [h0', g0, h0]) hcall3]
  have hpermA : (g.ws.reverse ++ g.a :: x :: Tx).Perm (g.a :: (g.ws.reverse ++ x :: Tx)) := List.perm_middle
  have hpermB : (g.ws.reverse ++ x :: Tx).Perm (g.ws ++ x :: Tx) := (List.reverse_perm g.ws).append_right _
  obtain ⟨r, hr, -, hdr, G', hsub, hch3, hfr3⟩ :=
    decCall_spec ho hT8 hT hT16 hTp hdec hfree (hchn.perm hpermA) (by omega : g.a < 2 ^ 64)
  rw [hcall3] at hr
  cases hr
  simp only at hdr hch3 hfr3
  have hclA := hcln.perm hpermA
  have hcl3 := CClosed.after hclA hsub hch3 hchn.sub
  obtain ⟨D3, hv3⟩ := hfr3.base.view hvn hchn.sub
  have hsubOK : SubOK (g.ws.reverse ++ x :: Tx) G G' := ⟨fun e he => hsub.subset he, hchn.nodup,
    fun e he => (hchn.obj e he).even, hcl3⟩
  have htot := total_sublist hsub (g.ws.reverse ++ x :: Tx)
  refine apCall_tail (Ap := Ap) hspec hkeep hPar fu hwn hlu hv3 hinv hgl
    (hk.subOK (by intro a h; simp [h]) hsubOK) hrel hlt (hch3.perm hpermB) (hcl3.perm hpermB) ?_ hpre
    (harn.frame hfr3.base hdr) (hdr.trans hdn) ?_ (fun i hi j hj => ?_) hcode hsy
    (by simp [Regs.set, h44', g44, h44]) (by simp [Regs.set, h41', g41, h41])
  · refine hbn.of hfr3 (by rw [hdr, hdn]; exact Nat.le_refl _) ?_ (Nat.le_refl _)
    simp only [total, List.length_append, List.length_cons, List.length_reverse] at htot ⊢
    omega
  · exact ⟨{ base := Ap.address, size := 8 * (us.length + 1), frame := some (d + 1) },
      Array.mem_of_getElem? (i := iA) (by rw [hobjs3, Array.getElem?_map, hoAn]; simp [hdn]), rfl, Nat.le_refl _,
      by simp [hlu], by simp; omega⟩
  · have hil : i < n + 1 := by simp [hwn] at hi; omega
    have := habv g (hch.sub g hg)
    rw [hbytes3 _ (by omega) (.inr (by omega)), hbyn _ (by omega) (by show Ap.address.toNat ≤ _; omega)]
    exact hby i hi j hj

/-! ## The array -/

omit [NumM] [LiveB] in
theorem copyLoop_heapLimit (dst src : Pointer) : ∀ (l : List Nat) {m m' : MemoryState},
    copyLoop dst src l m = .ok m' → m'.heapLimit = m.heapLimit
  | [], m, m', h => by simp only [copyLoop] at h; cases h; rfl
  | i :: is, m, m', h => by
    simp only [copyLoop] at h
    obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m1, hs, h⟩ := Interp.bind_eq_ok h
    rw [copyLoop_heapLimit dst src is h, (MemoryState.llvmStore_objects hs).2.2.1]

variable {rc : Nat} {B : Bud} {D : List Nat}

/-- The state `ApSt` from the memory `m2` with the array. -/
theorem apState {m1 m2 m₀2 : MemoryState} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hg : g ∈ G) (hws : g.ws.length = us.length)
    (hcc : CClo m g rc) (hrus : ∀ k (h1 : k < us.length) (h2 : k < g.ws.length), RObj R m₀ us[k] g.ws[k])
    (hglob : m₀.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f)) (hrx : RObj R m₀ vx x) (hx : x < 2 ^ 64)
    (hch : CHeap K U m G (g.a :: x :: Tx)) (hcl : CClosed G (g.a :: x :: Tx))
    (hfit : @Fits ⟨lim, base⟩ G (g.a :: x :: Tx) (⟨us.length, cell (8 * (us.length + 1))⟩ + B) m)
    (hsz : 8 * (us.length + 1) < 2 ^ 64)
    (hal : ({ m with depth := m.depth + 1 } : MemoryState).alloc (UInt64.ofNat (8 * (us.length + 1))) (some (m.depth + 1)) =
      .ok (m1, Ap)) (hroom : Room lim B.b m1) (ho2 : m2.objects = m1.objects) (hl2 : m2.heapLimit = m1.heapLimit)
    (hd2 : m2.depth = m.depth + 1) (hv2 : ∃ D, CountViewD (U.map CEnt.a) D m₀2 m2) (hinv2 : HeapInv m₀2)
    (hext2 : Extends m₀ m₀2) (hgl2 : GlobalsOK m₀2) (hfr : FreshAbove m m2 Ap.address.toNat)
    (hb1 : ∀ k (hk : k < g.ws.length), ∀ j < 8, m2.byte (UInt64.ofNat (Ap.address.toNat + 8 * k + j)) =
      ⟨UInt8.ofNat (g.ws[k] / 2 ^ (8 * j)), 0⟩)
    (hb2 : ∀ j < 8, m2.byte (UInt64.ofNat (Ap.address.toNat + 8 * us.length + j)) = ⟨UInt8.ofNat (x / 2 ^ (8 * j)), 0⟩) :
    ApSt R f K U G g x Tx us vx m₀ lim base m.depth B Ap fp m.objects.size m₀2 m2 := by
  obtain ⟨hm1, hlt, hpast, -, -⟩ := alloc_ok hal
  rw [UInt64.toNat_ofNat_of_lt' hsz] at hlt hm1
  have ho : m2.objects = m.objects.push { base := Ap.address, size := 8 * (us.length + 1), frame := some (m.depth + 1) } := by
    rw [ho2, hm1]
  have har : ArenaT base m2 := (ArenaT.enter (@Fits.arena ⟨lim, base⟩ _ _ _ _ hfit)).push hd2 ho rfl
  have hgs := hcc.size
  have hch2 : CHeap K U m2 G (g.a :: x :: Tx) := hch.fresh hfr fun j o hj hs => by
    rw [ho, Array.getElem?_push] at hj
    split at hj
    · cases hj; simp
    · exact absurd (Array.getElem?_eq_some_iff.mp hj).1 (Nat.not_lt.mpr hs)
  refine {
    view := hv2, inv := hinv2, glob := hgl2, mem := hg, len := hws, heap := hch2, clos := hcl, arena := har, dep := hd2,
    keep := (Keep.refl G Tx m₀).ext hv (fun e he => ⟨_, hch.obj e he⟩) hext2,
    tag := hfr.byteVal hcc.tag ?_, code := hext2.globalAt _ _ hglob, top := by omega,
    obj := by rw [ho]; simp,
    rel := fun j h1 h2 => ?_, lt := fun a ha => ?_, above := fun e he => ?_, bytes := fun i hi j hj => ?_,
    fits := @Fits.mk ⟨lim, m.depth + 1⟩ _ _ _ _ (by have := @Fits.refs ⟨lim, base⟩ _ _ _ _ hfit; exact this) ((hroom.congr ho2 hl2).sub ?_)
      (by have := har.here; rwa [hd2] at this) }
  · obtain ⟨og, hog, -, -, hogb, hogs, -⟩ := hcc.obj
    have := hpast og (Array.mem_of_getElem? hog); omega
  · rw [getElem_append_single h1, getElem_append_single h2]
    by_cases hj : j < us.length
    · simp only [hj, show j < g.ws.length by omega, ↓reduceDIte]
      exact RObj_mono_ext hext2 _ _ (hrus j hj (by omega))
    · simp only [hj, show ¬ j < g.ws.length by omega, ↓reduceDIte]
      exact RObj_mono_ext hext2 _ _ hrx
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have := (hcc.fields i hi).1; simpa using this
    · rw [List.mem_singleton.mp ha]; exact hx
  · simp only [Bud.add_b]; omega
  · obtain ⟨o, ho', hb', hs'⟩ := hch.uobj e he
    have := hch.udisj.size e he
    have := hpast o (Array.mem_of_getElem? ho'); omega
  · rw [getElem_append_single hi]
    by_cases hin : i < g.ws.length
    · simp only [hin, ↓reduceDIte]; exact hb1 i hin j hj
    · have hi' : i = us.length := by simp at hi; omega
      simp only [hin, ↓reduceDIte]
      rw [hi']; exact hb2 j hj

/-- **The block `full`**: the array is allocated from the budget and filled. -/
theorem apFull_state {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hgl : GlobalsOK m₀) (hg : g ∈ G)
    (hws : g.ws.length = us.length) (hcc : CClo m g rc)
    (hrus : ∀ k (h1 : k < us.length) (h2 : k < g.ws.length), RObj R m₀ us[k] g.ws[k])
    (hsrc₀ : LiveHolds m₀ (g.a + 24) (8 * us.length)) (hfp : PtrAt m (g.a + 8) fp)
    (hglob : m₀.globalAt? ⟨UInt64.ofNat fp⟩ = some (R.cloSym f)) (hrx : RObj R m₀ vx x) (hx : x < 2 ^ 64)
    (hch : CHeap K U m G (g.a :: x :: Tx)) (hcl : CClosed G (g.a :: x :: Tx))
    (hfit : @Fits ⟨lim, base⟩ G (g.a :: x :: Tx) (⟨us.length, cell (8 * (us.length + 1))⟩ + B) m)
    (hnf : us.length + 1 < 65536) {b : BitVec 1} (fu : Nat)
    (h0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩))) (h1 : regs "x1" = some (.addr (.val ⟨UInt64.ofNat x⟩)))
    (h6 : regs "v6" = some (.int 64 (.val (BitVec.ofNat 64 (us.length + 1)))))
    (h9 : regs "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))))
    (h12 : regs "v12" = some (.int 64 (.val (BitVec.ofNat 64 (8 * us.length)))))
    (h16 : regs "a16" = some (.addr (.val (ptrAt (g.a + 24))))) (h15 : regs "v15" = some (.int 1 (.val b))) :
    ∃ Ap m₀2 m2 r2, ApSt R f K U G g x Tx us vx m₀ lim base m.depth B Ap fp m.objects.size m₀2 m2 ∧
      r2 "x0" = regs "x0" ∧ r2 "a41" = some (.addr (.val Ap)) ∧ r2 "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩)) ∧
      (b = 1#1 → PureVeir.Proof.runFrom T call applyRCLit.blocks (fu + 1) apFull.ops.toList apFull.term regs
        { m with depth := m.depth + 1 } = PureVeir.Proof.runFrom T call applyRCLit.blocks fu apFu.ops.toList apFu.term r2 m2) ∧
      (b ≠ 1#1 → r2 "v7" = regs "v7" ∧ (0 < us.length → r2 "a16" = regs "a16") ∧
        PureVeir.Proof.runFrom T call applyRCLit.blocks (fu + 1) apFull.ops.toList apFull.term regs
        { m with depth := m.depth + 1 } = PureVeir.Proof.runFrom T call applyRCLit.blocks fu apFs.ops.toList apFs.term r2 m2) := by
  have hgs := hcc.size
  have hglt := hcc.lt
  have hc0 := hcc.ne0
  have hgU := hch.sub g hg
  have hsz : 8 * (us.length + 1) < 2 ^ 64 := by omega
  have hsn : (UInt64.ofNat (8 * (us.length + 1))).toNat = 8 * (us.length + 1) := UInt64.toNat_ofNat_of_lt' hsz
  have hxP : (⟨UInt64.ofNat x⟩ : Pointer).address.toNat = x := UInt64.toNat_ofNat_of_lt hx
  obtain ⟨m1, Ap, hal, hroom⟩ := alloc_roomF (lim := lim) (c := B.b) (m := { m with depth := m.depth + 1 })
    (n := UInt64.ofNat (8 * (us.length + 1))) (some (m.depth + 1))
    (by rw [hsn]; exact (@Fits.room ⟨lim, base⟩ _ _ _ _ hfit).congr rfl rfl)
  obtain ⟨og, hog, hogl, hogf, hogb, hogs, -⟩ := hcc.obj
  obtain ⟨hm1, hlt, hpast, -, h64k⟩ := alloc_ok hal
  rw [hsn] at hlt hm1
  have hgA : g.a + g.s < Ap.address.toNat := by
    have := hpast og (Array.mem_of_getElem? hog); omega
  have hfpA : ∀ {m2}, FreshAbove m m2 Ap.address.toNat → PtrAt m2 (g.a + 8) fp := fun hfr => hfr.scalarAt hfp (by omega)
  by_cases h00 : us.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero h00
    have hw0 : g.ws = [] := List.eq_nil_of_length_eq_zero (by rw [hws]; rfl)
    have hlive1 : LiveHolds m1 Ap.address.toNat 8 :=
      ⟨{ base := Ap.address, size := 8, frame := some (m.depth + 1) }, by rw [hm1]; exact Array.mem_push_self, rfl,
        Nat.le_refl _, Nat.le_refl _, by simp at hlt ⊢; omega⟩
    obtain ⟨m2, hst⟩ := llvmStore_ptr_ok hlive1 (by omega) ⟨UInt64.ofNat x⟩
    obtain ⟨m₀2, D2, hv2, hinv2, hext2, hgl2, hfr, -, hbytes2, -⟩ := apArray_view (d := m.depth + 1) hv hinv hgl hal hst
    rw [hxP] at hbytes2
    obtain ⟨ho2, -, hl2, hd2⟩ := MemoryState.llvmStore_objects hst
    have S : ApSt R f K U G g x Tx [] vx m₀ lim base m.depth B Ap fp m.objects.size m₀2 m2 :=
      apState hv hg hws hcc hrus hglob hrx hx hch hcl hfit hsz hal hroom ho2 hl2 (by rw [hd2, hm1]) ⟨D2, hv2⟩ hinv2 hext2 hgl2
        hfr (fun k hk => by simp [hw0] at hk) (by simpa using hbytes2)
    have hst' : m1.llvmStore ⟨UInt64.ofInt ↑Ap.address.toNat + UInt64.ofInt 0⟩ (.addr (.val ⟨UInt64.ofNat x⟩)) = .ok m2 := by
      rw [gep0_eq]; exact hst
    by_cases hb : b = 1#1
    · subst hb
      obtain ⟨r2, f0, f41, f44, hrun⟩ := apFull_run0u (call := call) hTp g.a (by omega) _ m1 m2 fu regs h0 h1 h6 h9 h12 h16 h15
        hal hst' (hfpA hfr)
      exact ⟨Ap, m₀2, m2, r2, S, f0, f41, f44, fun _ => hrun, fun h => absurd rfl h⟩
    · obtain ⟨r2, f0, f41, f44, f7, hrun⟩ := apFull_run0s (call := call) hTp g.a (by omega) _ m1 m2 fu regs h0 h1 h6 h9 h12 h16
        h15 hb hal hst' (hfpA hfr)
      exact ⟨Ap, m₀2, m2, r2, S, f0, f41, f44, fun h => absurd h hb, fun _ => ⟨f7, fun h => absurd h (Nat.lt_irrefl 0), hrun⟩⟩
  · have hn0 : 0 < us.length := Nat.pos_of_ne_zero h00
    obtain ⟨oA, hoA⟩ : ∃ oA : MemoryObject,
        oA = { base := Ap.address, size := 8 * (us.length + 1), frame := some (m.depth + 1) } := ⟨_, rfl⟩
    have hm1o : m1.objects = m.objects.push oA := by rw [hm1, hoA]
    have hpc : (ptrAt (g.a + 24)).address.toNat = g.a + 24 := ptrAt_address (by omega)
    obtain ⟨m1', hcl'⟩ : ∃ m1', copyLoop Ap (ptrAt (g.a + 24)) (List.range' 0 (8 * us.length)) m1 = .ok m1' := by
      apply copyLoop_ok
      intro i hi
      simp [List.mem_range'] at hi
      rw [hpc]
      exact ⟨⟨oA, by rw [hm1o]; exact Array.mem_push_self, by rw [hoA], by simp [hoA], by simp [hoA]; omega, by simp [hoA]; omega⟩,
        ⟨og, by rw [hm1o]; exact Array.mem_push_of_mem _ (Array.mem_of_getElem? hog), hogl, by omega, by omega, by omega⟩,
        by omega, by omega⟩
    have hcp : m1.memcpy Ap (ptrAt (g.a + 24)) (8 * us.length) = .ok m1' := by
      rw [memcpy_eq _ _ _ _ (by rw [hpc]; omega)]; exact hcl'
    have ho1' : m1'.objects = m1.objects := (copyLoop_spec Ap (ptrAt (g.a + 24)) _ hcl' List.nodup_range'
      (fun i hi => by simp [List.mem_range'] at hi; rw [hpc]; omega)
      (fun i hi j hj => by simp [List.mem_range'] at hi hj; rw [hpc]; omega)).1
    have hlive1 : LiveHolds m1' (Ap.address.toNat + 8 * us.length) 8 :=
      ⟨oA, by rw [ho1', hm1o]; exact Array.mem_push_self, by rw [hoA], by simp [hoA], by simp [hoA]; omega, by simp [hoA]; omega⟩
    obtain ⟨m2, hst⟩ := llvmStore_ptr_ok hlive1 (by omega) ⟨UInt64.ofNat x⟩
    have hU : ∀ c' ∈ U.map CEnt.a, ∃ o ∈ m.objects, o.base.toNat = c' ∧ 6 ≤ o.size := by
      intro c' hc'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨o, ho, hb', hs'⟩ := hch.uobj e he
      have := hch.udisj.size e he
      exact ⟨o, Array.mem_of_getElem? ho, hb', by omega⟩
    have hwsb : ∀ k (hk : k < g.ws.length), ∀ j < 8,
        m.byte (UInt64.ofNat (g.a + 24 + 8 * k + j)) = ⟨UInt8.ofNat (g.ws[k] / 2 ^ (8 * j)), 0⟩ := by
      intro k hk j hj
      have := (hcc.fields k hk).2 j (by simp; omega)
      rw [leBytes_getElem] at this
      unfold cloObjOff at this
      rwa [show g.a + (24 + 8 * k) + j = g.a + 24 + 8 * k + j by omega] at this
    obtain ⟨m₀2, D2, hv2, hinv2, hext2, hgl2, hfr, -, -, hd2, -, -, hbw, hbx⟩ :=
      apArrayN_view (d := m.depth + 1) hv hinv hgl hws hn0 hal hsz hcp hst (by omega) (by omega) hsrc₀ hwsb
        (fun i hi c' hc' => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc'
          have := hch.udisj.rcAvoid hgU (b := g.a + 24 + i) (k := 1) (by omega) (by omega) e.a
            (List.mem_map.mpr ⟨e, he, rfl⟩)
          omega) hU
    rw [hxP] at hbx
    obtain ⟨ho2, -, hl2, -⟩ := MemoryState.llvmStore_objects hst
    have S : ApSt R f K U G g x Tx us vx m₀ lim base m.depth B Ap fp m.objects.size m₀2 m2 :=
      apState hv hg hws hcc hrus hglob hrx hx hch hcl hfit hsz hal hroom (ho2.trans ho1')
        (hl2.trans (copyLoop_heapLimit _ _ _ hcl')) hd2 ⟨D2, hv2⟩ hinv2 hext2 hgl2 hfr hbw hbx
    by_cases hb : b = 1#1
    · subst hb
      obtain ⟨r2, f0, f41, f44, -, hrun⟩ := apFull_runNu (call := call) hTp g.a us.length (by omega) hn0 hnf _ m1 m1' m2 fu regs
        h0 h1 h6 h9 h12 h16 h15 hal hcp hst (hfpA hfr)
      exact ⟨Ap, m₀2, m2, r2, S, f0, f41, f44, fun _ => hrun, fun h => absurd rfl h⟩
    · obtain ⟨r2, f0, f41, f44, f7, f16, hrun⟩ := apFull_runNs (call := call) hTp g.a us.length (by omega) hn0 hnf _ m1 m1' m2 fu
        regs h0 h1 h6 h9 h12 h16 h15 hb hal hcp hst (hfpA hfr)
      exact ⟨Ap, m₀2, m2, r2, S, f0, f41, f44, fun h => absurd h hb, fun _ => ⟨f7, fun _ => f16, hrun⟩⟩

/-! ## The specification -/

/-- The budget of a saturating application: the captured references, the array, and the run of the function. -/
def appBud (Bf : List IVal → Bud) (vc vx : IVal) : Bud :=
  match vc with
  | .pap _ us => ⟨us.length, cell (8 * (us.length + 1))⟩ + Bf (us ++ [vx])
  | _ => 0

/-- **`pg_apply_1` returns on a saturating application**, for a shared and for a unique closure with `n` captured arguments,
    if the budget holds the array, one reference to each captured argument, and the run of the function. -/
theorem applySpecT_full [NoArr] (ho : NumM.old = false) {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (hinc : RunsAt T call "pg_inc" incFnLit)
    (hdec : RunsAt T call "pg_dec" decM) (happ : RunsAt T call "pg_apply_1" applyRCLit) (hfree : FreeOK call)
    (hkeep : KeepF call) (hn : n + 1 < 65536) (har : R.arity f = n + 1) (hPar : Pg.arity? f = some (n + 1))
    (hspec : ∀ b, CloSpecT ⟨lim, b⟩ R Pg call f (n + 1) Bf Pre Sy) :
    ApplySpecT ⟨lim, base⟩ R Pg call (appBud Bf)
      (fun vc vx => ∃ us, vc = .pap f us ∧ us.length = n ∧ Pre (us ++ [vx])) Sy := by
  refine ⟨fun K U G c x Tx vc vx k m m₀ D hv hinv hgl hsy hrc hrx hc hx hch hcl hfit hpre => ?_⟩
  obtain ⟨us, rfl, hus, hpre⟩ := hpre
  obtain ⟨g, hg, rfl, hws, hcc, har', hnf', hcnt, hrus, hsrc₀, -, fp, hfp, hglob⟩ :=
    RcMain.Free.Reu.cloFactsN hv hch hcl hrc
  rw [har] at har'
  have hglt := hcc.lt
  obtain ⟨r1, e0, e1, e6, e7, e9, e12, e16, ⟨b, e15, hb⟩, hrun1⟩ :=
    apEntry_full (call := call) hT16 hT g.a (by omega) hcc.ne0 ({ m with depth := m.depth + 1 }) (2 * n + 5)
      (Regs.set (Regs.set (fun _ => none) "x1" (.addr (.val ⟨UInt64.ofNat x⟩))) "x0"
        (.addr (.val ⟨UInt64.ofNat g.a⟩))) (by simp [Regs.set]) har' hnf' hcnt (by omega) (by omega)
  have hx1 : r1 "x1" = some (.addr (.val ⟨UInt64.ofNat x⟩)) := by rw [e1]; simp [Regs.set]
  have hx0 : r1 "x0" = some (.addr (.val ⟨UInt64.ofNat g.a⟩)) := by rw [e0]; simp [Regs.set]
  obtain ⟨Ap, m₀2, m2, r2, S, f0, f41, f44, hu, hs⟩ := apFull_state (call := call) (lim := lim) (base := base)
    (B := Bf (us ++ [vx]) + k) hTp hv hinv hgl hg hws hcc hrus hsrc₀ hfp hglob hrx hx hch hcl
    (by letI : LimB := ⟨lim, base⟩; exact hfit.budget (by simp only [appBud]; bomega)) (by omega) (2 * n + 4) hx0 hx1
    (by rw [hus]; exact e6) e9 e12 e16 e15
  have main : OkOrFail (PureVeir.Proof.runFrom T call applyRCLit.blocks (2 * n + 5 + 1) apEntry.ops.toList apEntry.term
      (Regs.set (Regs.set (fun _ => none) "x1" (.addr (.val ⟨UInt64.ofNat x⟩))) "x0" (.addr (.val ⟨UInt64.ofNat g.a⟩)))
      { m with depth := m.depth + 1 }) (ApPost ⟨lim, base⟩ R Pg f us vx K G Tx m₀ k m.depth) := by
    rw [hrun1]
    by_cases h1 : refs G (g.a :: x :: Tx) g.a = 1
    · rw [hu (hb.mpr h1)]
      exact apUnique hspec hsy hkeep hPar hfree hus hpre S h1 (2 * n + 2) (f0.trans hx0) f44 f41
    · obtain ⟨f7, f16, hr⟩ := hs fun h => h1 (hb.mp h)
      rw [hr, show 2 * n + 4 = 0 + 2 + 2 * n + 2 by omega]
      exact apShared hspec hsy hkeep hPar ho hT8 hT hT16 hTp hinc hdec hfree hus (by omega) hpre S h1 0 (f0.trans hx0) f44 f41
        (by rw [f7, e7, hus]) (fun h => (f16 (by omega)).trans e16)
  obtain ⟨a, hr, w, hw, hfc, hret⟩ := main
  have hrun := applyRCLit_entry (T := T) (call := call) (2 * n + 5 + 1) (.addr (.val ⟨UInt64.ofNat g.a⟩))
    (.addr (.val ⟨UInt64.ofNat x⟩)) m
  rw [hr, Interp.bind_ok] at hrun
  obtain ⟨p, hp, -⟩ := id hret
  exact ⟨_, happ [⟨UInt64.ofNat g.a⟩, ⟨UInt64.ofNat x⟩] m _ ⟨UInt64.ofNat p⟩ rfl (runFuncCFG_of 0 hrun) hp, w, hw, hfc, hret⟩

end

end PureVeir.Proof.RcRet.Tok
