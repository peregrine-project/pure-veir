module

public import PureVeir.Proof.Mpn.FftScalar
public import PureVeir.Proof.Mpn.FftSpec
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The rule for a loop over `j < n`

Most functions of the transform are an entry block, the head `forHead` (`j = n`?), one body block and the end `forDone`. `for_enters`
proves such a loop from its body: `K` lists the registers that stay, `D j` is what holds of the memory after `j` iterations.
`fills_func`, `fills_ret`: a call that meets `Fills`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

/-! ## Calls that fill an array -/

/-- `Fills` for the value and the memory at the return, one frame deeper. -/
def FillQ (m : MemoryState) (rp n : Nat) (Q : List Nat → Prop) (r : RuntimeValue × MemoryState) : Prop :=
  (∃ v, r.1 = argWord v) ∧ Writes m (r.2.popFrame m.depth) rp (8 * n) ∧
    ∃ zs : List Nat, zs.length = n ∧ WordsAt (r.2.popFrame m.depth) rp zs ∧ Q zs

/-- A call of a loop, from its entry block. -/
theorem fills_func {fn : MFunc} {b : MBlock} {rest : List MBlock} {args : Array RuntimeValue} {m : MemoryState} {regs : Regs}
    {rp n : Nat} {Q : List Nat → Prop} (hb : fn.blocks = b :: rest) (hr : bindArgs b.args args.toList = some regs)
    (h : Safe tot T call fn.blocks (FillQ m rp n Q) b.ops.toList b.term regs (enter m)) (F : Nat) :
    Fills tot (runFn tot T call F fn args m) m rp n Q :=
  Safe.func hb hr
    (P := fun r => (∃ v, r.2 = #[argWord v]) ∧ Writes m r.1 rp (8 * n) ∧ ∃ zs : List Nat, zs.length = n ∧ WordsAt r.1 rp zs ∧ Q zs)
    (fun F => (h F).mono fun _ ⟨⟨v, e⟩, h⟩ => ⟨⟨v, by rw [e]⟩, h⟩) F

/-- The result of a loop that wrote the words `zs`. -/
theorem fills_ret {m m' : MemoryState} {rp n : Nat} {v : Nat} {zs : List Nat} {Q : List Nat → Prop} (hn : NLA m)
    (hw : Writes (enter m) m' rp (8 * n)) (h : WordsAt m' rp zs) (hl : zs.length = n) (hq : Q zs) : FillQ m rp n Q (argWord v, m') :=
  ⟨⟨v, rfl⟩, writes_return hn hw, zs, hl, h.popFrame hn hw, hq⟩

theorem Fills.mono {x : Interp (MemoryState × Array RuntimeValue)} {m : MemoryState} {rp n : Nat} {Q Q' : List Nat → Prop}
    (h : Fills tot x m rp n Q) (hq : ∀ zs, Q zs → Q' zs) : Fills tot x m rp n Q' :=
  Runs.mono h fun _ ⟨h1, h2, zs, h3, h4, h5⟩ => ⟨h1, h2, zs, h3, h4, hq zs h5⟩

/-! ## The loop -/

def forHead : MBlock :=
  { label := "head", args := [("j", .i 64)], ops := #[.icmp "c" 0 (.i 64) "j" "n"], term := .condBr "c" "done" [] "body" [] }
def forDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("j", .i 64) }

/-- The registers of the list `K` have the given values. -/
def Keep : List (String × RuntimeValue) → Regs → Prop
  | [], _ => True
  | x :: K, regs => regs x.1 = some x.2 ∧ Keep K regs

theorem Keep.get : ∀ {K : List (String × RuntimeValue)} {regs : Regs}, Keep K regs → ∀ x ∈ K, regs x.1 = some x.2
  | y :: K, regs, ⟨h1, h2⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact Keep.get h2 x hx

theorem Keep.set : ∀ {K : List (String × RuntimeValue)} {regs : Regs} {r : String} {v : RuntimeValue}, Keep K regs →
    (K.all fun x => x.1 != r) = true → Keep K (regs.set r v)
  | [], _, _, _, _, _ => trivial
  | x :: K, regs, r, v, ⟨h1, h2⟩, h => by
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    refine ⟨?_, h2.set h.2⟩
    rw [regs_set_apply, ite_eq_right h.1]; exact h1

variable {bs : List MBlock} {Q : RuntimeValue × MemoryState → Prop}

/-- **A loop over `j < n`**, from its body. -/
theorem for_enters {bd : MBlock} {n : Nat} {K : List (String × RuntimeValue)} {D : Nat → MemoryState → Prop}
    (b1 : blockOf bs "head" = some forHead) (b2 : blockOf bs "body" = some bd) (b3 : blockOf bs "done" = some forDone)
    (ha : bd.args = []) (ht : bd.term = .br "head" [("j1", .i 64)])
    (hk : (K.all fun x => x.1 != "j" && x.1 != "c") = true) (hn : n < 2 ^ 64) (hnK : ("n", argWord n) ∈ K)
    (hb : ∀ j regs m, j < n → regs "j" = some (argWord j) → Keep K regs → D j m →
      Runs tot (execOps T call bd.ops.toList (regs, m)) fun s => Keep K s.1 ∧ s.1 "j1" = some (argWord (j + 1)) ∧ D (j + 1) s.2)
    (hq : ∀ m, D n m → Q (argWord n, m)) {z : String} {regs : Regs} {m : MemoryState} (hz : regs z = some (argWord 0))
    (hK : Keep K regs) (hD : D 0 m) : Enters tot T call bs Q regs m "head" [(z, .i 64)] := by
  have hkj : (K.all fun x => x.1 != "j") = true := by
    simp only [List.all_eq_true, Bool.and_eq_true] at hk ⊢; exact fun x hx => (hk x hx).1
  have hkc : (K.all fun x => x.1 != "c") = true := by
    simp only [List.all_eq_true, Bool.and_eq_true] at hk ⊢; exact fun x hx => (hk x hx).2
  have key := Safe.loop (tot := tot) (T := T) (call := call) (bs := bs) (Q := Q) (ops := forHead.ops.toList)
    (term := forHead.term)
    (I := fun k regs m => ∃ j, j + k = n ∧ regs "j" = some (argWord j) ∧ Keep K regs ∧ D j m) ?_ ?_
  · simp only [Enters, b1, List.mapM_cons, List.mapM_nil, hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact key n _ _ ⟨0, by omega, by simp [Regs.set], hK.set hkj, hD⟩
  · rintro regs m ⟨j, hj, rj, hK, hD⟩
    obtain rfl : j = n := by omega
    have rn := hK.get _ hnK
    dsimp only at rn
    refine Safe.step ?_
    simp only [forHead]
    run_ops [rj, rn, word_eq hn hn]
    refine .ok ⟨j = j, inferInstance, by simp [Regs.set, argBit], fun _ => ?_, fun h => absurd rfl h⟩
    simp only [Enters, b3, forDone, List.mapM_nil]
    exact Safe.step (.ok ⟨argWord j, by run_ops [rj], hq _ hD⟩)
  · rintro k ih regs m ⟨j, hj, rj, hK, hD⟩
    have rn := hK.get _ hnK
    dsimp only at rn
    refine Safe.step ?_
    simp only [forHead]
    run_ops [rj, rn, word_eq (show j < 2 ^ 64 by omega) hn]
    refine .ok ⟨j = n, inferInstance, by simp [Regs.set, argBit], fun h => absurd h (by omega), fun _ => ?_⟩
    simp only [Enters, b2, List.mapM_nil, Option.pure_def, ha, bindInto]
    refine Safe.step ((hb j _ m (by omega) ?_ (hK.set hkc) hD).mono fun s hs => ?_)
    · simp [Regs.set, rj]
    · obtain ⟨h1, h2, h3⟩ := hs
      rw [ht]
      simp only [Exits, Enters, b1, List.mapM_cons, List.mapM_nil, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      exact ih _ _ ⟨j + 1, by omega, by simp [Regs.set], h1.set hkj, h3⟩

/-- The last operations of a body: the store of a word and the next index. The registers are a variable here, because the kernel does not
    get through the same step on the registers of a whole body. -/
theorem for_tail {K : List (String × RuntimeValue)} {regs : Regs} {m m1 : MemoryState} {pa r : String} {a w j : Nat}
    {D : MemoryState → Prop} (hK : Keep K regs) (hk : (K.all fun x => x.1 != "c1") = true) (hk' : (K.all fun x => x.1 != "j1") = true)
    (h1 : regs pa = some (argPtr a)) (h2 : regs r = some (argWord w)) (h3 : regs "j" = some (argWord j))
    (st : m.llvmStore (ptrAt a) (.int 64 (.val (BitVec.ofNat 64 w))) = .ok m1) (hD : D m1) :
    Runs tot (execOps T call [.store r (.i 64) pa, .const "c1" (.i 64) 1, .binop "j1" "add" (.i 64) "j" "c1"] (regs, m)) fun s =>
      Keep K s.1 ∧ s.1 "j1" = some (argWord (j + 1)) ∧ D s.2 := by
  run_ops [h1, h2, h3, st]
  exact .ok ⟨(hK.set hk).set hk', by simp [Regs.set], hD⟩

/-- `Keep` after a chain of writes to other registers. -/
macro "keep" h:term : tactic => `(tactic| (repeat refine Keep.set ?_ rfl) <;> exact $h)

theorem mix_word{m : MemoryState} {a n j : Nat} {f g : Nat → Nat} (h : WordsAt m a (mix n j f g)) (hj : j < n) : g j < 2 ^ 64 := by
  have h1 := arr_word (g := fun i => if i < j then f i else g i) h hj
  rwa [ite_eq_right (Nat.lt_irrefl j)] at h1

theorem two_p(p : Nat) : BitVec.ofNat 64 (p + p) = BitVec.ofNat 64 (2 * p) := by rw [Nat.two_mul]

end PureVeir.Proof.Mpn.Fft
