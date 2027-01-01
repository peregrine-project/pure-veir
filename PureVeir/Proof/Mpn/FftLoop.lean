module

public import PureVeir.Proof.Mpn.FftFor
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Single operations and loops with more registers

* `op_const`, `op_add`, `op_mul`, `op_diff`, `op_gep`, `op_load`, `op_store`: one operation on any registers. A long body is a chain of
  them; the kernel then never sees the words of the whole body at once.
* `forX_enters`: the rule for a loop over `j < n` that carries more registers `xs`, with any block at the end.
* `call_fills`: a call of a function that meets `Fills`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

/-! ## Operations -/

section
variable {r a b c t : String} {os : List MOp} {regs : Regs} {m m' : MemoryState} {R : Regs × MemoryState → Prop}

theorem op_const {v : Nat} (h : Runs tot (execOps T call os (regs.set r (argWord v), m)) R) :
    Runs tot (execOps T call (.const r (.i 64) v :: os) (regs, m)) R := by
  run_ops []; exact h

theorem op_add {x y : Nat} (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y))
    (h : Runs tot (execOps T call os (regs.set r (argWord (x + y)), m)) R) :
    Runs tot (execOps T call (.binop r "add" (.i 64) a b :: os) (regs, m)) R := by
  run_ops [h1, h2]; exact h

theorem op_mul {x y : Nat} (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y))
    (h : Runs tot (execOps T call os (regs.set r (argWord (x * y)), m)) R) :
    Runs tot (execOps T call (.binop r "mul" (.i 64) a b :: os) (regs, m)) R := by
  run_ops [h1, h2]; exact h

theorem argWord_wAdd (x y : Nat) : argWord (x + y) = argWord (wAdd x y) := by unfold argWord; rw [ofNat_wAdd]

/-- The sum, reduced. -/
theorem op_wAdd {x y : Nat} (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y))
    (h : Runs tot (execOps T call os (regs.set r (argWord (wAdd x y)), m)) R) :
    Runs tot (execOps T call (.binop r "add" (.i 64) a b :: os) (regs, m)) R :=
  op_add h1 h2 (by rw [argWord_wAdd]; exact h)

theorem op_wSub {x y : Nat} (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y)) (hy : y < 2 ^ 64)
    (h : Runs tot (execOps T call os (regs.set r (argWord (wSub x y)), m)) R) :
    Runs tot (execOps T call (.binop r "sub" (.i 64) a b :: os) (regs, m)) R := by
  run_ops [h1, h2, word_wSub hy]; exact h

/-- A difference of words that are in order. -/
theorem op_sub {x y : Nat} (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y)) (hy : y ≤ x) (hx : x < 2 ^ 64)
    (h : Runs tot (execOps T call os (regs.set r (argWord (x - y)), m)) R) :
    Runs tot (execOps T call (.binop r "sub" (.i 64) a b :: os) (regs, m)) R :=
  op_wSub h1 h2 (by omega) (by rwa [show wSub x y = x - y by unfold wSub; omega])

/-- `x - y + z`, by `x + z - y`. -/
theorem op_diff {x y z : Nat} (h1 : regs a = some (argWord x)) (h2 : regs c = some (argWord z)) (h3 : regs b = some (argWord y))
    (hbt : (b == t) = false) (hy : y < 2 ^ 64)
    (h : Runs tot (execOps T call os ((regs.set t (argWord (wAdd x z))).set r (argWord (wAdd (wSub x y) z)), m)) R) :
    Runs tot (execOps T call (.binop t "add" (.i 64) a c :: .binop r "sub" (.i 64) t b :: os) (regs, m)) R :=
  op_wAdd h1 h2 (op_wSub (x := wAdd x z) (y := y) (by simp [Regs.set])
    (by rw [regs_set_apply, ite_eq_right (by simpa using hbt)]; exact h3) hy (by rwa [wAdd_sub hy]))

theorem op_gep {p x : Nat} (h1 : regs a = some (argPtr p)) (h2 : regs b = some (argWord x))
    (h : Runs tot (execOps T call os (regs.set r (argPtr (p + x)), m)) R) :
    Runs tot (execOps T call (.gepDyn r a b :: os) (regs, m)) R := by
  run_ops [h1, h2]; exact h

theorem op_load {p w : Nat} (h1 : regs a = some (argPtr p))
    (h2 : m.llvmLoad (ptrAt p) (T (.i 64)) = .ok (.int 64 (.val (BitVec.ofNat 64 w))))
    (h : Runs tot (execOps T call os (regs.set r (argWord w), m)) R) :
    Runs tot (execOps T call (.load r (.i 64) a :: os) (regs, m)) R := by
  run_ops [h1, h2]; exact h

theorem op_store {p w : Nat} (h1 : regs b = some (argPtr p)) (h2 : regs a = some (argWord w))
    (h3 : m.llvmStore (ptrAt p) (.int 64 (.val (BitVec.ofNat 64 w))) = .ok m')
    (h : Runs tot (execOps T call os (regs, m')) R) :
    Runs tot (execOps T call (.store a (.i 64) b :: os) (regs, m)) R := by
  run_ops [h1, h2, h3]; exact h

theorem op_nil (h : R (regs, m)) : Runs tot (execOps T call [] (regs, m)) R := .ok h

/-- A call that fills an array. -/
theorem call_fills {f : String} {args : List MArg} {rp n : Nat} {Q : List Nat → Prop} (vs : List RuntimeValue)
    (hv : args.mapM (fun a => regs a.1) = some vs) (hc : Fills tot (call (sym f) vs.toArray m) m rp n Q)
    (h : ∀ m' v zs, Writes m m' rp (8 * n) → zs.length = n → WordsAt m' rp zs → Q zs →
      Runs tot (execOps T call os (regs.set r v, m')) R) :
    Runs tot (execOps T call (.call r (.i 64) f args :: os) (regs, m)) R :=
  runs_call vs hv hc fun m' _ ⟨⟨v, e⟩, W, zs, l, w, q⟩ => ⟨argWord v, e, h m' (argWord v) zs W l w q⟩
end

/-! ## Loops that carry registers -/

theorem Keep.append : ∀ {K K' : List (String × RuntimeValue)} {regs : Regs}, Keep K regs → Keep K' regs → Keep (K ++ K') regs
  | [], _, _, _, h => h
  | _ :: _, _, _, ⟨h1, h2⟩, h => ⟨h1, h2.append h⟩

/-- `Keep` depends only on the registers of the list. -/
theorem Keep.congr : ∀ {K : List (String × RuntimeValue)} {regs regs' : Regs}, Keep K regs → (∀ x ∈ K, regs' x.1 = regs x.1) → Keep K regs'
  | [], _, _, _, _ => trivial
  | x :: K, _, _, ⟨h1, h2⟩, h => ⟨(h x (.head _)).trans h1, h2.congr fun y hy => h y (.tail _ hy)⟩

/-- The parameters of a block. -/
theorem bind_keep : ∀ (xs : List String) (vs : List RuntimeValue) (regs : Regs), xs.Nodup → vs.length = xs.length →
    ∃ r, bindInto regs (xs.map (·, .i 64)) vs = some r ∧ Keep (xs.zip vs) r ∧ ∀ s, s ∉ xs → r s = regs s
  | [], [], regs, _, _ => ⟨regs, rfl, trivial, fun _ _ => rfl⟩
  | x :: xs, v :: vs, regs, hn, hl => by
    obtain ⟨r, h1, h2, h3⟩ := bind_keep xs vs regs (List.nodup_cons.mp hn).2 (by simpa using hl)
    have hx := (List.nodup_cons.mp hn).1
    refine ⟨r.set x v, by simp [bindInto, h1], ⟨by simp [Regs.set], h2.congr fun y hy => ?_⟩, fun s hs => ?_⟩
    · rw [regs_set_apply, ite_eq_right]
      intro e
      exact hx (e ▸ (List.of_mem_zip hy).1)
    · simp only [List.mem_cons, not_or] at hs
      rw [regs_set_apply, ite_eq_right hs.1, h3 s hs.2]

theorem mapM_keep : ∀ (ys : List String) (vs : List RuntimeValue) (regs : Regs), vs.length = ys.length → Keep (ys.zip vs) regs →
    (ys.map fun y => (y, MTy.i 64)).mapM (fun a => regs a.1) = some vs
  | [], [], _, _, _ => rfl
  | y :: ys, v :: vs, regs, hl, ⟨h1, h2⟩ => by
    have := mapM_keep ys vs regs (by simpa using hl) h2
    dsimp only at h1
    simp only [List.map_cons, List.mapM_cons, h1, this, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- The head of a loop that carries the registers `xs`. -/
def headX (xs : List String) : MBlock :=
  { label := "head", args := ("j", .i 64) :: xs.map (·, .i 64), ops := #[.icmp "c" 0 (.i 64) "j" "n"],
    term := .condBr "c" "done" [] "body" [] }

variable {bs : List MBlock} {Q : RuntimeValue × MemoryState → Prop}

/-- **A loop over `j < n` that carries registers.** `D j vs m`: what holds of the carried values and the memory after `j` iterations. -/
theorem forX_enters {bd : MBlock} {xs ys : List String} {n : Nat} {K : List (String × RuntimeValue)}
    {D : Nat → List RuntimeValue → MemoryState → Prop}
    (b1 : blockOf bs "head" = some (headX xs)) (b2 : blockOf bs "body" = some bd)
    (ha : bd.args = []) (ht : bd.term = .br "head" (("j1", .i 64) :: ys.map (·, .i 64)))
    (hx : ("j" :: xs).Nodup) (hxc : "c" ∉ xs) (hxy : ys.length = xs.length)
    (hk : (K.all fun x => x.1 != "j" && x.1 != "c" && !xs.contains x.1) = true) (hn : n < 2 ^ 64) (hnK : ("n", argWord n) ∈ K)
    (hb : ∀ j vs regs m, j < n → vs.length = xs.length → regs "j" = some (argWord j) → Keep K regs → Keep (xs.zip vs) regs → D j vs m →
      Runs tot (execOps T call bd.ops.toList (regs, m)) fun s => Keep K s.1 ∧ s.1 "j1" = some (argWord (j + 1)) ∧
        ∃ vs', vs'.length = xs.length ∧ Keep (ys.zip vs') s.1 ∧ D (j + 1) vs' s.2)
    (hq : ∀ vs regs m, vs.length = xs.length → regs "j" = some (argWord n) → Keep K regs → Keep (xs.zip vs) regs → D n vs m →
      Enters tot T call bs Q regs m "done" [])
    {z : String} {zs : List String} {vs : List RuntimeValue} {regs : Regs} {m : MemoryState} (hz : regs z = some (argWord 0))
    (hzl : zs.length = xs.length) (hvl : vs.length = xs.length) (hzs : Keep (zs.zip vs) regs)
    (hK : Keep K regs) (hD : D 0 vs m) : Enters tot T call bs Q regs m "head" ((z, .i 64) :: zs.map (·, .i 64)) := by
  have hk' : ∀ x ∈ K, x.1 ≠ "j" ∧ x.1 ≠ "c" ∧ x.1 ∉ xs := by
    intro x hx
    have := List.all_eq_true.mp hk x hx
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  -- a jump to the head
  have enter : ∀ {j : Nat} {z : String} {zs : List String} {vs : List RuntimeValue} {regs : Regs} {m : MemoryState},
      regs z = some (argWord j) → zs.length = xs.length → vs.length = xs.length → Keep (zs.zip vs) regs → Keep K regs → D j vs m →
      (∀ regs' : Regs, regs' "j" = some (argWord j) → Keep K regs' → Keep (xs.zip vs) regs' →
        Safe tot T call bs Q (headX xs).ops.toList (headX xs).term regs' m) →
      Enters tot T call bs Q regs m "head" ((z, .i 64) :: zs.map (·, .i 64)) := by
    intro j z zs vs regs m hz hzl hvl hzs hK _ h
    obtain ⟨r, e1, e2, e3⟩ := bind_keep ("j" :: xs) (argWord j :: vs) regs hx (by simpa using hvl)
    have em : ((z, MTy.i 64) :: zs.map (·, .i 64)).mapM (fun a => regs a.1) = some (argWord j :: vs) :=
      mapM_keep (z :: zs) (argWord j :: vs) regs (by simp [hzl, hvl]) ⟨hz, hzs⟩
    unfold Enters
    rw [b1, em]
    have e1 : bindInto regs (headX xs).args (argWord j :: vs) = some r := e1
    simp only [e1]
    refine h r e2.1 (hK.congr fun x hx => e3 _ ?_) e2.2
    have := hk' x hx
    simp [this.1, this.2.2]
  have hcK : (K.all fun x => x.1 != "c") = true := List.all_eq_true.mpr fun x hx => by simp [(hk' x hx).2.1]
  have hcX : ∀ vs : List RuntimeValue, ((xs.zip vs).all fun x => x.1 != "c") = true := fun vs => List.all_eq_true.mpr fun x hx => by
    have := (List.of_mem_zip hx).1
    simp only [bne_iff_ne, ne_eq]
    intro e; rw [e] at this; exact hxc this
  have key := Safe.loop (tot := tot) (T := T) (call := call) (bs := bs) (Q := Q) (ops := (headX xs).ops.toList)
    (term := (headX xs).term)
    (I := fun k regs m => ∃ j vs, j + k = n ∧ vs.length = xs.length ∧ regs "j" = some (argWord j) ∧ Keep K regs ∧
      Keep (xs.zip vs) regs ∧ D j vs m) ?_ ?_
  · exact enter hz hzl hvl hzs hK hD fun regs' h1 h2 h3 => key n _ _ ⟨0, vs, by omega, hvl, h1, h2, h3, hD⟩
  · rintro regs m ⟨j, vs, hj, hvl, rj, hK, hX, hD⟩
    obtain rfl : j = n := by omega
    have rn := hK.get _ hnK
    dsimp only at rn
    refine Safe.step ?_
    simp only [headX]
    run_ops [rj, rn, word_eq hn hn]
    refine .ok ⟨j = j, inferInstance, by simp [Regs.set, argBit], fun _ => ?_, fun h => absurd rfl h⟩
    exact hq vs _ m hvl (by simp [Regs.set, rj]) (hK.set hcK) (hX.set (hcX vs)) hD
  · rintro k ih regs m ⟨j, vs, hj, hvl, rj, hK, hX, hD⟩
    have rn := hK.get _ hnK
    dsimp only at rn
    refine Safe.step ?_
    simp only [headX]
    run_ops [rj, rn, word_eq (show j < 2 ^ 64 by omega) hn]
    refine .ok ⟨j = n, inferInstance, by simp [Regs.set, argBit], fun h => absurd h (by omega), fun _ => ?_⟩
    simp only [Enters, b2, List.mapM_nil, Option.pure_def, ha, bindInto]
    refine Safe.step ((hb j vs _ m (by omega) hvl ?_ (hK.set hcK) (hX.set (hcX vs)) hD).mono fun s hs => ?_)
    · simp [Regs.set, rj]
    · obtain ⟨h1, h2, vs', h3, h4, h5⟩ := hs
      rw [ht]
      exact enter h2 hxy h3 h4 h1 h5 fun regs' g1 g2 g3 => ih _ _ ⟨j + 1, vs', by omega, h3, g1, g2, g3, h5⟩

end PureVeir.Proof.Mpn.Fft
