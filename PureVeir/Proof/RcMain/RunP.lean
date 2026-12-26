module

public import PureVeir.Proof.RcMain.ProgCheckP
public import PureVeir.Proof.RcMain.LeakP

/-!
# The run of a closed program under the counted emitter

`rcMain_num`: a program that passes the check and whose `root` (no parameters) returns the number
`k` in λpure: **every successful run of the emitted `root` in the counted knot, from every
well-formed memory, returns the box `2k+1`** (and `k < 2^63`), and leaves a counted heap whose
only outside reference is that box. This is the statement `leanVeirRC_of_front` needs from this
side, for the model `knotRC`; the link of `knotRC` to VeIR's run of the parsed module is missing.

`rcMain_freed`: with the memory invariant `CLive` of the final memory (not proved to be kept by
the rules: leak freedom), every heap object the run allocated is freed.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data

/-- The result of a counted run of `root` that returns the number `k`. -/
def RunNum (k : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  k < 2 ^ 63 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] ∧
    ∃ U G, CHeap U r.1 G [2 * k + 1] ∧ CClosed G [2 * k + 1]

theorem rcMain_num [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (n : Nat) :
    OkOrFail (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunNum k) := by
  have hS := callSpecC_of_rcCheck hT8 hT hT16 hT64 hTp fi fuel h hcomp n root hroot
  have hs := hS.spec [] [] [] [] [] 0 m m [] (CountView.refl _ m).toD hinv hgl rfl (by simp [har])
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h) (cHeap_init m) cClosed_init
    (by simpa [total] using hcost) ⟨⟨n₀, _, hrun⟩, by simp⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D', G, -, -, -, hrel, hch, hcl, -⟩
  -- the pass changes no result
  have hE := (RCPass.erase_aux (RC.rcProg (progC ds) true) ⟨(primErase_progC ds).prims⟩ n').2.2.1 root [] w hw
  rw [eraseProg_rcProg_init, RCPass.eraseProg_of_noRC (noRC_progC h)] at hE
  have hwk : RCPass.eraseVal w = .num k := callDecl_det (by exact hE) hrun
  have hwn : w = .num k := by
    cases w <;> simp [RCPass.eraseVal] at hwk ⊢; exact hwk
  subst hwn
  have hno : NatObj NatRep.none m₀' p k := by simpa [RObj, rtC] using hrel
  rcases hno with ⟨hk, rfl⟩ | ⟨-, hf⟩
  · exact ⟨hk, hr, U, G, hch, hcl⟩
  · exact hf.elim

/-- **Memory**: a run that returns a number and whose final counted heap satisfies `CLive` has
    freed every heap object it allocated (index from `b` on). -/
theorem rcMain_freed {b k : Nat} {U G : List CEnt} {m : MemoryState}
    (hch : CHeap U m G [2 * k + 1]) (hl : CLive b m G [2 * k + 1]) :
    ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → b ≤ i → o.frame = none → o.live = false :=
  fun _ _ hi hb hf => hl.none_of_box hch (by omega) hi hb hf

end PureVeir.Proof.RcMain
