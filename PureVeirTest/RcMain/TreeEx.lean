import PureVeirTest.RcMain.FibProg

/-!
# Binary trees through the counted knot

The functions of the `binary trees` benchmark, **written by hand** in the shape of the compiler's
output: `make` (the subtree shared twice in a node), `check` (projections, two recursive calls),
the addition both as a curried closure (`addF`, `addL`: a closure with captured arguments, two
applications) and specialised (`addS`, called with an erased argument).

Two differences from the dump: the erased argument `◾` of the calls of `addS` is bound by a `let`
before the call (`treeBad`: with `◾` in the call the check fails, the fragment has variables as
arguments only); and `main` is `let c := check (make 3); add c c`, without `Nat.pow`, whose
result is outside the counted model (no runtime entry points in the knot).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

namespace PureVeirTest.RcMain

def makeN : Name := `PureVeirTest.RcMain.make
def checkN : Name := `PureVeirTest.RcMain.check
def addLN : Name := `PureVeirTest.RcMain.addL
def addFN : Name := `PureVeirTest.RcMain.addF
def addSN : Name := `PureVeirTest.RcMain.addS
def mainTN : Name := `PureVeirTest.RcMain.mainT

def cLeaf : CtorInfo := { name := `BTree.leaf, cidx := 0, size := 0, usize := 0, ssize := 0 }
def cNode : CtorInfo := { name := `BTree.node, cidx := 1, size := 3, usize := 0, ssize := 0 }

/-- `if x = 0 then b else a`, in the shape of the dumps; the variables from `s` on are used. The
    branches jump to `s + 6`. -/
def onZero (s x : Nat) (a b : Code .impure) : Code .impure :=
  .let (lt s (nat 0)) <| .let (lt (s + 1) (app2 ``Nat.beq x s) u8) <|
  jpt (s + 2) (s + 3)
    (jpt (s + 6) (s + 7) (.return (v (s + 7))) (ite' (s + 3) a b))
    (toB (s + 1) (s + 2) (s + 4))

/-- `make n := if n = 0 then leaf else let t := make (n - 1); node 0 t t`. -/
def makeD : Decl .impure := decl makeN [72] <| onZero 74 72
  (.let (lt 82 (nat 1)) <| .let (lt 83 (app2 ``Nat.sub 72 82)) <|
   .let (lt 84 (.fap makeN #[.fvar (v 83)])) <| .let (lt 85 (nat 0)) <|
   .let (lt 86 (.ctor cNode #[.fvar (v 85), .fvar (v 84), .fvar (v 84)])) <| go 80 86)
  (.let (lt 87 (.ctor cLeaf #[])) <| go 80 87)

/-- `check t`: the number of nodes, `1 + (check l + check r)`. -/
def checkD : Decl .impure := decl checkN [54] <|
  jpt 56 57 (.return (v 57)) <|
  .cases (.mk `BTree tobj (v 54) #[
    .ctorAlt cLeaf (.let (lt 58 (nat 0)) <| go 56 58) rfl,
    .ctorAlt cNode (.let (lt 60 (.oproj 1 (v 54))) <| .let (lt 61 (.oproj 2 (v 54))) <|
      .let (lt 63 (nat 1)) <| .let (lt 66 (.fap checkN #[.fvar (v 60)])) <|
      .let (lt 68 (.fap checkN #[.fvar (v 61)])) <| .let (lt 64 .erased) <|
      .let (lt 69 (.fap addSN #[.fvar (v 66), .fvar (v 64), .fvar (v 68)])) <|
      .let (lt 70 (.fap addSN #[.fvar (v 63), .fvar (v 64), .fvar (v 69)])) <| go 56 70) rfl])

/-- `addS a ◾ b := if a = 0 then b else addS (a - 1) ◾ b + 1`. -/
def addSD : Decl .impure := decl addSN [90, 91, 92] <| onZero 94 90
  (.let (lt 102 (nat 1)) <| .let (lt 103 (app2 ``Nat.sub 90 102)) <|
   .let (lt 104 (.fap addSN #[.fvar (v 103), .fvar (v 91), .fvar (v 92)])) <|
   .let (lt 105 (nat 1)) <| .let (lt 106 (app2 ``Nat.add 104 105)) <| go 100 106)
  (go 100 92)

/-- `addL a f b := if a = 0 then b else f (a - 1) b + 1`. -/
def addLD : Decl .impure := decl addLN [35, 36, 37] <| onZero 38 35
  (.let (lt 46 (nat 1)) <| .let (lt 47 (app2 ``Nat.sub 35 46)) <|
   .let (lt 48 (.fvar (v 36) #[.fvar (v 47)])) <| .let (lt 49 (.fvar (v 48) #[.fvar (v 37)])) <|
   .let (lt 50 (nat 1)) <| .let (lt 51 (app2 ``Nat.add 49 50)) <| go 44 51)
  (go 44 37)

/-- `addF a := pap addL a (pap addF)`. -/
def addFD : Decl .impure := decl addFN [33] <|
  .let (lt 34 (.pap addFN #[])) <| .let (lt 52 (.pap addLN #[.fvar (v 33), .fvar (v 34)])) <|
  .return (v 52)

def mainTD : Decl .impure := decl mainTN [] <|
  .let (lt 1 (nat 3)) <| .let (lt 2 (.fap makeN #[.fvar (v 1)])) <|
  .let (lt 3 (.fap checkN #[.fvar (v 2)])) <| .let (lt 4 (.pap addFN #[])) <|
  .let (lt 5 (.fvar (v 4) #[.fvar (v 3)])) <| .let (lt 6 (.fvar (v 5) #[.fvar (v 3)])) <|
  .return (v 6)

def treeDs : List (Decl .impure) := [makeD, checkD, addSD, addLD, addFD, mainTD]
def treeCs : List Name := [addLN, addFN]

theorem tree_frag : rcFragB treeDs treeCs fibBs = true := by decide +kernel

/-- With the erased argument in the call, as in the dump, the check fails. -/
def treeBad : List (Decl .impure) :=
  [decl mainTN [] (.let (lt 1 (nat 3)) <|
    .let (lt 2 (.fap addSN #[.fvar (v 1), .erased, .fvar (v 1)])) <| .return (v 2)), addSD]
theorem treeBad_frag : rcFragB treeBad [] fibBs = false := by decide +kernel

#guard compB treeDs
#guard rcLinkB treeDs mainTN treeCs fibBs

theorem tree_runs : isNum 14 (callDecl (progC treeDs) 400 mainTN []) = true := by decide +kernel

theorem tree_pre : PreE (progC treeDs) treeCs (arC treeDs) mainTN [] :=
  ⟨⟨_, _, isNum_sound tree_runs⟩, by simp⟩

open Veir in
/-- **Every function of the tree program meets the counted specification at every level of the
    knot.** -/
theorem tree_spec [OvfRt] {T : MTy → TypeAttr} {sg8 sg sg16 sg64 : IntegerType.Signedness}
    {pa : LLVM.PointerType} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) (hTp : (T .ptr).val = .llvmPointerType pa)
    (fi fuel : Nat) (hc : compB treeDs = true) : ∀ n, ∀ g ∈ treeDs.map (·.name),
    CallSpecC (rtC treeDs) (RC.rcProg (progC treeDs) true)
      (knotRC T fi (fueled fuel (tableC treeDs treeCs fibBs)) n) g (arC treeDs g)
      (costF (progC treeDs) g) (PreE (progC treeDs) treeCs (arC treeDs) g) :=
  callSpecC_of_rcCheck hT8 hT hT16 hT64 hTp fi fuel tree_frag hc

#print axioms tree_spec
#print axioms tree_pre

end PureVeirTest.RcMain
