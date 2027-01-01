import PureVeirTest.RcNumRt.Entry
import PureVeir.Compiler.Used
import PureVeir.Proof.Used.End

/-!
# The part of a module that a run can reach: the harness

`cmp P root env start read`: the module `P` and its part (`pruneMod`) are printed, parsed and verified by VeIR and run by
`interpretSym`, each from its own start memory. Shown: the functions with a body, the declarations, the bytes of the text and
the value, before and after; the names of the declarations that are left; the check `partB`, also in the other direction;
and whether the whole module, run from the start memory of its part, has the result and the memory of the part
(`used_run`). These are evaluations, not proofs. The runs are in `Runs.lean` and `Cmd.lean`, the attempts to refute the
statement in `Falsify.lean`, a theorem on one program in `Returns.lean`; these files do not depend on each other.
-/

open PureVeir.Compiler PureVeir.Proof Veir Veir.Data PureVeirTest.VeirCheck
open PureVeir.Proof.Mpn PureVeir.Proof.Mpn.BigCheck PureVeir.Proof.Used

namespace PureVeirTest.Used

/-- The block step of SHA-256 on the words in memory: the kernel on arrays. -/
def shaK : Hdl := fun args m =>
  match args.toList with
  | [.addr (.val d), .addr (.val b)] =>
    let h := (readWords m d.address.toNat 8).map UInt64.ofNat
    let w := (readWords m b.address.toNat 16).map UInt64.ofNat
    storeRet m d.address.toNat ((PureVeir.Sha256.absorb [h, w]).toList.map (·.toNat)) (argWord 0)
  | _ => .fail none

/-- `M` with the kernel on arrays. -/
def withSha {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) : ModuleEnv ctx :=
  { M with externals := fun s => if s = sym PureVeir.shaCall.kernel then some shaK else M.externals s }

abbrev Env := (ctx : WfIRContext OpCode) → OperationPtr → ModuleEnv ctx
abbrev Start := {ctx : WfIRContext OpCode} → ModuleEnv ctx → MemoryState

def startU : Start := fun M => MemoryState.ofModule M heapLimit

structure Row where
  /-- functions with a body, before and after -/
  fns : Nat × Nat
  /-- declarations, before and after -/
  decls : Nat × Nat
  /-- bytes of the text, before and after -/
  text : Nat × Nat
  /-- the values, before and after -/
  val : Nat × Nat
  /-- live heap objects that the run leaves, before and after -/
  live : Nat × Nat
  /-- the declarations that are left -/
  left : List String
  /-- `partB`, `usedB` in the other direction, the two runs from one memory agree -/
  checks : Bool × Bool × Bool
  deriving Repr, DecidableEq

/-- The bound on the operations of a block and the blocks of a function. -/
def bnd : Nat := 100000

/-- The same objects, with the same bytes in the first 4096 of each. -/
def sameMem (m m' : MemoryState) : Bool :=
  m.objects.size == m'.objects.size && m.nextBase == m'.nextBase && m.depth == m'.depth &&
  (m.objects.toList.zip m'.objects.toList).all fun (o, o') => o.base == o'.base && o.size == o'.size && o.live == o'.live &&
    (List.range (min o.size 4096)).all fun i =>
      let a := (o.base.toNat + i).toUInt64
      (m.byte a).value == (m'.byte a).value && (m.byte a).poison == (m'.byte a).poison

def cmp (P : MModule) (root : String) (env : Env) (start : Start)
    (read : MemoryState → Array RuntimeValue → Except String Nat) : Except String Row := do
  let P' := pruneMod [root] P
  let K := (usedNames [root] P).map sym
  let (ctx, op) ← parseModule P.print
  let (ctx', op') ← parseModule P'.print
  let M := env ctx op
  let M' := env ctx' op'
  let m := start M
  let m' := start M'
  let live := fun (m : MemoryState) => (PureVeirTest.RcFree.liveO 0 m).length
  let (m1, r1) ← okOf "before" (interpretSym M (sym root) #[] m)
  let (m2, r2) ← okOf "after" (interpretSym M' (sym root) #[] m')
  let (m3, r3) ← okOf "the whole module from the memory of the part" (interpretSym M (sym root) #[] m')
  let nb := fun (P : MModule) => (P.funcs.filter (!·.blocks.isEmpty)).length
  let nd := fun (P : MModule) => (P.funcs.filter (·.blocks.isEmpty)).length
  return { fns := (nb P, nb P'), decls := (nd P, nd P'), text := (P.print.utf8ByteSize, P'.print.utf8ByteSize),
           val := (← read m1 r1, ← read m2 r2), live := (live m1 - live m, live m2 - live m'),
           left := (P'.funcs.filter (·.blocks.isEmpty)).map (·.name),
           checks := (partB K bnd M M' (sym root), usedB K bnd M' M, sameMem m2 m3 && r2 == r3) }

/-- The checks hold, both values are `v`, the live objects are the same in number, and the sizes are `s`: functions,
    declarations and bytes of the text, before and after. -/
def good (r : Except String Row) (v : Nat) (s : (Nat × Nat) × (Nat × Nat) × (Nat × Nat)) : Bool :=
  match r with
  | .ok r => r.checks == (true, true, true) && r.val == (v, v) && r.live.1 == r.live.2 && (r.fns, r.decls, r.text) == s
  | .error _ => false

end PureVeirTest.Used
