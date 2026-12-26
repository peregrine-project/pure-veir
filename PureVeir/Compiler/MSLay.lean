module

public import PureVeir.Compiler.MS

/-!
# The layout of MS code in a CFG of `MOp` blocks

`Lay bs env R L A pre t`: the terminator `t` of a structured block of the region `R`, whose
operations so far are `pre`, is laid out in the flat blocks `bs` (an `MFunc`'s blocks) in the flat
block with label `L` and block arguments `A`; `env` holds the labels of the enclosing levels, the
innermost first. It extends the relation of WASM-0's calibration sketch
(`proof/Wasm/sketch/Flatten.lean` of lean-to-lambdabox) to `MOp` blocks with block arguments
(`MArg`), `branchIf` as `condBr`, `branchTable` as `switch`, `ifte`, returns and `unreachable`;
calls are straight-line operations (`MOp.call`, `MOp.callInd`) and stay in the operations.

* A block **starts** a flat block (`Lay bs env R b.label b.args b.ops b.term`): the flat block has
  the block's label and arguments, and its operations begin with the block's operations.
* `block r [] succ` may be laid out **inline**: the entry block of `r` (without arguments) continues
  the current flat block (the emitter's layout of a join point and of the nest of `cases`); or by a
  jump: the current flat block ends with `br` to the entry of `r` (the flattening's layout).
* `loop r inputs`: the current flat block ends with `br` to the entry of `r` with `inputs`, which
  starts a flat block (the loop header).
* `branchIf c k args els elsArgs`: the flat block ends with `condBr c` to the `k`-th level's label
  and to `els`, which starts a flat block; or, when `els` is a block `branch k₂ a₂` without
  arguments and operations, with `condBr c` to the `k`-th and the `k₂`-th levels' labels (a
  threaded else: WasmSSA's `branch_if` followed by `branch` in the else block, one flat edge).
* The successor of `block`/`ifte` and the else block of `branchIf` are looked up in the region
  (`SRegion.find?`) and start flat blocks.

`layB` is the decidable check (with fuel), `layB_sound` its soundness; `LayF`/`layFB` lift both to
functions (distinct flat labels, the entry block first); `flatten_lay`: the flattening of a
well-labelled structured function (`WellLabelled`) lays it out.
-/

@[expose] public section

namespace PureVeir.Compiler

/-- A flat block. -/
abbrev mb (L : String) (A : List MArg) (pre : Array MOp) (t : MTerm) : MBlock :=
  { label := L, args := A, ops := pre, term := t }

/-- **The layout relation** (see the module docstring). -/
inductive Lay (bs : List MBlock) :
    List String → List SBlock → String → List MArg → Array MOp → STerm → Prop
  | ret {env R L A pre v} : mb L A pre (.ret v) ∈ bs → Lay bs env R L A pre (.ret v)
  | unreachable {env R L A pre} : mb L A pre .unreachable ∈ bs →
      Lay bs env R L A pre .unreachable
  | branch {env R L A pre k args} : k < env.length →
      mb L A pre (.br (env.getD k "") args) ∈ bs → Lay bs env R L A pre (.branch k args)
  | branchIf {env R L A pre c k args els elsArgs b} : k < env.length →
      mb L A pre (.condBr c (env.getD k "") args els elsArgs) ∈ bs →
      SRegion.find? R els = some b → Lay bs env R b.label b.args b.ops b.term →
      Lay bs env R L A pre (.branchIf c k args els elsArgs)
  | branchIfThr {env R L A pre c k args els k₂ a₂} : k < env.length → k₂ < env.length →
      mb L A pre (.condBr c (env.getD k "") args (env.getD k₂ "") a₂) ∈ bs →
      SRegion.find? R els = some (.mk els [] #[] (.branch k₂ a₂)) →
      Lay bs env R L A pre (.branchIf c k args els [])
  | branchTable {env R L A pre v ty cases dflt} : dflt < env.length →
      (∀ p ∈ cases, p.2 < env.length) →
      mb L A pre (.switch v ty (env.getD dflt "") (cases.map fun p => (p.1, env.getD p.2 ""))) ∈ bs →
      Lay bs env R L A pre (.branchTable v ty cases dflt)
  | blockIn {env R L A pre e rest succ b} : e.args = [] →
      Lay bs (succ :: env) (e :: rest) L A (pre ++ e.ops) e.term →
      SRegion.find? R succ = some b → Lay bs env R b.label b.args b.ops b.term →
      Lay bs env R L A pre (.block (.mk (e :: rest)) [] succ)
  | blockJmp {env R L A pre e rest inputs succ b} : mb L A pre (.br e.label inputs) ∈ bs →
      Lay bs (succ :: env) (e :: rest) e.label e.args e.ops e.term →
      SRegion.find? R succ = some b → Lay bs env R b.label b.args b.ops b.term →
      Lay bs env R L A pre (.block (.mk (e :: rest)) inputs succ)
  | loop {env R L A pre e rest inputs} : mb L A pre (.br e.label inputs) ∈ bs →
      Lay bs (e.label :: env) (e :: rest) e.label e.args e.ops e.term →
      Lay bs env R L A pre (.loop (.mk (e :: rest)) inputs)
  | ifte {env R L A pre c et ts ee es succ b} :
      mb L A pre (.condBr c et.label [] ee.label []) ∈ bs →
      Lay bs (succ :: env) (et :: ts) et.label et.args et.ops et.term →
      Lay bs (succ :: env) (ee :: es) ee.label ee.args ee.ops ee.term →
      SRegion.find? R succ = some b → Lay bs env R b.label b.args b.ops b.term →
      Lay bs env R L A pre (.ifte c (.mk (et :: ts)) (.mk (ee :: es)) succ)

/-- **The layout of a function**: same name and signature, distinct flat labels, and the entry
    block of the body starts the first flat block (a declaration: no blocks on either side). -/
def LayF (f : MFunc) (s : SFunc) : Prop :=
  f.name = s.name ∧ f.params = s.params ∧ f.ret = s.ret ∧ (f.blocks.map (·.label)).Nodup ∧
  match s.body.blocks with
  | [] => f.blocks = []
  | e :: rest => f.blocks.head?.map (·.label) = some e.label ∧
      Lay f.blocks [] (e :: rest) e.label e.args e.ops e.term

/-! ## The check -/

mutual
/-- The number of blocks of the regions of a terminator. -/
def countT : STerm → Nat
  | .block (.mk bs) _ _ => countBs bs
  | .loop (.mk bs) _ => countBs bs
  | .ifte _ (.mk ts) (.mk es) _ => countBs ts + countBs es
  | _ => 0
/-- The number of blocks of a list of blocks and of their regions. -/
def countBs : List SBlock → Nat
  | [] => 0
  | .mk _ _ _ t :: bs => 1 + countT t + countBs bs
end

/-- **The check of `Lay`**, with fuel (the depth of the recursion); deterministic: `block` inline
    unless the flat block ends with `br` to the region's entry, `branchIf` threaded unless the flat
    `condBr`'s else target is `els`. -/
def layB (bs : List MBlock) :
    Nat → List String → List SBlock → String → List MArg → Array MOp → STerm → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, env, R, L, A, pre, t =>
    match t with
    | .ret v => decide (mb L A pre (.ret v) ∈ bs)
    | .unreachable => decide (mb L A pre .unreachable ∈ bs)
    | .branch k args => decide (k < env.length) && decide (mb L A pre (.br (env.getD k "") args) ∈ bs)
    | .branchIf c k args els elsArgs =>
      decide (k < env.length) &&
      match SRegion.find? R els with
      | none => false
      | some b =>
        if decide (mb L A pre (.condBr c (env.getD k "") args els elsArgs) ∈ bs) then
          layB bs n env R b.label b.args b.ops b.term
        else
          match b with
          | .mk l [] o (.branch k₂ a₂) =>
            decide (l = els) && decide (o = #[]) && decide (elsArgs = []) && decide (k₂ < env.length) &&
            decide (mb L A pre (.condBr c (env.getD k "") args (env.getD k₂ "") a₂) ∈ bs)
          | _ => false
    | .branchTable v ty cases dflt =>
      decide (dflt < env.length) && cases.all (fun p => decide (p.2 < env.length)) &&
      decide (mb L A pre (.switch v ty (env.getD dflt "") (cases.map fun p => (p.1, env.getD p.2 ""))) ∈ bs)
    | .block (.mk []) _ _ => false
    | .block (.mk (e :: rest)) inputs succ =>
      (if decide (mb L A pre (.br e.label inputs) ∈ bs) then
        layB bs n (succ :: env) (e :: rest) e.label e.args e.ops e.term
      else
        decide (inputs = []) && decide (e.args = []) &&
        layB bs n (succ :: env) (e :: rest) L A (pre ++ e.ops) e.term) &&
      match SRegion.find? R succ with
      | none => false
      | some b => layB bs n env R b.label b.args b.ops b.term
    | .loop (.mk []) _ => false
    | .loop (.mk (e :: rest)) inputs =>
      decide (mb L A pre (.br e.label inputs) ∈ bs) &&
      layB bs n (e.label :: env) (e :: rest) e.label e.args e.ops e.term
    | .ifte c (.mk (et :: ts)) (.mk (ee :: es)) succ =>
      decide (mb L A pre (.condBr c et.label [] ee.label []) ∈ bs) &&
      layB bs n (succ :: env) (et :: ts) et.label et.args et.ops et.term &&
      layB bs n (succ :: env) (ee :: es) ee.label ee.args ee.ops ee.term &&
      match SRegion.find? R succ with
      | none => false
      | some b => layB bs n env R b.label b.args b.ops b.term
    | .ifte _ _ _ _ => false

/-- The check of a function (fuel: one more than the number of structured blocks). -/
def layFB (f : MFunc) (s : SFunc) : Bool :=
  decide (f.name = s.name) && decide (f.params = s.params) && decide (f.ret = s.ret) &&
  decide ((f.blocks.map (·.label)).Nodup) &&
  match s.body.blocks with
  | [] => decide (f.blocks = [])
  | e :: rest => decide (f.blocks.head?.map (·.label) = some e.label) &&
      layB f.blocks (countBs (e :: rest) + 1) [] (e :: rest) e.label e.args e.ops e.term

/-! ## Well-labelled structured code -/

mutual
/-- The labels of the blocks of the regions of a terminator. -/
def labelsT : STerm → List String
  | .block (.mk bs) _ _ => labelsBs bs
  | .loop (.mk bs) _ => labelsBs bs
  | .ifte _ (.mk ts) (.mk es) _ => labelsBs ts ++ labelsBs es
  | _ => []
/-- The labels of a list of blocks and of their regions, in the flattening's order. -/
def labelsBs : List SBlock → List String
  | [] => []
  | .mk l _ _ t :: bs => l :: labelsT t ++ labelsBs bs
end

mutual
/-- The references of a terminator under `d` levels, in a block followed by the blocks `post` of
    its region: levels below `d`, regions not empty, successors and else blocks among `post`. -/
def wlT (d : Nat) (post : List SBlock) : STerm → Bool
  | .ret _ | .unreachable => true
  | .branch k _ => decide (k < d)
  | .branchIf _ k _ els _ => decide (k < d) && (SRegion.find? post els).isSome
  | .branchTable _ _ cases dflt => decide (dflt < d) && cases.all (fun p => decide (p.2 < d))
  | .block (.mk bs) _ succ => !bs.isEmpty && wlBs (d + 1) bs && (SRegion.find? post succ).isSome
  | .loop (.mk bs) _ => !bs.isEmpty && wlBs (d + 1) bs
  | .ifte _ (.mk ts) (.mk es) succ =>
    !ts.isEmpty && !es.isEmpty && wlBs (d + 1) ts && wlBs (d + 1) es &&
      (SRegion.find? post succ).isSome
/-- `wlT` of every block of a list, with the blocks after it. -/
def wlBs (d : Nat) : List SBlock → Bool
  | [] => true
  | .mk _ _ _ t :: bs => wlT d bs t && wlBs d bs
end

/-- **A well-labelled structured function**: distinct labels, levels in range, non-empty regions,
    and each successor and else block a later block of its region. -/
def WellLabelled (s : SFunc) : Prop :=
  (labelsBs s.body.blocks).Nodup ∧ wlBs 0 s.body.blocks = true

end PureVeir.Compiler
