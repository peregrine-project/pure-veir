import PureVeirTest.BorrowRet.Count

/-!
# The two rules of the reset/reuse pass on a program

`countsN n false` and `countsN n true` (`BorrowRet/Count.lean`) run the real pass with the old rule (`RMode.jp = false`)
and with tokens across join points. `rr_counts` and `rr_counts_of` show the programs on which the counts differ and the
number of the others; `rr_ok` pins the counts of a program. These are evaluations, not proofs.
-/

open Lean Meta Elab Command
open Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink PureVeir.Proof.ArrFront
open PureVeirTest.VeirCheck PureVeirTest.RcMain PureVeirTest.RcNumR.ModRuns PureVeirTest.BorrowRet

namespace PureVeirTest.ReuseJp

/-- The runs of a program for the two rules, by the kinds of the emitter. -/
def pairsN (n : Name) : TermElabM (List (String × Except String (Counts × Counts))) := do
  let old ← countsN n false
  let new ← countsN n true
  return (old.zip new).map fun ((k, a), _, b) => (k, do return (← a, ← b))

def logPairs (ns : List Name) : TermElabM Unit := do
  let mut lines : Array String := #[]
  let mut same : Nat := 0
  let mut skip : Array String := #[]
  for n in ns do
    for (k, r) in ← pairsN n do
      match r with
      | .ok (a, b) =>
        if a = b then same := same + 1
        else lines := lines.push s!"{n} {k}\n  old {a.show}\n  new {b.show}"
      | .error e => skip := skip.push s!"{n} {k}: {e.take 60}"
  logInfo m!"{"\n".intercalate lines.toList}\nequal: {same}, different: {lines.size}, left out: {skip.size}\n{"\n".intercalate skip.toList}"

/-- `rr_counts i/k [M, …]`: as `rc_counts`. -/
elab "rr_counts " i:num "/" k:num " [" ms:ident,* "]" : command => liftTermElabM do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for m in ms.getElems do
    let some idx := env.getModuleIdx? m.getId | throwError "{m.getId} is not imported"
    for n in env.header.moduleData[idx]!.constNames do
      if ← withCurrHeartbeats (isRoot n) then roots := roots.push n
  logPairs ((roots.toList.zipIdx.filter fun q => q.2 % k.getNat == i.getNat).map (·.1))

elab "rr_counts_of " ids:ident* : command => liftTermElabM do
  logPairs (← ids.toList.mapM fun (i : Ident) => realizeGlobalConstNoOverload i)

/-- `rr_ok n a₀ a u₀ u v₀ v`: the run allocates exactly `a₀` objects with the old rule and `a` with the new one. The updates
are `u₀` and `u` with masked resets (kind `br`), `v₀` and `v` without masks (kind `brn`). No object is left alive. -/
elab "rr_ok " n:ident a₀:num a:num u₀:num u:num v₀:num v:num : command => liftTermElabM do
  let rs ← pairsN (← realizeGlobalConstNoOverload n)
  unless rs.map (·.1) == ["br", "brn"] do throwError "the kinds are {rs.map (·.1)}"
  for ((k, r), p, q) in rs.zip [(u₀.getNat, u.getNat), (v₀.getNat, v.getNat)] do
    match r with
    | .error e => throwError "{k}: {e}"
    | .ok (x, y) =>
      unless x.live == 0 && y.live == 0 && x.updates == p && x.allocs == a₀.getNat && y.updates == q &&
        y.allocs == a.getNat do throwError "{k}\n  old {x.show}\n  new {y.show}"

/-- `rr_sig n f [b, …] [c, …]`: the inferred flags of `f` in the program `n` with the old rule and with the new one, `true`
for an owned parameter. -/
elab "rr_sig " n:ident f:ident " [" bs:ident,* "]" " [" cs:ident,* "]" : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverload n
  let f ← realizeGlobalConstNoOverload f
  let (_, m, _) ← lambdaPureOf n
  let old := bs.getElems.toList.map (·.getId == `true)
  let new := cs.getElems.toList.map (·.getId == `true)
  for (jp, want) in [(false, old), (true, new)] do
    let P := (RCB.rrProg (progOfMap m) [n] (rrd := { d := false, jp })).1
    let fl := RCB.Sig.flags (RCB.inferBorrow P [n]) f
    unless fl == some want do throwError "{f}, jp {jp}: {fl}"

end PureVeirTest.ReuseJp
