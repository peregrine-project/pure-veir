import PureVeirTest.Gate.Class
import PureVeir.Proof.Gate.Source

/-!
# Programs in which a name is bound in two alternatives

`shareP p` is `p` with the numbers of the bound variables taken again in each alternative of a `cases`, as in the output of an
inliner that copies a body with its names. The checks refuse some of them. After `uqP` they accept all.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain PureVeir.Proof.RcMain.Gate PureVeir.Compiler.Uniq

namespace PureVeirTest.Gate

/-- As `uqC`, but each alternative starts with the same number. -/
partial def shareC (σ : Rn) (n : Nat) : Code .impure → Code .impure × Nat
  | .let d k =>
    let r := shareC ((d.fvarId, uN n) :: σ) (n + 1) k
    (.let { d with fvarId := uN n, value := rnL σ d.value } r.1, r.2)
  | .jp (.mk j b ps t v) k =>
    let r := shareC (rnB σ (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v
    let s := shareC ((j, uN n) :: σ) r.2 k
    (.jp (.mk (uN n) b (rnPl ps.toList (n + 1)).toArray t r.1) s.1, s.2)
  | .cases (.mk tn t x alts) =>
    let rs := alts.map fun a => match a with
      | .ctorAlt i c h => let r := shareC σ n c; (Alt.ctorAlt i r.1 h, r.2)
      | .default c => let r := shareC σ n c; (.default r.1, r.2)
      | a => (a, n)
    (.cases (.mk tn t (σ.ap x) (rs.map (·.1))), rs.foldl (fun m r => max m r.2) n)
  | c => uqC σ n c

def shareP (ds : List (Decl .impure)) : List (Decl .impure) := ds.map fun d => match d.value with
  | .code b => { d with
      params := (rnPl d.params.toList 0).toArray
      value := .code (shareC (rnB [] (declParams d) 0) d.params.size b).1 }
  | .extern _ => d

/-- The seeds whose program the checks refuse, with the parts. -/
def refused (k size n seeds : Nat) (f : List (Decl .impure) → List (Decl .impure)) : List (Nat × List String) :=
  (List.range seeds).filterMap fun i =>
    let w := (why (kd (n + i)) (f (prog k size (n + i))) mainN).map partOf
    if w.isEmpty then none else some (n + i, w)

-- without the pass the checks refuse 16 of the 24 programs (23 with the former check of the sizes)
#guard (refused 3 7 5000 24 shareP).length = 16
#guard (refused 3 7 5000 24 fun p => uqP (shareP p)).isEmpty
#guard (List.range 40).all fun i => classB eN mainN (uqP (shareP (prog 3 7 (5000 + i))))

/-- An unused join point before each `cases`, and `unreach` in place of each alternative that only returns. -/
partial def deadC : Code .impure → Code .impure
  | .let d k => .let d (deadC k)
  | .jp (.mk j b ps t v) k => .jp (.mk j b ps t (deadC v)) (deadC k)
  | .cases (.mk tn t x alts) =>
    let as := alts.map fun a => match a with
      | .ctorAlt i (.return _) h => .ctorAlt i (.unreach tobj) h
      | .ctorAlt i c h => .ctorAlt i (deadC c) h
      | .default c => .default (deadC c)
      | a => a
    .jp (.mk (v 70000) `j #[par 70001] tobj (.return (v 70001))) (.cases (.mk tn t x as))
  | c => c

def deadP (ds : List (Decl .impure)) : List (Decl .impure) := ds.map fun d => match d.value with
  | .code b => { d with value := .code (deadC b) }
  | .extern _ => d

/-! ## The class of source programs, before the pass -/

#guard freshE eN
#guard [selfTail, nested, nested2, retField [4] [1], retField [] []].all (classS mainN)
#guard (List.range 40).all fun i => classS mainN (prog 3 7 (5000 + i))
#guard (List.range 40).all fun i => classS mainN (shareP (prog 3 7 (5000 + i)))
#guard (List.range 40).all fun i => classS mainN (deadP (shareP (prog 3 7 (5000 + i))))
-- the checks refuse the source with these shapes, and accept it after the pass
#guard (refused 3 7 5000 24 fun p => deadP (shareP p)).length = 24
#guard (refused 3 7 5000 24 fun p => uqP (deadP (shareP p))).isEmpty
-- outside the class: a name without a declaration, a main function that is not there, a result of another type
#guard !classS `Gate.no (prog 3 7 5000)
#guard !classS mainN [decl mainN [] (.let (lt 1 (.fap `Gate.no #[.fvar (v 0)])) (.return (v 1)))]
#guard !classS mainN [decl mainN [] (.let (lt 1 (app2 ``Nat.beq 0 0) u8) (.return (v 1)))]

end PureVeirTest.Gate
