import PureVeirTest.MainNonVacuity
import PureVeir.Compiler.RC

/-!
# The RC fragment is not vacuous

The pass `RC.rcDecl` applied to the declarations of the whole-program `dsRec` (`joinShared_t`, with a join
point shared by two alternatives) inserts four `inc`/`dec` instructions (`#eval`), and every
declaration of the result is in the fragment `CodeOKB true` (`declBB true`, decided by the kernel):
the premises of `compileDecl_cfg_correctT` and `compileDecl_loop_correctT` at `rcOn = true` hold
for the pass's output (`rec_rc_codeOK`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeirTest.MainNonVacuity

namespace PureVeirTest.RCNonVacuity

/-- The number of `inc`/`dec` instructions of a body. -/
partial def nRC : Code .impure → Nat
  | .let _ k => nRC k
  | .jp d k => nRC d.value + nRC k
  | .cases cs => cs.alts.toList.foldl (fun a alt => a + nRC alt.getCode) 0
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => 1 + nRC k
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => nRC k
  | _ => 0

/-- The declarations of `dsRec` after the pass. -/
def dsRecRC : List (Decl .impure) := dsRec.map (RC.rcDecl (IProg.ofDecls dsRec))

-- `[0, 0, 0, 3, 0, 1]`: the pass inserts four instructions.
#guard dsRecRC.map (fun d => match d.value with | .code b => nRC b | _ => 0) = [0, 0, 0, 3, 0, 1]

theorem rec_rc_frag : dsRecRC.all
    (declBB true (rtOf dsRec (compiled dsRec rootRec).widths) (RC.rcProg (IProg.ofDecls dsRec))) = true := by
  decide +kernel

/-- Every declaration of the pass's output satisfies the fragment premises at `rcOn = true`. -/
theorem rec_rc_codeOK : ∀ d ∈ dsRecRC,
    ∃ body tys rt, d.value = .code body ∧ d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧
      rtyOf d.type = .ok rt ∧ ∃ (Γ : Ctx) (Δ : FVarId → Option (List RTy)),
        (∀ j (h1 : j < d.params.size) (h2 : j < tys.length), Γ d.params[j].fvarId = some tys[j]) ∧
        ((hasSelfTail d.name body = true ∧ CodeOKB true (rtOf dsRec (compiled dsRec rootRec).widths)
            (RC.rcProg (IProg.ofDecls dsRec)) (some (d.name, tys)) Δ rt Γ body) ∨
         (hasSelfTail d.name body = false ∧ CodeOKB true (rtOf dsRec (compiled dsRec rootRec).widths)
            (RC.rcProg (IProg.ofDecls dsRec)) none Δ rt Γ body)) := by
  intro d hd
  exact declBB_sound (List.all_eq_true.mp rec_rc_frag d hd)

/- `compileProg` succeeds on the pass's output (the knot's functions; `#eval`). -/
#eval match compileProg (RC.rcProg (IProg.ofDecls dsRec)) [rootRec] with
  | .ok C => s!"ok: {C.module.funcs.length} functions"
  | .error e => s!"error: {repr e}"

end PureVeirTest.RCNonVacuity
