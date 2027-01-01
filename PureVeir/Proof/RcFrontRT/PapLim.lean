module

public import PureVeir.Proof.RcFrontRT.ApplyFull
public import PureVeir.Proof.RcFrontRT.PapMain
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The closures of a checked program over the ideal runtime

* `applySpecT_limI`: `pg_apply_1` returns on a closure that gets its last argument, over `limI`, for each function of which a checked program builds
  closures. A run of the function that builds or applies a closure has the price `2 ^ 64`, so this is about runs that do not.
* **`papMain_limI`**: a function that builds one closure and returns it (`PapMain`) returns over `limI`, if the memory has the symbol of the closure.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof
open PureVeir.Proof.RcMain (fueled rcNames_sound)
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcMain.Free.Reu (rtRN tabR_none tabR_look tagsRB)
open PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcLink (TOK)
open PureVeir.Proof.RcNumR (limI limP_runsInc limP_runsDec limP_alloc limP_tab idealB_mono limI_freeOK limI_keepF)
open PureVeir.Proof.Mpn.Cnt (cntStart)
attribute [local instance] rankAny cntStart cntMode

variable {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name}
  {T : MTy → Veir.TypeAttr} {B : Nat}

/-- What the code of a function of the table returns, the oracle returns at its symbol. -/
theorem limI_run (hfr : FragR dr ss F Yv Cs Bs) {s : String} {fn : MFunc} (hs : s ∈ namesR dr ss Cs Bs) (hm : (sym s, fn) ∈ tableR dr ss Cs Bs)
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : runFuncCFG T (limI T B (tableR dr ss Cs Bs)) 0 fn a m = .ok r) : limI T B (tableR dr ss Cs Bs) (sym s) a m = .ok r := by
  obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.names _ hs).1
  exact limP_tab (idealB_mono B) n1 n2 n3 n4 (fun N => tabR_look hfr (tableR_fst dr ss Cs Bs) N hm) h

theorem applySpecT_limI [LiveB] {lim base : Nat} (hT : TOK T) (hB : lim ≤ B)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) (htag : tagsRB dr = true)
    (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs) {g : Name} (hg : g ∈ Cs) {n : Nat} (hn : arR dr ss g = n + 1) (N : Nat) :
    letI := xR ss
    ApplySpecT ⟨lim, base⟩ (rtRN dr ss) (progR dr ss) (limI T B (tableR dr ss Cs Bs)) (appBud (budF (progR dr ss) g))
      (fun vc vx => ∃ us, vc = .pap g us ∧ us.length = n ∧ PreE (progR dr ss) Cs (arR dr ss) N g (us ++ [vx])) := by
  letI := xR ss
  have hfr := rcFragR_sound h
  have hfst := tableR_fst dr ss Cs Bs
  have hr : RcNumR.MonoC (Loop.Conv.idealB T B) := idealB_mono B
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hTp⟩ := id hT.ptr
  obtain ⟨hgd, -, hlt, hF⟩ := hfr.clo g hg
  have hcs := fun b => @callSpecCB_total dr ss F Yv Cs Bs _ ⟨lim, b⟩ T (tableR dr ss Cs Bs) B hT hB h hcomp htag hbig hfst
    (fun d hd => List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))
    (fun f hf => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩)))))
    (fun s hs => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))) N g hgd
  refine applySpecT_full rfl hT8 hT32 hT16 hTp (limP_runsInc hr) (limP_runsDec hr)
    (fun ps m r q _ h1 _ => limI_run hfr (s := "pg_apply_1") (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
      (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)) h1)
    (limI_freeOK hT B fun N => tabR_none hfst hbig N) (limI_keepF B _) (by omega) hn (by rw [← hn]; exact ((typR_of_check hfr).clos g hg).2.2.1) fun b => ?_
  refine cloSpecT_of_callSpec ⟨lim, b⟩ hTp (Nat.succ_pos n) (fun p q m r h1 _ => ?_) ?_
  · exact limI_run hfr (s := mangle (nameStr g) ++ "._clo") (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, by rw [hn]⟩))) h1
  · have := hcs b; rw [hF, hn] at this; exact @CallSpecCB.toS _ _ _ ⟨lim, b⟩ _ _ _ _ _ _ _ this

/-- **A function that builds one closure and returns it returns over the ideal runtime**, within `papCost 0`. -/
theorem papMain_limI [LiveB] [LimB] (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    {f g : Name} {fd : Decl .impure} {d : LetDecl .impure} (hf : f ∈ dr.map (·.name)) (hm : PapMain (progR dr ss) f g fd d) (hg : g ∈ Cs)
    {K U G : List CEnt} {Tx : List Nat} {k : Bud} {m m₀ : MemoryState} {D : List Nat}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hgl : GlobalsOK m₀) (hsym : (m₀.globals[(rtRN dr ss).cloSym g]?).isSome)
    (hch : CHeap K U m G Tx) (hcl : CClosed G Tx) (hb : Fits G Tx (papCost 0 + k) m) :
    OkOrFail (limI T B (tableR dr ss Cs Bs) (sym (mangle (nameStr f))) #[] m) fun r => RetOK (rtRN dr ss) K G Tx m₀ k (.pap g []) r := by
  have hfr := rcFragR_sound h
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hf
  obtain ⟨d', hm', hd', hn, b, tys, D'⟩ := hfr.decl d₀ hd₀
  cases hd'.symm.trans hm.decl
  cases D'.val.symm.trans hm.val
  obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcomp fd hm')
  have hc : ∃ ms', Compiler.compileDecl (progR dr ss) {} fd false = .ok (fn, ms') := by
    unfold compCR at hfn
    split at hfn
    · rename_i fn' ms' hc; cases hfn; exact ⟨ms', hc⟩
    · cases hfn
  obtain ⟨ms', hc⟩ := hc
  obtain ⟨-, ⟨gd, ps, hsig⟩, -, hps⟩ := (typR_of_check hfr).clos g hg
  obtain ⟨-, hpos, hlt, -⟩ := hfr.clo g hg
  have hl := hps _ _ hsig
  obtain ⟨r, h1, h2⟩ := papMain_run (T := T) (call := limI T B (tableR dr ss Cs Bs)) (limP_alloc (idealB_mono B)) hm D'.res D'.self hc hsig rfl
    hl (Nat.lt_trans hlt (by decide)) (by omega) hv hinv hgl hsym hch hcl hb 0
  refine ⟨r, ?_, h2⟩
  rw [← hn]
  exact limI_run hfr (List.mem_append_left _ (List.mem_map.2 ⟨fd, hm', rfl⟩)) (List.mem_append_left _ (List.mem_map.2 ⟨fd, hm', by rw [hfn]; rfl⟩)) h1

end PureVeir.Proof.RcRet.Tok
