module

public import PureVeir.Proof.ArrMain.Entry
public import PureVeir.Proof.ArrFront.BytSem
public import PureVeir.Proof.RcLink.Typed
public import PureVeir.Proof.ArrMain.Lit
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all PureVeir.Semantics.Builtins

/-!
# The arrays on the main heap: all functions over one base

* **`memRt_calls`**: all entries of `memCalls` meet their contracts over one base of functions, from `exclOK_emitted`
  (`Excl.lean`) and `entryOK` (`Entry.lean`);
* `decOK_decFnNA`: the `pg_dec` that `decFnNA` emits meets its contract;
* `stA_init`: the start of a run; `memRet_end`: a run that returns a number leaves only the result;
* `primRes_sval`: the results of the entries stay in the fragment of values.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR CntBound)
open PureVeir.Proof.Mpn (Wrapper layer)

attribute [local instance] rankAny

section
variable [NumM] [LiveB] {R : RtCtx} {T : MTy → TypeAttr} {E : CallOracle}

/-- The start: no counted object, no reference, no token. -/
theorem stA_init {m : MemoryState} (hinv : HeapInv m) (hb : NumM.tidy → m.objects.size ≤ LiveB.b) :
    StA [] [] [] m m [] [] :=
  ⟨(CountView.refl _ m).toD, hinv, Reu.cHeap_init m hb, fun _ h => by cases h⟩

/-- **The array functions over the base `E`**: `pg_arr_excl` and `pg_bytes_excl` call the base, the entries call both. -/
def memRt (W : Wrapper) (T : MTy → TypeAttr) (F : Nat) (E : CallOracle) : CallOracle :=
  layer W T F (layer W T F E [ArrFn.exclFn, BytFn.exclFn]) (memCalls.map MemCall.code)

/-- **The `pg_dec` that `decFnNA` emits meets its contract.** The fuel is at least 6: with less the run fails in the model
    by its bound, and the functions of a module are run at any larger fuel. -/
theorem decOK_decFnNA [HasArr] (hT : RcLink.TOK T) (hF : FreeOK E) {P : IProg} {d : MFunc} (hd : decFnNA P = .ok d)
    (fi : Nat) (hdec : ∀ a m, E (sym "pg_dec") a m = runFuncCFG T E (fi + 6) d a m) : DecOK E := by
  rw [NA.decFnNA_eq] at hd
  cases hd
  exact decOK_emitted hT hF fi fun a m => by rw [hdec, decM, ite_eq_left HasArr.yes]
end

/-- A number object is the same in the modes with and without arrays: only their field `start` is read. -/
theorem cNum_cntMode [StartM] {m : MemoryState} {e : CEnt} {n : Nat} (h : @CNum cntModeA m e n) :
    @CNum cntMode m e n := by
  cases h
  apply @CNum.mk cntMode <;> assumption

/-- **A call without arguments, of a function that meets a contract `MemRet`, that returns a number leaves nothing but the
    result.** The conclusion is that of `rcFrontP_big`. -/
theorem memRet_end [StartM] [CntBound] {R : RtCtx} [CntR R] {m : MemoryState} {k : Nat}
    {r : MemoryState × Array RuntimeValue} :
    letI : NumM := cntModeA
    letI : LiveB := ⟨m.objects.size⟩
    MemRet R [] [] [] m 0 .obj (.num k) r → RunFreed m.objects.size k r := by
  letI : NumM := cntModeA
  letI : LiveB := ⟨m.objects.size⟩
  rintro ⟨p, hr, hp, U, D, m₀, G, h, -, hrel, -⟩
  have hch : Free.CHeap U r.1 G [p] := h.heap.noTok
  have hcl : CClosed G [p] := h.closed
  have hno : NatObj cntRep m₀ p k := by
    have h1 : RObj R.arrs m₀ (.num k) (UInt64.ofNat p).toNat := hrel
    rw [UInt64.toNat_ofNat_of_lt' hp] at h1
    have h2 : NatObj R.arrs.nat m₀ p k := by simpa only [RObj] using h1
    rwa [show R.arrs.nat = cntRep from CntR.nat (R := R)] at h2
  have hpG := hcl p (by simp)
  have hnr := hch.natObj h.view hpG hno
  refine ⟨p, hp, hr, h.view.heapInv h.inv, hnr, ?_⟩
  rcases hno with ⟨hk, hpk⟩ | ⟨hk, hat⟩
  · have hpk : p = 2 * k + 1 := hpk
    exact .inl ⟨hk, hpk, fun i o hi hb hf =>
      Free.CHeapX.none_of_box trivial (fun h => nomatch h) hch (by omega) hi hb hf⟩
  · have hev := (cntRep.tag hat).2.1
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hpG.resolve_left (by omega))
    obtain ⟨c, hc, -⟩ := hch.cNum_of_at h.view he hat
    obtain ⟨-, h1, h2⟩ := Free.CHeapX.only_num trivial rfl hch he hc
    exact .inr ⟨hk, e, rfl, cNum_cntMode h1, h2⟩

/-! ## All entries -/

theorem MemCall.code_name {e : MemCall} (he : e ∈ memCalls) : e.code.name = mangle (nameStr e.name) := by
  rcases List.mem_append.1 he with he | he
  · simp only [arrMCalls, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [bytCalls, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **All entries meet their contracts over the base**, for the functions as they are and any fuel. -/
theorem memRt_calls [NumM] [HasArr] [LiveB] [CntBound] {R : RtCtx} [CntR R] {T : MTy → TypeAttr} {E : CallOracle}
    {wo : Arena.W} (hT : RcLink.TOK T) (hE : MemBase wo E) (hn : namesOK = true) (F : Nat) :
    ∀ e ∈ memCalls, MemFnOK R (memRt (fun _ f => f) T F E) e := by
  intro e he
  replace hn := of_decide_eq_true hn
  have h1 : ∀ n, n ≠ "pg_arr_excl" → n ≠ "pg_bytes_excl" →
      layer (fun _ f => f) T F E [ArrFn.exclFn, BytFn.exclFn] (sym n) = E (sym n) := fun n h h' =>
    Mpn.layer_none _ _ _ _ fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact h
      · exact h'
  have hE' : MemBase wo (layer (fun _ f => f) T F E [ArrFn.exclFn, BytFn.exclFn]) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1 _ (by decide) (by decide)]; exact hE.alloc
    · unfold FreeOK; rw [h1 _ (by decide) (by decide), h1 _ (by decide) (by decide)]; exact hE.free
    · unfold IncOK; rw [h1 _ (by decide) (by decide)]; exact hE.inc
    · unfold DecOK; rw [h1 _ (by decide) (by decide)]; exact hE.dec
  have hX : ExclOK R (layer (fun _ f => f) T F E [ArrFn.exclFn, BytFn.exclFn]) :=
    exclOK_emitted hT hE.alloc hE.free hE.inc hE.dec F fun a m =>
      congrFun (congrFun (Mpn.layer_self (fun _ f => f) T F E (f := ArrFn.exclFn) (fs := [BytFn.exclFn]) rfl) a) m
  have hY : ExclB (layer (fun _ f => f) T F E [ArrFn.exclFn, BytFn.exclFn]) :=
    exclB_emitted hT hE.alloc hE.free hE.dec F fun a m => by
      rw [Mpn.layer_other _ _ _ _ (show "pg_bytes_excl" ≠ ArrFn.exclFn.name by decide)]
      exact congrFun (congrFun (Mpn.layer_self (fun _ f => f) T F E (f := BytFn.exclFn) (fs := []) rfl) a) m
  refine entryOK hT hE' hX hY F he fun a m => ?_
  have hp : (memCalls.map MemCall.code).Pairwise fun f g => f.name ≠ g.name := by
    have := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
    rwa [List.Nodup, List.pairwise_map] at this
  unfold memRt
  rw [← MemCall.code_name he,Mpn.layer_mem _ _ _ _ hp (List.mem_map.mpr ⟨e, he, rfl⟩)]

/-- **The results of the entries stay in the fragment of values.** -/
theorem primRes_sval {e : MemCall} (he : e ∈ memCalls) {vs : List IVal} {w : IVal} (h : primRes e.name vs = some w)
    (hv : ∀ v ∈ vs, SVal v) : SVal w := by
  have hA : ∀ {a : IVal} {xs : List IVal}, a ∈ vs → arrOfI? a = some xs → ∀ x ∈ xs, SVal x := fun ha hx =>
    (SVals_iff _).mp (sVals_arr hx (hv _ ha))
  have mk : ∀ {xs : List IVal}, (∀ x ∈ xs, SVal x) → SVal (Impure.arrI xs) := fun h => sVal_arrI ((SVals_iff _).mpr h)
  rcases List.mem_append.1 he with he | he
  case inr =>
    have hn := ArrF.bytCalls_names e he
    obtain ⟨ar, g, hs⟩ := ArrF.bytSem_names (dec := bytesOfI?) (enc := Impure.bytesI) hn
    have h1 := (ArrF.bytSem_shape hs ((ArrF.primRes_byt hn hs).1 h)).2
    split at h1
    · obtain ⟨bs, rfl⟩ := h1; exact sVal_bytesI bs
    · obtain ⟨n, rfl⟩ := h1; simp [SVal]
  unfold primRes at h
  simp only [arrMCalls, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [impurePrims, arrayPrimsI, Option.orElse] at h <;> split at h <;> try (cases h; done)
  all_goals try (split at h <;> try (cases h; done))
  all_goals first
    | (cases h; exact mk (xs := []) (List.forall_mem_nil _))
    | (cases h; exact mk fun x hx => (List.eq_of_mem_replicate hx) ▸ hv _ (by simp))
    | (obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.mp h
       exact hA (by simp) hx _ (List.mem_of_getElem? h))
    | (obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp h
       have hs := hA (by simp) hx
       first
         | (simp [SVal]; done)
         | exact mk fun x hx => hs x (List.dropLast_subset _ hx)
         | exact mk fun x hx => (List.mem_append.mp hx).elim (hs x) fun h => List.mem_singleton.mp h ▸ hv _ (by simp)
         | exact mk fun x hx => (List.mem_or_eq_of_mem_set hx).elim (hs x) fun h => h ▸ hv _ (by simp)
         | (rename_i d _ i _
            rcases hi : xs[i]? with _ | y
            · exact hv d (by simp)
            · exact hs y (List.mem_of_getElem? hi)))

end PureVeir.Proof.RcMain.Free.Arr
