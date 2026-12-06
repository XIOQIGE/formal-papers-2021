module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.AWPP
public import Papers.arxiv_2108_11454.AffineTM
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import CslibFrontier.Computability.Complexity.Classes.SharpP
import CslibFrontier.Computability.Complexity.Classes.SharpP.Characterization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 7 (`AffTM = AWPP`): Reverse Inclusion and Non-Vacuity Witness

This module completes the proof of **Theorem 7** (`main.tex:255-257`, originally due to
Lee & Selby 2016) of Ciarán M. Gilligan-Lee, *"Computation in a general physical setting"*
(`arXiv:2108.11454`), by constructing an explicit four-phase rational-weight Affine Turing
Machine realizing every `AWPP` language, yielding both `AffTMClass = AWPP encBits` and
`AffTMClassRational = AWPP encBits`, together with a concrete negative-weight non-vacuity witness.

## Main definitions

* `Papers.arxiv_2108_11454.headTrueAffTM`: a concrete `0`-work-tape proper efficient rational
  AffTM with genuine negative weights `(1, -1/2, 1/2)`.

## Main results

* `Papers.arxiv_2108_11454.awpp_subset_afftm_rational`: every language in `AWPP` is decided
  with bounded error by an efficient proper AffTM with rational transition weights.
* `Papers.arxiv_2108_11454.afftm_eq_awpp`, `Papers.arxiv_2108_11454.afftm_rational_eq_awpp`:
  **Theorem 7** (`main.tex:255-257`).
* `Papers.arxiv_2108_11454.headTrueAffTM_witness`: unconditional non-vacuity witness.
-/

public section

namespace Papers.arxiv_2108_11454

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM
open scoped BigOperators

/-! ### Part 1: Four-phase rational AffTM realizing `AWPP` -/

/-- Disjoint control states for the four-phase rational AffTM realizing an `AWPP` language:
1. `prep`: run the deterministic tidy machine writing `1^{p(|x|)}` on tape `tapP`.
2. `halve`: scan `1^{p(|x|)}` on `tapP`, branching `(1/2, 1/2)` per bit to multiply by
   `2^{-p(|x|)}`.
3. `split`: branch with weights `(+1, -1, +1)` into `M₁`, `M₂`, and a halting reject sink.
4. `run1` / `run2`: simulate counting machines `M₁` / `M₂` with weight `+1` per action plus
   a `(1 - d)` halting reject sink. -/
private inductive CombineState (Sp S₁ S₂ : Type) where
  | prep (s : Sp)
  | halve
  | split
  | run1 (s : S₁)
  | run2 (s : S₂)

private instance instFiniteCombineState {Sp S₁ S₂ : Type} [Finite Sp] [Finite S₁] [Finite S₂] :
    Finite (CombineState Sp S₁ S₂) := by
  let e : CombineState Sp S₁ S₂ ≃ Sp ⊕ Unit ⊕ Unit ⊕ S₁ ⊕ S₂ :=
    { toFun := fun
        | .prep s => .inl s
        | .halve => .inr (.inl ())
        | .split => .inr (.inr (.inl ()))
        | .run1 s => .inr (.inr (.inr (.inl s)))
        | .run2 s => .inr (.inr (.inr (.inr s)))
      invFun := fun
        | .inl s => .prep s
        | .inr (.inl ()) => .halve
        | .inr (.inr (.inl ())) => .split
        | .inr (.inr (.inr (.inl s))) => .run1 s
        | .inr (.inr (.inr (.inr s))) => .run2 s
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by
        rcases s with s | ⟨⟩ | ⟨⟩ | s | s <;> rfl }
  exact Finite.of_equiv _ e.symm

/-- A halting rejecting action (emits `false` and enters `none`), guaranteeing `output ≠ [true]`. -/
private def rejectAction (K : ℕ) (S : Type) : Turing.Action K Bool S where
  inputTape := 0
  workTapes := fun _ => (none, 0)
  output := some false
  state := none

private theorem apply_rejectAction_halted {K : ℕ} {S : Type} {x : List Bool}
    (cfg : Cfg K Bool S x) : ((rejectAction K S).apply cfg).Halted := rfl

private theorem apply_rejectAction_output_ne {K : ℕ} {S : Type} {x : List Bool}
    (cfg : Cfg K Bool S x) : ((rejectAction K S).apply cfg).output ≠ [true] := by
  intro heq
  have hlast : ((rejectAction K S).apply cfg).output.getLast? = some false := by
    simp [rejectAction, List.getLast?_append]
  rw [heq] at hlast
  simp at hlast

/-- A pure state-change no-op action (moves no heads, writes nothing, emits nothing). -/
private def jumpAction (K : ℕ) {S : Type} (q : S) : Turing.Action K Bool S where
  inputTape := 0
  workTapes := fun _ => (none, 0)
  output := none
  state := some q

private theorem apply_jumpAction {K : ℕ} {S : Type} {x : List Bool} (q : S)
    (cfg : Cfg K Bool S x) :
    (jumpAction K q).apply cfg = cfg.withState (some q) := by
  apply Cfg.ext
  · simp [jumpAction]
  · simp [jumpAction]
  · funext i z; simp [jumpAction]
  · funext i; simp [jumpAction]
  · simp [jumpAction]

/-- Move a single work tape `tap` one cell right without writing, staying in state `q`. -/
private def moveRightAction {K : ℕ} {S : Type} (tap : Fin K) (q : S) : Turing.Action K Bool S where
  inputTape := 0
  workTapes := fun j => if j = tap then (none, 1) else (none, 0)
  output := none
  state := some q

/-- Relabel the successor state of an action. -/
private def mapActionState {K : ℕ} {S S' : Type} (f : Option S → Option S')
    (act : Turing.Action K Bool S) : Turing.Action K Bool S' where
  inputTape := act.inputTape
  workTapes := act.workTapes
  output := act.output
  state := f act.state

private theorem apply_mapActionState {K : ℕ} {S S' : Type} {x : List Bool}
    (f : Option S → Option S') (act : Turing.Action K Bool S)
    (cfg : Cfg K Bool S x) (g : Option S → Option S') :
    (mapActionState f act).apply (cfg.mapState g) = (act.apply cfg).mapState f := by
  apply Cfg.ext
  · simp [mapActionState]
  · simp [mapActionState]
  · funext i z
    simp only [Cfg.mapState_workTapes, Action.apply_workTapes, mapActionState]
    cases h : (act.workTapes i).1 <;> simp [Function.update]
  · funext i; simp [mapActionState]
  · simp [mapActionState]

private theorem cfg_mapState_inputSymbol {K : ℕ} {S S' : Type} {x : List Bool}
    (f : Option S → Option S') (cfg : Cfg K Bool S x) :
    (cfg.mapState f).inputSymbol = cfg.inputSymbol := rfl

private theorem cfg_mapState_workTapeSymbols {K : ℕ} {S S' : Type} {x : List Bool}
    (f : Option S → Option S') (cfg : Cfg K Bool S x) :
    (cfg.mapState f).workTapeSymbols = cfg.workTapeSymbols := rfl

private theorem list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (l.length + 1) => f (a :: l)[i])).symm

/-- The four-phase rational AffTM built from a deterministic `outputToWord` machine `tmP`
and two tape-extended counting machines `M₁'`, `M₂'`. -/
private noncomputable def combineAffTM {K : ℕ} {Sp S₁ S₂ : Type}
    (tmP : MultiTapeTM K Bool Sp) (tapP : Fin K)
    (M₁' : MultiTapeCTM K Bool S₁) (M₂' : MultiTapeCTM K Bool S₂) :
    AffTM K (CombineState Sp S₁ S₂) where
  initial := .prep tmP.q₀
  tr q a w :=
    match q with
    | .prep s =>
      let act := tmP.tr s a w
      [(mapActionState (fun o => some (o.elim .halve .prep)) act, 1)]
    | .halve =>
      if w tapP = some true then
        [(moveRightAction tapP .halve, (1 : ℝ) / 2), (rejectAction K _, (1 : ℝ) / 2)]
      else
        [(jumpAction K .split, 1)]
    | .split =>
      [(jumpAction K (.run1 M₁'.initial), 1),
       (jumpAction K (.run2 M₂'.initial), -1),
       (rejectAction K _, 1)]
    | .run1 s =>
      let acts := (M₁'.tr s a w Empty.elim).map MultiTapeMachine.Action.emptyOracleEquiv
      (acts.map fun act => (mapActionState (Option.map .run1) act, (1 : ℝ))) ++
        [(rejectAction K _, 1 - (acts.length : ℝ))]
    | .run2 s =>
      let acts := (M₂'.tr s a w Empty.elim).map MultiTapeMachine.Action.emptyOracleEquiv
      (acts.map fun act => (mapActionState (Option.map .run2) act, (1 : ℝ))) ++
        [(rejectAction K _, 1 - (acts.length : ℝ))]
  tr_sum_one q a w := by
    cases q with
    | prep s => simp
    | halve =>
      split_ifs <;> norm_num
    | split => norm_num
    | run1 s =>
      simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_map]
      have h1 : (List.map (fun _ => (1 : ℝ)) (M₁'.tr s a w Empty.elim)).sum =
          ((M₁'.tr s a w Empty.elim).length : ℝ) := by
        rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]
      rw [h1]
      ring
    | run2 s =>
      simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_map]
      have h1 : (List.map (fun _ => (1 : ℝ)) (M₂'.tr s a w Empty.elim)).sum =
          ((M₂'.tr s a w Empty.elim).length : ℝ) := by
        rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]
      rw [h1]
      ring

private theorem combineAffTM_rational {K : ℕ} {Sp S₁ S₂ : Type}
    (tmP : MultiTapeTM K Bool Sp) (tapP : Fin K)
    (M₁' : MultiTapeCTM K Bool S₁) (M₂' : MultiTapeCTM K Bool S₂) :
    (combineAffTM tmP tapP M₁' M₂').HasRationalWeights := by
  intro q a w ⟨iv, hiv⟩
  change ∃ r : ℚ, ((combineAffTM tmP tapP M₁' M₂').tr q a w)[iv].2 = r
  set p := ((combineAffTM tmP tapP M₁' M₂').tr q a w)[iv]
  have hmem : p ∈ (combineAffTM tmP tapP M₁' M₂').tr q a w := List.getElem_mem hiv
  cases q with
  | prep s =>
    simp only [combineAffTM, List.mem_singleton] at hmem
    exact ⟨1, by rw [hmem]; norm_num⟩
  | halve =>
    by_cases hw : w tapP = some true
    · simp only [combineAffTM, hw, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | hmem <;> exact ⟨1 / 2, by rw [hmem]; norm_num⟩
    · simp only [combineAffTM, hw, ↓reduceIte, List.mem_singleton] at hmem
      exact ⟨1, by rw [hmem]; norm_num⟩
  | split =>
    simp only [combineAffTM, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hmem | hmem | hmem
    · exact ⟨1, by rw [hmem]; norm_num⟩
    · exact ⟨-1, by rw [hmem]; norm_num⟩
    · exact ⟨1, by rw [hmem]; norm_num⟩
  | run1 s =>
    simp only [combineAffTM, List.mem_append, List.mem_map, List.mem_singleton] at hmem
    rcases hmem with ⟨_, _, hmem⟩ | hmem
    · exact ⟨1, by rw [← hmem]; norm_num⟩
    · exact ⟨1 - (((M₁'.tr s a w Empty.elim).map
        MultiTapeMachine.Action.emptyOracleEquiv).length : ℚ), by rw [hmem]; push_cast; rfl⟩
  | run2 s =>
    simp only [combineAffTM, List.mem_append, List.mem_map, List.mem_singleton] at hmem
    rcases hmem with ⟨_, _, hmem⟩ | hmem
    · exact ⟨1, by rw [← hmem]; norm_num⟩
    · exact ⟨1 - (((M₂'.tr s a w Empty.elim).map
        MultiTapeMachine.Action.emptyOracleEquiv).length : ℚ), by rw [hmem]; push_cast; rfl⟩

/-- Phase 4 (`run1`): `combineAffTM` faithfully simulates `M₁'` on `.run1` states. -/
private theorem combineAffTM_run1 {K : ℕ} {Sp S₁ S₂ : Type} {x : List Bool}
    (tmP : MultiTapeTM K Bool Sp) (tapP : Fin K)
    (M₁' : MultiTapeCTM K Bool S₁) (M₂' : MultiTapeCTM K Bool S₂) (t : ℕ) :
    ∀ cfg : Cfg K Bool S₁ x,
      ((combineAffTM tmP tapP M₁' M₂').acceptWeightAt t (cfg.mapState (Option.map .run1)) =
        (M₁'.acceptCount t cfg : ℝ)) ∧
      (M₁'.HaltsWithin t cfg →
        (combineAffTM tmP tapP M₁' M₂').toCTM.HaltsWithin t (cfg.mapState (Option.map .run1))) := by
  induction t with
  | zero =>
    intro cfg
    constructor
    · rw [AffTM.acceptWeightAt_zero]
      cases hs : cfg.state with
      | none =>
        have hc : M₁'.acceptCount 0 cfg = if cfg.output == [true] then 1 else 0 := by
          rw [MultiTapeCTM.acceptCount, MultiTapeCTM.HaltsWithin.branchCount_eq_countP
            (.halt hs), MultiTapeCTM.runList_zero]
          simp
        rw [hc]
        by_cases ho : (cfg.output == [true]) = true <;> simp [hs, ho]
      | some s =>
        have hc : M₁'.acceptCount 0 cfg = 0 := by
          rw [MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList, MultiTapeCTM.runList_zero]
          simp [hs]
        simp [hs, hc]
    · intro hhalt
      cases hhalt with
      | halt hh => exact .halt (Option.map_eq_none_iff.mpr hh)
  | succ t ih =>
    intro cfg
    cases hs : cfg.state with
    | none =>
      have hmap_halted :
          (cfg.mapState (Option.map (CombineState.run1 (Sp := Sp) (S₂ := S₂)))).Halted := by
        change (cfg.mapState (Option.map (CombineState.run1 (Sp := Sp) (S₂ := S₂)))).state = none
        simp [hs]
      constructor
      · rw [AffTM.acceptWeightAt_halted _ hmap_halted (t + 1)]
        have hc : M₁'.acceptCount (t + 1) cfg = if cfg.output == [true] then 1 else 0 := by
          rw [MultiTapeCTM.acceptCount, MultiTapeCTM.HaltsWithin.branchCount_eq_countP
            (.halt hs), MultiTapeCTM.runList_halted M₁' hs (t + 1)]
          simp
        rw [hc]
        by_cases ho : (cfg.output == [true]) = true <;> simp [ho]
      · intro _; exact .halt hmap_halted
    | some s =>
      have hms : (cfg.mapState (Option.map (CombineState.run1 (Sp := Sp) (S₂ := S₂)))).state =
          some (.run1 s) := by
        simp [hs]
      have hacts_eq : (M₁'.tr s cfg.inputSymbol cfg.workTapeSymbols Empty.elim).map
          MultiTapeMachine.Action.emptyOracleEquiv = M₁'.actions cfg := by
        simp [MultiTapeCTM.actions, hs]
      have htr1 : (combineAffTM tmP tapP M₁' M₂').tr (.run1 s) cfg.inputSymbol
          cfg.workTapeSymbols =
          ((M₁'.actions cfg).map fun act => (mapActionState (Option.map .run1) act, (1 : ℝ))) ++
            [(rejectAction K _, 1 - ((M₁'.actions cfg).length : ℝ))] := by
        simp only [combineAffTM, hacts_eq]
      constructor
      · rw [AffTM.acceptWeightAt_succ_some _ t _ hms, cfg_mapState_inputSymbol,
          cfg_mapState_workTapeSymbols, htr1]
        simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [AffTM.acceptWeightAt_halted_of_output_ne _ (apply_rejectAction_halted _)
          (apply_rejectAction_output_ne _) t, mul_zero, add_zero]
        rw [MultiTapeCTM.acceptCount, MultiTapeCTM.branchCount_succ M₁' _ cfg t s hs,
          Nat.cast_sum, list_map_sum_eq_fin_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [one_mul, apply_mapActionState]
        exact (ih ((M₁'.actions cfg)[idx].apply cfg)).1
      · intro hhalt
        have hnonempty : (combineAffTM tmP tapP M₁' M₂').toCTM.actions
            (cfg.mapState (Option.map CombineState.run1)) ≠ [] :=
          (combineAffTM tmP tapP M₁' M₂').toCTM_nonblocking.actions_ne_nil _ (by simp [hs])
        refine .step hnonempty fun idx => ?_
        have hacts_comb : (combineAffTM tmP tapP M₁' M₂').toCTM.actions
            (cfg.mapState (Option.map CombineState.run1)) =
            ((M₁'.actions cfg).map (mapActionState (Option.map .run1))) ++
              [rejectAction K _] := by
          rw [AffTM.toCTM_actions_some _ _ hms, cfg_mapState_inputSymbol,
            cfg_mapState_workTapeSymbols, htr1]
          simp [List.map_map, Function.comp_def]
        have hidx_lt_comb : idx.val <
            (((M₁'.actions cfg).map (mapActionState (Option.map (CombineState.run1
              (Sp := Sp) (S₂ := S₂))))) ++ [rejectAction K _]).length := by
          simpa [hacts_comb] using idx.isLt
        have hget : ((combineAffTM tmP tapP M₁' M₂').toCTM.actions
            (cfg.mapState (Option.map CombineState.run1)))[idx] =
            (((M₁'.actions cfg).map (mapActionState (Option.map .run1))) ++
              [rejectAction K _])[idx.val]'hidx_lt_comb := by
          have hq := congrArg (·[idx.val]?) hacts_comb
          rw [List.getElem?_eq_getElem idx.isLt, List.getElem?_eq_getElem hidx_lt_comb] at hq
          exact Option.some.inj hq
        rw [hget]
        by_cases hlt : idx.val < (M₁'.actions cfg).length
        · rw [List.getElem_append_left (by simpa using hlt), List.getElem_map,
            apply_mapActionState]
          cases hhalt with
          | halt hh =>
            have hnone : cfg.state = none := hh
            rw [hs] at hnone
            cases hnone
          | step _ hnext =>
            exact (ih ((M₁'.actions cfg)[idx.val].apply cfg)).2 (hnext ⟨idx.val, hlt⟩)
        · have heq : idx.val = (M₁'.actions cfg).length := by
            simp only [List.length_append, List.length_map, List.length_singleton] at hidx_lt_comb
            omega
          rw [List.getElem_append_right (by simp [heq])]
          simp only [List.length_map, heq, Nat.sub_self, List.getElem_cons_zero]
          exact .halt (apply_rejectAction_halted _)

/-- Phase 4 (`run2`): `combineAffTM` faithfully simulates `M₂'` on `.run2` states. -/
private theorem combineAffTM_run2 {K : ℕ} {Sp S₁ S₂ : Type} {x : List Bool}
    (tmP : MultiTapeTM K Bool Sp) (tapP : Fin K)
    (M₁' : MultiTapeCTM K Bool S₁) (M₂' : MultiTapeCTM K Bool S₂) (t : ℕ) :
    ∀ cfg : Cfg K Bool S₂ x,
      ((combineAffTM tmP tapP M₁' M₂').acceptWeightAt t (cfg.mapState (Option.map .run2)) =
        (M₂'.acceptCount t cfg : ℝ)) ∧
      (M₂'.HaltsWithin t cfg →
        (combineAffTM tmP tapP M₁' M₂').toCTM.HaltsWithin t (cfg.mapState (Option.map .run2))) := by
  induction t with
  | zero =>
    intro cfg
    constructor
    · rw [AffTM.acceptWeightAt_zero]
      cases hs : cfg.state with
      | none =>
        have hc : M₂'.acceptCount 0 cfg = if cfg.output == [true] then 1 else 0 := by
          rw [MultiTapeCTM.acceptCount, MultiTapeCTM.HaltsWithin.branchCount_eq_countP
            (.halt hs), MultiTapeCTM.runList_zero]
          simp
        rw [hc]
        by_cases ho : (cfg.output == [true]) = true <;> simp [hs, ho]
      | some s =>
        have hc : M₂'.acceptCount 0 cfg = 0 := by
          rw [MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList, MultiTapeCTM.runList_zero]
          simp [hs]
        simp [hs, hc]
    · intro hhalt
      cases hhalt with
      | halt hh => exact .halt (Option.map_eq_none_iff.mpr hh)
  | succ t ih =>
    intro cfg
    cases hs : cfg.state with
    | none =>
      have hmap_halted :
          (cfg.mapState (Option.map (CombineState.run2 (Sp := Sp) (S₁ := S₁)))).Halted := by
        change (cfg.mapState (Option.map (CombineState.run2 (Sp := Sp) (S₁ := S₁)))).state = none
        simp [hs]
      constructor
      · rw [AffTM.acceptWeightAt_halted _ hmap_halted (t + 1)]
        have hc : M₂'.acceptCount (t + 1) cfg = if cfg.output == [true] then 1 else 0 := by
          rw [MultiTapeCTM.acceptCount, MultiTapeCTM.HaltsWithin.branchCount_eq_countP
            (.halt hs), MultiTapeCTM.runList_halted M₂' hs (t + 1)]
          simp
        rw [hc]
        by_cases ho : (cfg.output == [true]) = true <;> simp [ho]
      · intro _; exact .halt hmap_halted
    | some s =>
      have hms : (cfg.mapState (Option.map (CombineState.run2 (Sp := Sp) (S₁ := S₁)))).state =
          some (.run2 s) := by
        simp [hs]
      have hacts_eq : (M₂'.tr s cfg.inputSymbol cfg.workTapeSymbols Empty.elim).map
          MultiTapeMachine.Action.emptyOracleEquiv = M₂'.actions cfg := by
        simp [MultiTapeCTM.actions, hs]
      have htr2 : (combineAffTM tmP tapP M₁' M₂').tr (.run2 s) cfg.inputSymbol
          cfg.workTapeSymbols =
          ((M₂'.actions cfg).map fun act => (mapActionState (Option.map .run2) act, (1 : ℝ))) ++
            [(rejectAction K _, 1 - ((M₂'.actions cfg).length : ℝ))] := by
        simp only [combineAffTM, hacts_eq]
      constructor
      · rw [AffTM.acceptWeightAt_succ_some _ t _ hms, cfg_mapState_inputSymbol,
          cfg_mapState_workTapeSymbols, htr2]
        simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [AffTM.acceptWeightAt_halted_of_output_ne _ (apply_rejectAction_halted _)
          (apply_rejectAction_output_ne _) t, mul_zero, add_zero]
        rw [MultiTapeCTM.acceptCount, MultiTapeCTM.branchCount_succ M₂' _ cfg t s hs,
          Nat.cast_sum, list_map_sum_eq_fin_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [one_mul, apply_mapActionState]
        exact (ih ((M₂'.actions cfg)[idx].apply cfg)).1
      · intro hhalt
        have hnonempty : (combineAffTM tmP tapP M₁' M₂').toCTM.actions
            (cfg.mapState (Option.map CombineState.run2)) ≠ [] :=
          (combineAffTM tmP tapP M₁' M₂').toCTM_nonblocking.actions_ne_nil _ (by simp [hs])
        refine .step hnonempty fun idx => ?_
        have hacts_comb : (combineAffTM tmP tapP M₁' M₂').toCTM.actions
            (cfg.mapState (Option.map CombineState.run2)) =
            ((M₂'.actions cfg).map (mapActionState (Option.map .run2))) ++
              [rejectAction K _] := by
          rw [AffTM.toCTM_actions_some _ _ hms, cfg_mapState_inputSymbol,
            cfg_mapState_workTapeSymbols, htr2]
          simp [List.map_map, Function.comp_def]
        have hidx_lt_comb : idx.val <
            (((M₂'.actions cfg).map (mapActionState (Option.map (CombineState.run2
              (Sp := Sp) (S₁ := S₁))))) ++ [rejectAction K _]).length := by
          simpa [hacts_comb] using idx.isLt
        have hget : ((combineAffTM tmP tapP M₁' M₂').toCTM.actions
            (cfg.mapState (Option.map CombineState.run2)))[idx] =
            (((M₂'.actions cfg).map (mapActionState (Option.map .run2))) ++
              [rejectAction K _])[idx.val]'hidx_lt_comb := by
          have hq := congrArg (·[idx.val]?) hacts_comb
          rw [List.getElem?_eq_getElem idx.isLt, List.getElem?_eq_getElem hidx_lt_comb] at hq
          exact Option.some.inj hq
        rw [hget]
        by_cases hlt : idx.val < (M₂'.actions cfg).length
        · rw [List.getElem_append_left (by simpa using hlt), List.getElem_map,
            apply_mapActionState]
          cases hhalt with
          | halt hh =>
            have hnone : cfg.state = none := hh
            rw [hs] at hnone
            cases hnone
          | step _ hnext =>
            exact (ih ((M₂'.actions cfg)[idx.val].apply cfg)).2 (hnext ⟨idx.val, hlt⟩)
        · have heq : idx.val = (M₂'.actions cfg).length := by
            simp only [List.length_append, List.length_map, List.length_singleton] at hidx_lt_comb
            omega
          rw [List.getElem_append_right (by simp [heq])]
          simp only [List.length_map, heq, Nat.sub_self, List.getElem_cons_zero]
          exact .halt (apply_rejectAction_halted _)

/-- Phase 2 (`halve`): scanning `m` remaining `true` cells on `tapP` multiplies the acceptance
weight by `(1 / 2) ^ m` and lands in `.split` with head at `n` and all other tapes untouched. -/
private theorem combineAffTM_halve {K : ℕ} {Sp S₁ S₂ : Type} {x : List Bool}
    (tmP : MultiTapeTM K Bool Sp) (tapP : Fin K)
    (M₁' : MultiTapeCTM K Bool S₁) (M₂' : MultiTapeCTM K Bool S₂)
    (n : ℕ) (tRem : ℕ) :
    ∀ (m : ℕ) (_hm : m ≤ n) (cfg : Cfg K Bool (CombineState Sp S₁ S₂) x),
      cfg.state = some .halve →
      cfg.workTapes tapP = tapeOfList (List.replicate n true) →
      cfg.workTapePos tapP = ((n - m : ℕ) : ℤ) →
      let cfgEnd : Cfg K Bool (CombineState Sp S₁ S₂) x :=
        { cfg with
          state := some .split
          workTapePos := Function.update cfg.workTapePos tapP (n : ℤ) }
      ((combineAffTM tmP tapP M₁' M₂').acceptWeightAt (m + 1 + tRem) cfg =
        (1 / 2 : ℝ) ^ m * (combineAffTM tmP tapP M₁' M₂').acceptWeightAt tRem cfgEnd) ∧
      ((combineAffTM tmP tapP M₁' M₂').toCTM.HaltsWithin tRem cfgEnd →
        (combineAffTM tmP tapP M₁' M₂').toCTM.HaltsWithin (m + 1 + tRem) cfg) := by
  intro m
  induction m with
  | zero =>
    intro _ cfg hst htap hpos
    dsimp only
    have hread : cfg.workTapeSymbols tapP = none := by
      change cfg.workTapes tapP (cfg.workTapePos tapP) = none
      simp only [htap, hpos, Nat.sub_zero, tapeOfList_ofNat,
        List.getElem?_eq_none (by simp : (List.replicate n true).length ≤ n)]
    have hne : cfg.workTapeSymbols tapP ≠ some true := by rw [hread]; simp
    have hcfgEnd : (jumpAction K (CombineState.split (Sp := Sp) (S₁ := S₁) (S₂ := S₂))).apply cfg =
        { cfg with
          state := some .split
          workTapePos := Function.update cfg.workTapePos tapP (n : ℤ) } := by
      rw [apply_jumpAction]
      apply Cfg.ext
      · rfl
      · rfl
      · rfl
      · funext i; by_cases hi : i = tapP
        · subst hi; simpa using hpos
        · simp [hi]
      · rfl
    constructor
    · rw [zero_add, add_comm 1 tRem, AffTM.acceptWeightAt_succ_some _ tRem cfg hst]
      simp [combineAffTM, hne, hcfgEnd]
    · intro hhalt
      rw [zero_add, add_comm 1 tRem]
      have hne_acts := (combineAffTM tmP tapP M₁' M₂').toCTM_nonblocking.actions_ne_nil cfg
        (by simp [hst])
      refine .step hne_acts fun idx => ?_
      have hacts : (combineAffTM tmP tapP M₁' M₂').toCTM.actions cfg = [jumpAction K .split] := by
        rw [AffTM.toCTM_actions_some _ cfg hst]
        simp [combineAffTM, hne]
      have hidx0 : idx.val = 0 := by
        have hlt_idx : idx.val < 1 := by simpa [hacts] using idx.isLt
        omega
      have hact : ((combineAffTM tmP tapP M₁' M₂').toCTM.actions cfg)[idx] =
          jumpAction K .split := by
        have hget : ((combineAffTM tmP tapP M₁' M₂').toCTM.actions cfg)[idx.val]? =
            some (jumpAction K .split) := by rw [hidx0, hacts]; rfl
        rw [List.getElem?_eq_getElem idx.isLt] at hget
        exact Option.some.inj hget
      rw [hact, hcfgEnd]
      exact hhalt
  | succ m ih =>
    intro hm cfg hst htap hpos
    have hlt : n - (m + 1) < n := by omega
    have hread : cfg.workTapeSymbols tapP = some true := by
      have hlt_rep : n - (m + 1) < (List.replicate n true).length := by simpa using hlt
      change cfg.workTapes tapP (cfg.workTapePos tapP) = some true
      simp only [htap, hpos, tapeOfList_ofNat,
        List.getElem?_eq_getElem hlt_rep, List.getElem_replicate]
    let actH : Action K Bool (CombineState Sp S₁ S₂) := moveRightAction tapP .halve
    let cfgNext := actH.apply cfg
    have hnext_st : cfgNext.state = some .halve := rfl
    have hnext_tap : cfgNext.workTapes tapP = tapeOfList (List.replicate n true) := by
      simpa [cfgNext, actH, moveRightAction] using htap
    have hnext_pos : cfgNext.workTapePos tapP = ((n - m : ℕ) : ℤ) := by
      simp only [cfgNext, actH, Action.apply_workTapePos, moveRightAction, ↓reduceIte, hpos]
      have hcast1 : ((1 : SignType) : ℤ) = 1 := rfl
      rw [hcast1]
      have : n - (m + 1) + 1 = n - m := by omega
      exact_mod_cast this
    have hcfgEnd_eq :
        ({ cfgNext with
          state := some .split
          workTapePos := Function.update cfgNext.workTapePos tapP (n : ℤ) } :
          Cfg K Bool (CombineState Sp S₁ S₂) x) =
        { cfg with
          state := some .split
          workTapePos := Function.update cfg.workTapePos tapP (n : ℤ) } := by
      apply Cfg.ext
      · rfl
      · simp [cfgNext, actH, moveRightAction]
      · funext j z
        by_cases hj : j = tapP <;> simp [cfgNext, actH, moveRightAction, hj]
      · funext j
        by_cases hj : j = tapP
        · subst hj; simp [Function.update_self]
        · simp [cfgNext, actH, moveRightAction, hj]
      · simp [cfgNext, actH, moveRightAction]
    have hstep_ih := ih (by omega) cfgNext hnext_st hnext_tap hnext_pos
    dsimp only at hstep_ih ⊢
    rw [hcfgEnd_eq] at hstep_ih
    have htime : m + 1 + 1 + tRem = (m + 1 + tRem) + 1 := by omega
    have htrH : (combineAffTM tmP tapP M₁' M₂').tr .halve cfg.inputSymbol cfg.workTapeSymbols =
        [(moveRightAction tapP .halve, (1 : ℝ) / 2), (rejectAction K _, (1 : ℝ) / 2)] := by
      simp [combineAffTM, hread]
    constructor
    · rw [htime, AffTM.acceptWeightAt_succ_some _ (m + 1 + tRem) cfg hst, htrH]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [AffTM.acceptWeightAt_halted_of_output_ne _ (apply_rejectAction_halted _)
        (apply_rejectAction_output_ne _) (m + 1 + tRem), mul_zero, add_zero]
      change (1 / 2 : ℝ) * (combineAffTM tmP tapP M₁' M₂').acceptWeightAt (m + 1 + tRem) cfgNext = _
      rw [hstep_ih.1, pow_succ', mul_assoc]
    · intro hhalt
      rw [htime]
      have hne_acts := (combineAffTM tmP tapP M₁' M₂').toCTM_nonblocking.actions_ne_nil cfg
        (by simp [hst])
      refine .step hne_acts fun idx => ?_
      have hacts : (combineAffTM tmP tapP M₁' M₂').toCTM.actions cfg =
          [moveRightAction tapP .halve, rejectAction K _] := by
        rw [AffTM.toCTM_actions_some _ cfg hst]
        simp [combineAffTM, hread]
      have hidx_cases : idx.val = 0 ∨ idx.val = 1 := by
        have hlt_idx : idx.val < 2 := by simpa [hacts] using idx.isLt
        omega
      rcases hidx_cases with h0 | h1
      · have hact : ((combineAffTM tmP tapP M₁' M₂').toCTM.actions cfg)[idx] =
            moveRightAction tapP .halve := by
          have hget : ((combineAffTM tmP tapP M₁' M₂').toCTM.actions cfg)[idx.val]? =
              some (moveRightAction tapP .halve) := by rw [h0, hacts]; rfl
          rw [List.getElem?_eq_getElem idx.isLt] at hget
          exact Option.some.inj hget
        rw [hact]
        exact hstep_ih.2 hhalt
      · have hact : ((combineAffTM tmP tapP M₁' M₂').toCTM.actions cfg)[idx] =
            rejectAction K _ := by
          have hget : ((combineAffTM tmP tapP M₁' M₂').toCTM.actions cfg)[idx.val]? =
              some (rejectAction K _) := by rw [h1, hacts]; rfl
          rw [List.getElem?_eq_getElem idx.isLt] at hget
          exact Option.some.inj hget
        rw [hact]
        exact .halt (apply_rejectAction_halted _)

/-- Phase 1 (`prep`): if the deterministic machine `tmP` halts at `cfgEnd` within `t` steps,
then `combineAffTM` transitions deterministically with weight `1` into
`cfgEnd.withState (some .halve)` in some `t₀ ≤ t` steps. -/
private theorem combineAffTM_prep {K : ℕ} {Sp S₁ S₂ : Type} {x : List Bool}
    (tmP : MultiTapeTM K Bool Sp) (tapP : Fin K)
    (M₁' : MultiTapeCTM K Bool S₁) (M₂' : MultiTapeCTM K Bool S₂) (t : ℕ) :
    ∀ (cfg : Cfg K Bool Sp x) (cfgEnd : Cfg K Bool Sp x),
      cfg.state.isSome →
      tmP.runFrom cfg t = cfgEnd →
      cfgEnd.state = none →
      ∃ t₀ ≤ t,
        (combineAffTM tmP tapP M₁' M₂').runWeighted t₀ (cfg.mapState (Option.map .prep)) =
          [(cfgEnd.withState (some .halve), 1)] := by
  induction t with
  | zero =>
    intro cfg cfgEnd hsome hrun hend
    have h0 : cfg = cfgEnd := hrun
    subst h0
    simp [hend] at hsome
  | succ t ih =>
    intro cfg cfgEnd hsome hrun hend
    cases hs : cfg.state with
    | none => simp [hs] at hsome
    | some s =>
      have hrun_step : tmP.runFrom (tmP.step cfg) t = cfgEnd := by
        simpa [MultiTapeTM.runFrom, Function.iterate_succ_apply] using hrun
      rw [MultiTapeTM.step_of_state hs] at hrun_step
      set cfg1 := (tmP.tr s cfg.inputSymbol cfg.workTapeSymbols).apply cfg
      have hms : (cfg.mapState (Option.map (CombineState.prep (S₁ := S₁) (S₂ := S₂)))).state =
          some (.prep s) := by
        simp [hs]
      have hone : (combineAffTM tmP tapP M₁' M₂').runWeighted 1
          (cfg.mapState (Option.map .prep)) =
          [(cfg1.mapState (fun o => some (o.elim .halve .prep)), 1)] := by
        rw [AffTM.runWeighted_succ_some _ 0 _ hms, cfg_mapState_inputSymbol,
          cfg_mapState_workTapeSymbols]
        simp only [combineAffTM, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          AffTM.runWeighted_zero, List.map_cons, List.map_nil, mul_one, apply_mapActionState]
        rfl
      cases hs1 : cfg1.state with
      | none =>
        have hfix : ∀ m, tmP.runFrom cfg1 m = cfg1 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [MultiTapeTM.runFrom_succ, ihm, MultiTapeTM.step_of_halt hs1]
        rw [hfix t] at hrun_step
        subst hrun_step
        refine ⟨1, Nat.succ_le_succ (Nat.zero_le t), ?_⟩
        rw [hone]
        congr 1
        refine Prod.ext ?_ rfl
        apply Cfg.ext
        · simp [hs1]
        · rfl
        · rfl
        · rfl
        · rfl
      | some s1 =>
        obtain ⟨t₀, ht₀, hwt₀⟩ := ih cfg1 cfgEnd (by simp [hs1]) hrun_step hend
        refine ⟨1 + t₀, by omega, ?_⟩
        rw [AffTM.runWeighted_add _ 1 t₀, hone]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, one_mul]
        have hmap_eq : cfg1.mapState
            (fun o => some (o.elim (CombineState.halve (Sp := Sp) (S₁ := S₁) (S₂ := S₂))
              CombineState.prep)) =
            cfg1.mapState (Option.map CombineState.prep) := by
          apply Cfg.ext
          · simp [hs1]
          · rfl
          · rfl
          · rfl
          · rfl
        rw [hmap_eq, hwt₀]
        simp

/-- **Backward direction of Theorem 7 (`main.tex:255-257`)**: every language in `AWPP` is decided
with bounded error by an efficient proper AffTM with rational transition weights. -/
theorem awpp_subset_afftm_rational : AWPP encBits ⊆ AffTMClassRational := by
  rintro L ⟨g, hg, p, hL⟩
  obtain ⟨f₁, hf₁, f₂, hf₂, hg_eq⟩ := mem_GapP.mp hg
  obtain ⟨k₁, S₁, hfin₁, M₁, clock₁, hnon₁, hM₁⟩ := mem_SharpP_iff_exists_machine.mp hf₁
  obtain ⟨k₂, S₂, hfin₂, M₂, clock₂, hnon₂, hM₂⟩ := mem_SharpP_iff_exists_machine.mp hf₂
  have hp_comp : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encUnary :=
    (ComputableInPolyTime.unary_eval p).comp ComputableInPolyTime.length_bits
  obtain ⟨c, d, kp, Sp, hfinp, tmp, htmp⟩ := Internal.NormalForm.polyTime hp_comp
  let K : ℕ := (kp + 1) + max k₁ k₂
  let eP : Fin (kp + 1) ↪ Fin K := Fin.castAddEmb (max k₁ k₂)
  let e₁ : Fin k₁ ↪ Fin K :=
    (Fin.castLEEmb (le_max_left k₁ k₂)).trans (Fin.natAddEmb (kp + 1))
  let e₂ : Fin k₂ ↪ Fin K :=
    (Fin.castLEEmb (le_max_right k₁ k₂)).trans (Fin.natAddEmb (kp + 1))
  let tapP : Fin K := eP (Fin.last kp)
  let tmP : MultiTapeTM K Bool (Sp ⊕ RewindWorkState) := tmp.outputToWord.extendTapes eP
  let M₁' : MultiTapeCTM K Bool S₁ := M₁.extendTapes e₁
  let M₂' : MultiTapeCTM K Bool S₂ := M₂.extendTapes e₂
  let M : AffTM K (CombineState (Sp ⊕ RewindWorkState) S₁ S₂) := combineAffTM tmP tapP M₁' M₂'
  let polyPrep : Polynomial ℕ :=
    Polynomial.C c * (Polynomial.X + 1) ^ d + p + Polynomial.C 2
  let totalClock : Polynomial ℕ :=
    polyPrep + (p + 1) + 1 + (clock₁ + clock₂)
  have hmain : ∀ x : List Bool,
      M.HaltsWithin (totalClock.eval x.length) x ∧
      M.acceptWeight totalClock x = (g x : ℝ) / (2 : ℝ) ^ (p.eval x.length) := by
    intro x
    set n := p.eval x.length
    set tPrep := c * (x.length + 1) ^ d + n + 2
    set tSub := clock₁.eval x.length + clock₂.eval x.length
    have hpolyPrep : polyPrep.eval x.length = tPrep := by
      simp [polyPrep, tPrep, n]
    have htotalClock : totalClock.eval x.length = tPrep + (n + 1) + 1 + tSub := by
      simp [totalClock, hpolyPrep, tSub, n]
    have htrans := (htmp x).outputToWord_onTape (e := eP) (V := tapP) rfl
    have hrunP_exists := (transformsTapes_iff_runFrom.mp htrans) x (fun _ => []) [] ⟨rfl, rfl⟩
    rcases hrunP_exists with ⟨ws', em, hrunP, ⟨rfl, rfl⟩, -⟩
    have hrunP' : tmP.runFrom (Cfg.init tmP.q₀ x) tPrep =
        wordsCfg x none (Function.update (fun _ => []) tapP (List.replicate n true)) [] := by
      rw [Cfg.init_eq_wordsCfg]
      simpa only [List.nil_append, encBits_apply, encUnary_apply, List.length_replicate,
        tPrep, tmP, n] using hrunP
    obtain ⟨t₀, ht₀_le, hprep_wt⟩ := combineAffTM_prep tmP tapP M₁' M₂' tPrep
      (Cfg.init tmP.q₀ x)
      (wordsCfg x none (Function.update (fun _ => []) tapP (List.replicate n true)) [])
      (by simp) hrunP' rfl
    set cfgHalve : Cfg K Bool (CombineState (Sp ⊕ RewindWorkState) S₁ S₂) x :=
      (wordsCfg x none (Function.update (fun _ => []) tapP (List.replicate n true)) []).withState
        (some .halve)
    have hinit_map : (Cfg.init (k := K) tmP.q₀ x).mapState (Option.map CombineState.prep) =
        Cfg.init (k := K) M.initial x := by
      apply Cfg.ext <;> rfl
    rw [hinit_map] at hprep_wt
    have hhalve_st : cfgHalve.state = some .halve := rfl
    have hhalve_tap : cfgHalve.workTapes tapP = tapeOfList (List.replicate n true) := by
      funext z; simp [cfgHalve]
    have hhalve_pos : cfgHalve.workTapePos tapP = ((n - n : ℕ) : ℤ) := by
      simp [cfgHalve]
    have hhalve := combineAffTM_halve tmP tapP M₁' M₂' n (1 + tSub) n le_rfl cfgHalve
      hhalve_st hhalve_tap hhalve_pos
    dsimp only at hhalve
    set cfgSplit : Cfg K Bool (CombineState (Sp ⊕ RewindWorkState) S₁ S₂) x :=
      { cfgHalve with
        state := some .split
        workTapePos := Function.update cfgHalve.workTapePos tapP (n : ℤ) }
    have he₁_ne : ∀ i : Fin k₁, e₁ i ≠ tapP := fun i h => by
      have hv : (e₁ i).val = tapP.val := congrArg Fin.val h
      have h1 : (e₁ i).val = (kp + 1) + i.val := rfl
      have h2 : tapP.val = kp := rfl
      omega
    have he₂_ne : ∀ i : Fin k₂, e₂ i ≠ tapP := fun i h => by
      have hv : (e₂ i).val = tapP.val := congrArg Fin.val h
      have h1 : (e₂ i).val = (kp + 1) + i.val := rfl
      have h2 : tapP.val = kp := rfl
      omega
    let cfg1_base : Cfg K Bool S₁ x :=
      ((M₁.initialConfig x).embed e₁ cfgSplit.workTapes cfgSplit.workTapePos).tapes
    let cfg2_base : Cfg K Bool S₂ x :=
      ((M₂.initialConfig x).embed e₂ cfgSplit.workTapes cfgSplit.workTapePos).tapes
    have hjump1 : (jumpAction K (CombineState.run1 M₁'.initial)).apply cfgSplit =
        cfg1_base.mapState (Option.map .run1) := by
      rw [apply_jumpAction]
      apply Cfg.ext
      · simp [cfg1_base, MultiTapeMachine.Config.embed,
          MultiTapeTM.embed, MultiTapeMachine.initialConfig, M₁']
      · simp [cfg1_base, MultiTapeMachine.Config.embed,
          MultiTapeTM.embed, MultiTapeMachine.initialConfig, cfgSplit, cfgHalve]
      · funext j z
        simp only [Cfg.withState_workTapes, Cfg.mapState_workTapes, cfg1_base,
          MultiTapeMachine.Config.embed, MultiTapeTM.embed]
        by_cases hmem : j ∈ Set.range e₁
        · rcases hmem with ⟨i, rfl⟩
          rw [MultiTapeTM.partialInv_embed]
          simp [MultiTapeMachine.initialConfig, cfgSplit, cfgHalve,
            Function.update_of_ne (he₁_ne i), tapeOfList_nil]
        · rw [MultiTapeTM.partialInv_eq_none e₁ hmem]
      · funext j
        simp only [Cfg.withState_workTapePos, Cfg.mapState_workTapePos, cfg1_base,
          MultiTapeMachine.Config.embed, MultiTapeTM.embed]
        by_cases hmem : j ∈ Set.range e₁
        · rcases hmem with ⟨i, rfl⟩
          rw [MultiTapeTM.partialInv_embed]
          simp [MultiTapeMachine.initialConfig, cfgSplit, cfgHalve,
            Function.update_of_ne (he₁_ne i)]
        · rw [MultiTapeTM.partialInv_eq_none e₁ hmem]
      · simp [cfg1_base, MultiTapeMachine.Config.embed,
          MultiTapeTM.embed, MultiTapeMachine.initialConfig, cfgSplit, cfgHalve]
    have hjump2 : (jumpAction K (CombineState.run2 M₂'.initial)).apply cfgSplit =
        cfg2_base.mapState (Option.map .run2) := by
      rw [apply_jumpAction]
      apply Cfg.ext
      · simp [cfg2_base, MultiTapeMachine.Config.embed,
          MultiTapeTM.embed, MultiTapeMachine.initialConfig, M₂']
      · simp [cfg2_base, MultiTapeMachine.Config.embed,
          MultiTapeTM.embed, MultiTapeMachine.initialConfig, cfgSplit, cfgHalve]
      · funext j z
        simp only [Cfg.withState_workTapes, Cfg.mapState_workTapes, cfg2_base,
          MultiTapeMachine.Config.embed, MultiTapeTM.embed]
        by_cases hmem : j ∈ Set.range e₂
        · rcases hmem with ⟨i, rfl⟩
          rw [MultiTapeTM.partialInv_embed]
          simp [MultiTapeMachine.initialConfig, cfgSplit, cfgHalve,
            Function.update_of_ne (he₂_ne i), tapeOfList_nil]
        · rw [MultiTapeTM.partialInv_eq_none e₂ hmem]
      · funext j
        simp only [Cfg.withState_workTapePos, Cfg.mapState_workTapePos, cfg2_base,
          MultiTapeMachine.Config.embed, MultiTapeTM.embed]
        by_cases hmem : j ∈ Set.range e₂
        · rcases hmem with ⟨i, rfl⟩
          rw [MultiTapeTM.partialInv_embed]
          simp [MultiTapeMachine.initialConfig, cfgSplit, cfgHalve,
            Function.update_of_ne (he₂_ne i)]
        · rw [MultiTapeTM.partialInv_eq_none e₂ hmem]
      · simp [cfg2_base, MultiTapeMachine.Config.embed,
          MultiTapeTM.embed, MultiTapeMachine.initialConfig, cfgSplit, cfgHalve]
    have hhalt1 : M₁'.HaltsWithin tSub cfg1_base := by
      have h1 : M₁'.HaltsWithin (clock₁.eval x.length) cfg1_base :=
        MultiTapeCTM.HaltsWithin.embed hnon₁ e₁ (M₁.initialConfig x)
          cfgSplit.workTapes cfgSplit.workTapePos (clock₁.eval x.length) (hM₁ x).1
      exact h1.mono (Nat.le_add_right _ _)
    have hhalt2 : M₂'.HaltsWithin tSub cfg2_base := by
      have h2 : M₂'.HaltsWithin (clock₂.eval x.length) cfg2_base :=
        MultiTapeCTM.HaltsWithin.embed hnon₂ e₂ (M₂.initialConfig x)
          cfgSplit.workTapes cfgSplit.workTapePos (clock₂.eval x.length) (hM₂ x).1
      exact h2.mono (Nat.le_add_left _ _)
    have hacc1 : M₁'.acceptCount tSub cfg1_base = f₁ x := by
      have h1 : M₁'.HaltsWithin (clock₁.eval x.length) cfg1_base :=
        MultiTapeCTM.HaltsWithin.embed hnon₁ e₁ (M₁.initialConfig x)
          cfgSplit.workTapes cfgSplit.workTapePos (clock₁.eval x.length) (hM₁ x).1
      rw [MultiTapeCTM.acceptCount, MultiTapeCTM.HaltsWithin.branchCount_eq_countP hhalt1,
        MultiTapeCTM.runList_add_of_halted M₁' (clock₁.eval x.length) (clock₂.eval x.length)
          cfg1_base (fun c hc => h1.halted_of_mem_runList hc),
        ← MultiTapeCTM.HaltsWithin.branchCount_eq_countP (verdict := fun o => o == [true]) h1,
        MultiTapeCTM.branchCount_embed]
      exact (hM₁ x).2
    have hacc2 : M₂'.acceptCount tSub cfg2_base = f₂ x := by
      have h2 : M₂'.HaltsWithin (clock₂.eval x.length) cfg2_base :=
        MultiTapeCTM.HaltsWithin.embed hnon₂ e₂ (M₂.initialConfig x)
          cfgSplit.workTapes cfgSplit.workTapePos (clock₂.eval x.length) (hM₂ x).1
      rw [MultiTapeCTM.acceptCount, MultiTapeCTM.HaltsWithin.branchCount_eq_countP hhalt2,
        show tSub = clock₂.eval x.length + clock₁.eval x.length by omega,
        MultiTapeCTM.runList_add_of_halted M₂' (clock₂.eval x.length) (clock₁.eval x.length)
          cfg2_base (fun c hc => h2.halted_of_mem_runList hc),
        ← MultiTapeCTM.HaltsWithin.branchCount_eq_countP (verdict := fun o => o == [true]) h2,
        MultiTapeCTM.branchCount_embed]
      exact (hM₂ x).2
    have hsplit_halt : M.toCTM.HaltsWithin (1 + tSub) cfgSplit := by
      rw [add_comm 1 tSub]
      have hne := M.toCTM_nonblocking.actions_ne_nil cfgSplit (by simp [cfgSplit])
      refine .step hne fun idx => ?_
      have hacts : M.toCTM.actions cfgSplit =
          [jumpAction K (.run1 M₁'.initial), jumpAction K (.run2 M₂'.initial),
           rejectAction K _] := by
        rw [AffTM.toCTM_actions_some _ cfgSplit rfl]
        simp [M, combineAffTM]
      have hi : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 := by
        have hlt_idx : idx.val < 3 := by simpa [hacts] using idx.isLt
        omega
      rcases hi with h0 | h1 | h2
      · have hact : (M.toCTM.actions cfgSplit)[idx] = jumpAction K (.run1 M₁'.initial) := by
          have hget : (M.toCTM.actions cfgSplit)[idx.val]? =
              some (jumpAction K (.run1 M₁'.initial)) := by rw [h0, hacts]; rfl
          rw [List.getElem?_eq_getElem idx.isLt] at hget; exact Option.some.inj hget
        rw [hact, hjump1]
        exact (combineAffTM_run1 tmP tapP M₁' M₂' tSub cfg1_base).2 hhalt1
      · have hact : (M.toCTM.actions cfgSplit)[idx] = jumpAction K (.run2 M₂'.initial) := by
          have hget : (M.toCTM.actions cfgSplit)[idx.val]? =
              some (jumpAction K (.run2 M₂'.initial)) := by rw [h1, hacts]; rfl
          rw [List.getElem?_eq_getElem idx.isLt] at hget; exact Option.some.inj hget
        rw [hact, hjump2]
        exact (combineAffTM_run2 tmP tapP M₁' M₂' tSub cfg2_base).2 hhalt2
      · have hact : (M.toCTM.actions cfgSplit)[idx] = rejectAction K _ := by
          have hget : (M.toCTM.actions cfgSplit)[idx.val]? = some (rejectAction K _) := by
            rw [h2, hacts]; rfl
          rw [List.getElem?_eq_getElem idx.isLt] at hget; exact Option.some.inj hget
        rw [hact]
        exact .halt (apply_rejectAction_halted _)
    have hsplit_wt : M.acceptWeightAt (1 + tSub) cfgSplit = (f₁ x : ℝ) - (f₂ x : ℝ) := by
      have htrS : M.tr .split cfgSplit.inputSymbol cfgSplit.workTapeSymbols =
          [(jumpAction K (.run1 M₁'.initial), (1 : ℝ)),
           (jumpAction K (.run2 M₂'.initial), (-1 : ℝ)),
           (rejectAction K _, (1 : ℝ))] := rfl
      rw [add_comm 1 tSub, AffTM.acceptWeightAt_succ_some _ tSub cfgSplit rfl, htrS]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, one_mul, neg_mul]
      rw [hjump1, hjump2,
        (combineAffTM_run1 tmP tapP M₁' M₂' tSub cfg1_base).1,
        (combineAffTM_run2 tmP tapP M₁' M₂' tSub cfg2_base).1,
        AffTM.acceptWeightAt_halted_of_output_ne _ (apply_rejectAction_halted _)
          (apply_rejectAction_output_ne _) tSub, hacc1, hacc2]
      ring
    have hhalve_halt : M.toCTM.HaltsWithin (n + 1 + (1 + tSub)) cfgHalve := hhalve.2 hsplit_halt
    have hrunList_t0 : MultiTapeCTM.runList M.toCTM t₀ (Cfg.init M.initial x) = [cfgHalve] := by
      rw [← M.map_fst_runWeighted_eq_runList t₀ (Cfg.init M.initial x), hprep_wt]
      rfl
    have hhalt_t0 : M.HaltsWithin (t₀ + (n + 1 + (1 + tSub))) x := by
      apply MultiTapeCTM.haltsWithin_of_halted M.toCTM M.toCTM_nonblocking.actions_ne_nil
      intro final hfinal
      rw [MultiTapeCTM.runList_add, hrunList_t0, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hfinal
      exact hhalve_halt.halted_of_mem_runList hfinal
    have hle_total : t₀ + (n + 1 + (1 + tSub)) ≤ totalClock.eval x.length := by
      rw [htotalClock]; omega
    have hhalt_total : M.HaltsWithin (totalClock.eval x.length) x := hhalt_t0.mono hle_total
    have hwt_t0 : M.acceptWeightAt (t₀ + (n + 1 + (1 + tSub))) (Cfg.init M.initial x) =
        M.acceptWeightAt (n + 1 + (1 + tSub)) cfgHalve :=
      M.acceptWeightAt_add_of_singleton t₀ (n + 1 + (1 + tSub)) _ cfgHalve hprep_wt
    have hwt_total : M.acceptWeight totalClock x = (g x : ℝ) / (2 : ℝ) ^ n := by
      rw [M.acceptWeight_eq_of_haltsWithin totalClock hhalt_t0 hhalt_total, hwt_t0,
        hhalve.1, hsplit_wt, hg_eq x]
      push_cast
      rw [one_div_pow, one_div_mul_eq_div]
    exact ⟨hhalt_total, hwt_total⟩
  refine ⟨K, CombineState (Sp ⊕ RewindWorkState) S₁ S₂, inferInstance, M, totalClock,
    combineAffTM_rational tmP tapP M₁' M₂', fun x => (hmain x).1, ?_, ?_⟩
  · intro x
    rw [(hmain x).2]
    obtain ⟨⟨h0, h1⟩, _, _⟩ := hL x
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p.eval x.length) := by positivity
    constructor
    · exact div_nonneg (by exact_mod_cast h0) (le_of_lt h2pos)
    · rw [div_le_one h2pos]
      exact_mod_cast h1
  · constructor
    · intro x hx
      rw [(hmain x).2]
      obtain ⟨⟨_, h1⟩, hyes, _⟩ := hL x
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p.eval x.length) := by positivity
      have hy : (2 : ℝ) * (2 : ℝ) ^ (p.eval x.length) ≤ 3 * (g x : ℝ) := by
        exact_mod_cast hyes hx
      constructor
      · rw [div_le_div_iff₀ (by norm_num) h2pos]; linarith
      · rw [div_le_one h2pos]; exact_mod_cast h1
    · intro x hx
      rw [(hmain x).2]
      obtain ⟨⟨h0, _⟩, _, hno⟩ := hL x
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p.eval x.length) := by positivity
      have hn : (3 : ℝ) * (g x : ℝ) ≤ (2 : ℝ) ^ (p.eval x.length) := by
        exact_mod_cast hno hx
      constructor
      · exact div_nonneg (by exact_mod_cast h0) (le_of_lt h2pos)
      · rw [div_le_div_iff₀ h2pos (by norm_num)]; linarith

/-- **Theorem 7 (`main.tex:255-257`, Lee & Selby 2016)**: the class of languages decided with
bounded error by some efficient proper Affine Turing Machine (with polynomial-time computable
weights) is equal to `AWPP`. -/
theorem afftm_eq_awpp : AffTMClass = AWPP encBits :=
  Set.Subset.antisymm afftm_subset_awpp
    (awpp_subset_afftm_rational.trans afftmClassRational_subset_afftmClass)

/-- **Theorem 7 (rational-weight form, `main.tex:255-257`)**: the class of languages decided
with bounded error by some efficient proper AffTM with rational transition weights is equal
to `AWPP`. -/
theorem afftm_rational_eq_awpp : AffTMClassRational = AWPP encBits :=
  Set.Subset.antisymm (afftmClassRational_subset_afftmClass.trans afftm_subset_awpp)
    awpp_subset_afftm_rational

/-! ### Part 2: Concrete non-vacuity witness with genuine negative weights -/

/-- A concrete `0`-work-tape proper efficient rational AffTM using genuine negative transition
weights `(1, -1/2, 1/2)` (summing to `+1`) that decides `{ x : List Bool | x.head? = some true }`
with acceptance weight `1` on yes-instances and `0` on no-instances. -/
noncomputable def headTrueAffTM : AffTM 0 Unit where
  initial := ()
  tr _ a _ :=
    match a with
    | some true =>
      [(⟨0, fun i => i.elim0, some true, none⟩, 1),
       (⟨0, fun i => i.elim0, some false, none⟩, -(1 : ℝ) / 2),
       (⟨0, fun i => i.elim0, some false, none⟩, (1 : ℝ) / 2)]
    | _ =>
      [(⟨0, fun i => i.elim0, some true, none⟩, (1 : ℝ) / 2),
       (⟨0, fun i => i.elim0, some true, none⟩, -(1 : ℝ) / 2),
       (⟨0, fun i => i.elim0, some false, none⟩, 1)]
  tr_sum_one _ a _ := by
    cases a with
    | none => norm_num
    | some b => cases b <;> norm_num

/-- Non-vacuity witness: `headTrueAffTM` has rational weights (including `-1/2`), halts in `1`
step, is proper, and decides `{ x | x.head? = some true }` with bounded error. -/
theorem headTrueAffTM_witness :
    headTrueAffTM.HasRationalWeights ∧
    headTrueAffTM.IsEfficient 1 ∧
    headTrueAffTM.IsProper 1 ∧
    headTrueAffTM.DecidesWithBoundedError 1 { x : List Bool | x.head? = some true } := by
  have hwt : ∀ x : List Bool,
      headTrueAffTM.acceptWeight 1 x = if x.head? = some true then 1 else 0 := by
    intro x
    have hsym : (Cfg.init (k := 0) headTrueAffTM.initial x).inputSymbol = x.head? := by
      cases x with
      | nil => exact inputSymbol_eq_none_of_boundary (Or.inr (by simp))
      | cons b bs => exact inputSymbolInner 0 (by simp) (by simp)
    rw [headTrueAffTM.acceptWeight_one]
    change headTrueAffTM.acceptWeightAt (0 + 1) (Cfg.init (k := 0) headTrueAffTM.initial x) = _
    rw [AffTM.acceptWeightAt_succ_some _ 0 _
        (rfl : (Cfg.init (k := 0) headTrueAffTM.initial x).state = some ())]
    rw [hsym]
    cases hx : x.head? with
    | none =>
      simp [headTrueAffTM, AffTM.acceptWeightAt_zero]
      norm_num
    | some b =>
      cases b <;> simp [headTrueAffTM, AffTM.acceptWeightAt_zero]
      norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ a _ ⟨iv, hiv⟩
    cases a with
    | none =>
      have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by simp [headTrueAffTM] at hiv; omega
      rcases hi with rfl | rfl | rfl
      · exact ⟨1 / 2, by simp [headTrueAffTM]⟩
      · exact ⟨-1 / 2, by simp [headTrueAffTM]⟩
      · exact ⟨1, by simp [headTrueAffTM]⟩
    | some b =>
      cases b
      · have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by simp [headTrueAffTM] at hiv; omega
        rcases hi with rfl | rfl | rfl
        · exact ⟨1 / 2, by simp [headTrueAffTM]⟩
        · exact ⟨-1 / 2, by simp [headTrueAffTM]⟩
        · exact ⟨1, by simp [headTrueAffTM]⟩
      · have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 := by simp [headTrueAffTM] at hiv; omega
        rcases hi with rfl | rfl | rfl
        · exact ⟨1, by simp [headTrueAffTM]⟩
        · exact ⟨-1 / 2, by simp [headTrueAffTM]⟩
        · exact ⟨1 / 2, by simp [headTrueAffTM]⟩
  · intro x
    rw [headTrueAffTM.haltsWithin_one_iff]
    refine .step (headTrueAffTM.toCTM_nonblocking.actions_ne_nil _ (by simp))
      fun idx => ?_
    set act := (headTrueAffTM.toCTM.actions (Cfg.init headTrueAffTM.initial x))[idx]
    have hmem : act ∈ headTrueAffTM.toCTM.actions (Cfg.init headTrueAffTM.initial x) :=
      List.getElem_mem idx.isLt
    have hst : (act.apply (Cfg.init headTrueAffTM.initial x)).Halted := by
      rw [AffTM.toCTM_actions_some _ _ rfl] at hmem
      rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
      rw [← hpeq]
      dsimp only [headTrueAffTM] at hp
      generalize hsym : (Cfg.init headTrueAffTM.initial x).inputSymbol = a at hp
      cases a with
      | none =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> rfl
      | some b =>
        cases b <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
          rcases hp with rfl | rfl | rfl <;> rfl
    exact .halt hst
  · intro x
    rw [hwt x]
    split_ifs <;> norm_num
  · intro x hx
    rw [hwt x]
    simp only [Set.mem_ofPred_eq] at hx
    simp only [hx, ↓reduceIte]
    norm_num
  · intro x hx
    rw [hwt x]
    simp only [Set.mem_ofPred_eq] at hx
    simp only [hx, ↓reduceIte]
    norm_num

end Papers.arxiv_2108_11454
