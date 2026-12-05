module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Nöllenburg, Anaïs Villedieu, Jules
   Wulms, "Layered Area-Proportional Rectangle Contact Representations", arXiv:2108.10711,
   https://arxiv.org/abs/2108.10711. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10711.Defs
public import Papers.arxiv_2108_10711.TwoLayerAlg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Case-2 Refutation of Theorem 2 (`thm:2layer`) and Non-Vacuity Witness

Mechanized refutations of Theorem 2 (`thm:2layer`, `main.tex:202–204`, Appendix B
`main.tex:287–345`) of *Layered Area-Proportional Rectangle Contact Representations*
(`arXiv:2108.10711`), together with a non-degenerate standing-hypothesis witness where Algorithm
`A` succeeds.

## Main definitions

* `Papers.arxiv_2108_10711.algAPositiveWitnessGraph`: 5-vertex 2-layer graph on which Algorithm
  `A` achieves all `7` edges.
* `Papers.arxiv_2108_10711.counterexample7Graph`: 7-vertex universal counterexample refuting
  Theorem 2 under ALL standing hypotheses (`0 < ε ≤ 1`, `∀ v, ε < w_v`, `v_{0,0}` a fan and
  `v_{1,0}` a T-vertex) and BOTH tie-breaking conventions (`9` vs. `10` contacts).
* `Papers.arxiv_2108_10711.counterexample6Graph`: 6-vertex counterexample targeting the greedy
  rightward tie-breaking rule (`main.tex:195, 303`: `6` vs. `7` contacts).

## Main results

* `Papers.arxiv_2108_10711.algA_positive_witness`: standing-hypothesis non-vacuity witness.
* `Papers.arxiv_2108_10711.theorem_2layer_refuted`: **Case-2 refutation of Theorem 2**
  (`thm:2layer`, `main.tex:202–204`).
* `Papers.arxiv_2108_10711.theorem_2layer_tiebreak_refuted`: secondary refutation targeting
  greedy rightward tie-breaking (`main.tex:195`).
-/

public section

namespace Papers.arxiv_2108_10711

open Finset

/-! ### Standing-Hypothesis Non-Vacuity Witness (Algorithm `A` succeeds on a 5-vertex graph) -/

/-- Non-degenerate 5-vertex 2-layer graph (`n₀ = 2, n₁ = 3`, all widths `2`, zig-zag edges)
satisfying all standing hypotheses (`0 < 1/2 ≤ 1`, `∀ v, 1/2 < w_v`, `v_{0,0}` fan,
`v_{1,0}` T-vertex) on which Algorithm `A` achieves all `7` possible contacts. -/
def algAPositiveWitnessGraph : TwoLayerGraph where
  n₀ := 2
  n₁ := 3
  n₀_pos := by omega
  n₁_pos := by omega
  w₀ _ := 2
  w₁ _ := 2
  w₀_pos _ := by norm_num
  w₁_pos _ := by norm_num
  strip :=
    { lo := fun j ↦ if j.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      hi := fun j ↦ if j.1 = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      lo_le_hi := fun j ↦ by dsimp; split_ifs <;> omega
      lo_zero := rfl
      hi_last := rfl
      lo_succ := fun j hj ↦ by
        match j with
        | 0 => rfl
        | _ + 1 => omega }

/-- **Non-vacuity witness**: on `algAPositiveWitnessGraph` with `ε = 1/2`, all standing hypotheses
hold and `algA` produces a contact-maximal valid representation realizing all `7` edges. -/
theorem algA_positive_witness :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
    (∀ v : algAPositiveWitnessGraph.toLayeredGraph.Vertex,
      (1 / 2 : ℝ) < algAPositiveWitnessGraph.toLayeredGraph.vWidth v) ∧
    algAPositiveWitnessGraph.IsBotFan ⟨0, by decide⟩ ∧
    algAPositiveWitnessGraph.IsTopTVertex ⟨0, by decide⟩ ∧
    (algA algAPositiveWitnessGraph (1 / 2)).IsContactMaximal (1 / 2) ∧
    (algA algAPositiveWitnessGraph (1 / 2)).realizedContacts (1 / 2) = 7 := by
  have hfan : algAPositiveWitnessGraph.IsBotFan ⟨0, by decide⟩ := by
    rw [TwoLayerGraph.isBotFan_iff]; dsimp [algAPositiveWitnessGraph]; omega
  have htv : algAPositiveWitnessGraph.IsTopTVertex ⟨0, by decide⟩ := by
    rcases (algAPositiveWitnessGraph.initial_fan_dichotomy (Or.inl (by decide))).1 with
      ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · exact absurd ⟨hfan, h1⟩
        (algAPositiveWitnessGraph.initial_fan_dichotomy (Or.inl (by decide))).2
  have hw : ∀ v : algAPositiveWitnessGraph.toLayeredGraph.Vertex,
      (1 / 2 : ℝ) < algAPositiveWitnessGraph.toLayeredGraph.vWidth v := by
    rw [TwoLayerGraph.toLayeredGraph_vWidth_gt_iff]
    exact ⟨fun _ ↦ by dsimp [algAPositiveWitnessGraph]; norm_num,
      fun _ ↦ by dsimp [algAPositiveWitnessGraph]; norm_num⟩
  have hvalid : (algA algAPositiveWitnessGraph (1 / 2)).IsValid :=
    algA_isValid algAPositiveWitnessGraph (1 / 2)
  let x₀_0 : Fin algAPositiveWitnessGraph.n₀ → ℝ := fun _ ↦ 0
  let x₁_0 : Fin algAPositiveWitnessGraph.n₁ → ℝ := fun _ ↦ 0
  let x₁_1 : Fin algAPositiveWitnessGraph.n₁ → ℝ := setCoord x₁_0 0 (-(3 / 2 : ℝ))
  let x₁_2 : Fin algAPositiveWitnessGraph.n₁ → ℝ := setCoord x₁_1 1 (1 / 2 : ℝ)
  let x₀_3 : Fin algAPositiveWitnessGraph.n₀ → ℝ := setCoord x₀_0 1 (2 : ℝ)
  let x₁_4 : Fin algAPositiveWitnessGraph.n₁ → ℝ := setCoord x₁_2 2 (5 / 2 : ℝ)
  have hs1 : algAStep algAPositiveWitnessGraph (1 / 2) true
      (algAInit algAPositiveWitnessGraph) = ⟨1, 1, false, x₀_0, x₁_1⟩ := by
    rw [algAInit_eq]
    exact algAStep_bot_noShift (G := algAPositiveWitnessGraph) (ε := 1 / 2) (pref := true)
      rfl (by dsimp [algAPositiveWitnessGraph]; omega)
      (by dsimp [algAPositiveWitnessGraph]; omega) (by dsimp [algAPositiveWitnessGraph]; omega)
      (xNew := -(3 / 2 : ℝ))
      (by dsimp [algAPositiveWitnessGraph]; norm_num)
      (by dsimp [algAPositiveWitnessGraph]; norm_num)
  have hs2 : algAStep algAPositiveWitnessGraph (1 / 2) true ⟨1, 1, false, x₀_0, x₁_1⟩ =
      ⟨1, 2, true, x₀_0, x₁_2⟩ :=
    algAStep_bot_noShift (G := algAPositiveWitnessGraph) (ε := 1 / 2) (pref := true)
      rfl (by dsimp [algAPositiveWitnessGraph]; omega)
      (by dsimp [algAPositiveWitnessGraph]; omega) (by dsimp [algAPositiveWitnessGraph]; omega)
      (xNew := 1 / 2)
      (by simp only [algAPositiveWitnessGraph, x₁_1, x₁_0, setCoord_apply]; norm_num)
      (by dsimp [algAPositiveWitnessGraph, x₀_0]; norm_num)
  have hs3 : algAStep algAPositiveWitnessGraph (1 / 2) true ⟨1, 2, true, x₀_0, x₁_2⟩ =
      ⟨2, 2, false, x₀_3, x₁_2⟩ :=
    algAStep_top_noShift (G := algAPositiveWitnessGraph) (ε := 1 / 2) (pref := true)
      (by decide) (by dsimp [algAPositiveWitnessGraph]; omega)
      (by dsimp [algAPositiveWitnessGraph]; omega) (by dsimp [algAPositiveWitnessGraph]; omega)
      (xNew := 2)
      (by simp only [algAPositiveWitnessGraph, x₀_0, x₁_2, x₁_1, x₁_0, setCoord_apply]; norm_num)
      (by simp only [algAPositiveWitnessGraph, x₁_2, x₁_1, x₁_0, setCoord_apply]; norm_num)
  have hs4 : algAStep algAPositiveWitnessGraph (1 / 2) true ⟨2, 2, false, x₀_3, x₁_2⟩ =
      ⟨2, 3, true, x₀_3, x₁_4⟩ :=
    algAStep_bot_noShift (G := algAPositiveWitnessGraph) (ε := 1 / 2) (pref := true)
      rfl (by dsimp [algAPositiveWitnessGraph]; omega)
      (by dsimp [algAPositiveWitnessGraph]; omega) (by dsimp [algAPositiveWitnessGraph]; omega)
      (xNew := 5 / 2)
      (by
        simp only [algAPositiveWitnessGraph, x₀_3, x₀_0, x₁_2, x₁_1, x₁_0, setCoord_apply]
        norm_num)
      (by simp only [algAPositiveWitnessGraph, x₀_3, x₀_0, setCoord_apply]; norm_num)
  have hrun : algARun algAPositiveWitnessGraph (1 / 2) true = ⟨2, 3, true, x₀_3, x₁_4⟩ := by
    have hiter : algAPositiveWitnessGraph.n₀ + algAPositiveWitnessGraph.n₁ - 1 = 4 := rfl
    rw [algARun_eq, hiter]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hs1, hs2, hs3, hs4]
  have hx0_3_eq : x₀_3 = fun j ↦ match j.1 with | 0 => 0 | _ => 2 := by
    funext ⟨j, hj⟩; dsimp [algAPositiveWitnessGraph] at hj
    interval_cases j <;> simp only [x₀_3, x₀_0, setCoord_apply] <;> norm_num
  have hx1_4_eq : x₁_4 = fun k ↦ match k.1 with | 0 => -(3 / 2) | 1 => 1 / 2 | _ => 5 / 2 := by
    funext ⟨k, hk⟩; dsimp [algAPositiveWitnessGraph] at hk
    interval_cases k <;> simp only [x₁_4, x₁_2, x₁_1, x₁_0, setCoord_apply] <;> norm_num
  have hcard : (algA algAPositiveWitnessGraph (1 / 2)).realizedContacts (1 / 2) = 7 := by
    rw [algA_eq, algAWith_eq, hrun, realizedContacts_mkRepr_eq_prefixContacts,
      hx0_3_eq, hx1_4_eq, prefixContacts_eq_sum]
    change (∑ j : Fin 2, _) + (∑ k : Fin 3, _) + (∑ j : Fin 2, ∑ k : Fin 3, _) = 7
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, algAPositiveWitnessGraph]
    norm_num
  have hmax : (algA algAPositiveWitnessGraph (1 / 2)).IsContactMaximal (1 / 2) := by
    rw [Representation.isContactMaximal_iff]
    refine ⟨hvalid, fun R' _ ↦ ?_⟩
    have hle := R'.realizedContacts_le_numEdges (1 / 2)
    have hnum : algAPositiveWitnessGraph.toLayeredGraph.numEdges = 7 := by
      rw [algAPositiveWitnessGraph.numEdges_eq]; rfl
    omega
  exact ⟨by norm_num, by norm_num, hw, hfan, htv, hmax, hcard⟩

/-! ### Case-2 Refutation of Theorem 2 (`thm:2layer`, `main.tex:202–204`) -/

/-- **7-vertex universal counterexample to Theorem 2 (`thm:2layer`, `main.tex:202–204`)**:
`n₀ = 3`, `n₁ = 4`, zig-zag triangulated strip `lo = (0, 1, 2)`, `hi = (1, 2, 3)`, and widths
`w₀ = (5/4, 11/4, 5/4)`, `w₁ = (3/4, 5/2, 3/4, 3/4)` with `ε = 1/2`.
* All standing hypotheses hold: `0 < ε ≤ 1`, `∀ v, ε < w_v`, `v_{0,0}` is a fan and `v_{1,0}` is
  a T-vertex.
* Algorithm `A` (under BOTH tie-breaking conventions) realizes `9` contacts: at the placement of
  `R_{0,2}`, shifting `R_{1,2}` (as a block or solo) to gain an `ε`-contact with `R_{0,2}` loses
  `2` contacts (`7 < 8`), so `R_{1,2}` stays at `[3, 15/4]`, forcing a gap before `R_{1,3}` at `4`.
* Shifting layer `1` rightward by only `+1/4` (forming a `0`-length point contact between `R_{1,2}`
  and `R_{0,2}`, directly refuting `main.tex:306`) yields a valid representation with `10`
  realized contacts. -/
noncomputable def counterexample7Graph : TwoLayerGraph where
  n₀ := 3
  n₁ := 4
  n₀_pos := by omega
  n₁_pos := by omega
  w₀ j := match j.1 with | 0 => 5 / 4 | 1 => 11 / 4 | _ => 5 / 4
  w₁ k := match k.1 with | 0 => 3 / 4 | 1 => 5 / 2 | 2 => 3 / 4 | _ => 3 / 4
  w₀_pos j := by obtain ⟨j, hj⟩ := j; interval_cases j <;> norm_num
  w₁_pos k := by obtain ⟨k, hk⟩ := k; interval_cases k <;> norm_num
  strip :=
    { lo := fun j ↦ ⟨j.1, by omega⟩
      hi := fun j ↦ ⟨j.1 + 1, by omega⟩
      lo_le_hi := fun j ↦ by dsimp; omega
      lo_zero := rfl
      hi_last := rfl
      lo_succ := fun _ _ ↦ rfl }

/-- Explicit valid representation of `counterexample7Graph` realizing `10` contacts with `ε = 1/2`:
`x₀ = (0, 5/4, 4)` and `x₁ = (0, 3/4, 13/4, 4)`. -/
noncomputable def counterexample7BetterRepr :
    Representation counterexample7Graph.toLayeredGraph :=
  counterexample7Graph.mkRepr
    (fun j ↦ match j.1 with | 0 => 0 | 1 => 5 / 4 | _ => 4)
    (fun k ↦ match k.1 with | 0 => 0 | 1 => 3 / 4 | 2 => 13 / 4 | _ => 4)

private lemma counterexample7_better_valid_and_contacts :
    counterexample7BetterRepr.IsValid ∧
    counterexample7BetterRepr.realizedContacts (1 / 2) = 10 := by
  have hV : counterexample7BetterRepr.IsValid := by
    dsimp [counterexample7BetterRepr]
    rw [← prefixValid_full_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨j, hj⟩ hjp _
      dsimp [counterexample7Graph] at hj hjp ⊢
      interval_cases j <;> first | omega | norm_num
    · rintro ⟨k, hk⟩ hkp _
      dsimp [counterexample7Graph] at hk hkp ⊢
      interval_cases k <;> first | omega | norm_num
    · rintro ⟨j, hj⟩ ⟨k, hk⟩ _ _ hfl
      dsimp [counterexample7Graph] at hj hk hfl ⊢
      interval_cases j <;> interval_cases k <;> simp at hfl; all_goals norm_num
    · rintro ⟨j, hj⟩ ⟨k, hk⟩ _ _ hfr
      dsimp [counterexample7Graph] at hj hk hfr ⊢
      interval_cases j <;> interval_cases k <;> simp at hfr; all_goals norm_num
  have hC : counterexample7BetterRepr.realizedContacts (1 / 2) = 10 := by
    dsimp [counterexample7BetterRepr]
    rw [realizedContacts_mkRepr_eq_prefixContacts, prefixContacts_eq_sum]
    change (∑ j : Fin 3, _) + (∑ k : Fin 4, _) + (∑ j : Fin 3, ∑ k : Fin 4, _) = 10
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, counterexample7Graph]
    norm_num
  exact ⟨hV, hC⟩

private lemma counterexample7_algA_contacts (preferNewOnTie : Bool) :
    (algAWith preferNewOnTie counterexample7Graph (1 / 2)).realizedContacts (1 / 2) = 9 := by
  classical
  let x₀_0 : Fin counterexample7Graph.n₀ → ℝ := fun _ ↦ 0
  let x₁_0 : Fin counterexample7Graph.n₁ → ℝ := fun _ ↦ 0
  let x₁_1 : Fin counterexample7Graph.n₁ → ℝ := setCoord x₁_0 0 (-(1 / 4 : ℝ))
  let x₁_2 : Fin counterexample7Graph.n₁ → ℝ := setCoord x₁_1 1 (1 / 2 : ℝ)
  let x₀_3 : Fin counterexample7Graph.n₀ → ℝ := setCoord x₀_0 1 (5 / 4 : ℝ)
  let x₁_4 : Fin counterexample7Graph.n₁ → ℝ := setCoord x₁_2 2 (3 : ℝ)
  let x₀_5 : Fin counterexample7Graph.n₀ → ℝ := setCoord x₀_3 2 (4 : ℝ)
  let x₁_6 : Fin counterexample7Graph.n₁ → ℝ := setCoord x₁_4 3 (4 : ℝ)
  have hs1 : algAStep counterexample7Graph (1 / 2) preferNewOnTie
      (algAInit counterexample7Graph) = ⟨1, 1, false, x₀_0, x₁_1⟩ := by
    rw [algAInit_eq]
    exact algAStep_bot_noShift rfl (by dsimp [counterexample7Graph]; omega)
      (by dsimp [counterexample7Graph]; omega) (by dsimp [counterexample7Graph]; omega)
      (xNew := -(1 / 4))
      (by dsimp [counterexample7Graph]; norm_num)
      (by dsimp [counterexample7Graph]; norm_num)
  have hs2 : algAStep counterexample7Graph (1 / 2) preferNewOnTie ⟨1, 1, false, x₀_0, x₁_1⟩ =
      ⟨1, 2, true, x₀_0, x₁_2⟩ :=
    algAStep_bot_noShift rfl (by dsimp [counterexample7Graph]; omega)
      (by dsimp [counterexample7Graph]; omega) (by dsimp [counterexample7Graph]; omega)
      (xNew := 1 / 2)
      (by simp only [counterexample7Graph, x₁_1, x₁_0, setCoord_apply]; norm_num)
      (by dsimp [counterexample7Graph, x₀_0]; norm_num)
  have hs3 : algAStep counterexample7Graph (1 / 2) preferNewOnTie ⟨1, 2, true, x₀_0, x₁_2⟩ =
      ⟨2, 2, false, x₀_3, x₁_2⟩ :=
    algAStep_top_noShift (by decide) (by dsimp [counterexample7Graph]; omega)
      (by dsimp [counterexample7Graph]; omega) (by dsimp [counterexample7Graph]; omega)
      (xNew := 5 / 4)
      (by simp only [counterexample7Graph, x₀_0, x₁_2, x₁_1, x₁_0, setCoord_apply]; norm_num)
      (by simp only [counterexample7Graph, x₁_2, x₁_1, x₁_0, setCoord_apply]; norm_num)
  have hs4 : algAStep counterexample7Graph (1 / 2) preferNewOnTie ⟨2, 2, false, x₀_3, x₁_2⟩ =
      ⟨2, 3, true, x₀_3, x₁_4⟩ :=
    algAStep_bot_noShift rfl (by dsimp [counterexample7Graph]; omega)
      (by dsimp [counterexample7Graph]; omega) (by dsimp [counterexample7Graph]; omega)
      (xNew := 3)
      (by
        simp only [counterexample7Graph, x₀_3, x₀_0, x₁_2, x₁_1, x₁_0, setCoord_apply]
        norm_num)
      (by simp only [counterexample7Graph, x₀_3, x₀_0, setCoord_apply]; norm_num)
  have hbStart5 : blockStart x₁_4 counterexample7Graph.w₁ 2 (by decide) = 0 := by
    rw [blockStart_succ_eq _ _ 1 (by decide)
      (by simp only [x₁_4, x₁_2, x₁_1, x₁_0, counterexample7Graph, setCoord_apply]; norm_num)]
    rw [blockStart_succ_eq _ _ 0 (by decide)
      (by simp only [x₁_4, x₁_2, x₁_1, x₁_0, counterexample7Graph, setCoord_apply]; norm_num)]
    exact blockStart_zero _ _ _
  have hx0_5_eq : x₀_5 = fun j ↦ match j.1 with | 0 => 0 | 1 => 5 / 4 | _ => 4 := by
    funext ⟨j, hj⟩; dsimp [counterexample7Graph] at hj
    interval_cases j <;> simp only [x₀_5, x₀_3, x₀_0, setCoord_apply] <;> norm_num
  have hx1_4_eq : x₁_4 = fun k ↦ match k.1 with
      | 0 => -(1 / 4) | 1 => 1 / 2 | 2 => 3 | _ => 0 := by
    funext ⟨k, hk⟩; dsimp [counterexample7Graph] at hk
    interval_cases k <;> simp only [x₁_4, x₁_2, x₁_1, x₁_0, setCoord_apply] <;> norm_num
  have hx1_6_eq : x₁_6 = fun k ↦ match k.1 with
      | 0 => -(1 / 4) | 1 => 1 / 2 | 2 => 3 | _ => 4 := by
    funext ⟨k, hk⟩; dsimp [counterexample7Graph] at hk
    interval_cases k <;> simp only [x₁_6, x₁_4, x₁_2, x₁_1, x₁_0, setCoord_apply] <;> norm_num
  have hcBase5 : prefixContacts counterexample7Graph (1 / 2) 3 3 x₀_5 x₁_4 = 8 := by
    rw [hx0_5_eq, hx1_4_eq, prefixContacts_eq_sum]
    change (∑ j : Fin 3, _) + (∑ k : Fin 4, _) + (∑ j : Fin 3, ∑ k : Fin 4, _) = 8
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, counterexample7Graph]
    norm_num
  have hcBlk5 :
      prefixContacts counterexample7Graph (1 / 2) 3 3 x₀_5 (shiftRange x₁_4 0 2 (3 / 4)) = 7 := by
    rw [hx0_5_eq, hx1_4_eq, prefixContacts_eq_sum]
    change (∑ j : Fin 3, _) + (∑ k : Fin 4, _) + (∑ j : Fin 3, ∑ k : Fin 4, _) = 7
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, counterexample7Graph, shiftRange_apply]
    norm_num
  have hcSolo5 :
      prefixContacts counterexample7Graph (1 / 2) 3 3 x₀_5 (shiftRange x₁_4 2 2 (3 / 4)) = 7 := by
    rw [hx0_5_eq, hx1_4_eq, prefixContacts_eq_sum]
    change (∑ j : Fin 3, _) + (∑ k : Fin 4, _) + (∑ j : Fin 3, ∑ k : Fin 4, _) = 7
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, counterexample7Graph, shiftRange_apply]
    norm_num
  have hs5 : algAStep counterexample7Graph (1 / 2) preferNewOnTie ⟨2, 3, true, x₀_3, x₁_4⟩ =
      ⟨3, 3, false, x₀_5, x₁_4⟩ := by
    have hstep := algAStep_top_shift_stay (G := counterexample7Graph) (ε := 1 / 2)
      (pref := preferNewOnTie) (st := ⟨2, 3, true, x₀_3, x₁_4⟩)
      (by decide) (by dsimp [counterexample7Graph]; omega)
      (by dsimp [counterexample7Graph]; omega) (by dsimp [counterexample7Graph]; omega)
      (xNew := 4) (δ := 3 / 4) (bStart := 0)
      (by
        simp only [x₀_3, x₀_0, x₁_4, x₁_2, x₁_1, x₁_0, counterexample7Graph, setCoord_apply]
        norm_num)
      (by simp only [x₁_4, x₁_2, x₁_1, x₁_0, counterexample7Graph, setCoord_apply]; norm_num)
      (by norm_num)
      hbStart5
      (by
        rintro ⟨_, hcmp⟩
        change (if preferNewOnTie then
            prefixContacts counterexample7Graph (1 / 2) 3 3 x₀_5 x₁_4 ≤
              prefixContacts counterexample7Graph (1 / 2) 3 3 x₀_5 (shiftRange x₁_4 0 2 (3 / 4))
          else
            prefixContacts counterexample7Graph (1 / 2) 3 3 x₀_5 x₁_4 <
              prefixContacts counterexample7Graph (1 / 2) 3 3 x₀_5 (shiftRange x₁_4 0 2 (3 / 4)))
          at hcmp
        rw [hcBase5, hcBlk5] at hcmp
        cases preferNewOnTie <;> simp at hcmp)
      (by
        intro hcmp
        change (if preferNewOnTie then
            prefixContacts counterexample7Graph (1 / 2) 3 3 x₀_5 x₁_4 ≤
              prefixContacts counterexample7Graph (1 / 2) 3 3 x₀_5 (shiftRange x₁_4 2 2 (3 / 4))
          else
            prefixContacts counterexample7Graph (1 / 2) 3 3 x₀_5 x₁_4 <
              prefixContacts counterexample7Graph (1 / 2) 3 3 x₀_5 (shiftRange x₁_4 2 2 (3 / 4)))
          at hcmp
        rw [hcBase5, hcSolo5] at hcmp
        cases preferNewOnTie <;> simp at hcmp)
    have hjn : ¬ (2 + 1 < counterexample7Graph.n₀) := by dsimp [counterexample7Graph]; omega
    simpa only [hjn, ↓reduceDIte] using hstep
  have hs6 : algAStep counterexample7Graph (1 / 2) preferNewOnTie ⟨3, 3, false, x₀_5, x₁_4⟩ =
      ⟨3, 4, true, x₀_5, x₁_6⟩ :=
    algAStep_bot_noShift rfl (by dsimp [counterexample7Graph]; omega)
      (by dsimp [counterexample7Graph]; omega) (by dsimp [counterexample7Graph]; omega)
      (xNew := 4)
      (by
        simp only [counterexample7Graph, x₀_5, x₀_3, x₀_0, x₁_4, x₁_2, x₁_1, x₁_0, setCoord_apply]
        norm_num)
      (by simp only [counterexample7Graph, x₀_5, x₀_3, x₀_0, setCoord_apply]; norm_num)
  have hrun : algARun counterexample7Graph (1 / 2) preferNewOnTie = ⟨3, 4, true, x₀_5, x₁_6⟩ := by
    have hiter : counterexample7Graph.n₀ + counterexample7Graph.n₁ - 1 = 6 := rfl
    rw [algARun_eq, hiter]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
  rw [algAWith_eq, hrun, realizedContacts_mkRepr_eq_prefixContacts,
    hx0_5_eq, hx1_6_eq, prefixContacts_eq_sum]
  change (∑ j : Fin 3, _) + (∑ k : Fin 4, _) + (∑ j : Fin 3, ∑ k : Fin 4, _) = 9
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, counterexample7Graph]
  norm_num

/-- **Case-2 Refutation of Theorem 2 (`thm:2layer`, `main.tex:202–204`)**:
There exists an internally triangulated 2-layer graph `G` (`counterexample7Graph`, `7` vertices)
and contact threshold `ε = 1/2` satisfying ALL standing and local hypotheses (`0 < ε ≤ 1`,
`∀ v, ε < w_v`, `v_{0,0}` a fan and `v_{1,0}` a T-vertex) such that Algorithm `A` — under BOTH
tie-breaking conventions — produces a valid representation with `9` realized contacts while
`G` admits a valid representation with `10` realized contacts, so Algorithm `A`'s output is
**not** contact-maximal. -/
theorem theorem_2layer_refuted :
    ∃ (G : TwoLayerGraph) (ε : ℝ),
      0 < ε ∧ ε ≤ 1 ∧
      (∀ v : G.toLayeredGraph.Vertex, ε < G.toLayeredGraph.vWidth v) ∧
      G.IsBotFan ⟨0, G.n₀_pos⟩ ∧
      G.IsTopTVertex ⟨0, G.n₁_pos⟩ ∧
      (∀ preferNewOnTie : Bool,
        (algAWith preferNewOnTie G ε).IsValid ∧
        ¬ (algAWith preferNewOnTie G ε).IsContactMaximal ε ∧
        (∃ R : Representation G.toLayeredGraph,
          R.IsValid ∧
            (algAWith preferNewOnTie G ε).realizedContacts ε < R.realizedContacts ε)) := by
  refine ⟨counterexample7Graph, 1 / 2, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [TwoLayerGraph.toLayeredGraph_vWidth_gt_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · dsimp [counterexample7Graph] at hj ⊢; interval_cases j <;> norm_num
    · dsimp [counterexample7Graph] at hk ⊢; interval_cases k <;> norm_num
  · rw [TwoLayerGraph.isBotFan_iff]; dsimp [counterexample7Graph]; omega
  · have hfan : counterexample7Graph.IsBotFan ⟨0, by decide⟩ := by
      rw [TwoLayerGraph.isBotFan_iff]; dsimp [counterexample7Graph]; omega
    rcases (counterexample7Graph.initial_fan_dichotomy (Or.inl (by decide))).1 with
      ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · exact absurd ⟨hfan, h1⟩ (counterexample7Graph.initial_fan_dichotomy (Or.inl (by decide))).2
  · intro preferNewOnTie
    have hV := algAWith_isValid preferNewOnTie counterexample7Graph (1 / 2)
    have h9 := counterexample7_algA_contacts preferNewOnTie
    obtain ⟨hBV, h10⟩ := counterexample7_better_valid_and_contacts
    refine ⟨hV, ?_, ⟨counterexample7BetterRepr, hBV, by omega⟩⟩
    rw [Representation.isContactMaximal_iff]
    rintro ⟨_, hmax⟩
    have hle := hmax counterexample7BetterRepr hBV
    omega

/-! ### Secondary 6-Vertex Tie-Breaking Counterexample (`main.tex:195, 303`) -/

/-- **6-vertex tie-breaking counterexample (`main.tex:195, 303`)**:
`n₀ = 4, n₁ = 2`, `lo = (0, 1, 1, 1)`, `hi = (1, 1, 1, 1)`, widths `w₀ = (3/4, 15/4, 9/4, 15/4)`,
`w₁ = (3/2, 15/4)`, `ε = 1/2`. Exact Algorithm `A` (`preferNewOnTie = true`) shifts `R_{0,0}`
rightward on a `2`-vs-`2` tie and finishes with `6` contacts, whereas leaving `R_{0,0}` at `0`
yields a valid representation with `7` contacts. -/
noncomputable def counterexample6Graph : TwoLayerGraph where
  n₀ := 4
  n₁ := 2
  n₀_pos := by omega
  n₁_pos := by omega
  w₀ j := match j.1 with | 0 => 3 / 4 | 1 => 15 / 4 | 2 => 9 / 4 | _ => 15 / 4
  w₁ k := match k.1 with | 0 => 3 / 2 | _ => 15 / 4
  w₀_pos j := by obtain ⟨j, hj⟩ := j; interval_cases j <;> norm_num
  w₁_pos k := by obtain ⟨k, hk⟩ := k; interval_cases k <;> norm_num
  strip :=
    { lo := fun j ↦ if j.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      hi := fun _ ↦ ⟨1, by omega⟩
      lo_le_hi := fun j ↦ by dsimp; split_ifs <;> omega
      lo_zero := rfl
      hi_last := rfl
      lo_succ := fun _ _ ↦ rfl }

/-- Explicit valid representation of `counterexample6Graph` realizing `7` contacts with `ε = 1/2`:
`x₀ = (0, 3/4, 9/2, 27/4)` and `x₁ = (-1, 7/2)`. -/
noncomputable def counterexample6BetterRepr :
    Representation counterexample6Graph.toLayeredGraph :=
  counterexample6Graph.mkRepr
    (fun j ↦ match j.1 with | 0 => 0 | 1 => 3 / 4 | 2 => 9 / 2 | _ => 27 / 4)
    (fun k ↦ match k.1 with | 0 => -1 | _ => 7 / 2)

/-- Secondary disproof specifically exhibiting how greedy rightward tie-breaking (`main.tex:195`)
loses optimality (`6` vs. `7` realized contacts) on `counterexample6Graph`. -/
theorem theorem_2layer_tiebreak_refuted :
    counterexample6BetterRepr.IsValid ∧
    counterexample6BetterRepr.realizedContacts (1 / 2) = 7 ∧
    (algA counterexample6Graph (1 / 2)).realizedContacts (1 / 2) = 6 ∧
    ¬ (algA counterexample6Graph (1 / 2)).IsContactMaximal (1 / 2) := by
  classical
  have hBV : counterexample6BetterRepr.IsValid := by
    dsimp [counterexample6BetterRepr]
    rw [← prefixValid_full_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨j, hj⟩ hjp _
      dsimp [counterexample6Graph] at hj hjp ⊢
      interval_cases j <;> first | omega | norm_num
    · rintro ⟨k, hk⟩ hkp _
      dsimp [counterexample6Graph] at hk hkp ⊢
      interval_cases k <;> first | omega | norm_num
    · rintro ⟨j, hj⟩ ⟨k, hk⟩ _ _ hfl
      dsimp [counterexample6Graph] at hj hk hfl ⊢
      interval_cases j <;> interval_cases k <;> simp at hfl; all_goals norm_num
    · rintro ⟨j, hj⟩ ⟨k, hk⟩ _ _ hfr
      dsimp [counterexample6Graph] at hj hk hfr ⊢; omega
  have hB7 : counterexample6BetterRepr.realizedContacts (1 / 2) = 7 := by
    dsimp [counterexample6BetterRepr]
    rw [realizedContacts_mkRepr_eq_prefixContacts, prefixContacts_eq_sum]
    change (∑ j : Fin 4, _) + (∑ k : Fin 2, _) + (∑ j : Fin 4, ∑ k : Fin 2, _) = 7
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, counterexample6Graph]
    norm_num
  let x₀_0 : Fin counterexample6Graph.n₀ → ℝ := fun _ ↦ 0
  let x₁_0 : Fin counterexample6Graph.n₁ → ℝ := fun _ ↦ 0
  let x₁_1 : Fin counterexample6Graph.n₁ → ℝ := setCoord x₁_0 0 (-1 : ℝ)
  let x₁_2 : Fin counterexample6Graph.n₁ → ℝ := setCoord x₁_1 1 (1 / 2 : ℝ)
  let x₀_2 : Fin counterexample6Graph.n₀ → ℝ := shiftRange x₀_0 0 0 (1 / 4 : ℝ)
  let x₀_3 : Fin counterexample6Graph.n₀ → ℝ := setCoord x₀_2 1 (1 : ℝ)
  let x₀_4 : Fin counterexample6Graph.n₀ → ℝ := setCoord x₀_3 2 (19 / 4 : ℝ)
  let x₀_5 : Fin counterexample6Graph.n₀ → ℝ := setCoord x₀_4 3 (7 : ℝ)
  let x₁_5 : Fin counterexample6Graph.n₁ → ℝ := shiftRange x₁_2 1 1 (13 / 4 : ℝ)
  have hx1_2_eq : x₁_2 = fun k ↦ match k.1 with | 0 => -1 | _ => 1 / 2 := by
    funext ⟨k, hk⟩; dsimp [counterexample6Graph] at hk
    interval_cases k <;> simp only [x₁_2, x₁_1, x₁_0, setCoord_apply] <;> norm_num
  have hx0_2_eq : x₀_2 = fun j ↦ match j.1 with | 0 => 1 / 4 | _ => 0 := by
    funext ⟨j, hj⟩; dsimp [counterexample6Graph] at hj
    interval_cases j <;> simp only [x₀_2, x₀_0, shiftRange_apply] <;> norm_num
  have hx0_4_eq : x₀_4 = fun j ↦ match j.1 with
      | 0 => 1 / 4 | 1 => 1 | 2 => 19 / 4 | _ => 0 := by
    funext ⟨j, hj⟩; dsimp [counterexample6Graph] at hj
    interval_cases j <;>
      simp only [x₀_4, x₀_3, x₀_2, x₀_0, setCoord_apply, shiftRange_apply] <;> norm_num
  have hx0_5_eq : x₀_5 = fun j ↦ match j.1 with
      | 0 => 1 / 4 | 1 => 1 | 2 => 19 / 4 | _ => 7 := by
    funext ⟨j, hj⟩; dsimp [counterexample6Graph] at hj
    interval_cases j <;>
      simp only [x₀_5, x₀_4, x₀_3, x₀_2, x₀_0, setCoord_apply, shiftRange_apply] <;> norm_num
  have hx1_5_eq : x₁_5 = fun k ↦ match k.1 with | 0 => -1 | _ => 15 / 4 := by
    funext ⟨k, hk⟩; dsimp [counterexample6Graph] at hk
    interval_cases k <;>
      simp only [x₁_5, x₁_2, x₁_1, x₁_0, setCoord_apply, shiftRange_apply] <;> norm_num
  have hs1 : algAStep counterexample6Graph (1 / 2) true (algAInit counterexample6Graph) =
      ⟨1, 1, false, x₀_0, x₁_1⟩ := by
    rw [algAInit_eq]
    exact algAStep_bot_noShift rfl (by dsimp [counterexample6Graph]; omega)
      (by dsimp [counterexample6Graph]; omega) (by dsimp [counterexample6Graph]; omega)
      (xNew := -1)
      (by dsimp [counterexample6Graph]; norm_num)
      (by dsimp [counterexample6Graph]; norm_num)
  have hs2 : algAStep counterexample6Graph (1 / 2) true ⟨1, 1, false, x₀_0, x₁_1⟩ =
      ⟨1, 2, true, x₀_2, x₁_2⟩ := by
    have hcBase2 : prefixContacts counterexample6Graph (1 / 2) 1 2 x₀_0 x₁_2 = 2 := by
      rw [hx1_2_eq, prefixContacts_eq_sum]
      change (∑ j : Fin 4, _) + (∑ k : Fin 2, _) + (∑ j : Fin 4, ∑ k : Fin 2, _) = 2
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, counterexample6Graph, x₀_0]
      norm_num
    have hcShift2 : prefixContacts counterexample6Graph (1 / 2) 1 2 x₀_2 x₁_2 = 2 := by
      rw [hx0_2_eq, hx1_2_eq, prefixContacts_eq_sum]
      change (∑ j : Fin 4, _) + (∑ k : Fin 2, _) + (∑ j : Fin 4, ∑ k : Fin 2, _) = 2
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, counterexample6Graph]
      norm_num
    have hV2 : PrefixValid counterexample6Graph 1 2 x₀_2 x₁_2 := by
      refine ⟨fun _ h _ ↦ by omega, ?_, ?_, ?_⟩
      · rintro ⟨k, hk⟩ hk1 _
        dsimp [counterexample6Graph] at hk hk1 ⊢
        interval_cases k
        · rw [hx1_2_eq]; norm_num
        · omega
      · rintro ⟨j, hj⟩ ⟨k, hk⟩ hj1 _ hfl
        dsimp [counterexample6Graph] at hj hk hj1 hfl
        have : j = 0 := by omega
        subst this; simp at hfl
      · rintro ⟨j, hj⟩ ⟨k, hk⟩ _ _ hfr
        dsimp [counterexample6Graph] at hj hk hfr; omega
    exact algAStep_bot_shift_blk (G := counterexample6Graph) (ε := 1 / 2) (pref := true)
      (st := ⟨1, 1, false, x₀_0, x₁_1⟩)
      rfl (by dsimp [counterexample6Graph]; omega)
      (by dsimp [counterexample6Graph]; omega) (by dsimp [counterexample6Graph]; omega)
      (xNew := 1 / 2) (δ := 1 / 4) (bStart := 0)
      (by simp only [x₁_1, x₁_0, counterexample6Graph, setCoord_apply]; norm_num)
      (by dsimp [x₀_0, counterexample6Graph]; norm_num)
      (by norm_num)
      (blockStart_zero _ _ _)
      hV2
      (by change prefixContacts counterexample6Graph (1 / 2) 1 2 x₀_0 x₁_2 ≤
            prefixContacts counterexample6Graph (1 / 2) 1 2 x₀_2 x₁_2
          rw [hcBase2, hcShift2])
  have hs3 : algAStep counterexample6Graph (1 / 2) true ⟨1, 2, true, x₀_2, x₁_2⟩ =
      ⟨2, 2, true, x₀_3, x₁_2⟩ :=
    algAStep_top_noShift (by decide) (by dsimp [counterexample6Graph]; omega)
      (by dsimp [counterexample6Graph]; omega) (by dsimp [counterexample6Graph]; omega)
      (xNew := 1)
      (by rw [hx0_2_eq, hx1_2_eq]; dsimp [counterexample6Graph]; norm_num)
      (by rw [hx1_2_eq]; dsimp [counterexample6Graph]; norm_num)
  have hbStart12 : blockStart x₁_2 counterexample6Graph.w₁ 1 (by decide) = 0 := by
    rw [blockStart_succ_eq _ _ 0 (by decide)
      (by rw [hx1_2_eq]; dsimp [counterexample6Graph]; norm_num)]
    exact blockStart_zero _ _ _
  have hs4 : algAStep counterexample6Graph (1 / 2) true ⟨2, 2, true, x₀_3, x₁_2⟩ =
      ⟨3, 2, true, x₀_4, x₁_2⟩ := by
    have hBlkInvalid4 : ¬ PrefixValid counterexample6Graph 3 2 x₀_4 (shiftRange x₁_2 0 1 1) := by
      intro hV
      have hfl := hV.2.2.1 ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide) rfl
      rw [hx0_4_eq, shiftRange_apply, hx1_2_eq] at hfl
      dsimp [counterexample6Graph] at hfl
      norm_num at hfl
    have hcBase4 : prefixContacts counterexample6Graph (1 / 2) 3 2 x₀_4 x₁_2 = 5 := by
      rw [hx0_4_eq, hx1_2_eq, prefixContacts_eq_sum]
      change (∑ j : Fin 4, _) + (∑ k : Fin 2, _) + (∑ j : Fin 4, ∑ k : Fin 2, _) = 5
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, counterexample6Graph]
      norm_num
    have hcSolo4 :
        prefixContacts counterexample6Graph (1 / 2) 3 2 x₀_4 (shiftRange x₁_2 1 1 1) = 4 := by
      rw [hx0_4_eq, hx1_2_eq, prefixContacts_eq_sum]
      change (∑ j : Fin 4, _) + (∑ k : Fin 2, _) + (∑ j : Fin 4, ∑ k : Fin 2, _) = 4
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, counterexample6Graph, shiftRange_apply]
      norm_num
    have hstep := algAStep_top_shift_stay (G := counterexample6Graph) (ε := 1 / 2) (pref := true)
      (st := ⟨2, 2, true, x₀_3, x₁_2⟩)
      (by decide) (by dsimp [counterexample6Graph]; omega)
      (by dsimp [counterexample6Graph]; omega) (by dsimp [counterexample6Graph]; omega)
      (xNew := 19 / 4) (δ := 1) (bStart := 0)
      (by
        simp only [x₀_3, hx0_2_eq, hx1_2_eq, counterexample6Graph, setCoord_apply]
        norm_num)
      (by rw [hx1_2_eq]; dsimp [counterexample6Graph]; norm_num)
      (by norm_num)
      hbStart12
      (fun h ↦ hBlkInvalid4 h.1)
      (by
        change ¬ (prefixContacts counterexample6Graph (1 / 2) 3 2 x₀_4 x₁_2 ≤
          prefixContacts counterexample6Graph (1 / 2) 3 2 x₀_4 (shiftRange x₁_2 1 1 1))
        rw [hcBase4, hcSolo4]; omega)
    have hjn : 2 + 1 < counterexample6Graph.n₀ := by dsimp [counterexample6Graph]; omega
    rw [hstep]
    simp only [hjn, ↓reduceDIte]
    rfl
  have hs5 : algAStep counterexample6Graph (1 / 2) true ⟨3, 2, true, x₀_4, x₁_2⟩ =
      ⟨4, 2, false, x₀_5, x₁_5⟩ := by
    have hBlkInvalid5 :
        ¬ PrefixValid counterexample6Graph 4 2 x₀_5 (shiftRange x₁_2 0 1 (13 / 4)) := by
      intro hV
      have hfl := hV.2.2.1 ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide) rfl
      rw [hx0_5_eq, shiftRange_apply, hx1_2_eq] at hfl
      dsimp [counterexample6Graph] at hfl
      norm_num at hfl
    have hcBase5 : prefixContacts counterexample6Graph (1 / 2) 4 2 x₀_5 x₁_2 = 6 := by
      rw [hx0_5_eq, hx1_2_eq, prefixContacts_eq_sum]
      change (∑ j : Fin 4, _) + (∑ k : Fin 2, _) + (∑ j : Fin 4, ∑ k : Fin 2, _) = 6
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, counterexample6Graph]
      norm_num
    have hcSolo5 : prefixContacts counterexample6Graph (1 / 2) 4 2 x₀_5 x₁_5 = 6 := by
      rw [hx0_5_eq, hx1_5_eq, prefixContacts_eq_sum]
      change (∑ j : Fin 4, _) + (∑ k : Fin 2, _) + (∑ j : Fin 4, ∑ k : Fin 2, _) = 6
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, counterexample6Graph]
      norm_num
    have hstep := algAStep_top_shift_solo (G := counterexample6Graph) (ε := 1 / 2) (pref := true)
      (st := ⟨3, 2, true, x₀_4, x₁_2⟩)
      (by decide) (by dsimp [counterexample6Graph]; omega)
      (by dsimp [counterexample6Graph]; omega) (by dsimp [counterexample6Graph]; omega)
      (xNew := 7) (δ := 13 / 4) (bStart := 0)
      (by rw [hx0_4_eq, hx1_2_eq]; dsimp [counterexample6Graph]; norm_num)
      (by rw [hx1_2_eq]; dsimp [counterexample6Graph]; norm_num)
      (by norm_num)
      hbStart12
      (fun h ↦ hBlkInvalid5 h.1)
      (by
        change prefixContacts counterexample6Graph (1 / 2) 4 2 x₀_5 x₁_2 ≤
          prefixContacts counterexample6Graph (1 / 2) 4 2 x₀_5 x₁_5
        rw [hcBase5, hcSolo5])
    have hjn : ¬ (3 + 1 < counterexample6Graph.n₀) := by dsimp [counterexample6Graph]; omega
    simpa only [hjn, ↓reduceDIte] using hstep
  have hrun : algARun counterexample6Graph (1 / 2) true = ⟨4, 2, false, x₀_5, x₁_5⟩ := by
    have hiter : counterexample6Graph.n₀ + counterexample6Graph.n₁ - 1 = 5 := rfl
    rw [algARun_eq, hiter]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hs1, hs2, hs3, hs4, hs5]
  have hA6 : (algA counterexample6Graph (1 / 2)).realizedContacts (1 / 2) = 6 := by
    rw [algA_eq, algAWith_eq, hrun, realizedContacts_mkRepr_eq_prefixContacts,
      hx0_5_eq, hx1_5_eq, prefixContacts_eq_sum]
    change (∑ j : Fin 4, _) + (∑ k : Fin 2, _) + (∑ j : Fin 4, ∑ k : Fin 2, _) = 6
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, counterexample6Graph]
    norm_num
  refine ⟨hBV, hB7, hA6, ?_⟩
  rw [Representation.isContactMaximal_iff]
  rintro ⟨_, hmax⟩
  have := hmax counterexample6BetterRepr hBV
  omega

end Papers.arxiv_2108_10711
