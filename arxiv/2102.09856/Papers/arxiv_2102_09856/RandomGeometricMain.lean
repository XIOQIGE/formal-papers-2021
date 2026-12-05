module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich, Martin S.
   Krejca, Louise Molitor, "The Flip Schelling Process on Random Geometric and Erd\"os-R\'enyi
   Graphs", arXiv:2102.09856, https://arxiv.org/abs/2102.09856. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2102_09856.DecisiveAndRandomWalk
public import Papers.arxiv_2102_09856.Defs
public import Papers.arxiv_2102_09856.MultinomialAndBinomialBounds
public import Papers.arxiv_2102_09856.TechnicalLemmas
public import Papers.arxiv_2102_09856.TorusGeometry

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Main Segregation Theorem for Random Geometric Graphs

This module combines the decisiveness framework (`DecisiveAndRandomWalk`), torus disk geometry
(`TorusGeometry`), and multinomial–binomial neighborhood bounds (`MultinomialAndBinomialBounds`)
to prove the main segregation lower bound for one round of the Flip-Schelling-Process on random
geometric graphs on the flat unit torus (`UnitTorus2`) under standard Lean axioms.

## Main declarations

- `rggAvgDegree`, `rggSegregationTerm`, `rggSegregationTerm_ge_pos_of_two_le`: expected average
  degree `δbar = (n - 1) π r²` and the positive segregation lower-bound term for `δbar ≥ 2`.
- `rgg_large_commonNeighbor_prob_fixed_pair`: fixed-endpoint quantitative lower bound on
  `P(N_{u \ v} ≤ N_{u ∩ v} ∧ N_{v \ u} ≤ N_{u ∩ v} ∧ 1 < N_{u ∩ v})` on the remaining `n - 2`
  vertices via multinomial–binomial coupling and positive association.
- `rgg_edge_monochrome_prob_ge_quant`: quantitative per-edge monochrome lower bound on
  `rggFspMeasure n`.
- `integral_edgeFinset_card_rgg`, `integral_edgeFinset_card_rgg_eq_avgDegree`,
  `integral_monochromeEdgeCount_rgg_ge_quant`, `variance_edgeFinset_card_rgg_le`,
  `integral_monochromeEdgeFraction_rgg_ge_ratio_sub`: exact expected edge count, pairwise edge
  independence on `UnitTorus2`, variance bound `Var(#E) ≤ E[#E]`, expected monochrome edge count
  lower bound, and transfer to `E[#M / #E]`.
- `rgg_edge_monochrome_prob_ge`: asymptotic lower bound on both the edge-conditional monochrome
  probability `P[M | {u, v} ∈ E]` and the ratio `E[#M] / E[#E]`.
- `rgg_expected_monochromeEdgeFraction_ge`: literal expected monochrome edge fraction
  `E[#M / #E]` lower bound.
- `rgg_expected_monochromeEdgeFraction_ge_const`, `exists_rgg_radius_satisfying_hypotheses`,
  `rgg_constant_degree_segregation_lower_bound`: intended-domain non-vacuity and explicit
  constant-degree segregation bound.

## Source correspondence

- `arxiv_random_schelling.tex` (arXiv:2102.09856), Section 3
  (`thm:final-result`) and Section 3.5 (Proof of Theorem `thm:final-result`).
-/

public section

namespace Papers.arxiv_2102_09856

open scoped ENNReal NNReal ProbabilityTheory unitInterval Asymptotics
open MeasureTheory ProbabilityTheory

/-! ### 1. Expected Average Degree and Segregation Lower-Bound Coefficient -/

/-- Expected average degree `δbar = (n - 1) π r²` of a random geometric graph `G(n, r)` on
`UnitTorus2` (exact for `0 ≤ r ≤ 1 / 2`). -/
noncomputable def rggAvgDegree (n : ℕ) (r : ℝ) : ℝ :=
  ((n : ℝ) - 1) * Real.pi * r ^ 2

theorem rggAvgDegree_def (n : ℕ) (r : ℝ) :
    rggAvgDegree n r = ((n : ℝ) - 1) * Real.pi * r ^ 2 := by rfl

/-- The segregation excess term
`(9 / 800) * (1 / 2 - 1 / √(2 π ⌊δbar / 2⌋))² * (1 - e^{-δbar / 2} (1 + δbar / 2))`. -/
noncomputable def rggSegregationTerm (δbar : ℝ) : ℝ :=
  9 / 800 *
    (1 / 2 - 1 / Real.sqrt (2 * Real.pi * (Nat.floor (δbar / 2) : ℝ))) ^ 2 *
    (1 - Real.exp (-δbar / 2) * (1 + δbar / 2))

theorem rggSegregationTerm_def (δbar : ℝ) :
    rggSegregationTerm δbar =
      9 / 800 *
        (1 / 2 - 1 / Real.sqrt (2 * Real.pi * (Nat.floor (δbar / 2) : ℝ))) ^ 2 *
        (1 - Real.exp (-δbar / 2) * (1 + δbar / 2)) := by rfl

private lemma one_sub_exp_neg_mul_one_add_ge_quarter {c : ℝ} (hc : 1 ≤ c) :
    1 / 4 ≤ 1 - Real.exp (-c) * (1 + c) := by
  have htaylor := Real.sum_le_exp_of_nonneg (show 0 ≤ c by linarith) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at htaylor
  norm_num at htaylor
  have hpoly : (4 / 3 : ℝ) * (1 + c) ≤ 1 + c + c ^ 2 / 2 + c ^ 3 / 6 := by
    have hnn : 0 ≤ (c - 1) * (c ^ 2 + 4 * c + 2) / 6 := by nlinarith
    linarith [show (1 + c + c ^ 2 / 2 + c ^ 3 / 6) - (4 / 3 : ℝ) * (1 + c) =
      (c - 1) * (c ^ 2 + 4 * c + 2) / 6 by ring]
  have hmul := mul_le_mul_of_nonneg_right (le_trans hpoly htaylor) (Real.exp_pos (-c)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith

private lemma one_sub_exp_neg_mul_one_add_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    1 - Real.exp (-a) * (1 + a) ≤ 1 - Real.exp (-b) * (1 + b) := by
  have hexp : 1 + (b - a) ≤ Real.exp (b - a) := by linarith [Real.add_one_le_exp (b - a)]
  have h1 : 1 + b ≤ Real.exp (b - a) * (1 + a) :=
    le_trans (by nlinarith) (mul_le_mul_of_nonneg_right hexp (by linarith))
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-b)).le
  rw [← mul_assoc, ← Real.exp_add, show -b + (b - a) = -a by ring] at hmul; linarith

private lemma one_sub_exp_neg_mul_one_add_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hba : b / 2 ≤ a) :
    (1 - Real.exp (-b) * (1 + b)) - (1 - Real.exp (-a) * (1 + a)) ≤ b - a := by
  set h := b - a
  have h2 : (1 - h) * (1 + b) ≤ Real.exp (-h) * (1 + b) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-h)]) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-a)).le
  rw [show Real.exp (-a) * (Real.exp (-h) * (1 + b)) = Real.exp (-b) * (1 + b) by
    rw [← mul_assoc, ← Real.exp_add, show -a + -h = -b by simp only [h]; ring]] at h3
  have hdiff : Real.exp (-a) * (1 + a) - Real.exp (-b) * (1 + b) ≤ h * b * Real.exp (-a) := by
    linarith [show Real.exp (-a) * ((1 - h) * (1 + b)) =
      Real.exp (-a) * (1 + a) - h * b * Real.exp (-a) by simp only [h]; ring]
  have htaylor := Real.sum_le_exp_of_nonneg (show 0 ≤ b / 2 by linarith) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at htaylor
  norm_num at htaylor
  have hb_exp : b ≤ Real.exp a :=
    le_trans (by nlinarith) (le_trans htaylor (Real.exp_le_exp.mpr hba))
  have hb_le_one : b * Real.exp (-a) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hb_exp (Real.exp_pos (-a)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  have hh : 0 ≤ h := sub_nonneg.mpr hab
  nlinarith

private lemma sqrt_two_pi_nat_gt {d : ℕ} (hd : 1 ≤ d) :
    (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi * (d : ℝ)) := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt (2 * Real.pi * (d : ℝ)) := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)

private lemma half_sub_inv_sqrt_two_pi_ge {d : ℕ} (hd : 1 ≤ d) :
    1 / 10 < 1 / 2 - 1 / Real.sqrt (2 * Real.pi * (d : ℝ)) := by
  have hS := sqrt_two_pi_nat_gt hd
  have hinv : 1 / Real.sqrt (2 * Real.pi * (d : ℝ)) < 2 / 5 :=
    (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  linarith

/-- For every expected average degree `δbar ≥ 2`, the segregation lower-bound term is uniformly
bounded below by `9 / 320000 > 0`. -/
theorem rggSegregationTerm_ge_pos_of_two_le {δbar : ℝ} (hδ : 2 ≤ δbar) :
    9 / 320000 ≤ rggSegregationTerm δbar ∧ 0 < rggSegregationTerm δbar := by
  rw [rggSegregationTerm_def]
  have hd1 : 1 ≤ Nat.floor (δbar / 2) := Nat.le_floor (by norm_num; linarith)
  have hA := half_sub_inv_sqrt_two_pi_ge hd1
  have hA2 : (1 / 100 : ℝ) ≤
      (1 / 2 - 1 / Real.sqrt (2 * Real.pi * (Nat.floor (δbar / 2) : ℝ))) ^ 2 := by nlinarith
  have hB : 1 / 4 ≤ 1 - Real.exp (-δbar / 2) * (1 + δbar / 2) := by
    simpa [neg_div] using one_sub_exp_neg_mul_one_add_ge_quarter (show 1 ≤ δbar / 2 by linarith)
  have hge : 9 / 320000 ≤
      9 / 800 * (1 / 2 - 1 / Real.sqrt (2 * Real.pi * (Nat.floor (δbar / 2) : ℝ))) ^ 2 *
        (1 - Real.exp (-δbar / 2) * (1 + δbar / 2)) := by
    calc (9 / 320000 : ℝ) = 9 / 800 * (1 / 100) * (1 / 4) := by norm_num
      _ ≤ _ := by gcongr
  exact ⟨hge, by linarith⟩

private lemma radius_le_half_of_avgDegree {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    (havg : rggAvgDegree n r / ((n : ℝ) - 1) ≤ 1 / 2) : r ≤ 1 / 2 := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [rggAvgDegree_def,
    show ((n : ℝ) - 1) * Real.pi * r ^ 2 / ((n : ℝ) - 1) = Real.pi * r ^ 2 by
      field_simp [hn1.ne']] at havg
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

/-! ### 2. Measurability Helpers for Random Geometric Graphs and FSP -/

private lemma measurableSet_geometricGraph_eq (n : ℕ) (r : ℝ) (G : SimpleGraph (Fin n)) :
    MeasurableSet {Ψ : Fin n → UnitTorus2 | SimpleGraph.geometricGraph Ψ r = G} := by
  classical
  rw [show {Ψ : Fin n → UnitTorus2 | SimpleGraph.geometricGraph Ψ r = G} =
      ⋂ u : Fin n, ⋂ v : Fin n,
        {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ r).Adj u v ↔ G.Adj u v} by
    ext Ψ; simp [SimpleGraph.ext_iff, funext_iff]]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
  have hcl : MeasurableSet {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ r} :=
    (isClosed_le ((continuous_apply u).dist (continuous_apply v)) continuous_const).measurableSet
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · convert hcl using 1; ext Ψ; simp [SimpleGraph.geometricGraph_adj, huv, hadj]
    · convert hcl.compl using 1; ext Ψ; simp [SimpleGraph.geometricGraph_adj, huv, hadj]

private lemma measurableSet_of_geometricGraph (n : ℕ) (r : ℝ) (P : SimpleGraph (Fin n) → Prop) :
    MeasurableSet {Ψ : Fin n → UnitTorus2 | P (SimpleGraph.geometricGraph Ψ r)} := by
  have : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  rw [show {Ψ : Fin n → UnitTorus2 | P (SimpleGraph.geometricGraph Ψ r)} =
      ⋃ (G : SimpleGraph (Fin n)) (_ : P G),
        {Ψ : Fin n → UnitTorus2 | SimpleGraph.geometricGraph Ψ r = G} by ext Ψ; simp]
  exact MeasurableSet.biUnion (Set.to_countable _) fun G _ ↦ measurableSet_geometricGraph_eq n r G

private lemma measurable_of_geometricGraph {α : Type*} [MeasurableSpace α] (n : ℕ) (r : ℝ)
    (f : SimpleGraph (Fin n) → α) :
    Measurable fun Ψ : Fin n → UnitTorus2 ↦ f (SimpleGraph.geometricGraph Ψ r) := fun s _ ↦
  measurableSet_of_geometricGraph n r fun G ↦ f G ∈ s

private lemma measurableSet_rggFsp_of_graph (n : ℕ) (r : ℝ)
    (P : SimpleGraph (Fin n) → (Fin n → Bool) × (Fin n → Bool) → Prop) :
    MeasurableSet
      {ω : (Fin n → UnitTorus2) × ((Fin n → Bool) × (Fin n → Bool)) |
        P (SimpleGraph.geometricGraph ω.1 r) ω.2} := by
  rw [show {ω : (Fin n → UnitTorus2) × ((Fin n → Bool) × (Fin n → Bool)) |
        P (SimpleGraph.geometricGraph ω.1 r) ω.2} =
      ⋃ (στ : (Fin n → Bool) × (Fin n → Bool)),
        {Ψ : Fin n → UnitTorus2 | P (SimpleGraph.geometricGraph Ψ r) στ} ×ˢ {στ} by
    ext ⟨Ψ, στ⟩; simp]
  exact MeasurableSet.iUnion fun στ ↦
    (measurableSet_of_geometricGraph n r fun G ↦ P G στ).prod MeasurableSet.of_discrete

private lemma measurable_rggFsp_of_graph {α : Type*} [MeasurableSpace α] (n : ℕ) (r : ℝ)
    (f : SimpleGraph (Fin n) → (Fin n → Bool) × (Fin n → Bool) → α) :
    Measurable fun ω : (Fin n → UnitTorus2) × ((Fin n → Bool) × (Fin n → Bool)) ↦
      f (SimpleGraph.geometricGraph ω.1 r) ω.2 := fun s _ ↦
  measurableSet_rggFsp_of_graph n r fun G στ ↦ f G στ ∈ s

private lemma integrable_rggFsp_of_graph_bound (n : ℕ) (r : ℝ)
    (f : SimpleGraph (Fin n) → (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (C : ℝ) (hC : ∀ G στ, ‖f G στ‖ ≤ C) :
    Integrable (fun ω ↦ f (SimpleGraph.geometricGraph ω.1 r) ω.2) (rggFspMeasure n) :=
  Integrable.of_bound (measurable_rggFsp_of_graph n r f).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun _ ↦ hC _ _)

private lemma integrable_uniformSample_of_graph_bound (n : ℕ) (r : ℝ)
    (f : SimpleGraph (Fin n) → ℝ) (C : ℝ) (hC : ∀ G, ‖f G‖ ≤ C) :
    Integrable (fun Ψ ↦ f (SimpleGraph.geometricGraph Ψ r))
      (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure) :=
  Integrable.of_bound (measurable_of_geometricGraph n r f).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun _ ↦ hC _)

private lemma integral_rggFsp_fst (n : ℕ) (f : (Fin n → UnitTorus2) → ℝ) :
    ∫ ω, f ω.1 ∂(rggFspMeasure n) =
      ∫ Ψ, f Ψ ∂(ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure) := by
  have h := MeasureTheory.integral_prod_mul
    (μ := ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure)
    (ν := fspMeasure (Fin n)) f (fun _ ↦ (1 : ℝ))
  simpa [rggFspMeasure_def] using h

/-! ### 3. Fixed-Pair Neighborhood Size and Monochrome Bounds on `rggFspMeasure n` -/

private lemma indep_prod_binomial_coords {n' : ℕ} (p' q' : unitInterval) :
    let P_bin :=
      (ProbabilityTheory.binomial n' p').prod
        ((ProbabilityTheory.binomial n' q').prod (ProbabilityTheory.binomial n' q'))
    let Y₁ : ℕ × (ℕ × ℕ) → ℕ := fun z ↦ z.1
    let Y₂ : ℕ × (ℕ × ℕ) → ℕ := fun z ↦ z.2.1
    let Y₃ : ℕ × (ℕ × ℕ) → ℕ := fun z ↦ z.2.2
    HasLaw Y₁ (ProbabilityTheory.binomial n' p') P_bin ∧
    HasLaw Y₂ (ProbabilityTheory.binomial n' q') P_bin ∧
    HasLaw Y₃ (ProbabilityTheory.binomial n' q') P_bin ∧
    IndepFun Y₁ (fun z ↦ (Y₂ z, Y₃ z)) P_bin ∧
    IndepFun Y₂ Y₃ P_bin := by
  intro P_bin Y₁ Y₂ Y₃
  have hY₁ : HasLaw Y₁ (ProbabilityTheory.binomial n' p') P_bin :=
    (MeasureTheory.measurePreserving_fst (μ := ProbabilityTheory.binomial n' p')
      (ν := (ProbabilityTheory.binomial n' q').prod (ProbabilityTheory.binomial n' q'))).hasLaw
  have hY₂₃ : HasLaw (fun z : ℕ × (ℕ × ℕ) ↦ (Y₂ z, Y₃ z))
      ((ProbabilityTheory.binomial n' q').prod (ProbabilityTheory.binomial n' q')) P_bin :=
    (MeasureTheory.measurePreserving_snd (μ := ProbabilityTheory.binomial n' p')
      (ν := (ProbabilityTheory.binomial n' q').prod (ProbabilityTheory.binomial n' q'))).hasLaw
  have hY₂ : HasLaw Y₂ (ProbabilityTheory.binomial n' q') P_bin :=
    (MeasureTheory.measurePreserving_fst (μ := ProbabilityTheory.binomial n' q')
      (ν := ProbabilityTheory.binomial n' q')).hasLaw.comp hY₂₃
  have hY₃ : HasLaw Y₃ (ProbabilityTheory.binomial n' q') P_bin :=
    (MeasureTheory.measurePreserving_snd (μ := ProbabilityTheory.binomial n' q')
      (ν := ProbabilityTheory.binomial n' q')).hasLaw.comp hY₂₃
  refine ⟨hY₁, hY₂, hY₃, ?_, ?_⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hY₁.map_eq, hY₂₃.map_eq]
    exact Measure.map_id
  · have hm2 : Measurable Y₂ := measurable_fst.comp measurable_snd
    have hm3 : Measurable Y₃ := measurable_snd.comp measurable_snd
    rw [indepFun_iff_map_prod_eq_prod_map_map hm2.aemeasurable hm3.aemeasurable,
      hY₂.map_eq, hY₃.map_eq]
    exact hY₂₃.map_eq

private lemma binomial_gt_step_bound {n' d₀ d : ℕ} {t : ℝ}
    (hd₀ : 1 ≤ d₀) (hd₀d : d₀ ≤ d) (ht0 : 0 ≤ t) (ht8 : t ≤ 1 / 8)
    (hd2_le : (d : ℝ) ^ 2 / (n' : ℝ) ≤ t) :
    (1 / 2 - 1 / Real.sqrt (2 * Real.pi * (d₀ : ℝ))) * (1 - 8 * t) ≤
      1 / 2 - 1 / (Real.sqrt (2 * Real.pi * (d : ℝ)) * (1 - (d : ℝ) ^ 2 / (n' : ℝ))) := by
  set S₀ := Real.sqrt (2 * Real.pi * (d₀ : ℝ))
  have hS₀_gt : (5 / 2 : ℝ) < S₀ := sqrt_two_pi_nat_gt hd₀
  have hS₀_pos : (0 : ℝ) < S₀ := by linarith
  have hS_le : S₀ ≤ Real.sqrt (2 * Real.pi * (d : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hd₀d) (by positivity))
  have hinv_le : 1 / (Real.sqrt (2 * Real.pi * (d : ℝ)) * (1 - (d : ℝ) ^ 2 / (n' : ℝ))) ≤
      1 / (S₀ * (1 - t)) :=
    one_div_le_one_div_of_le (mul_pos hS₀_pos (by linarith))
      (mul_le_mul hS_le (by linarith) (by linarith) (Real.sqrt_nonneg _))
  have hinv_lt : 1 / S₀ < 2 / 5 := (div_lt_div_iff₀ hS₀_pos (by norm_num)).mpr (by linarith)
  have hdiff : 1 / (S₀ * (1 - t)) - 1 / S₀ ≤ 8 * t * (1 / 2 - 1 / S₀) := by
    rw [show 1 / (S₀ * (1 - t)) - 1 / S₀ = (1 / S₀) * (t / (1 - t)) by
      field_simp [hS₀_pos.ne', (show 1 - t ≠ 0 by linarith)]; ring]
    have h1 : t / (1 - t) ≤ 2 * t := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    calc (1 / S₀) * (t / (1 - t))
        ≤ (4 * (1 / 2 - 1 / S₀)) * (2 * t) :=
          mul_le_mul (by linarith) h1 (div_nonneg ht0 (by linarith)) (by linarith)
      _ = 8 * t * (1 / 2 - 1 / S₀) := by ring
  linarith

private lemma binomial_gt_one_step_bound {n : ℕ} {δbar p : ℝ} (hn4 : 4 ≤ n) (hδ : 2 ≤ δbar)
    (hp_lo : δbar / (2 * ((n : ℝ) - 1)) ≤ p) (hp_hi : p ≤ δbar / ((n : ℝ) - 1))
    (hδ_small : 8 * δbar ^ 2 ≤ (n : ℝ) - 2) :
    let n' := n - 2
    let t := δbar ^ 2 / ((n : ℝ) - 2)
    (1 - Real.exp (-δbar / 2) * (1 + δbar / 2)) * (1 - 3 * t) ≤
      (1 - Real.exp (-(p * (n' : ℝ))) * (1 + p * (n' : ℝ))) *
        (1 - 4 * max (1 / (n' : ℝ)) p) := by
  intro n' t
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn'_cast : (n' : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by linarith
  have ht0 : 0 ≤ t := div_nonneg (sq_nonneg δbar) (by linarith)
  have ht8 : t ≤ 1 / 8 := (div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 2)).mpr (by linarith)
  have hδ_div : δbar / ((n : ℝ) - 1) ≤ t / 2 := by
    rw [div_le_div_iff₀ hn1_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : t * ((n : ℝ) - 1) = δbar ^ 2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
      simp only [t]; ring
    have hrat : (1 : ℝ) ≤ ((n : ℝ) - 1) / ((n : ℝ) - 2) :=
      (one_le_div (by linarith : (0 : ℝ) < (n : ℝ) - 2)).mpr (by linarith)
    nlinarith
  set B := 1 - Real.exp (-δbar / 2) * (1 + δbar / 2)
  have hB_ge : 1 / 4 ≤ B := by
    simpa [B, neg_div] using
      one_sub_exp_neg_mul_one_add_ge_quarter (show 1 ≤ δbar / 2 by linarith)
  set x₀ := δbar / 2 with hx₀_def
  have hx₀_nonneg : 0 ≤ x₀ := by rw [hx₀_def]; linarith
  set x₁ := x₀ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) with hx₁_def
  have hx₁_nonneg : 0 ≤ x₁ := mul_nonneg hx₀_nonneg (div_nonneg (by linarith) hn1_pos.le)
  have hx₁_le_c : x₁ ≤ p * (n' : ℝ) := by
    rw [show x₁ = (δbar / (2 * ((n : ℝ) - 1))) * (n' : ℝ) by
      rw [hx₁_def, hx₀_def, hn'_cast]; field_simp [hn1_pos.ne']]
    exact mul_le_mul_of_nonneg_right hp_lo hn'_pos.le
  have hx₁_le_x₀ : x₁ ≤ x₀ := by
    have hrat : ((n : ℝ) - 2) / ((n : ℝ) - 1) ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
    calc x₁ = x₀ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) := hx₁_def
      _ ≤ x₀ * 1 := mul_le_mul_of_nonneg_left hrat hx₀_nonneg
      _ = x₀ := mul_one x₀
  have hx₀_half : x₀ / 2 ≤ x₁ := by
    have hrat : (1 / 2 : ℝ) ≤ ((n : ℝ) - 2) / ((n : ℝ) - 1) :=
      (le_div_iff₀ hn1_pos).mpr (by linarith)
    calc x₀ / 2 = x₀ * (1 / 2) := by ring
      _ ≤ x₀ * (((n : ℝ) - 2) / ((n : ℝ) - 1)) := mul_le_mul_of_nonneg_left hrat hx₀_nonneg
  have hf_mono := one_sub_exp_neg_mul_one_add_mono hx₁_nonneg hx₁_le_c
  have hf_sub : B - (1 - Real.exp (-x₁) * (1 + x₁)) ≤ x₀ - x₁ := by
    rw [show B = 1 - Real.exp (-x₀) * (1 + x₀) by simp only [B, hx₀_def, neg_div]]
    exact one_sub_exp_neg_mul_one_add_sub_le hx₁_nonneg hx₁_le_x₀ hx₀_half
  have hdiff_x : x₀ - x₁ = (δbar / ((n : ℝ) - 1)) / 2 := by
    rw [hx₁_def, hx₀_def]; field_simp [hn1_pos.ne']; ring
  have hf_ge : B * (1 - t) ≤ 1 - Real.exp (-(p * (n' : ℝ))) * (1 + p * (n' : ℝ)) := by nlinarith
  have hmax_le : max (1 / (n' : ℝ)) p ≤ t / 2 := by
    refine max_le ?_ (le_trans hp_hi hδ_div)
    have h1 : 1 / (n' : ℝ) ≤ 2 / ((n : ℝ) - 1) := by
      rw [hn'_cast, div_le_div_iff₀ (by linarith) hn1_pos]; linarith
    have h2 : 2 / ((n : ℝ) - 1) ≤ δbar / ((n : ℝ) - 1) :=
      div_le_div_of_nonneg_right hδ hn1_pos.le
    linarith
  have hBt : B * (1 - 3 * t) ≤ B * (1 - t) * (1 - 2 * t) := by
    have hnn : 0 ≤ B * (2 * t ^ 2) := mul_nonneg (by linarith) (by positivity)
    linarith [show B * (1 - t) * (1 - 2 * t) - B * (1 - 3 * t) = B * (2 * t ^ 2) by ring]
  exact le_trans hBt (mul_le_mul hf_ge (by linarith) (by linarith) (by nlinarith))

private lemma combine_three_factor_errors {A B t P : ℝ}
    (hA : 1 / 10 < A) (hB : 1 / 4 ≤ B) (ht0 : 0 ≤ t) (ht8 : t ≤ 1 / 8)
    (hP : (A * (1 - 8 * t)) * (A * (1 - 8 * t)) * (B * (1 - 3 * t)) ≤ P) :
    A ^ 2 * B * (1 - 2419 * t) ≤ P - 6 * t := by
  have hA2 : (1 / 100 : ℝ) ≤ A ^ 2 := by nlinarith
  have hAB : 1 / 400 ≤ A ^ 2 * B := by nlinarith
  have htail : 0 ≤ A ^ 2 * B * (t ^ 2 * (112 - 192 * t)) :=
    mul_nonneg (by linarith) (mul_nonneg (sq_nonneg t) (by linarith))
  have hid : (A * (1 - 8 * t)) * (A * (1 - 8 * t)) * (B * (1 - 3 * t)) -
      A ^ 2 * B * (1 - 19 * t) = A ^ 2 * B * (t ^ 2 * (112 - 192 * t)) := by ring
  nlinarith

/-- Fixed-endpoint quantitative lower bound on the probability that the remaining `n - 2` vertices
produce a common neighborhood strictly larger than both exclusive neighborhoods (and of size at
least `2`), whenever `μ(R_{u \ v}) ≤ μ(R_{u ∩ v})`, `δbar ≥ 2`, and `8 δbar² ≤ n - 2`. -/
theorem rgg_large_commonNeighbor_prob_fixed_pair {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    {r : ℝ} (hr : 0 < r)
    (hδ_ge : 2 ≤ rggAvgDegree n r)
    (hδ_small : 8 * rggAvgDegree n r ^ 2 ≤ (n : ℝ) - 2)
    {x y : UnitTorus2} (hxy_reg : exclRegionProb x y r ≤ commonRegionProb x y r) :
    (1 / 2 - 1 / Real.sqrt (2 * Real.pi * (Nat.floor (rggAvgDegree n r / 2) : ℝ))) ^ 2 *
        (1 - Real.exp (-rggAvgDegree n r / 2) * (1 + rggAvgDegree n r / 2)) *
        (1 - 2419 * (rggAvgDegree n r ^ 2 / ((n : ℝ) - 2))) ≤
      (ProbabilityTheory.uniformSampleMeasure
          {w : Fin n // w ≠ u ∧ w ≠ v} unitTorus2Measure).real
        {Ψ_W | regionCounts x y r Ψ_W 1 < regionCounts x y r Ψ_W 0 ∧
               regionCounts x y r Ψ_W 2 < regionCounts x y r Ψ_W 0 ∧
               1 < regionCounts x y r Ψ_W 0} := by
  set δbar := rggAvgDegree n r
  set n' := n - 2
  have hn_gt : (34 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn4 : 4 ≤ n := by exact_mod_cast (show (4 : ℝ) ≤ (n : ℝ) by linarith)
  have hn2 : 2 ≤ n := by omega
  have hn'_ge : 2 ≤ n' := by omega
  have hn'_cast : (n' : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set t := δbar ^ 2 / ((n : ℝ) - 2)
  have ht0 : 0 ≤ t := div_nonneg (sq_nonneg δbar) (by linarith)
  have ht8 : t ≤ 1 / 8 := (div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 2)).mpr (by linarith)
  have hr_half : r ≤ 1 / 2 := radius_le_half_of_avgDegree hn2 hr
    ((div_le_iff₀ hn1_pos).mpr (by nlinarith))
  set p := commonRegionProb x y r
  set q := exclRegionProb x y r
  have hp0 : 0 ≤ p := commonRegionProb_nonneg x y r
  have hq0 : 0 ≤ q := exclRegionProb_nonneg x y r
  have hpq1 : p + 2 * q ≤ 1 := commonRegionProb_add_two_exclRegionProb_le_one x y r
  have hpq_sum : p + q = δbar / ((n : ℝ) - 1) := by
    have h1 := torus_exclRegionProb_eq hn2 hr.le hr_half (rggAvgDegree_def n r) x y
    change q = δbar / ((n : ℝ) - 1) - p at h1; linarith
  have hp_lo : δbar / (2 * ((n : ℝ) - 1)) ≤ p := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) - 1))]
    linarith [(div_le_iff₀ hn1_pos).mp (show δbar / ((n : ℝ) - 1) ≤ 2 * p by linarith)]
  have hp_hi : p ≤ δbar / ((n : ℝ) - 1) := by linarith
  have hp_half : p ≤ 1 / 2 := by
    have : δbar / ((n : ℝ) - 1) ≤ 1 / 2 := (div_le_iff₀ hn1_pos).mpr (by nlinarith)
    linarith
  set p' : unitInterval := ⟨p, hp0, by linarith⟩
  set q' : unitInterval := ⟨q, hq0, by linarith⟩
  set W := {w : Fin n // w ≠ u ∧ w ≠ v}
  set P_other := ProbabilityTheory.uniformSampleMeasure W unitTorus2Measure
  set P_bin :=
    (ProbabilityTheory.binomial n' p').prod
      ((ProbabilityTheory.binomial n' q').prod (ProbabilityTheory.binomial n' q'))
  have hlaw_X : HasLaw (regionCounts (ι := W) x y r)
      (TauCeti.Probability.multinomialMeasure n' (fourCellSimplex p q hp0 hq0 hpq1)) P_other := by
    rw [← regionSimplex_eq_fourCellSimplex x y r]
    exact hasLaw_regionCounts_otherVertices huv x y r
  have hcouple :
      P_bin.real {z : ℕ × (ℕ × ℕ) | z.2.1 < z.1 ∧ z.2.2 < z.1 ∧ 1 < z.1} -
        6 * (n' : ℝ) * max p q ^ 2 ≤
      P_other.real {Ψ_W | regionCounts x y r Ψ_W 1 < regionCounts x y r Ψ_W 0 ∧
          regionCounts x y r Ψ_W 2 < regionCounts x y r Ψ_W 0 ∧
          1 < regionCounts x y r Ψ_W 0} := by
    simpa only [P_bin, p', q'] using multinomial_prob_ge_binomial_sub_six hp0 hq0 hpq1 hlaw_X
      (fun y : ℕ × ℕ × ℕ ↦ y.2.1 < y.1 ∧ y.2.2 < y.1 ∧ 1 < y.1)
  have hmax_sq : 6 * (n' : ℝ) * max p q ^ 2 ≤ 6 * t := by
    rw [max_eq_left hxy_reg]
    have h1 : p ^ 2 ≤ (δbar / ((n : ℝ) - 1)) ^ 2 := by nlinarith
    have h2 : (n' : ℝ) * (δbar / ((n : ℝ) - 1)) ^ 2 ≤ t := by
      rw [hn'_cast, div_pow, show ((n : ℝ) - 2) * (δbar ^ 2 / ((n : ℝ) - 1) ^ 2) =
        δbar ^ 2 * (((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2) by ring]
      have hfrac : ((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2 ≤ 1 / ((n : ℝ) - 2) :=
        (div_le_div_iff₀ (sq_pos_of_pos hn1_pos) (by linarith)).mpr (by nlinarith)
      calc δbar ^ 2 * (((n : ℝ) - 2) / ((n : ℝ) - 1) ^ 2)
          ≤ δbar ^ 2 * (1 / ((n : ℝ) - 2)) := mul_le_mul_of_nonneg_left hfrac (sq_nonneg δbar)
        _ = t := by simp only [t]; ring
    nlinarith
  rcases indep_prod_binomial_coords (n' := n') p' q' with ⟨hY₁, hY₂, hY₃, h1_23, h23⟩
  have hassoc :
      P_bin.real {z : ℕ × (ℕ × ℕ) | z.2.1 < z.1} * P_bin.real {z : ℕ × (ℕ × ℕ) | z.2.2 < z.1} *
        P_bin.real {z : ℕ × (ℕ × ℕ) | 1 < z.1} ≤
      P_bin.real {z : ℕ × (ℕ × ℕ) | z.2.1 < z.1 ∧ z.2.2 < z.1 ∧ 1 < z.1} := by
    simpa only [Function.comp_apply] using prob_gt_and_gt_and_const_ge_mul (P := P_bin)
      measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
      h1_23 h23 1
  set d₀ := Nat.floor (δbar / 2)
  set d := Nat.floor ((p' : ℝ) * ((n' : ℝ) + 1))
  have hn'1 : (n' : ℝ) + 1 = (n : ℝ) - 1 := by linarith
  have hp_prod_lo : δbar / 2 ≤ (p' : ℝ) * ((n' : ℝ) + 1) := by
    rw [hn'1]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) - 1))).mp hp_lo
    change δbar / 2 ≤ p * ((n : ℝ) - 1); linarith
  have hp_prod_hi : (p' : ℝ) * ((n' : ℝ) + 1) ≤ δbar := by
    rw [hn'1]; exact (le_div_iff₀ hn1_pos).mp hp_hi
  have hd₀_ge : 1 ≤ d₀ := Nat.le_floor (by norm_num; linarith)
  have hd₀_le_d : d₀ ≤ d := Nat.floor_mono hp_prod_lo
  have hd_ge : 1 ≤ d := le_trans hd₀_ge hd₀_le_d
  have hd2_le_δ : (d : ℝ) ^ 2 ≤ δbar ^ 2 := by
    have hd_le_δ : (d : ℝ) ≤ δbar := le_trans (Nat.floor_le (by positivity)) hp_prod_hi
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hd2_lt : (d : ℝ) ^ 2 < (n' : ℝ) := by linarith
  have hd2_div_le : (d : ℝ) ^ 2 / (n' : ℝ) ≤ t := by
    rw [hn'_cast]; exact div_le_div_of_nonneg_right hd2_le_δ (by linarith)
  set A := 1 / 2 - 1 / Real.sqrt (2 * Real.pi * (d₀ : ℝ))
  have hA_gt : 1 / 10 < A := half_sub_inv_sqrt_two_pi_ge hd₀_ge
  have hP12 : A * (1 - 8 * t) ≤ P_bin.real {z | z.2.1 < z.1} :=
    le_trans (binomial_gt_step_bound hd₀_ge hd₀_le_d ht0 ht8 hd2_div_le)
      (binomial_gt_prob_ge_bernoulli hn'_ge hp_half hxy_reg hd_ge hd2_lt hY₁ hY₂
        (h1_23.comp measurable_id measurable_fst))
  have hP13 : A * (1 - 8 * t) ≤ P_bin.real {z | z.2.2 < z.1} :=
    le_trans (binomial_gt_step_bound hd₀_ge hd₀_le_d ht0 ht8 hd2_div_le)
      (binomial_gt_prob_ge_bernoulli hn'_ge hp_half hxy_reg hd_ge hd2_lt hY₁ hY₃
        (h1_23.comp measurable_id measurable_snd))
  set B := 1 - Real.exp (-δbar / 2) * (1 + δbar / 2)
  have hB_ge : 1 / 4 ≤ B := by
    simpa [B, neg_div] using
      one_sub_exp_neg_mul_one_add_ge_quarter (show 1 ≤ δbar / 2 by linarith)
  have hPgt1 : B * (1 - 3 * t) ≤ P_bin.real {z | 1 < z.1} :=
    le_trans (binomial_gt_one_step_bound hn4 hδ_ge hp_lo hp_hi hδ_small)
      (binomial_gt_one_prob_ge_mul_sub (by omega : 1 ≤ n') hY₁)
  have h12_mul := mul_le_mul hP12 hP13 (mul_nonneg (by linarith) (by linarith)) measureReal_nonneg
  have h123_mul := mul_le_mul h12_mul hPgt1 (mul_nonneg (by linarith) (by linarith))
    (mul_nonneg measureReal_nonneg measureReal_nonneg)
  have hcomb := combine_three_factor_errors hA_gt hB_ge ht0 ht8 (le_trans h123_mul hassoc)
  exact le_trans hcomb (le_trans (by linarith) hcouple)

private lemma measurePreserving_splitPair {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    MeasurePreserving
      (fun Ψ : Fin n → UnitTorus2 ↦
        ((Ψ u, Ψ v), fun w : {w : Fin n // w ≠ u ∧ w ≠ v} ↦ Ψ w.1))
      (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure)
      ((unitTorus2Measure.prod unitTorus2Measure).prod
        (ProbabilityTheory.uniformSampleMeasure {w : Fin n // w ≠ u ∧ w ≠ v}
          unitTorus2Measure)) := by
  set μ := ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure
  set W := {w : Fin n // w ≠ u ∧ w ≠ v}
  have hind := ProbabilityTheory.iIndepFun_eval_uniformSampleMeasure (ι := Fin n) unitTorus2Measure
  have hlaw_eval :=
    ProbabilityTheory.measurePreserving_eval_uniformSampleMeasure (ι := Fin n) unitTorus2Measure
  have hlaw_uv : HasLaw (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ u, Ψ v))
      (unitTorus2Measure.prod unitTorus2Measure) μ :=
    (hind.indepFun huv).hasLaw_prod (hlaw_eval u).hasLaw (hlaw_eval v).hasLaw
  have hlaw_W : HasLaw (fun Ψ : Fin n → UnitTorus2 ↦ (fun w : W ↦ Ψ w.1))
      (ProbabilityTheory.uniformSampleMeasure W unitTorus2Measure) μ := by
    rw [ProbabilityTheory.uniformSampleMeasure_def]
    exact (hind.precomp Subtype.val_injective).hasLaw_pi fun w ↦ (hlaw_eval w.1).hasLaw
  let S₁ : Finset (Fin n) := {u, v}
  let S₂ : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ w ≠ u ∧ w ≠ v
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hw1 hw2
    rcases hw1 with rfl | rfl <;> [exact hw2.1 rfl; exact hw2.2 rfl]
  have hφ : Measurable fun f : S₁ → UnitTorus2 ↦ (f ⟨u, by simp [S₁]⟩, f ⟨v, by simp [S₁]⟩) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hψ : Measurable fun f : S₂ → UnitTorus2 ↦
      (fun w : W ↦ f ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩) :=
    measurable_pi_iff.mpr fun w ↦ measurable_pi_apply _
  have hind_pair : IndepFun (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ u, Ψ v))
      (fun Ψ : Fin n → UnitTorus2 ↦ (fun w : W ↦ Ψ w.1)) μ :=
    (hind.indepFun_finset S₁ S₂ hdisj fun i ↦ measurable_pi_apply i).comp hφ hψ
  exact ⟨((measurable_pi_apply u).prodMk (measurable_pi_apply v)).prodMk
    (measurable_pi_iff.mpr fun w : W ↦ measurable_pi_apply w.1),
    (hind_pair.hasLaw_prod hlaw_uv hlaw_W).map_eq⟩

private lemma measurable_regionCounts_prod {ι : Type*} [Fintype ι] (r : ℝ) (k : Fin 4) :
    Measurable fun p : (UnitTorus2 × UnitTorus2) × (ι → UnitTorus2) ↦
      regionCounts p.1.1 p.1.2 r p.2 k := by
  classical
  rw [show (fun p : (UnitTorus2 × UnitTorus2) × (ι → UnitTorus2) ↦
      regionCounts p.1.1 p.1.2 r p.2 k) =
      fun p ↦ ∑ w : ι, if regionIndex p.1.1 p.1.2 r (p.2 w) = k then (1 : ℕ) else 0 by
    ext p; rw [regionCounts_apply, Finset.card_filter]]
  refine Finset.measurable_sum Finset.univ fun w _ ↦ ?_
  have hmeas1 : Measurable fun p : (UnitTorus2 × UnitTorus2) × (ι → UnitTorus2) ↦
      dist (p.2 w) p.1.1 :=
    ((measurable_pi_apply w).comp measurable_snd).dist (measurable_fst.comp measurable_fst)
  have hmeas2 : Measurable fun p : (UnitTorus2 × UnitTorus2) × (ι → UnitTorus2) ↦
      dist (p.2 w) p.1.2 :=
    ((measurable_pi_apply w).comp measurable_snd).dist (measurable_snd.comp measurable_fst)
  have hm1 : MeasurableSet {p : (UnitTorus2 × UnitTorus2) × (ι → UnitTorus2) |
      dist (p.2 w) p.1.1 ≤ r} := measurableSet_Iic.preimage hmeas1
  have hm2 : MeasurableSet {p : (UnitTorus2 × UnitTorus2) × (ι → UnitTorus2) |
      dist (p.2 w) p.1.2 ≤ r} := measurableSet_Iic.preimage hmeas2
  have hmk : MeasurableSet {p : (UnitTorus2 × UnitTorus2) × (ι → UnitTorus2) |
      regionIndex p.1.1 p.1.2 r (p.2 w) = k} := by
    fin_cases k
    · convert hm1.inter hm2 using 1; ext p; simp
    · convert hm1.diff hm2 using 1; ext p; simp [not_le]
    · convert hm2.diff hm1 using 1; ext p; simp [not_le]
    · convert (hm1.union hm2).compl using 1; ext p; simp [not_le]
  exact Measurable.ite hmk measurable_const measurable_const

/-- Quantitative per-edge monochrome probability lower bound on `rggFspMeasure n`:
for any distinct vertices `u ≠ v`, whenever `0 < r`, `2 ≤ δbar`, and `8 δbar² ≤ n - 2`,
`P({u, v} ∈ E ∧ M_{u, v}) ≥ (1 / 2 + rggSegregationTerm δbar * (1 - 2419 δbar² / (n - 2))) *
  P({u, v} ∈ E)`. -/
theorem rgg_edge_monochrome_prob_ge_quant {n : ℕ} {u v : Fin n} (huv : u ≠ v)
    {r : ℝ} (hr : 0 < r)
    (hδ_ge : 2 ≤ rggAvgDegree n r)
    (hδ_small : 8 * rggAvgDegree n r ^ 2 ≤ (n : ℝ) - 2) :
    (1 / 2 + rggSegregationTerm (rggAvgDegree n r) *
        (1 - 2419 * (rggAvgDegree n r ^ 2 / ((n : ℝ) - 2)))) *
        (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure).real
          {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ r).Adj u v} ≤
      (rggFspMeasure n).real
        {ω | (SimpleGraph.geometricGraph ω.1 r).Adj u v ∧
             ω.2 ∈ monochromeEvent (SimpleGraph.geometricGraph ω.1 r) u v} := by
  classical
  set δbar := rggAvgDegree n r
  set t := δbar ^ 2 / ((n : ℝ) - 2)
  set μ_G := ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure
  set E_adj : Set (Fin n → UnitTorus2) := {Ψ | (SimpleGraph.geometricGraph Ψ r).Adj u v}
  set E_large : Set (Fin n → UnitTorus2) :=
    {Ψ | (SimpleGraph.geometricGraph Ψ r).Adj u v ∧
         exclNeighborCard (SimpleGraph.geometricGraph Ψ r) u v ≤
           commonNeighborCard (SimpleGraph.geometricGraph Ψ r) u v ∧
         exclNeighborCard (SimpleGraph.geometricGraph Ψ r) v u ≤
           commonNeighborCard (SimpleGraph.geometricGraph Ψ r) u v ∧
         1 < commonNeighborCard (SimpleGraph.geometricGraph Ψ r) u v}
  have hn_gt : (34 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by linarith)
  have hr_half : r ≤ 1 / 2 := radius_le_half_of_avgDegree hn2 hr
    ((div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 1)).mpr (by nlinarith))
  have hstep12 :
      (1 / 2 : ℝ) * μ_G.real E_adj + ((3 / 16 : ℝ) ^ 2 / 2) * μ_G.real E_large ≤
        (rggFspMeasure n).real
          {ω | (SimpleGraph.geometricGraph ω.1 r).Adj u v ∧
               ω.2 ∈ monochromeEvent (SimpleGraph.geometricGraph ω.1 r) u v} := by
    let M_set : Set ((Fin n → UnitTorus2) × ((Fin n → Bool) × (Fin n → Bool))) :=
      {ω | (SimpleGraph.geometricGraph ω.1 r).Adj u v ∧
           ω.2 ∈ monochromeEvent (SimpleGraph.geometricGraph ω.1 r) u v}
    have hM_meas : MeasurableSet M_set :=
      measurableSet_rggFsp_of_graph n r fun G στ ↦ G.Adj u v ∧ στ ∈ monochromeEvent G u v
    have hE_adj_meas : MeasurableSet E_adj :=
      measurableSet_of_geometricGraph n r fun G ↦ G.Adj u v
    have hE_large_meas : MeasurableSet E_large :=
      measurableSet_of_geometricGraph n r fun G ↦
        G.Adj u v ∧ exclNeighborCard G u v ≤ commonNeighborCard G u v ∧
        exclNeighborCard G v u ≤ commonNeighborCard G u v ∧ 1 < commonNeighborCard G u v
    have hprod_eq : (rggFspMeasure n) M_set =
        ∫⁻ Ψ, (if Ψ ∈ E_adj then fspMeasure (Fin n)
            (monochromeEvent (SimpleGraph.geometricGraph Ψ r) u v) else 0) ∂μ_G := by
      rw [rggFspMeasure_def, Measure.prod_apply hM_meas]
      refine lintegral_congr fun Ψ ↦ ?_
      by_cases hΨ : Ψ ∈ E_adj
      · simp only [hΨ, ↓reduceIte]; congr 1; ext στ
        simp only [Set.mem_preimage, M_set, Set.mem_ofPred_eq]; exact and_iff_right hΨ
      · simp only [hΨ, ↓reduceIte]
        rw [show Prod.mk Ψ ⁻¹' M_set = ∅ by
          ext στ; simp only [Set.mem_preimage, M_set, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]; exact fun h ↦ hΨ h.1, measure_empty]
    let g1 : (Fin n → UnitTorus2) → ℝ :=
      fun Ψ ↦ (1 / 2 : ℝ) * E_adj.indicator (1 : (Fin n → UnitTorus2) → ℝ) Ψ
    let g2 : (Fin n → UnitTorus2) → ℝ :=
      fun Ψ ↦ ((3 / 16 : ℝ) ^ 2 / 2) * E_large.indicator (1 : (Fin n → UnitTorus2) → ℝ) Ψ
    let g_lo : (Fin n → UnitTorus2) → ℝ := fun Ψ ↦ g1 Ψ + g2 Ψ
    have hg_pt : ∀ Ψ, ENNReal.ofReal (g_lo Ψ) ≤
        if Ψ ∈ E_adj then fspMeasure (Fin n)
          (monochromeEvent (SimpleGraph.geometricGraph Ψ r) u v) else 0 := fun Ψ ↦ by
      by_cases hadj : Ψ ∈ E_adj
      · simp only [hadj, ↓reduceIte]
        rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def]
        have hmono := monochrome_prob_ge_of_decisive (SimpleGraph.geometricGraph Ψ r) hadj
        by_cases hlg : Ψ ∈ E_large
        · have hdec := decisive_prob_ge_of_large_commonNeighbor (SimpleGraph.geometricGraph Ψ r)
            hlg.2.1 hlg.2.2.1 hlg.2.2.2
          simp only [g_lo, g1, g2, Set.indicator_of_mem hadj, Set.indicator_of_mem hlg,
            Pi.one_apply, mul_one]; linarith
        · simp only [g_lo, g1, g2, Set.indicator_of_mem hadj, Set.indicator_of_notMem hlg,
            Pi.one_apply, mul_one, mul_zero, add_zero]
          linarith [measureReal_nonneg (μ := fspMeasure (Fin n))
            (s := decisiveEvent (SimpleGraph.geometricGraph Ψ r) u v)]
      · simp [g_lo, g1, g2, hadj, show Ψ ∉ E_large from fun h ↦ hadj h.1]
    have hg_nonneg : ∀ Ψ, 0 ≤ g_lo Ψ := fun Ψ ↦
      add_nonneg (mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) Ψ))
        (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) Ψ))
    have hg_int1 : Integrable g1 μ_G :=
      ((integrable_const (1 : ℝ)).indicator hE_adj_meas).const_mul (1 / 2)
    have hg_int2 : Integrable g2 μ_G :=
      ((integrable_const (1 : ℝ)).indicator hE_large_meas).const_mul ((3 / 16 : ℝ) ^ 2 / 2)
    have hg_int : Integrable g_lo μ_G := hg_int1.add hg_int2
    have hlint_le : ENNReal.ofReal (∫ Ψ, g_lo Ψ ∂μ_G) ≤ (rggFspMeasure n) M_set := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg),
        hprod_eq]
      exact lintegral_mono hg_pt
    have hreal_le := ENNReal.toReal_mono (measure_ne_top _ _) hlint_le
    rw [ENNReal.toReal_ofReal (integral_nonneg hg_nonneg), ← measureReal_def] at hreal_le
    have hint_eq : ∫ Ψ, g_lo Ψ ∂μ_G =
        (1 / 2 : ℝ) * μ_G.real E_adj + ((3 / 16 : ℝ) ^ 2 / 2) * μ_G.real E_large := by
      change ∫ Ψ, g1 Ψ + g2 Ψ ∂μ_G = _
      rw [integral_add hg_int1 hg_int2]
      simp only [g1, g2, integral_const_mul, integral_indicator_one hE_adj_meas,
        integral_indicator_one hE_large_meas]
    rwa [hint_eq] at hreal_le
  set c_fixed : ℝ :=
    (1 / 2 - 1 / Real.sqrt (2 * Real.pi * (Nat.floor (δbar / 2) : ℝ))) ^ 2 *
      (1 - Real.exp (-δbar / 2) * (1 + δbar / 2)) * (1 - 2419 * t)
  have hstep34 : (4 / 5 : ℝ) ^ 2 * c_fixed * μ_G.real E_adj ≤ μ_G.real E_large := by
    set W := {w : Fin n // w ≠ u ∧ w ≠ v}
    set P_W := ProbabilityTheory.uniformSampleMeasure W unitTorus2Measure
    set μ2 := unitTorus2Measure.prod unitTorus2Measure
    let f : (Fin n → UnitTorus2) → (UnitTorus2 × UnitTorus2) × (W → UnitTorus2) :=
      fun Ψ ↦ ((Ψ u, Ψ v), fun w : W ↦ Ψ w.1)
    let G_xy : Set (UnitTorus2 × UnitTorus2) := {p | dist p.1 p.2 ≤ 4 / 5 * r}
    have hG_xy_meas : MeasurableSet G_xy :=
      (isClosed_le continuous_dist continuous_const).measurableSet
    let S_good : Set ((UnitTorus2 × UnitTorus2) × (W → UnitTorus2)) :=
      {p | dist p.1.1 p.1.2 ≤ 4 / 5 * r ∧
           regionCounts p.1.1 p.1.2 r p.2 1 < regionCounts p.1.1 p.1.2 r p.2 0 ∧
           regionCounts p.1.1 p.1.2 r p.2 2 < regionCounts p.1.1 p.1.2 r p.2 0 ∧
           1 < regionCounts p.1.1 p.1.2 r p.2 0}
    have hS_meas : MeasurableSet S_good := by
      have h0 := measurable_regionCounts_prod (ι := W) r 0
      have h1 := measurable_regionCounts_prod (ι := W) r 1
      have h2 := measurable_regionCounts_prod (ι := W) r 2
      exact (hG_xy_meas.preimage measurable_fst).inter ((measurableSet_lt h1 h0).inter
        ((measurableSet_lt h2 h0).inter (measurableSet_lt measurable_const h0)))
    have hsub : f ⁻¹' S_good ⊆ E_large := fun Ψ hΨ ↦ by
      simp only [Set.mem_preimage, S_good, Set.mem_ofPred_eq, f] at hΨ
      have hadj : (SimpleGraph.geometricGraph Ψ r).Adj u v :=
        (SimpleGraph.geometricGraph_adj Ψ r u v).mpr ⟨huv, by linarith [hΨ.1]⟩
      refine ⟨hadj, ?_, ?_, ?_⟩
      · rw [commonNeighborCard_geometricGraph_eq Ψ (r := r) (x := Ψ u) (y := Ψ v) rfl rfl,
          exclNeighborCard_geometricGraph_eq Ψ (x := Ψ u) (y := Ψ v) rfl rfl hadj]
        exact hΨ.2.1
      · rw [commonNeighborCard_geometricGraph_eq Ψ (r := r) (x := Ψ u) (y := Ψ v) rfl rfl,
          exclNeighborCard_geometricGraph_symm_eq Ψ (x := Ψ u) (y := Ψ v) rfl rfl hadj]
        exact hΨ.2.2.1
      · rw [commonNeighborCard_geometricGraph_eq Ψ (r := r) (x := Ψ u) (y := Ψ v) rfl rfl]
        exact hΨ.2.2.2
    have hmp := measurePreserving_splitPair huv
    have hlow_enn : ENNReal.ofReal c_fixed * μ2 G_xy ≤ (μ2.prod P_W) S_good := by
      rw [Measure.prod_apply hS_meas]
      calc ENNReal.ofReal c_fixed * μ2 G_xy
          = ∫⁻ xy, G_xy.indicator (fun _ ↦ ENNReal.ofReal c_fixed) xy ∂μ2 := by
            rw [lintegral_indicator hG_xy_meas, lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ xy, P_W (Prod.mk xy ⁻¹' S_good) ∂μ2 := by
            refine lintegral_mono fun ⟨x, y⟩ ↦ ?_
            by_cases hxy : (x, y) ∈ G_xy
            · simp only [Set.indicator_of_mem hxy]
              rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def]
              rw [show Prod.mk (x, y) ⁻¹' S_good =
                  {Ψ_W : W → UnitTorus2 |
                    regionCounts x y r Ψ_W 1 < regionCounts x y r Ψ_W 0 ∧
                    regionCounts x y r Ψ_W 2 < regionCounts x y r Ψ_W 0 ∧
                    1 < regionCounts x y r Ψ_W 0} by
                ext Ψ_W
                simp only [Set.mem_preimage, S_good, G_xy, Set.mem_ofPred_eq] at hxy ⊢
                exact ⟨fun h ↦ h.2, fun h ↦ ⟨hxy, h⟩⟩]
              exact rgg_large_commonNeighbor_prob_fixed_pair huv hr hδ_ge hδ_small
                (exclRegionProb_le_commonRegionProb_of_dist_le hr hxy)
            · simp [Set.indicator_of_notMem hxy]
    have hlow_real : c_fixed * μ2.real G_xy ≤ μ_G.real E_large := by
      have h1 : ENNReal.ofReal c_fixed * μ2 G_xy ≤ μ_G E_large :=
        le_trans hlow_enn (hmp.measure_preimage hS_meas.nullMeasurableSet ▸ measure_mono hsub)
      have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
      rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def] at h2
      have h3 : c_fixed ≤ (ENNReal.ofReal c_fixed).toReal := by
        rcases le_total 0 c_fixed with hc | hc
        · rw [ENNReal.toReal_ofReal hc]
        · rw [ENNReal.ofReal_of_nonpos hc, ENNReal.toReal_zero]; exact hc
      exact le_trans (mul_le_mul_of_nonneg_right h3 measureReal_nonneg) h2
    have hG_xy_val : μ2.real G_xy = (4 / 5 : ℝ) ^ 2 * μ_G.real E_adj := by
      have hmp_uv : MeasurePreserving (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ u, Ψ v)) μ_G μ2 :=
        (MeasureTheory.measurePreserving_fst (μ := μ2) (ν := P_W)).comp hmp
      rw [show μ2.real G_xy = μ_G.real {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ 4 / 5 * r} by
          rw [measureReal_def, measureReal_def,
            ← hmp_uv.measure_preimage hG_xy_meas.nullMeasurableSet]; rfl,
        show E_adj = {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ r} by
          ext Ψ; simp [E_adj, SimpleGraph.geometricGraph_adj, huv],
        uniformSampleMeasure_real_dist_le n huv (4 / 5 * r),
        uniformSampleMeasure_real_dist_le n huv r,
        unitTorus2Measure_real_closedBall 0 (by positivity) (by linarith),
        unitTorus2Measure_real_closedBall 0 hr.le hr_half]; ring
    rw [hG_xy_val] at hlow_real; linarith
  have hconst : ((3 / 16 : ℝ) ^ 2 / 2) * ((4 / 5 : ℝ) ^ 2 * c_fixed) =
      rggSegregationTerm δbar * (1 - 2419 * t) := by
    rw [rggSegregationTerm_def]; simp only [c_fixed]; ring
  have hscale := mul_le_mul_of_nonneg_left hstep34 (by positivity : (0 : ℝ) ≤ (3 / 16 : ℝ) ^ 2 / 2)
  linarith [congrArg (· * μ_G.real E_adj) hconst]

/-! ### 4. Expected Edge Count, Monochrome Edge Count, and Pairwise Edge Independence -/

private def offDiagPairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

private lemma card_offDiagPairs (n : ℕ) : (offDiagPairs n).card = n.choose 2 := by
  classical
  rw [offDiagPairs, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma mem_offDiagPairs_iff {n : ℕ} {e : Sym2 (Fin n)} :
    e ∈ offDiagPairs n ↔ ¬ e.IsDiag := by
  classical
  rw [offDiagPairs, SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with | _ u v => simp

private lemma edgeFinset_card_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : G.edgeFinset.card ≤ n.choose 2 := by
  rw [← card_offDiagPairs n]
  exact Finset.card_le_card fun e he ↦
    mem_offDiagPairs_iff.mpr (G.not_isDiag_of_mem_edgeFinset he)

private lemma edgeFinset_card_eq_sum_offDiag {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (G.edgeFinset.card : ℝ) =
      ∑ e ∈ offDiagPairs n, if e ∈ G.edgeFinset then (1 : ℝ) else 0 := by
  classical
  have hsub : G.edgeFinset ⊆ offDiagPairs n := fun e he ↦
    mem_offDiagPairs_iff.mpr (G.not_isDiag_of_mem_edgeFinset he)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
    Finset.sum_const, nsmul_eq_mul, mul_one]

private def isMonochromeSym2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (στ : (Fin n → Bool) × (Fin n → Bool)) (e : Sym2 (Fin n)) : Bool :=
  Sym2.lift ⟨fun u v ↦ decide (fspStep G στ.1 στ.2 u = fspStep G στ.1 στ.2 v),
    fun u v ↦ by simp [eq_comm]⟩ e

private lemma monochromeEdgeCount_eq_sum_offDiag {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (στ : (Fin n → Bool) × (Fin n → Bool)) :
    (monochromeEdgeCount G στ : ℝ) =
      ∑ e ∈ offDiagPairs n,
        if e ∈ G.edgeFinset ∧ isMonochromeSym2 G στ e = true then (1 : ℝ) else 0 := by
  classical
  rw [monochromeEdgeCount_def]
  have hfilt : (offDiagPairs n).filter
      (fun e ↦ e ∈ G.edgeFinset ∧ isMonochromeSym2 G στ e = true) =
      G.edgeFinset.filter (fun e ↦ isMonochromeSym2 G στ e = true) := by
    ext e; simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, hG, hm⟩ ↦ ⟨hG, hm⟩,
      fun ⟨hG, hm⟩ ↦ ⟨mem_offDiagPairs_iff.mpr (G.not_isDiag_of_mem_edgeFinset hG), hG, hm⟩⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl

private lemma integral_indicator_edge_uniformSample (n : ℕ) (r : ℝ) {e : Sym2 (Fin n)}
    (he : e ∈ offDiagPairs n) :
    ∫ Ψ, (if e ∈ (SimpleGraph.geometricGraph Ψ r).edgeFinset then (1 : ℝ) else 0)
        ∂(ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure) =
      unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [mem_offDiagPairs_iff] using he
    let E : Set (Fin n → UnitTorus2) := {Ψ | dist (Ψ u) (Ψ v) ≤ r}
    have hE_meas : MeasurableSet E :=
      (isClosed_le ((continuous_apply u).dist (continuous_apply v)) continuous_const).measurableSet
    rw [show (fun Ψ : Fin n → UnitTorus2 ↦
        if s(u, v) ∈ (SimpleGraph.geometricGraph Ψ r).edgeFinset then (1 : ℝ) else 0) =
        E.indicator (1 : (Fin n → UnitTorus2) → ℝ) by
      ext Ψ; by_cases h : dist (Ψ u) (Ψ v) ≤ r <;>
        simp [E, h, SimpleGraph.mem_edgeFinset, SimpleGraph.geometricGraph_adj, huv],
      integral_indicator_one hE_meas, uniformSampleMeasure_real_dist_le n huv r]

/-- Expected number of edges in a random geometric graph `G(n, r)` on `UnitTorus2` under
`rggFspMeasure n`. -/
theorem integral_edgeFinset_card_rgg (n : ℕ) (r : ℝ) :
    ∫ ω, ((SimpleGraph.geometricGraph ω.1 r).edgeFinset.card : ℝ) ∂(rggFspMeasure n) =
      (n.choose 2 : ℝ) * unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r) := by
  classical
  rw [integral_rggFsp_fst n (fun Ψ ↦ ((SimpleGraph.geometricGraph Ψ r).edgeFinset.card : ℝ))]
  simp_rw [edgeFinset_card_eq_sum_offDiag]
  rw [MeasureTheory.integral_finsetSum]
  · calc ∑ e ∈ offDiagPairs n,
          ∫ Ψ, (if e ∈ (SimpleGraph.geometricGraph Ψ r).edgeFinset then (1 : ℝ) else 0)
            ∂(ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure)
        = ∑ _e ∈ offDiagPairs n, unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r) :=
          Finset.sum_congr rfl fun e he ↦ integral_indicator_edge_uniformSample n r he
      _ = (n.choose 2 : ℝ) * unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r) := by
          rw [Finset.sum_const, card_offDiagPairs, nsmul_eq_mul]
  · intro e _
    exact integrable_uniformSample_of_graph_bound n r
      (fun G ↦ if e ∈ G.edgeFinset then (1 : ℝ) else 0) 1 fun G ↦ by split_ifs <;> norm_num

/-- For `0 ≤ r ≤ 1 / 2`, the expected number of edges of `G(n, r)` on `UnitTorus2` equals
`n * rggAvgDegree n r / 2`. -/
theorem integral_edgeFinset_card_rgg_eq_avgDegree (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 2) :
    ∫ ω, ((SimpleGraph.geometricGraph ω.1 r).edgeFinset.card : ℝ) ∂(rggFspMeasure n) =
      (n : ℝ) * rggAvgDegree n r / 2 := by
  rw [integral_edgeFinset_card_rgg, unitTorus2Measure_real_closedBall 0 hr0 hr, rggAvgDegree_def]
  have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    cases n with
    | zero => simp
    | succ m =>
      have hdiv : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      rw [Nat.add_sub_cancel, Nat.cast_div hdiv (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
  rw [hch]; ring

/-- Quantitative lower bound on the expected number of monochrome edges on `rggFspMeasure n`. -/
theorem integral_monochromeEdgeCount_rgg_ge_quant {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hδ_ge : 2 ≤ rggAvgDegree n r)
    (hδ_small : 8 * rggAvgDegree n r ^ 2 ≤ (n : ℝ) - 2) :
    (1 / 2 + rggSegregationTerm (rggAvgDegree n r) *
        (1 - 2419 * (rggAvgDegree n r ^ 2 / ((n : ℝ) - 2)))) *
        (∫ ω, ((SimpleGraph.geometricGraph ω.1 r).edgeFinset.card : ℝ) ∂(rggFspMeasure n)) ≤
      ∫ ω, (monochromeEdgeCount (SimpleGraph.geometricGraph ω.1 r) ω.2 : ℝ)
        ∂(rggFspMeasure n) := by
  classical
  simp_rw [monochromeEdgeCount_eq_sum_offDiag]
  rw [MeasureTheory.integral_finsetSum, integral_edgeFinset_card_rgg]
  · set α := 1 / 2 + rggSegregationTerm (rggAvgDegree n r) *
        (1 - 2419 * (rggAvgDegree n r ^ 2 / ((n : ℝ) - 2)))
    have hterm : ∀ e ∈ offDiagPairs n,
        α * unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r) ≤
          ∫ ω, (if e ∈ (SimpleGraph.geometricGraph ω.1 r).edgeFinset ∧
              isMonochromeSym2 (SimpleGraph.geometricGraph ω.1 r) ω.2 e = true
            then (1 : ℝ) else 0) ∂(rggFspMeasure n) := fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [mem_offDiagPairs_iff] using he
        let S : Set ((Fin n → UnitTorus2) × ((Fin n → Bool) × (Fin n → Bool))) :=
          {ω | (SimpleGraph.geometricGraph ω.1 r).Adj u v ∧
               ω.2 ∈ monochromeEvent (SimpleGraph.geometricGraph ω.1 r) u v}
        have hS_meas : MeasurableSet S :=
          measurableSet_rggFsp_of_graph n r fun G στ ↦ G.Adj u v ∧ στ ∈ monochromeEvent G u v
        have hfun : (fun ω : (Fin n → UnitTorus2) × ((Fin n → Bool) × (Fin n → Bool)) ↦
            if s(u, v) ∈ (SimpleGraph.geometricGraph ω.1 r).edgeFinset ∧
                isMonochromeSym2 (SimpleGraph.geometricGraph ω.1 r) ω.2 s(u, v) = true
            then (1 : ℝ) else 0) =
            S.indicator (1 : ((Fin n → UnitTorus2) × ((Fin n → Bool) × (Fin n → Bool))) → ℝ) := by
          ext ω
          have hiff : (s(u, v) ∈ (SimpleGraph.geometricGraph ω.1 r).edgeFinset ∧
              isMonochromeSym2 (SimpleGraph.geometricGraph ω.1 r) ω.2 s(u, v) = true) ↔
              ω ∈ S := by
            simp [S, isMonochromeSym2, SimpleGraph.mem_edgeFinset, mem_monochromeEvent_iff]
          by_cases h : ω ∈ S
          · rw [Set.indicator_of_mem h, Pi.one_apply,
              ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mpr h)).elim]
          · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr fun hc ↦ (h (hiff.mp hc)).elim]
        rw [hfun, integral_indicator_one hS_meas,
          show unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r) =
            (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure).real
              {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ r).Adj u v} by
            rw [show {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ r).Adj u v} =
                {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ r} by
              ext Ψ; simp [SimpleGraph.geometricGraph_adj, huv],
              uniformSampleMeasure_real_dist_le n huv r]]
        exact rgg_edge_monochrome_prob_ge_quant huv hr hδ_ge hδ_small
    calc α * ((n.choose 2 : ℝ) * unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r))
        = ∑ _e ∈ offDiagPairs n,
            α * unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r) := by
          rw [Finset.sum_const, card_offDiagPairs, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hterm
  · intro e _
    exact integrable_rggFsp_of_graph_bound n r (fun G στ ↦
      if e ∈ G.edgeFinset ∧ isMonochromeSym2 G στ e = true then (1 : ℝ) else 0) 1 fun G στ ↦ by
      split_ifs <;> norm_num

private lemma uniformSampleMeasure_real_dist_and_dist_disjoint {n : ℕ}
    {u₁ v₁ u₂ v₂ : Fin n} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hu12 : u₁ ≠ u₂) (hu1v2 : u₁ ≠ v₂) (hv1u2 : v₁ ≠ u₂) (hv12 : v₁ ≠ v₂) (r : ℝ) :
    (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure).real
      {Ψ : Fin n → UnitTorus2 | dist (Ψ u₁) (Ψ v₁) ≤ r ∧ dist (Ψ u₂) (Ψ v₂) ≤ r} =
      unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r) ^ 2 := by
  set μ := ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure
  have hind := ProbabilityTheory.iIndepFun_eval_uniformSampleMeasure (ι := Fin n) unitTorus2Measure
  have hlaw_eval :=
    ProbabilityTheory.measurePreserving_eval_uniformSampleMeasure (ι := Fin n) unitTorus2Measure
  let S₁ : Finset (Fin n) := {u₁, v₁}
  let S₂ : Finset (Fin n) := {u₂, v₂}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;> contradiction
  have hφ₁ : Measurable fun f : S₁ → UnitTorus2 ↦
      (f ⟨u₁, by simp [S₁]⟩, f ⟨v₁, by simp [S₁]⟩) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hφ₂ : Measurable fun f : S₂ → UnitTorus2 ↦
      (f ⟨u₂, by simp [S₂]⟩, f ⟨v₂, by simp [S₂]⟩) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hind_p : IndepFun (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ u₁, Ψ v₁))
      (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ u₂, Ψ v₂)) μ :=
    (hind.indepFun_finset S₁ S₂ hdisj fun i ↦ measurable_pi_apply i).comp hφ₁ hφ₂
  have hlaw1 : HasLaw (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ u₁, Ψ v₁))
      (unitTorus2Measure.prod unitTorus2Measure) μ :=
    (hind.indepFun h1).hasLaw_prod (hlaw_eval u₁).hasLaw (hlaw_eval v₁).hasLaw
  have hlaw2 : HasLaw (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ u₂, Ψ v₂))
      (unitTorus2Measure.prod unitTorus2Measure) μ :=
    (hind.indepFun h2).hasLaw_prod (hlaw_eval u₂).hasLaw (hlaw_eval v₂).hasLaw
  have hlaw12 := hind_p.hasLaw_prod hlaw1 hlaw2
  let D : Set (UnitTorus2 × UnitTorus2) := {q | dist q.1 q.2 ≤ r}
  have hD_meas : MeasurableSet D := (isClosed_le continuous_dist continuous_const).measurableSet
  have h12 : μ.real {Ψ | dist (Ψ u₁) (Ψ v₁) ≤ r ∧ dist (Ψ u₂) (Ψ v₂) ≤ r} =
      (unitTorus2Measure.prod unitTorus2Measure).real D *
        (unitTorus2Measure.prod unitTorus2Measure).real D := by
    change μ.real {Ψ | (Ψ u₁, Ψ v₁) ∈ D ∧ (Ψ u₂, Ψ v₂) ∈ D} = _
    rw [hlaw12.measureReal_eq (p := fun p : (UnitTorus2 × UnitTorus2) × (UnitTorus2 × UnitTorus2) ↦
        p.1 ∈ D ∧ p.2 ∈ D) (hD_meas.prod hD_meas)]
    change ((unitTorus2Measure.prod unitTorus2Measure).prod
      (unitTorus2Measure.prod unitTorus2Measure)).real (D ×ˢ D) = _
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def]
  have hD_val : (unitTorus2Measure.prod unitTorus2Measure).real D =
      unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r) := by
    change (unitTorus2Measure.prod unitTorus2Measure).real {q : UnitTorus2 × UnitTorus2 | q ∈ D} = _
    rw [← hlaw1.measureReal_eq (p := fun q : UnitTorus2 × UnitTorus2 ↦ q ∈ D) hD_meas]
    exact uniformSampleMeasure_real_dist_le n h1 r
  rw [h12, hD_val, sq]

private lemma uniformSampleMeasure_real_dist_and_dist_shared {n : ℕ}
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (r : ℝ) :
    (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure).real
      {Ψ : Fin n → UnitTorus2 | dist (Ψ a) (Ψ b) ≤ r ∧ dist (Ψ a) (Ψ c) ≤ r} =
      unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r) ^ 2 := by
  set μ := ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure
  have hind := ProbabilityTheory.iIndepFun_eval_uniformSampleMeasure (ι := Fin n) unitTorus2Measure
  have hlaw_eval :=
    ProbabilityTheory.measurePreserving_eval_uniformSampleMeasure (ι := Fin n) unitTorus2Measure
  let S₁ : Finset (Fin n) := {a}
  let S₂ : Finset (Fin n) := {b, c}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [S₁, S₂, Finset.mem_singleton, Finset.mem_insert] at hw1 hw2
    subst hw1; rcases hw2 with h | h <;> contradiction
  have hφ : Measurable fun f : S₁ → UnitTorus2 ↦ f ⟨a, by simp [S₁]⟩ := measurable_pi_apply _
  have hψ : Measurable fun f : S₂ → UnitTorus2 ↦
      (f ⟨b, by simp [S₂]⟩, f ⟨c, by simp [S₂]⟩) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hind_a_bc : IndepFun (fun Ψ : Fin n → UnitTorus2 ↦ Ψ a)
      (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ b, Ψ c)) μ :=
    (hind.indepFun_finset S₁ S₂ hdisj fun i ↦ measurable_pi_apply i).comp hφ hψ
  have hlaw_bc : HasLaw (fun Ψ : Fin n → UnitTorus2 ↦ (Ψ b, Ψ c))
      (unitTorus2Measure.prod unitTorus2Measure) μ :=
    (hind.indepFun hbc).hasLaw_prod (hlaw_eval b).hasLaw (hlaw_eval c).hasLaw
  have hlaw_abc := hind_a_bc.hasLaw_prod (hlaw_eval a).hasLaw hlaw_bc
  let D : Set (UnitTorus2 × (UnitTorus2 × UnitTorus2)) :=
    {p | dist p.1 p.2.1 ≤ r ∧ dist p.1 p.2.2 ≤ r}
  have hD_meas : MeasurableSet D :=
    (measurableSet_Iic.preimage (measurable_fst.dist (measurable_fst.comp measurable_snd))).inter
      (measurableSet_Iic.preimage (measurable_fst.dist (measurable_snd.comp measurable_snd)))
  rw [hlaw_abc.measureReal_eq (p := fun p ↦ dist p.1 p.2.1 ≤ r ∧ dist p.1 p.2.2 ≤ r) hD_meas,
    measureReal_def, Measure.prod_apply hD_meas]
  have hfib : ∀ x : UnitTorus2,
      (unitTorus2Measure.prod unitTorus2Measure) (Prod.mk x ⁻¹' D) =
        unitTorus2Measure (Metric.closedBall (0 : UnitTorus2) r) *
          unitTorus2Measure (Metric.closedBall (0 : UnitTorus2) r) := fun x ↦ by
    rw [show Prod.mk x ⁻¹' D = Metric.closedBall x r ×ˢ Metric.closedBall x r by
      ext ⟨y, z⟩; simp [D, Metric.mem_closedBall, dist_comm],
      Measure.prod_prod, unitTorus2Measure_closedBall_eq_zero]
  simp_rw [hfib]; simp [Measure.real, sq]

private lemma integral_mul_indicator_edges_uniformSample (n : ℕ) (r : ℝ)
    {e₁ e₂ : Sym2 (Fin n)} (he₁ : e₁ ∈ offDiagPairs n) (he₂ : e₂ ∈ offDiagPairs n)
    (hne : e₁ ≠ e₂) :
    ∫ Ψ, (if e₁ ∈ (SimpleGraph.geometricGraph Ψ r).edgeFinset then (1 : ℝ) else 0) *
          (if e₂ ∈ (SimpleGraph.geometricGraph Ψ r).edgeFinset then (1 : ℝ) else 0)
        ∂(ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure) =
      unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r) ^ 2 := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have h1 : u₁ ≠ v₁ := by simpa [mem_offDiagPairs_iff] using he₁
      have h2 : u₂ ≠ v₂ := by simpa [mem_offDiagPairs_iff] using he₂
      let S : Set (Fin n → UnitTorus2) :=
        {Ψ | dist (Ψ u₁) (Ψ v₁) ≤ r ∧ dist (Ψ u₂) (Ψ v₂) ≤ r}
      have hS_meas : MeasurableSet S :=
        (isClosed_le ((continuous_apply u₁).dist (continuous_apply v₁))
          continuous_const).measurableSet.inter
        (isClosed_le ((continuous_apply u₂).dist (continuous_apply v₂))
          continuous_const).measurableSet
      rw [show (fun Ψ : Fin n → UnitTorus2 ↦
          (if s(u₁, v₁) ∈ (SimpleGraph.geometricGraph Ψ r).edgeFinset then (1 : ℝ) else 0) *
          (if s(u₂, v₂) ∈ (SimpleGraph.geometricGraph Ψ r).edgeFinset then (1 : ℝ) else 0)) =
          S.indicator (1 : (Fin n → UnitTorus2) → ℝ) by
        ext Ψ; by_cases ha : dist (Ψ u₁) (Ψ v₁) ≤ r <;> by_cases hb : dist (Ψ u₂) (Ψ v₂) ≤ r <;>
          simp [S, ha, hb, SimpleGraph.mem_edgeFinset, SimpleGraph.geometricGraph_adj, h1, h2],
        integral_indicator_one hS_meas]
      by_cases hu12 : u₁ = u₂
      · subst hu12
        exact uniformSampleMeasure_real_dist_and_dist_shared h1 h2 (fun h ↦ hne (by rw [h])) r
      · by_cases hu1v2 : u₁ = v₂
        · subst hu1v2
          rw [show S = {Ψ | dist (Ψ u₁) (Ψ v₁) ≤ r ∧ dist (Ψ u₁) (Ψ u₂) ≤ r} by
            ext Ψ; simp only [S, Set.mem_ofPred_eq, dist_comm (Ψ u₂) (Ψ u₁)]]
          exact uniformSampleMeasure_real_dist_and_dist_shared h1 h2.symm
            (fun h ↦ hne (by rw [h, Sym2.eq_swap])) r
        · by_cases hv1u2 : v₁ = u₂
          · subst hv1u2
            rw [show S = {Ψ | dist (Ψ v₁) (Ψ u₁) ≤ r ∧ dist (Ψ v₁) (Ψ v₂) ≤ r} by
              ext Ψ; simp only [S, Set.mem_ofPred_eq, dist_comm (Ψ u₁) (Ψ v₁)]]
            exact uniformSampleMeasure_real_dist_and_dist_shared h1.symm h2 hu1v2 r
          · by_cases hv12 : v₁ = v₂
            · subst hv12
              rw [show S = {Ψ | dist (Ψ v₁) (Ψ u₁) ≤ r ∧ dist (Ψ v₁) (Ψ u₂) ≤ r} by
                ext Ψ; simp only [S, Set.mem_ofPred_eq, dist_comm (Ψ u₁) (Ψ v₁),
                  dist_comm (Ψ u₂) (Ψ v₁)]]
              exact uniformSampleMeasure_real_dist_and_dist_shared h1.symm h2.symm hu12 r
            · exact uniformSampleMeasure_real_dist_and_dist_disjoint h1 h2 hu12 hu1v2 hv1u2 hv12 r

/-- Pairwise edge independence on `UnitTorus2` implies that the variance of the edge count of
`G(n, r)` is at most its expectation: `E[(#E - E[#E])²] ≤ E[#E]`. -/
theorem variance_edgeFinset_card_rgg_le (n : ℕ) (r : ℝ) :
    ∫ ω, (((SimpleGraph.geometricGraph ω.1 r).edgeFinset.card : ℝ) -
        (∫ ω', ((SimpleGraph.geometricGraph ω'.1 r).edgeFinset.card : ℝ) ∂(rggFspMeasure n))) ^ 2
        ∂(rggFspMeasure n) ≤
      ∫ ω, ((SimpleGraph.geometricGraph ω.1 r).edgeFinset.card : ℝ) ∂(rggFspMeasure n) := by
  classical
  set p := unitTorus2Measure.real (Metric.closedBall (0 : UnitTorus2) r)
  set μ_G := ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure
  set μ_E := (n.choose 2 : ℝ) * p
  rw [integral_edgeFinset_card_rgg,
    integral_rggFsp_fst n
      (fun Ψ ↦ (((SimpleGraph.geometricGraph Ψ r).edgeFinset.card : ℝ) - μ_E) ^ 2)]
  let indE : Sym2 (Fin n) → (Fin n → UnitTorus2) → ℝ := fun e Ψ ↦
    if e ∈ (SimpleGraph.geometricGraph Ψ r).edgeFinset then (1 : ℝ) else 0
  have hexpand : ∀ Ψ,
      (((SimpleGraph.geometricGraph Ψ r).edgeFinset.card : ℝ) - μ_E) ^ 2 =
        ∑ e₁ ∈ offDiagPairs n, ∑ e₂ ∈ offDiagPairs n, (indE e₁ Ψ - p) * (indE e₂ Ψ - p) := by
    intro Ψ
    rw [show ((SimpleGraph.geometricGraph Ψ r).edgeFinset.card : ℝ) - μ_E =
        ∑ e ∈ offDiagPairs n, (indE e Ψ - p) by
      rw [edgeFinset_card_eq_sum_offDiag, Finset.sum_sub_distrib, Finset.sum_const,
        card_offDiagPairs, nsmul_eq_mul], sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e₁ _ ↦ Finset.mul_sum _ _ _
  have hint_pair : ∀ e₁ e₂ : Sym2 (Fin n),
      Integrable (fun Ψ ↦ (indE e₁ Ψ - p) * (indE e₂ Ψ - p)) μ_G := fun e₁ e₂ ↦
    integrable_uniformSample_of_graph_bound n r
      (fun G ↦ ((if e₁ ∈ G.edgeFinset then (1 : ℝ) else 0) - p) *
        ((if e₂ ∈ G.edgeFinset then (1 : ℝ) else 0) - p)) 1 fun G ↦ by
        have hp0 : 0 ≤ p := measureReal_nonneg
        have hp1 : p ≤ 1 := measureReal_le_one
        have h1 : |(if e₁ ∈ G.edgeFinset then (1 : ℝ) else 0) - p| ≤ 1 := by
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        have h2 : |(if e₂ ∈ G.edgeFinset then (1 : ℝ) else 0) - p| ≤ 1 := by
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg ((if e₁ ∈ G.edgeFinset then (1 : ℝ) else 0) - p),
          abs_nonneg ((if e₂ ∈ G.edgeFinset then (1 : ℝ) else 0) - p)]
  simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum _ fun e₁ _ ↦
    MeasureTheory.integrable_finsetSum _ fun e₂ _ ↦ hint_pair e₁ e₂]
  have hcov : ∀ e₁ ∈ offDiagPairs n, ∀ e₂ ∈ offDiagPairs n,
      ∫ Ψ, (indE e₁ Ψ - p) * (indE e₂ Ψ - p) ∂μ_G =
        if e₁ = e₂ then p * (1 - p) else 0 := fun e₁ he₁ e₂ he₂ ↦ by
    have hmul_int : Integrable (fun Ψ ↦ indE e₁ Ψ * indE e₂ Ψ) μ_G :=
      integrable_uniformSample_of_graph_bound n r (fun G ↦
        (if e₁ ∈ G.edgeFinset then (1 : ℝ) else 0) * (if e₂ ∈ G.edgeFinset then (1 : ℝ) else 0))
        1 fun G ↦ by split_ifs <;> norm_num
    have hI_int : ∀ e, Integrable (fun Ψ ↦ indE e Ψ) μ_G := fun e ↦
      integrable_uniformSample_of_graph_bound n r
        (fun G ↦ if e ∈ G.edgeFinset then (1 : ℝ) else 0) 1 fun G ↦ by split_ifs <;> norm_num
    have hrew : (fun Ψ ↦ (indE e₁ Ψ - p) * (indE e₂ Ψ - p)) =
        fun Ψ ↦ ((indE e₁ Ψ * indE e₂ Ψ - p * indE e₁ Ψ) - p * indE e₂ Ψ) + p ^ 2 := by ext Ψ; ring
    have h12_int : Integrable (fun Ψ ↦ indE e₁ Ψ * indE e₂ Ψ - p * indE e₁ Ψ) μ_G :=
      hmul_int.sub ((hI_int e₁).const_mul p)
    have h123_int : Integrable
        (fun Ψ ↦ (indE e₁ Ψ * indE e₂ Ψ - p * indE e₁ Ψ) - p * indE e₂ Ψ) μ_G :=
      h12_int.sub ((hI_int e₂).const_mul p)
    rw [hrew, integral_add h123_int (integrable_const _),
      integral_sub h12_int ((hI_int e₂).const_mul p),
      integral_sub hmul_int ((hI_int e₁).const_mul p),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_indicator_edge_uniformSample n r he₁,
      integral_indicator_edge_uniformSample n r he₂]
    by_cases hEq : e₁ = e₂
    · subst hEq
      rw [show (fun Ψ ↦ indE e₁ Ψ * indE e₁ Ψ) = fun Ψ ↦ indE e₁ Ψ by
        ext Ψ; simp only [indE]; split_ifs <;> norm_num,
        integral_indicator_edge_uniformSample n r he₁]
      simp only [↓reduceIte]; ring
    · simp only [hEq, ↓reduceIte]
      rw [integral_mul_indicator_edges_uniformSample n r he₁ he₂ hEq]; ring
  have hsum_eq :
      ∑ e₁ ∈ offDiagPairs n,
        ∫ Ψ, (∑ e₂ ∈ offDiagPairs n, (indE e₁ Ψ - p) * (indE e₂ Ψ - p)) ∂μ_G =
        μ_E * (1 - p) := by
    calc _ = ∑ e₁ ∈ offDiagPairs n,
            ∑ e₂ ∈ offDiagPairs n, ∫ Ψ, (indE e₁ Ψ - p) * (indE e₂ Ψ - p) ∂μ_G :=
          Finset.sum_congr rfl fun e₁ _ ↦
            MeasureTheory.integral_finsetSum _ fun e₂ _ ↦ hint_pair e₁ e₂
      _ = ∑ e₁ ∈ offDiagPairs n, ∑ e₂ ∈ offDiagPairs n, if e₁ = e₂ then p * (1 - p) else 0 :=
          Finset.sum_congr rfl fun e₁ he₁ ↦
            Finset.sum_congr rfl fun e₂ he₂ ↦ hcov e₁ he₁ e₂ he₂
      _ = ∑ _e₁ ∈ offDiagPairs n, p * (1 - p) :=
          Finset.sum_congr rfl fun e₁ he₁ ↦ by simp [he₁]
      _ = μ_E * (1 - p) := by rw [Finset.sum_const, card_offDiagPairs, nsmul_eq_mul]; ring
  rw [hsum_eq]
  nlinarith [show 0 ≤ p from measureReal_nonneg,
    show 0 ≤ μ_E from mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg]

private lemma monochrome_ratio_sub_frac_le {M E μ_E : ℝ} (hμ_pos : 0 < μ_E)
    (hM0 : 0 ≤ M) (hME : M ≤ E) :
    M / μ_E - M / E ≤
      1 / (2 * Real.sqrt μ_E) + (E - μ_E) ^ 2 / (2 * μ_E * Real.sqrt μ_E) := by
  set s := Real.sqrt μ_E
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hμ_pos
  have hs_sq : s ^ 2 = μ_E := Real.sq_sqrt hμ_pos.le
  have hstep1 : M / μ_E - M / E ≤ |E - μ_E| / μ_E := by
    rcases eq_or_lt_of_le (le_trans hM0 hME) with hE0 | hEpos
    · rw [show M = 0 by linarith, zero_div, zero_div, sub_self]
      exact div_nonneg (abs_nonneg _) hμ_pos.le
    · rw [show M / μ_E - M / E = (M / E) * ((E - μ_E) / μ_E) by
        field_simp [hμ_pos.ne', hEpos.ne']]
      calc (M / E) * ((E - μ_E) / μ_E)
          ≤ (M / E) * (|E - μ_E| / μ_E) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (le_abs_self _) hμ_pos.le) (div_nonneg hM0 hEpos.le)
        _ ≤ 1 * (|E - μ_E| / μ_E) :=
            mul_le_mul_of_nonneg_right ((div_le_one hEpos).mpr hME)
              (div_nonneg (abs_nonneg _) hμ_pos.le)
        _ = |E - μ_E| / μ_E := one_mul _
  have hstep2 : |E - μ_E| / μ_E ≤ 1 / (2 * s) + (E - μ_E) ^ 2 / (2 * μ_E * s) := by
    have hmul : 2 * s * |E - μ_E| ≤ μ_E + (E - μ_E) ^ 2 := by
      nlinarith [sq_nonneg (|E - μ_E| - s), sq_abs (E - μ_E), hs_sq]
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * μ_E * s)
    rw [show 2 * s * |E - μ_E| / (2 * μ_E * s) = |E - μ_E| / μ_E by
        field_simp [hμ_pos.ne', hs_pos.ne'],
      show (μ_E + (E - μ_E) ^ 2) / (2 * μ_E * s) =
        1 / (2 * s) + (E - μ_E) ^ 2 / (2 * μ_E * s) by
        field_simp [hμ_pos.ne', hs_pos.ne']] at hdiv
    exact hdiv
  exact le_trans hstep1 hstep2

private lemma ratio_sub_inv_sqrt_le_of_var_le {m_M m_F μ_E V : ℝ}
    (hμ_pos : 0 < μ_E) (hV : V ≤ μ_E)
    (hle : m_M / μ_E - m_F ≤ 1 / (2 * Real.sqrt μ_E) + V / (2 * μ_E * Real.sqrt μ_E)) :
    m_M / μ_E - 1 / Real.sqrt μ_E ≤ m_F := by
  set s := Real.sqrt μ_E
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hμ_pos
  have hvar_div : V / (2 * μ_E * s) ≤ 1 / (2 * s) :=
    le_trans (div_le_div_of_nonneg_right hV (by positivity))
      (by rw [show μ_E / (2 * μ_E * s) = 1 / (2 * s) by field_simp [hμ_pos.ne', hs_pos.ne']])
  have hsum : 1 / (2 * s) + 1 / (2 * s) = 1 / s := by field_simp [hs_pos.ne']; ring
  linarith

/-- Transfer inequality from the ratio `E[#M] / E[#E]` to the literal expected fraction
`E[#M / #E]` via `Var(#E) ≤ E[#E]`:
`E[#M] / E[#E] - 1 / √(E[#E]) ≤ E[#M / #E]`. -/
theorem integral_monochromeEdgeFraction_rgg_ge_ratio_sub {n : ℕ} {r : ℝ}
    (hμ_pos : 0 < ∫ ω, ((SimpleGraph.geometricGraph ω.1 r).edgeFinset.card : ℝ)
      ∂(rggFspMeasure n)) :
    (∫ ω, (monochromeEdgeCount (SimpleGraph.geometricGraph ω.1 r) ω.2 : ℝ) ∂(rggFspMeasure n)) /
        (∫ ω, ((SimpleGraph.geometricGraph ω.1 r).edgeFinset.card : ℝ) ∂(rggFspMeasure n)) -
        1 / Real.sqrt
          (∫ ω, ((SimpleGraph.geometricGraph ω.1 r).edgeFinset.card : ℝ) ∂(rggFspMeasure n)) ≤
      ∫ ω, monochromeEdgeFraction (SimpleGraph.geometricGraph ω.1 r) ω.2 ∂(rggFspMeasure n) := by
  classical
  have hvar := variance_edgeFinset_card_rgg_le n r
  generalize hμ_eq :
      (∫ ω, ((SimpleGraph.geometricGraph ω.1 r).edgeFinset.card : ℝ) ∂(rggFspMeasure n)) = μ_E
      at hμ_pos hvar ⊢
  have hpt : ∀ ω : (Fin n → UnitTorus2) × ((Fin n → Bool) × (Fin n → Bool)),
      (monochromeEdgeCount (SimpleGraph.geometricGraph ω.1 r) ω.2 : ℝ) / μ_E -
          monochromeEdgeFraction (SimpleGraph.geometricGraph ω.1 r) ω.2 ≤
        1 / (2 * Real.sqrt μ_E) +
          (((SimpleGraph.geometricGraph ω.1 r).edgeFinset.card : ℝ) - μ_E) ^ 2 /
            (2 * μ_E * Real.sqrt μ_E) := fun ω ↦ by
    rw [monochromeEdgeFraction_def]
    exact monochrome_ratio_sub_frac_le hμ_pos (Nat.cast_nonneg _)
      (by exact_mod_cast monochromeEdgeCount_le_edgeFinset_card _ ω.2)
  have hM_int : Integrable
      (fun ω ↦ (monochromeEdgeCount (SimpleGraph.geometricGraph ω.1 r) ω.2 : ℝ))
      (rggFspMeasure n) :=
    integrable_rggFsp_of_graph_bound n r (fun G στ ↦ (monochromeEdgeCount G στ : ℝ))
      (n.choose 2 : ℝ) fun G στ ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast le_trans (monochromeEdgeCount_le_edgeFinset_card G στ)
          (edgeFinset_card_le_choose_two G)
  have hF_int : Integrable
      (fun ω ↦ monochromeEdgeFraction (SimpleGraph.geometricGraph ω.1 r) ω.2)
      (rggFspMeasure n) :=
    integrable_rggFsp_of_graph_bound n r (fun G στ ↦ monochromeEdgeFraction G στ) 1 fun G στ ↦ by
      rw [Real.norm_of_nonneg (monochromeEdgeFraction_nonneg G στ)]
      exact monochromeEdgeFraction_le_one G στ
  have hV_int : Integrable
      (fun ω ↦ (((SimpleGraph.geometricGraph ω.1 r).edgeFinset.card : ℝ) - μ_E) ^ 2)
      (rggFspMeasure n) :=
    integrable_rggFsp_of_graph_bound n r (fun G _ ↦ ((G.edgeFinset.card : ℝ) - μ_E) ^ 2)
      (((n.choose 2 : ℝ) + |μ_E|) ^ 2) fun G _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : (G.edgeFinset.card : ℝ) ≤ n.choose 2 := by
          exact_mod_cast edgeFinset_card_le_choose_two G
        have habs : |(G.edgeFinset.card : ℝ) - μ_E| ≤ (n.choose 2 : ℝ) + |μ_E| := by
          linarith [abs_sub (G.edgeFinset.card : ℝ) μ_E,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) G.edgeFinset.card)]
        nlinarith [sq_abs ((G.edgeFinset.card : ℝ) - μ_E),
          abs_nonneg ((G.edgeFinset.card : ℝ) - μ_E)]
  have hint_le := integral_mono ((hM_int.div_const μ_E).sub hF_int)
    ((integrable_const _).add (hV_int.div_const (2 * μ_E * Real.sqrt μ_E))) hpt
  rw [integral_sub' (hM_int.div_const μ_E) hF_int, integral_div,
    integral_add' (integrable_const _) (hV_int.div_const (2 * μ_E * Real.sqrt μ_E)),
    integral_const, probReal_univ, one_smul, integral_div] at hint_le
  exact ratio_sub_inv_sqrt_le_of_var_le hμ_pos hvar hint_le

/-! ### 5. Main Segregation Theorems on Random Geometric Graphs -/

private lemma tendsto_avgDegree_sq_div_sub_two {r : ℕ → ℝ}
    (hδ_o : (fun n ↦ rggAvgDegree n (r n)) =o[Filter.atTop] (fun n : ℕ ↦ Real.sqrt n)) :
    Filter.Tendsto (fun n : ℕ ↦ rggAvgDegree n (r n) ^ 2 / ((n : ℝ) - 2))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ (by simpa using (hδ_o.tendsto_div_nhds_zero.pow 2).const_mul 2)
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (sq_nonneg _) (by linarith)
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), show 2 * (rggAvgDegree n (r n) ^ 2 / (n : ℝ)) =
      rggAvgDegree n (r n) ^ 2 / ((n : ℝ) / 2) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)

private lemma rgg_small_and_radius_half {n : ℕ} {r : ℝ} (hn : 4 ≤ n) (hr : 0 < r)
    (hδ : 2 ≤ rggAvgDegree n r) (ht : rggAvgDegree n r ^ 2 / ((n : ℝ) - 2) < 1 / 8) :
    8 * rggAvgDegree n r ^ 2 ≤ (n : ℝ) - 2 ∧ r ≤ 1 / 2 := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ_small : 8 * rggAvgDegree n r ^ 2 ≤ (n : ℝ) - 2 := by
    linarith [(div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 2)).mp ht]
  exact ⟨hδ_small, radius_le_half_of_avgDegree (by omega) hr
    ((div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 1)).mpr (by nlinarith))⟩

/-- Edge-conditional and expected-count ratio segregation lower bound for random geometric graphs
`G(n, r_n)` on `UnitTorus2` with expected average degree `δbar_n = (n - 1) π r_n²` satisfying
`δbar_n ≥ 2` and `δbar_n = o(√n)`. -/
theorem rgg_edge_monochrome_prob_ge {r : ℕ → ℝ}
    (hr_pos : ∀ᶠ n in Filter.atTop, 0 < r n)
    (hδ_ge : ∀ᶠ n in Filter.atTop, 2 ≤ rggAvgDegree n (r n))
    (hδ_o : (fun n ↦ rggAvgDegree n (r n)) =o[Filter.atTop] (fun n : ℕ ↦ Real.sqrt n)) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        let δbar := rggAvgDegree n (r n)
        let lb := 1 / 2 +
          9 / 800 *
            (1 / 2 - 1 / Real.sqrt (2 * Real.pi * (Nat.floor (δbar / 2) : ℝ))) ^ 2 *
            (1 - Real.exp (-δbar / 2) * (1 + δbar / 2)) * (1 - ε n)
        (∀ u v : Fin n, u ≠ v →
          lb ≤ (ProbabilityTheory.cond (rggFspMeasure n)
              {ω | (SimpleGraph.geometricGraph ω.1 (r n)).Adj u v}).real
              {ω | ω.2 ∈ monochromeEvent (SimpleGraph.geometricGraph ω.1 (r n)) u v}) ∧
        lb ≤ (∫ ω, (monochromeEdgeCount (SimpleGraph.geometricGraph ω.1 (r n)) ω.2 : ℝ)
                ∂(rggFspMeasure n)) /
              (∫ ω, ((SimpleGraph.geometricGraph ω.1 (r n)).edgeFinset.card : ℝ)
                ∂(rggFspMeasure n)) := by
  let t : ℕ → ℝ := fun n ↦ rggAvgDegree n (r n) ^ 2 / ((n : ℝ) - 2)
  have ht_zero : Filter.Tendsto t Filter.atTop (nhds 0) := tendsto_avgDegree_sq_div_sub_two hδ_o
  refine ⟨fun n ↦ 2419 * t n, by simpa using ht_zero.const_mul 2419, ?_⟩
  have ht_le : ∀ᶠ n in Filter.atTop, t n < 1 / 8 :=
    ht_zero.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [Filter.eventually_ge_atTop 4, hr_pos, hδ_ge, ht_le] with n hn hrn hδn htn
  dsimp only; rw [← rggSegregationTerm_def]
  rcases rgg_small_and_radius_half hn hrn hδn htn with ⟨hδ_small, hr_half⟩
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro u v huv
    let A : Set ((Fin n → UnitTorus2) × ((Fin n → Bool) × (Fin n → Bool))) :=
      {ω | (SimpleGraph.geometricGraph ω.1 (r n)).Adj u v}
    let B : Set ((Fin n → UnitTorus2) × ((Fin n → Bool) × (Fin n → Bool))) :=
      {ω | ω.2 ∈ monochromeEvent (SimpleGraph.geometricGraph ω.1 (r n)) u v}
    have hA_meas : MeasurableSet A :=
      measurableSet_rggFsp_of_graph n (r n) fun G _ ↦ G.Adj u v
    have hA_eq : (rggFspMeasure n).real A =
        (ProbabilityTheory.uniformSampleMeasure (Fin n) unitTorus2Measure).real
          {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ (r n)).Adj u v} := by
      rw [show A = {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ (r n)).Adj u v} ×ˢ
          Set.univ by ext ⟨Ψ, στ⟩; simp [A],
        measureReal_def, measureReal_def, rggFspMeasure_def, Measure.prod_prod,
        measure_univ, mul_one]
    have hA_pos : 0 < (rggFspMeasure n).real A := by
      rw [hA_eq, show {Ψ : Fin n → UnitTorus2 | (SimpleGraph.geometricGraph Ψ (r n)).Adj u v} =
          {Ψ : Fin n → UnitTorus2 | dist (Ψ u) (Ψ v) ≤ r n} by
            ext Ψ; simp [SimpleGraph.geometricGraph_adj, huv],
        uniformSampleMeasure_real_dist_le n huv (r n),
        unitTorus2Measure_real_closedBall 0 hrn.le hr_half]
      exact mul_pos Real.pi_pos (sq_pos_of_pos hrn)
    rw [show (ProbabilityTheory.cond (rggFspMeasure n) A).real B =
        (rggFspMeasure n).real (A ∩ B) / (rggFspMeasure n).real A by
      rw [measureReal_def, ProbabilityTheory.cond_apply hA_meas, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div],
      le_div_iff₀ hA_pos, hA_eq]
    exact rgg_edge_monochrome_prob_ge_quant huv hrn hδn hδ_small
  · have hμ_pos : 0 < ∫ ω, ((SimpleGraph.geometricGraph ω.1 (r n)).edgeFinset.card : ℝ)
        ∂(rggFspMeasure n) := by
      rw [integral_edgeFinset_card_rgg_eq_avgDegree n hrn.le hr_half]; nlinarith
    rw [le_div_iff₀ hμ_pos]
    exact integral_monochromeEdgeCount_rgg_ge_quant hrn hδn hδ_small

/-- Main segregation lower bound for the literal expected fraction of monochrome edges after one
round of the Flip-Schelling-Process on random geometric graphs `G(n, r_n)` on `UnitTorus2` with
expected average degree `δbar_n = (n - 1) π r_n²` satisfying `δbar_n ≥ 2` and `δbar_n = o(√n)`. -/
theorem rgg_expected_monochromeEdgeFraction_ge {r : ℕ → ℝ}
    (hr_pos : ∀ᶠ n in Filter.atTop, 0 < r n)
    (hδ_ge : ∀ᶠ n in Filter.atTop, 2 ≤ rggAvgDegree n (r n))
    (hδ_o : (fun n ↦ rggAvgDegree n (r n)) =o[Filter.atTop] (fun n : ℕ ↦ Real.sqrt n)) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        1 / 2 +
          9 / 800 *
            (1 / 2 -
              1 / Real.sqrt (2 * Real.pi * (Nat.floor (rggAvgDegree n (r n) / 2) : ℝ))) ^ 2 *
            (1 - Real.exp (-rggAvgDegree n (r n) / 2) * (1 + rggAvgDegree n (r n) / 2)) *
            (1 - ε n) ≤
          ∫ ω, monochromeEdgeFraction (SimpleGraph.geometricGraph ω.1 (r n)) ω.2
            ∂(rggFspMeasure n) := by
  let t : ℕ → ℝ := fun n ↦ rggAvgDegree n (r n) ^ 2 / ((n : ℝ) - 2)
  have ht_zero : Filter.Tendsto t Filter.atTop (nhds 0) := tendsto_avgDegree_sq_div_sub_two hδ_o
  have hinv_sqrt : Filter.Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, one_div] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine ⟨fun n ↦ 2419 * t n + (320000 / 9 : ℝ) * (1 / Real.sqrt (n : ℝ)), ?_, ?_⟩
  · simpa using (ht_zero.const_mul 2419).add (hinv_sqrt.const_mul (320000 / 9))
  · have ht_le : ∀ᶠ n in Filter.atTop, t n < 1 / 8 :=
      ht_zero.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop 4, hr_pos, hδ_ge, ht_le] with n hn hrn hδn htn
    rw [← rggSegregationTerm_def]
    rcases rgg_small_and_radius_half hn hrn hδn htn with ⟨hδ_small, hr_half⟩
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hμ_ge_n : (n : ℝ) ≤ ∫ ω, ((SimpleGraph.geometricGraph ω.1 (r n)).edgeFinset.card : ℝ)
        ∂(rggFspMeasure n) := by
      rw [integral_edgeFinset_card_rgg_eq_avgDegree n hrn.le hr_half]; nlinarith
    have hμ_pos : 0 < ∫ ω, ((SimpleGraph.geometricGraph ω.1 (r n)).edgeFinset.card : ℝ)
        ∂(rggFspMeasure n) := by linarith
    have hratio := (le_div_iff₀ hμ_pos).mpr
      (integral_monochromeEdgeCount_rgg_ge_quant hrn hδn hδ_small)
    have htrans := integral_monochromeEdgeFraction_rgg_ge_ratio_sub hμ_pos
    have hsqrt_le :
        1 / Real.sqrt
            (∫ ω, ((SimpleGraph.geometricGraph ω.1 (r n)).edgeFinset.card : ℝ)
              ∂(rggFspMeasure n)) ≤
          1 / Real.sqrt (n : ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hμ_ge_n)
    have hsqrt_absorb :
        1 / Real.sqrt (n : ℝ) ≤
          rggSegregationTerm (rggAvgDegree n (r n)) *
            ((320000 / 9 : ℝ) * (1 / Real.sqrt (n : ℝ))) := by
      calc 1 / Real.sqrt (n : ℝ)
          = (9 / 320000 : ℝ) * ((320000 / 9 : ℝ) * (1 / Real.sqrt (n : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (rggSegregationTerm_ge_pos_of_two_le hδn).1 (by positivity)
    linarith

/-! ### 6. Intended-Domain Non-Vacuity and Constant-Degree Segregation Bound -/

/-- Any sequence of random geometric graphs satisfying the expected-degree hypotheses achieves
expected monochrome edge fraction uniformly bounded below by `1 / 2 + 9 / 640000`. -/
theorem rgg_expected_monochromeEdgeFraction_ge_const {r : ℕ → ℝ}
    (hr_pos : ∀ᶠ n in Filter.atTop, 0 < r n)
    (hδ_ge : ∀ᶠ n in Filter.atTop, 2 ≤ rggAvgDegree n (r n))
    (hδ_o : (fun n ↦ rggAvgDegree n (r n)) =o[Filter.atTop] (fun n : ℕ ↦ Real.sqrt n)) :
    ∀ᶠ n in Filter.atTop,
      1 / 2 + (9 / 640000 : ℝ) ≤
        ∫ ω, monochromeEdgeFraction (SimpleGraph.geometricGraph ω.1 (r n)) ω.2
          ∂(rggFspMeasure n) := by
  obtain ⟨ε, hε_zero, hbound⟩ := rgg_expected_monochromeEdgeFraction_ge hr_pos hδ_ge hδ_o
  have hε_half : ∀ᶠ n in Filter.atTop, ε n ≤ 1 / 2 :=
    hε_zero.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hδ_ge, hε_half, hbound] with n hδn hεn hbn
  rw [← rggSegregationTerm_def] at hbn
  have hseg := (rggSegregationTerm_ge_pos_of_two_le hδn).1
  have hprod : (9 / 640000 : ℝ) ≤ rggSegregationTerm (rggAvgDegree n (r n)) * (1 - ε n) :=
    le_trans (by norm_num)
      (mul_le_mul hseg (show (1 / 2 : ℝ) ≤ 1 - ε n by linarith) (by norm_num) (by linarith))
  linarith

/-- Intended-domain non-vacuity: for any constant target expected average degree `δ₀ ≥ 2`, the
radius sequence `r n = √(δ₀ / ((n - 1) π))` satisfies all hypotheses of the main theorem, with
exact expected average degree `δ₀` for all `n ≥ 2`. -/
theorem exists_rgg_radius_satisfying_hypotheses {δ₀ : ℝ} (hδ₀ : 2 ≤ δ₀) :
    let r : ℕ → ℝ := fun n ↦ Real.sqrt (δ₀ / (((n : ℝ) - 1) * Real.pi))
    (∀ᶠ n in Filter.atTop, 0 < r n) ∧
    (∀ᶠ n in Filter.atTop, rggAvgDegree n (r n) = δ₀) ∧
    (∀ᶠ n in Filter.atTop, 2 ≤ rggAvgDegree n (r n)) ∧
    (fun n ↦ rggAvgDegree n (r n)) =o[Filter.atTop] (fun n : ℕ ↦ Real.sqrt n) := by
  intro r
  have hr_pos : ∀ᶠ n in Filter.atTop, 0 < r n := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.sqrt_pos.mpr (div_pos (by linarith) (mul_pos (by linarith) Real.pi_pos))
  have hδ_eq : ∀ᶠ n in Filter.atTop, rggAvgDegree n (r n) = δ₀ := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : 0 < ((n : ℝ) - 1) * Real.pi := mul_pos (by linarith) Real.pi_pos
    rw [rggAvgDegree_def, Real.sq_sqrt (div_nonneg (by linarith) hden.le)]
    field_simp [(show (n : ℝ) - 1 ≠ 0 by linarith), Real.pi_pos.ne']
  have hδ_ge : ∀ᶠ n in Filter.atTop, 2 ≤ rggAvgDegree n (r n) :=
    hδ_eq.mono fun _ hn ↦ by linarith
  have hδ_o : (fun n ↦ rggAvgDegree n (r n)) =o[Filter.atTop] (fun n : ℕ ↦ Real.sqrt n) := by
    rw [Asymptotics.isLittleO_iff_tendsto' ?_]
    · have hzero : Filter.Tendsto (fun n : ℕ ↦ δ₀ / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul δ₀
      exact hzero.congr' (hδ_eq.mono fun n hn ↦ by simp [hn])
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
      linarith [Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)]
  exact ⟨hr_pos, hδ_eq, hδ_ge, hδ_o⟩

/-- Concrete constant-degree segregation bound: for any target expected average degree `δ₀ ≥ 2`
and `r n = √(δ₀ / ((n - 1) π))`, the expected fraction of monochrome edges after one round of the
Flip-Schelling-Process is eventually at least `1 / 2 + 9 / 640000`. -/
theorem rgg_constant_degree_segregation_lower_bound {δ₀ : ℝ} (hδ₀ : 2 ≤ δ₀) :
    ∀ᶠ n in Filter.atTop,
      1 / 2 + (9 / 640000 : ℝ) ≤
        ∫ ω, monochromeEdgeFraction
            (SimpleGraph.geometricGraph ω.1 (Real.sqrt (δ₀ / (((n : ℝ) - 1) * Real.pi)))) ω.2
          ∂(rggFspMeasure n) := by
  rcases exists_rgg_radius_satisfying_hypotheses hδ₀ with ⟨hr_pos, _, hδ_ge, hδ_o⟩
  exact rgg_expected_monochromeEdgeFraction_ge_const hr_pos hδ_ge hδ_o

end Papers.arxiv_2102_09856
