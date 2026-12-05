module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Renegar, Song Zhou, "A Different
   Perspective On The Stochastic Convex Feasibility Problem", arXiv:2108.12029,
   https://arxiv.org/abs/2108.12029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12029.BernoulliHitting
public import Papers.arxiv_2108_12029.Growth

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Stochastic Convergence and Concentration Bounds for `PolyakFM`

This module formalizes the general stochastic hitting-time expectation and concentration bounds
and the improved Hölderian-growth iteration and concentration bounds for `PolyakFM` from
Renegar and Zhou ("A Different Perspective On The Stochastic Convex Feasibility Problem",
`arXiv:2108.12029`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_12029.polyakFM_hittingTime_bounds`,
  `Papers.arxiv_2108_12029.polyakFM_ae_finite`,
  `Papers.arxiv_2108_12029.polyakFM_lintegral_iter_le`,
  `Papers.arxiv_2108_12029.polyakFM_expected_iter_le`,
  `Papers.arxiv_2108_12029.polyakFM_concentration`: almost-sure finiteness, expected hitting
  time bound `(1 / p) * (M * dist(x₀, X_Ω) / ε)^2`, and geometric tail concentration for
  `PolyakFM` in the general convex Lipschitz setting.
* `Papers.arxiv_2108_12029.polyakFM_growth_hittingTime_bounds`,
  `Papers.arxiv_2108_12029.polyakFM_growth_ae_finite`,
  `Papers.arxiv_2108_12029.polyakFM_growth_lintegral_iter_le`,
  `Papers.arxiv_2108_12029.polyakFM_growth_expected_iter_le`,
  `Papers.arxiv_2108_12029.polyakFM_growth_concentration`: improved hitting-time expectation
  and concentration bounds under `HasHolderGrowth` via the endpoint-aligned dyadic accuracy
  schedule.

## Source correspondence

Read against `stochastic_convex_feasibility.tex`
(`arXiv:2108.12029v1`):

* Section 2 (``, ``): `polyakFM_hittingTime_bounds` and its
  component bounds `polyakFM_ae_finite`, `polyakFM_lintegral_iter_le`,
  `polyakFM_expected_iter_le`, and `polyakFM_concentration`.
* Section 3 (``, ``): `polyakFM_growth_hittingTime_bounds` and its
  component bounds `polyakFM_growth_ae_finite`, `polyakFM_growth_lintegral_iter_le`,
  `polyakFM_growth_expected_iter_le`, and `polyakFM_growth_concentration`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Finset
open scoped ENNReal

namespace Papers.arxiv_2108_12029

/-! ### Measurability and Trajectory Counting Helpers -/

section Helpers

private theorem measurable_prob_sublevelSet {α Ω E : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → E → ℝ} (hf : Measurable (Function.uncurry f))
    {X : α → E} (hX : Measurable X) (c : ℝ) :
    Measurable (fun a ↦ P.real (sublevelSet f (X a) c)) := by
  let S : Set (Ω × α) := { q | f q.1 (X q.2) ≤ c }
  have hS : MeasurableSet S :=
    measurableSet_le (hf.comp (measurable_fst.prodMk (hX.comp measurable_snd))) measurable_const
  have hmeas : Measurable (fun a ↦ P ((fun ω ↦ (ω, a)) ⁻¹' S)) :=
    measurable_measure_prodMk_right hS
  have heq : (fun a ↦ P.real (sublevelSet f (X a) c)) =
      fun a ↦ (P ((fun ω ↦ (ω, a)) ⁻¹' S)).toReal := by
    ext a
    simp [Measure.real, sublevelSet_def, S]
  rw [heq]
  exact hmeas.ennreal_toReal

private theorem measurableSet_exists_le {α : Type*} [MeasurableSpace α]
    (R : ℕ → α → Prop) (hR : ∀ r, MeasurableSet { a | R r a }) (j : ℕ) :
    MeasurableSet { a | ∃ r ≤ j, R r a } := by
  have heq : { a | ∃ r ≤ j, R r a } = ⋃ r ∈ Finset.range (j + 1), { a | R r a } := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop]
  rw [heq]
  exact Finset.measurableSet_biUnion (Finset.range (j + 1)) fun r _ ↦ hR r

private theorem measurable_card_filter_range {α : Type*} [MeasurableSpace α]
    (R : ℕ → α → Prop) [∀ j a, Decidable (R j a)]
    (hR : ∀ j, MeasurableSet { a | R j a }) (k : ℕ) :
    Measurable (fun a ↦ ((Finset.range k).filter (fun j ↦ R j a)).card) := by
  induction k with
  | zero => simp [measurable_const]
  | succ k ih =>
    have heq : (fun a ↦ ((Finset.range (k + 1)).filter (fun j ↦ R j a)).card) =
        fun a ↦ ((Finset.range k).filter (fun j ↦ R j a)).card +
          if R k a then 1 else 0 := by
      ext a
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hk
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rw [add_zero]
    rw [heq]
    exact ih.add (Measurable.ite (hR k) measurable_const measurable_const)

private theorem card_filter_Ico_polyakFMEps_mul_sq_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L) (ωSeq : ℕ → Fin L → Ω)
    {c : ℝ} (hc : 0 < c) {a b : ℕ} (hab : a ≤ b) :
    (((Finset.Ico a b).filter (fun j ↦ c ≤ polyakFMEps f g hL x₀ ωSeq j)).card : ℝ) *
        (c / M) ^ 2 ≤
      Metric.infDist (polyakFMIter f g hL x₀ ωSeq a) (feasibleSet f) ^ 2 -
        Metric.infDist (polyakFMIter f g hL x₀ ωSeq b) (feasibleSet f) ^ 2 := by
  classical
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hak
    · simp
    · have hak' : a ≤ k := Nat.lt_succ_iff.mp hak
      have ih' := ih hak'
      rw [Nat.Ico_succ_right_eq_insert_Ico hak', Finset.filter_insert]
      have hmono : Metric.infDist (polyakFMIter f g hL x₀ ωSeq (k + 1)) (feasibleSet f) ^ 2 ≤
          Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f) ^ 2 := by
        rw [polyakFMIter_def, polyakFMIter_def]
        exact generalPolyakFMIter_infDist_sq_succ_le hf_conv hg_sub hz₀ hM_pos hLip
          (fun _ ↦ L) (fun _ ↦ hL) ωSeq k
      split_ifs with hk
      · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_succ, add_mul, one_mul]
        have hstep := polyakFMIter_infDist_sq_le hf_conv hg_sub hz₀ hM_pos hLip hL ωSeq k
          (hc.trans_le hk).le
        have hdiv : (c / M) ^ 2 ≤ (polyakFMEps f g hL x₀ ωSeq k / M) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hc.le hM_pos.le)
            (div_le_div_of_nonneg_right hk hM_pos.le) 2
        linarith
      · exact ih'.trans (by linarith)

private theorem card_filter_Ico_polyakFMEps_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L) (ωSeq : ℕ → Fin L → Ω)
    {c : ℝ} (hc : 0 < c) {a k : ℕ} (hak : a ≤ k) :
    ((Finset.Ico a k).filter (fun j ↦ c ≤ polyakFMEps f g hL x₀ ωSeq j)).card ≤
      Nat.floor ((M * Metric.infDist (polyakFMIter f g hL x₀ ωSeq a) (feasibleSet f) / c) ^ 2) := by
  have htel := card_filter_Ico_polyakFMEps_mul_sq_le hf_conv hg_sub hz₀ hM_pos hLip hL ωSeq hc hak
  have hle : (((Finset.Ico a k).filter
      (fun j ↦ c ≤ polyakFMEps f g hL x₀ ωSeq j)).card : ℝ) * (c / M) ^ 2 ≤
      Metric.infDist (polyakFMIter f g hL x₀ ωSeq a) (feasibleSet f) ^ 2 :=
    htel.trans (sub_le_self _ (sq_nonneg _))
  have hstep_pos : 0 < (c / M) ^ 2 := sq_pos_of_pos (div_pos hc hM_pos)
  have hEq : (M * Metric.infDist (polyakFMIter f g hL x₀ ωSeq a) (feasibleSet f) / c) ^ 2 =
      Metric.infDist (polyakFMIter f g hL x₀ ωSeq a) (feasibleSet f) ^ 2 / (c / M) ^ 2 := by
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp
  refine Nat.le_floor ?_
  rw [hEq, le_div_iff₀ hstep_pos]
  exact hle

private theorem card_filter_Ico_polyakFMEps_lt_of_prob_lt
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → E → ℝ} {g : Ω → E → E}
    (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L) (ωSeq : ℕ → Fin L → Ω)
    {c : ℝ} (hc : 0 < c) {a k : ℕ} (hak : a ≤ k)
    (hprob : P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) c) < 1) :
    ((Finset.Ico a k).filter (fun j ↦ c ≤ polyakFMEps f g hL x₀ ωSeq j)).card <
      Nat.floor ((M * Metric.infDist (polyakFMIter f g hL x₀ ωSeq a) (feasibleSet f) / c) ^ 2) := by
  have hz₀_feas : z₀ ∈ feasibleSet f := VariationalAnalysis.nearestPts_subset _ _ hz₀
  have hk_ball : polyakFMIter f g hL x₀ ωSeq k ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ :=
    polyakFMIter_mem_closedBall hg_sub hL x₀ ωSeq hz₀_feas k
  have hc_lt : c < M * Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f) := by
    by_contra! hle
    have h1 := prob_sublevelSet_eq_one_of_mul_infDist_le P hf_conv hz₀ hLip hk_ball hle
    linarith
  have hdiv_lt : c / M < Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f) :=
    (div_lt_iff₀' hM_pos).2 hc_lt
  have hsq_lt : (c / M) ^ 2 <
      Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f) ^ 2 :=
    pow_lt_pow_left₀ hdiv_lt (div_nonneg hc.le hM_pos.le) two_ne_zero
  have htel := card_filter_Ico_polyakFMEps_mul_sq_le hf_conv hg_sub hz₀ hM_pos hLip hL ωSeq hc hak
  set cnt : ℕ := ((Finset.Ico a k).filter (fun j ↦ c ≤ polyakFMEps f g hL x₀ ωSeq j)).card
  have hlt_dist : ((cnt + 1 : ℕ) : ℝ) * (c / M) ^ 2 <
      Metric.infDist (polyakFMIter f g hL x₀ ωSeq a) (feasibleSet f) ^ 2 := by
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith
  have hstep_pos : 0 < (c / M) ^ 2 := sq_pos_of_pos (div_pos hc hM_pos)
  have hEq : (M * Metric.infDist (polyakFMIter f g hL x₀ ωSeq a) (feasibleSet f) / c) ^ 2 =
      Metric.infDist (polyakFMIter f g hL x₀ ωSeq a) (feasibleSet f) ^ 2 / (c / M) ^ 2 := by
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hc_ne : c ≠ 0 := hc.ne'
    field_simp
  have hsucc_le : cnt + 1 ≤
      Nat.floor ((M * Metric.infDist (polyakFMIter f g hL x₀ ωSeq a) (feasibleSet f) / c) ^ 2) := by
    refine Nat.le_floor ?_
    rw [hEq, le_div_iff₀ hstep_pos]
    exact hlt_dist.le
  exact Nat.lt_of_succ_le hsucc_le

end Helpers

/-! ### General Hitting-Time and Concentration Bounds for `PolyakFM` -/

section GeneralConvergence

/-- Hitting-time almost-sure finiteness, Lebesgue and Bochner expectation bounds, and geometric
tail concentration for `PolyakFM` in the general convex Lipschitz setting. -/
theorem polyakFM_hittingTime_bounds
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (hg_meas : Measurable (Function.uncurry g))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L)
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f)) :
    let p : ℝ := 1 - (1 - Γ) ^ L
    let E_bound : ℝ := (1 / p) * (M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2
    let τ := firstHitENat fun k ωSeq ↦
      1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε)
    (∀ᵐ ωSeq ∂(polyakFMMeasure P L), τ ωSeq ≠ ⊤) ∧
    (∫⁻ ωSeq, (τ ωSeq : ℝ≥0∞) ∂(polyakFMMeasure P L) ≤ ENNReal.ofReal E_bound) ∧
    (∫ ωSeq, ((τ ωSeq).toNat : ℝ) ∂(polyakFMMeasure P L) ≤ E_bound) ∧
    (∀ k : ℕ, 2 * E_bound ≤ k →
      (polyakFMMeasure P L).real { ωSeq | τ ωSeq = k } ≤
        (1 / 2) * (1 / (1 + (1 / 2) * (p / (1 - p)))) ^ (k - Nat.ceil (2 * E_bound))) := by
  intro p E_bound τ
  let Q_gen : ℕ → (ℕ → Fin L → Ω) → Prop := fun k ωSeq ↦
    1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε)
  classical
  have hM_pos : 0 < M := pos_of_lt_mul_infDist hε₀ hε₁
  have hq₀ : 0 < 1 - Γ := sub_pos.2 hΓ₁
  have hq₁ : 1 - Γ < 1 := sub_lt_self 1 hΓ₀
  have hpow_pos : 0 < (1 - Γ) ^ L := pow_pos hq₀ L
  have hpow_lt : (1 - Γ) ^ L < 1 := pow_lt_one₀ hq₀.le hq₁ (by omega)
  have hp₀ : 0 < p := sub_pos.2 hpow_lt
  have hp₁ : p < 1 := sub_lt_self 1 hpow_pos
  set M_star : ℕ := Nat.floor ((M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2)
  have hM_star_pos : 1 ≤ M_star := by
    have hgt1 : 1 < M * Metric.infDist x₀ (feasibleSet f) / ε := (one_lt_div hε₀).2 hε₁
    have hsq1 : (1 : ℝ) ≤ (M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2 := by
      have := one_lt_pow₀ hgt1 two_ne_zero
      linarith
    exact Nat.le_floor (by exact_mod_cast hsq1)
  have hE : (M_star : ℝ) / p ≤ E_bound := by
    have hfl : (M_star : ℝ) ≤ (M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2 :=
      Nat.floor_le (sq_nonneg _)
    have hdiv : (M_star : ℝ) / p ≤ (M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2 / p :=
      div_le_div_of_nonneg_right hfl hp₀.le
    simpa [E_bound, one_div, div_eq_mul_inv, mul_comm] using hdiv
  let Z : ℕ → (ℕ → Fin L → Ω) → ℕ := fun k ωSeq ↦
    ((Finset.range k).filter (fun j ↦
      (∃ r ≤ j, Q_gen r ωSeq) ∨ ε ≤ polyakFMEps f g hL x₀ ωSeq j)).card
  have hQ_meas : ∀ k, MeasurableSet { ωSeq | Q_gen k ωSeq } := by
    intro k
    exact measurableSet_le measurable_const
      (measurable_prob_sublevelSet P hf_meas (measurable_polyakFMIter hL hf_meas hg_meas x₀ k) ε)
  have hZ_meas : ∀ k, Measurable (Z k) := by
    intro k
    refine measurable_card_filter_range _ (fun j ↦ ?_) k
    exact (measurableSet_exists_le Q_gen hQ_meas j).union
      (measurableSet_le measurable_const (measurable_polyakFMEps hL hf_meas hg_meas x₀ j))
  have hZ_dep : ∀ k ω₁ ω₂, (∀ j < k, ω₁ j = ω₂ j) → Z k ω₁ = Z k ω₂ := by
    intro k ω₁ ω₂ hω
    dsimp [Z]
    congr 1
    refine Finset.filter_congr fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.1 hj
    have hQ_eq : ∀ r ≤ j, Q_gen r ω₁ ↔ Q_gen r ω₂ := by
      intro r hrj
      have hrk : r < k := lt_of_le_of_lt hrj hjk
      have hiter : polyakFMIter f g hL x₀ ω₁ r = polyakFMIter f g hL x₀ ω₂ r :=
        polyakFMIter_eq_of_eq_lt f g hL x₀ fun i hir ↦ hω i (lt_trans hir hrk)
      simp only [Q_gen, hiter]
    have heps_eq : polyakFMEps f g hL x₀ ω₁ j = polyakFMEps f g hL x₀ ω₂ j := by
      rw [polyakFMEps_def, polyakFMEps_def]
      exact generalPolyakFMEps_eq_of_eq_le f g (fun _ ↦ L) (fun _ ↦ hL) x₀
        fun i hij ↦ hω i (lt_of_le_of_lt hij hjk)
    simp only [heps_eq]
    constructor
    · rintro (⟨r, hr, hQr⟩ | hε)
      · exact Or.inl ⟨r, hr, (hQ_eq r hr).1 hQr⟩
      · exact Or.inr hε
    · rintro (⟨r, hr, hQr⟩ | hε)
      · exact Or.inl ⟨r, hr, (hQ_eq r hr).2 hQr⟩
      · exact Or.inr hε
  have hZ_mono : ∀ k ωSeq, Z k ωSeq ≤ Z (k + 1) ωSeq := fun k ωSeq ↦
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ k)))
  have hZ_prob : ∀ k ωSeq, Z k ωSeq < M_star →
      (Measure.pi fun _ : Fin L ↦ P).real
        { w | Z (k + 1) (Function.update ωSeq k w) = Z k ωSeq } ≤ 1 - p := by
    intro k ωSeq _
    have hsplit : ∀ w : Fin L → Ω,
        Z (k + 1) (Function.update ωSeq k w) = Z k ωSeq +
          (if (∃ r ≤ k, Q_gen r (Function.update ωSeq k w)) ∨
              ε ≤ polyakFMEps f g hL x₀ (Function.update ωSeq k w) k then 1 else 0) := by
      intro w
      dsimp [Z]
      rw [Finset.range_add_one, Finset.filter_insert]
      have hcong : (Finset.range k).filter (fun j ↦
          (∃ r ≤ j, Q_gen r (Function.update ωSeq k w)) ∨
            ε ≤ polyakFMEps f g hL x₀ (Function.update ωSeq k w) j) =
          (Finset.range k).filter (fun j ↦
            (∃ r ≤ j, Q_gen r ωSeq) ∨ ε ≤ polyakFMEps f g hL x₀ ωSeq j) := by
        refine Finset.filter_congr fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.1 hj
        have hQ_eq : ∀ r ≤ j, Q_gen r (Function.update ωSeq k w) ↔ Q_gen r ωSeq := by
          intro r hrj
          have hrk : r < k := lt_of_le_of_lt hrj hjk
          have hiter : polyakFMIter f g hL x₀ (Function.update ωSeq k w) r =
              polyakFMIter f g hL x₀ ωSeq r :=
            polyakFMIter_eq_of_eq_lt f g hL x₀ fun i hir ↦
              Function.update_of_ne (Nat.ne_of_lt (lt_trans hir hrk)) w ωSeq
          simp only [Q_gen, hiter]
        have heps_eq : polyakFMEps f g hL x₀ (Function.update ωSeq k w) j =
            polyakFMEps f g hL x₀ ωSeq j := by
          rw [polyakFMEps_def, polyakFMEps_def]
          exact generalPolyakFMEps_eq_of_eq_le f g (fun _ ↦ L) (fun _ ↦ hL) x₀
            fun i hij ↦ Function.update_of_ne (Nat.ne_of_lt (lt_of_le_of_lt hij hjk)) w ωSeq
        simp only [heps_eq]
        constructor
        · rintro (⟨r, hr, hQr⟩ | hε)
          · exact Or.inl ⟨r, hr, (hQ_eq r hr).1 hQr⟩
          · exact Or.inr hε
        · rintro (⟨r, hr, hQr⟩ | hε)
          · exact Or.inl ⟨r, hr, (hQ_eq r hr).2 hQr⟩
          · exact Or.inr hε
      split_ifs with hk
      · rw [Finset.card_insert_of_notMem (by simp), hcong]
      · rw [hcong, add_zero]
    have hQ_upd : ∀ w (r : ℕ), r ≤ k →
        (Q_gen r (Function.update ωSeq k w) ↔ Q_gen r ωSeq) := by
      intro w r hrk
      have hiter : polyakFMIter f g hL x₀ (Function.update ωSeq k w) r =
          polyakFMIter f g hL x₀ ωSeq r :=
        polyakFMIter_eq_of_eq_lt f g hL x₀ fun i hir ↦
          Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hir hrk)) w ωSeq
      simp only [Q_gen, hiter]
    by_cases hhit : ∃ r ≤ k, Q_gen r ωSeq
    · obtain ⟨r, hrk, hQr⟩ := hhit
      have hempty : { w | Z (k + 1) (Function.update ωSeq k w) = Z k ωSeq } = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [hsplit w, ite_eq_left (Or.inl ⟨r, hrk, (hQ_upd w r hrk).2 hQr⟩)]
        omega
      rw [hempty, measureReal_empty]
      exact sub_nonneg.2 hp₁.le
    · have hno_upd : ∀ w, ¬ (∃ r ≤ k, Q_gen r (Function.update ωSeq k w)) := by
        intro w ⟨r, hrk, hQr⟩
        exact hhit ⟨r, hrk, (hQ_upd w r hrk).1 hQr⟩
      set x_k := polyakFMIter f g hL x₀ ωSeq k
      have heps_upd : ∀ w, polyakFMEps f g hL x₀ (Function.update ωSeq k w) k =
          batchMaxVal f hL w x_k := by
        intro w
        have hiter : polyakFMIter f g hL x₀ (Function.update ωSeq k w) k = x_k :=
          polyakFMIter_eq_of_eq_lt f g hL x₀ fun i hik ↦
            Function.update_of_ne (Nat.ne_of_lt hik) w ωSeq
        rw [polyakFMEps_def, Function.update_self, hiter]
      have hsub : { w | Z (k + 1) (Function.update ωSeq k w) = Z k ωSeq } ⊆
          { w | batchMaxVal f hL w x_k ≤ ε } := by
        intro w hw
        rw [Set.mem_ofPred_eq, hsplit w] at hw
        rw [Set.mem_ofPred_eq]
        by_contra! hgt
        have hcond : (∃ r ≤ k, Q_gen r (Function.update ωSeq k w)) ∨
            ε ≤ polyakFMEps f g hL x₀ (Function.update ωSeq k w) k :=
          Or.inr (heps_upd w ▸ hgt.le)
        rw [ite_eq_left hcond] at hw
        omega
      have hprob_xk : P.real (sublevelSet f x_k ε) ≤ 1 - Γ := by
        have hnot : ¬ Q_gen k ωSeq := fun hQk ↦ hhit ⟨k, le_rfl, hQk⟩
        exact (not_le.1 hnot).le
      calc (Measure.pi fun _ : Fin L ↦ P).real
            { w | Z (k + 1) (Function.update ωSeq k w) = Z k ωSeq }
          ≤ (Measure.pi fun _ : Fin L ↦ P).real { w | batchMaxVal f hL w x_k ≤ ε } :=
            measureReal_mono hsub
        _ = (P.real (sublevelSet f x_k ε)) ^ L := prob_batchMaxVal_le f hL P x_k ε
        _ ≤ (1 - Γ) ^ L := pow_le_pow_left₀ measureReal_nonneg hprob_xk L
        _ = 1 - p := by simp [p]
  have hQ_dom : ∀ k ωSeq, (∀ j ≤ k, ¬ Q_gen j ωSeq) → Z k ωSeq < M_star := by
    intro k ωSeq hno
    have hZ_eq : Z k ωSeq =
        ((Finset.range k).filter (fun j ↦ ε ≤ polyakFMEps f g hL x₀ ωSeq j)).card := by
      dsimp [Z]
      congr 1
      refine Finset.filter_congr fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.1 hj
      have hnot : ¬ (∃ r ≤ j, Q_gen r ωSeq) := fun ⟨r, hrj, hQr⟩ ↦
        hno r (le_trans hrj hjk.le) hQr
      simp [hnot]
    have hprob_lt : P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε) < 1 :=
      lt_of_lt_of_le (not_le.1 (hno k le_rfl)) (sub_le_self 1 hΓ₀.le)
    have hlt := card_filter_Ico_polyakFMEps_lt_of_prob_lt P hf_conv hg_sub hz₀ hM_pos hLip
      hL ωSeq hε₀ (Nat.zero_le k) hprob_lt
    rw [Nat.Ico_zero_eq_range, polyakFMIter_zero] at hlt
    exact hZ_eq ▸ hlt
  have hbounds := hittingTime_bounds_of_adapted_counter
    (fun _ : ℕ ↦ Measure.pi fun _ : Fin L ↦ P) Z M_star hM_star_pos hp₀ hp₁ hE
    hZ_meas hZ_dep hZ_mono hZ_prob Q_gen hQ_meas hQ_dom
  simpa only [polyakFMMeasure_def] using hbounds

/-- Almost-sure finiteness of the first hitting time of `1 - Γ ≤ P.real (sublevelSet f x_k ε)`
for `PolyakFM`. -/
theorem polyakFM_ae_finite
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (hg_meas : Measurable (Function.uncurry g))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L)
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f)) :
    let τ := firstHitENat fun k ωSeq ↦
      1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε)
    ∀ᵐ ωSeq ∂(polyakFMMeasure P L), τ ωSeq ≠ ⊤ :=
  (polyakFM_hittingTime_bounds P f hf_conv hf_meas g hg_sub hg_meas hz₀ hLip hL
    hΓ₀ hΓ₁ hε₀ hε₁).1

/-- Lebesgue integral upper bound on the `ℕ∞`-valued first hitting time of
`1 - Γ ≤ P.real (sublevelSet f x_k ε)` for `PolyakFM`. -/
theorem polyakFM_lintegral_iter_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (hg_meas : Measurable (Function.uncurry g))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L)
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f)) :
    let p : ℝ := 1 - (1 - Γ) ^ L
    let E_bound : ℝ := (1 / p) * (M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2
    let τ := firstHitENat fun k ωSeq ↦
      1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε)
    ∫⁻ ωSeq, (τ ωSeq : ℝ≥0∞) ∂(polyakFMMeasure P L) ≤ ENNReal.ofReal E_bound :=
  (polyakFM_hittingTime_bounds P f hf_conv hf_meas g hg_sub hg_meas hz₀ hLip hL
    hΓ₀ hΓ₁ hε₀ hε₁).2.1

/-- Expected iteration upper bound `(1 / p) * (M * dist(x₀, X_Ω) / ε)^2` for `PolyakFM`. -/
theorem polyakFM_expected_iter_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (hg_meas : Measurable (Function.uncurry g))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L)
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f)) :
    let p : ℝ := 1 - (1 - Γ) ^ L
    let E_bound : ℝ := (1 / p) * (M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2
    let τ := firstHitENat fun k ωSeq ↦
      1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε)
    ∫ ωSeq, ((τ ωSeq).toNat : ℝ) ∂(polyakFMMeasure P L) ≤ E_bound :=
  (polyakFM_hittingTime_bounds P f hf_conv hf_meas g hg_sub hg_meas hz₀ hLip hL
    hΓ₀ hΓ₁ hε₀ hε₁).2.2.1

/-- Geometric tail concentration inequality for the first hitting time of `PolyakFM`. -/
theorem polyakFM_concentration
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (hg_meas : Measurable (Function.uncurry g))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L)
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f)) :
    let p : ℝ := 1 - (1 - Γ) ^ L
    let E_bound : ℝ := (1 / p) * (M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2
    let τ := firstHitENat fun k ωSeq ↦
      1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε)
    ∀ k : ℕ, 2 * E_bound ≤ k →
      (polyakFMMeasure P L).real { ωSeq | τ ωSeq = k } ≤
        (1 / 2) * (1 / (1 + (1 / 2) * (p / (1 - p)))) ^ (k - Nat.ceil (2 * E_bound)) :=
  (polyakFM_hittingTime_bounds P f hf_conv hf_meas g hg_sub hg_meas hz₀ hLip hL
    hΓ₀ hΓ₁ hε₀ hε₁).2.2.2

end GeneralConvergence

/-! ### Antitone Stage-Filter Helpers -/

section StageFilterHelpers

private theorem card_filter_Icc_add_one_le (R : ℕ → Prop) [DecidablePred R]
    {I : ℕ} (hI : 1 ≤ I) (hRI : ¬ R I) :
    ((Finset.Icc 1 I).filter R).card + 1 ≤ I := by
  have hsub : (Finset.Icc 1 I).filter R ⊆ Finset.Icc 1 (I - 1) := by
    intro i hi
    obtain ⟨hi1, _⟩ := Finset.mem_filter.1 hi
    rw [Finset.mem_Icc] at hi1 ⊢
    refine ⟨hi1.1, Nat.le_sub_one_of_lt (lt_of_le_of_ne hi1.2 ?_)⟩
    rintro rfl
    exact hRI (Finset.mem_filter.1 hi).2
  have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 (I - 1))
  omega

private theorem not_apply_card_filter_Icc_add_one (R : ℕ → Prop) [DecidablePred R]
    (hR_anti : ∀ {i₁ i₂}, i₁ ≤ i₂ → R i₂ → R i₁) {I : ℕ} (hI : 1 ≤ I) (hRI : ¬ R I) :
    ¬ R (((Finset.Icc 1 I).filter R).card + 1) := by
  intro hR
  set S := (Finset.Icc 1 I).filter R
  have hle : S.card + 1 ≤ I := card_filter_Icc_add_one_le R hI hRI
  have hsub : Finset.Icc 1 (S.card + 1) ⊆ S := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hi.1, hi.2.trans hle⟩, hR_anti hi.2 hR⟩
  have hcard := (Finset.card_le_card hsub).trans_eq' (Nat.card_Icc 1 (S.card + 1))
  omega

private theorem apply_card_filter_Icc_of_pos (R : ℕ → Prop) [DecidablePred R]
    (hR_anti : ∀ {i₁ i₂}, i₁ ≤ i₂ → R i₂ → R i₁) {I : ℕ}
    (hpos : 1 ≤ ((Finset.Icc 1 I).filter R).card) :
    R ((Finset.Icc 1 I).filter R).card := by
  by_contra hnot
  set S := (Finset.Icc 1 I).filter R
  have hsub : S ⊆ Finset.Icc 1 (S.card - 1) := by
    intro i hi
    obtain ⟨hi1, hiR⟩ := Finset.mem_filter.1 hi
    rw [Finset.mem_Icc] at hi1 ⊢
    refine ⟨hi1.1, Nat.le_sub_one_of_lt (lt_of_not_ge fun hge ↦ hnot (hR_anti hge hiR))⟩
  have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 (S.card - 1))
  omega

end StageFilterHelpers

/-! ### Improved Hitting-Time and Concentration Bounds Under Hölderian Growth -/

section GrowthConvergence

/-- Hitting-time almost-sure finiteness, Lebesgue and Bochner expectation bounds, and geometric
tail concentration for `PolyakFM` under `HasHolderGrowth`. -/
theorem polyakFM_growth_hittingTime_bounds
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (hg_meas : Measurable (Function.uncurry g))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L)
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f))
    {μ_g d Δ : ℝ} (hgrowth : HasHolderGrowth P f z₀ x₀ μ_g d Δ) (hΓΔ : Γ < Δ) :
    let p : ℝ := 1 - (1 - Γ) ^ L
    let E' : ℝ := growthIterBound M μ_g d ε (Metric.infDist x₀ (feasibleSet f)) p
    let τ' := firstHitENat fun k ωSeq ↦
      1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε) ∧
        Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f) ≤ (ε / μ_g) ^ (1 / d)
    (∀ᵐ ωSeq ∂(polyakFMMeasure P L), τ' ωSeq ≠ ⊤) ∧
    (∫⁻ ωSeq, (τ' ωSeq : ℝ≥0∞) ∂(polyakFMMeasure P L) ≤ ENNReal.ofReal E') ∧
    (∫ ωSeq, ((τ' ωSeq).toNat : ℝ) ∂(polyakFMMeasure P L) ≤ E') ∧
    (∀ k : ℕ, 2 * E' ≤ k →
      (polyakFMMeasure P L).real { ωSeq | τ' ωSeq = k } ≤
        (1 / 2) * (1 / (1 + (1 / 2) * (p / (1 - p)))) ^ (k - Nat.ceil (2 * E'))) := by
  intro p E' τ'
  let Q_growth : ℕ → (ℕ → Fin L → Ω) → Prop := fun k ωSeq ↦
    1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε) ∧
      Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f) ≤ (ε / μ_g) ^ (1 / d)
  classical
  have hz₀_feas : z₀ ∈ feasibleSet f := VariationalAnalysis.nearestPts_subset _ _ hz₀
  obtain ⟨hμ, hd, _, _, _⟩ := (hasHolderGrowth_iff P f z₀ x₀ μ_g d Δ).1 hgrowth
  have hM_pos : 0 < M := pos_of_lt_mul_infDist hε₀ hε₁
  have hq₀ : 0 < 1 - Γ := sub_pos.2 hΓ₁
  have hq₁ : 1 - Γ < 1 := sub_lt_self 1 hΓ₀
  have hpow_pos : 0 < (1 - Γ) ^ L := pow_pos hq₀ L
  have hpow_lt : (1 - Γ) ^ L < 1 := pow_lt_one₀ hq₀.le hq₁ (by omega)
  have hp₀ : 0 < p := sub_pos.2 hpow_lt
  have hp₁ : p < 1 := sub_lt_self 1 hpow_pos
  set dist₀ : ℝ := Metric.infDist x₀ (feasibleSet f)
  have hpE'_ge : 4 ≤ p * E' :=
    four_le_mul_growthIterBound hp₀.ne' hd hε₀ hε₁.le
  set M_star' : ℕ := Nat.floor (p * E')
  have hM_star'_pos : 1 ≤ M_star' := by
    have h4 : 4 ≤ M_star' := Nat.le_floor (by exact_mod_cast hpE'_ge)
    omega
  have hE' : (M_star' : ℝ) / p ≤ E' := by
    have hfl : (M_star' : ℝ) ≤ p * E' := Nat.floor_le (by linarith)
    rw [div_le_iff₀ hp₀, mul_comm]
    exact hfl
  set I : ℕ := dyadicNumStages M dist₀ ε
  have hI_pos : 1 ≤ I := dyadicNumStages_pos hM_pos hε₀ hε₁
  let e : ℕ → ℝ := alignedDyadicLevel M dist₀ ε
  let stage : ℕ → (ℕ → Fin L → Ω) → ℕ := fun j ωSeq ↦
    ((Finset.Icc 1 I).filter (fun i ↦
      ∃ r ≤ j, 1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e i)))).card
  let nextStage : ℕ → (ℕ → Fin L → Ω) → ℕ := fun j ωSeq ↦ stage j ωSeq + 1
  let Z' : ℕ → (ℕ → Fin L → Ω) → ℕ := fun k ωSeq ↦
    ((Finset.range k).filter (fun j ↦
      (∃ r ≤ j, Q_growth r ωSeq) ∨
        e (nextStage j ωSeq) ≤ polyakFMEps f g hL x₀ ωSeq j)).card
  have hprob_meas : ∀ (r : ℕ) (c : ℝ),
      Measurable (fun ωSeq : ℕ → Fin L → Ω ↦
        P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) c)) :=
    fun r c ↦ measurable_prob_sublevelSet P hf_meas
      (measurable_polyakFMIter hL hf_meas hg_meas x₀ r) c
  have hQ_meas : ∀ k, MeasurableSet { ωSeq | Q_growth k ωSeq } := by
    intro k
    have h1 : MeasurableSet { ωSeq : ℕ → Fin L → Ω |
        1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε) } :=
      measurableSet_le measurable_const (hprob_meas k ε)
    have hdist_meas : Measurable (fun ωSeq : ℕ → Fin L → Ω ↦
        Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f)) :=
      (Metric.continuous_infDist_pt (feasibleSet f)).measurable.comp
        (measurable_polyakFMIter hL hf_meas hg_meas x₀ k)
    have h2 : MeasurableSet { ωSeq : ℕ → Fin L → Ω |
        Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f) ≤ (ε / μ_g) ^ (1 / d) } :=
      measurableSet_le hdist_meas measurable_const
    exact h1.inter h2
  have hnextStage_meas : ∀ j, Measurable (nextStage j) := by
    intro j
    have hstage_eq : stage j = fun ωSeq ↦
        ∑ i ∈ Finset.Icc 1 I, if (∃ r ≤ j,
          1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e i))) then 1 else 0 := by
      ext ωSeq
      dsimp [stage]
      rw [Finset.card_filter]
    have hstage_meas : Measurable (stage j) := by
      rw [hstage_eq]
      refine Finset.measurable_sum (Finset.Icc 1 I) fun i _ ↦ ?_
      have hset : MeasurableSet { ωSeq : ℕ → Fin L → Ω | ∃ r ≤ j,
          1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e i)) } :=
        measurableSet_exists_le _ (fun r ↦ measurableSet_le measurable_const (hprob_meas r (e i))) j
      exact Measurable.ite hset measurable_const measurable_const
    exact hstage_meas.add measurable_const
  have hZ'_meas : ∀ k, Measurable (Z' k) := by
    intro k
    refine measurable_card_filter_range _ (fun j ↦ ?_) k
    have he_next : Measurable (fun ωSeq ↦ e (nextStage j ωSeq)) :=
      measurable_from_top.comp (hnextStage_meas j)
    exact (measurableSet_exists_le Q_growth hQ_meas j).union
      (measurableSet_le he_next (measurable_polyakFMEps hL hf_meas hg_meas x₀ j))
  have hZ'_dep : ∀ k ω₁ ω₂, (∀ j < k, ω₁ j = ω₂ j) → Z' k ω₁ = Z' k ω₂ := by
    intro k ω₁ ω₂ hω
    dsimp [Z']
    congr 1
    refine Finset.filter_congr fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.1 hj
    have hiter_eq : ∀ r ≤ j,
        polyakFMIter f g hL x₀ ω₁ r = polyakFMIter f g hL x₀ ω₂ r := by
      intro r hrj
      exact polyakFMIter_eq_of_eq_lt f g hL x₀ fun i hir ↦
        hω i (lt_trans hir (lt_of_le_of_lt hrj hjk))
    have hQ_eq : ∀ r ≤ j, Q_growth r ω₁ ↔ Q_growth r ω₂ := fun r hrj ↦ by
      simp only [Q_growth, hiter_eq r hrj]
    have hstage_eq : nextStage j ω₁ = nextStage j ω₂ := by
      dsimp [nextStage, stage]
      congr 2
      refine Finset.filter_congr fun i _ ↦ ?_
      constructor <;> rintro ⟨r, hrj, hr⟩ <;> exact ⟨r, hrj, (hiter_eq r hrj) ▸ hr⟩
    have heps_eq : polyakFMEps f g hL x₀ ω₁ j = polyakFMEps f g hL x₀ ω₂ j := by
      rw [polyakFMEps_def, polyakFMEps_def]
      exact generalPolyakFMEps_eq_of_eq_le f g (fun _ ↦ L) (fun _ ↦ hL) x₀
        fun i hij ↦ hω i (lt_of_le_of_lt hij hjk)
    simp only [hstage_eq, heps_eq]
    constructor
    · rintro (⟨r, hr, hQr⟩ | hε)
      · exact Or.inl ⟨r, hr, (hQ_eq r hr).1 hQr⟩
      · exact Or.inr hε
    · rintro (⟨r, hr, hQr⟩ | hε)
      · exact Or.inl ⟨r, hr, (hQ_eq r hr).2 hQr⟩
      · exact Or.inr hε
  have hZ'_mono : ∀ k ωSeq, Z' k ωSeq ≤ Z' (k + 1) ωSeq := fun k ωSeq ↦
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ k)))
  have hR_anti : ∀ (ωSeq : ℕ → Fin L → Ω) (j : ℕ) {i₁ i₂ : ℕ}, i₁ ≤ i₂ →
      (∃ r ≤ j, 1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e i₂))) →
      (∃ r ≤ j, 1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e i₁))) := by
    intro ωSeq j i₁ i₂ hi ⟨r, hrj, hr⟩
    refine ⟨r, hrj, hr.trans (measureReal_mono ?_ (measure_ne_top P _))⟩
    exact sublevelSet_mono f _ (alignedDyadicLevel_antitone hε₀.le hi)
  have hRI_of_not_Q : ∀ (ωSeq : ℕ → Fin L → Ω) (j : ℕ),
      (∀ r ≤ j, ¬ Q_growth r ωSeq) →
      ¬ (∃ r ≤ j, 1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e I))) := by
    intro ωSeq j hno ⟨r, hrj, hr⟩
    have heI : e I = ε := alignedDyadicLevel_dyadicNumStages M dist₀ ε
    rw [heI] at hr
    have hr_ball : polyakFMIter f g hL x₀ ωSeq r ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ :=
      polyakFMIter_mem_closedBall hg_sub hL x₀ ωSeq hz₀_feas r
    have hfr_meas : Measurable (fun ω ↦ f ω (polyakFMIter f g hL x₀ ωSeq r)) :=
      hf_meas.comp (measurable_id.prodMk measurable_const)
    have hdist := hgrowth.infDist_le hr_ball hfr_meas hΓΔ hε₀.le hr
    exact hno r hrj ⟨hr, hdist⟩
  have hZ'_prob : ∀ k ωSeq, Z' k ωSeq < M_star' →
      (Measure.pi fun _ : Fin L ↦ P).real
        { w | Z' (k + 1) (Function.update ωSeq k w) = Z' k ωSeq } ≤ 1 - p := by
    intro k ωSeq _
    have hiter_upd : ∀ w (r : ℕ), r ≤ k →
        polyakFMIter f g hL x₀ (Function.update ωSeq k w) r =
          polyakFMIter f g hL x₀ ωSeq r := by
      intro w r hrk
      exact polyakFMIter_eq_of_eq_lt f g hL x₀ fun i hir ↦
        Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le hir hrk)) w ωSeq
    have hQ_upd : ∀ w (r : ℕ), r ≤ k →
        (Q_growth r (Function.update ωSeq k w) ↔ Q_growth r ωSeq) := fun w r hrk ↦ by
      simp only [Q_growth, hiter_upd w r hrk]
    have hstage_upd : ∀ w, nextStage k (Function.update ωSeq k w) = nextStage k ωSeq := by
      intro w
      dsimp [nextStage, stage]
      congr 2
      refine Finset.filter_congr fun i _ ↦ ?_
      constructor <;> rintro ⟨r, hrk, hr⟩ <;> exact ⟨r, hrk, (hiter_upd w r hrk) ▸ hr⟩
    have hsplit : ∀ w : Fin L → Ω,
        Z' (k + 1) (Function.update ωSeq k w) = Z' k ωSeq +
          (if (∃ r ≤ k, Q_growth r (Function.update ωSeq k w)) ∨
              e (nextStage k (Function.update ωSeq k w)) ≤
                polyakFMEps f g hL x₀ (Function.update ωSeq k w) k then 1 else 0) := by
      intro w
      dsimp [Z']
      rw [Finset.range_add_one, Finset.filter_insert]
      have hcong : (Finset.range k).filter (fun j ↦
          (∃ r ≤ j, Q_growth r (Function.update ωSeq k w)) ∨
            e (nextStage j (Function.update ωSeq k w)) ≤
              polyakFMEps f g hL x₀ (Function.update ωSeq k w) j) =
          (Finset.range k).filter (fun j ↦
            (∃ r ≤ j, Q_growth r ωSeq) ∨
              e (nextStage j ωSeq) ≤ polyakFMEps f g hL x₀ ωSeq j) := by
        refine Finset.filter_congr fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.1 hj
        have hstage_j : nextStage j (Function.update ωSeq k w) = nextStage j ωSeq := by
          dsimp [nextStage, stage]
          congr 2
          refine Finset.filter_congr fun i _ ↦ ?_
          constructor <;> rintro ⟨r, hrj, hr⟩ <;>
            exact ⟨r, hrj, (hiter_upd w r (le_trans hrj hjk.le)) ▸ hr⟩
        have heps_j : polyakFMEps f g hL x₀ (Function.update ωSeq k w) j =
            polyakFMEps f g hL x₀ ωSeq j := by
          rw [polyakFMEps_def, polyakFMEps_def]
          exact generalPolyakFMEps_eq_of_eq_le f g (fun _ ↦ L) (fun _ ↦ hL) x₀
            fun i hij ↦ Function.update_of_ne (Nat.ne_of_lt (lt_of_le_of_lt hij hjk)) w ωSeq
        simp only [hstage_j, heps_j]
        constructor
        · rintro (⟨r, hr, hQr⟩ | hε)
          · exact Or.inl ⟨r, hr, (hQ_upd w r (le_trans hr hjk.le)).1 hQr⟩
          · exact Or.inr hε
        · rintro (⟨r, hr, hQr⟩ | hε)
          · exact Or.inl ⟨r, hr, (hQ_upd w r (le_trans hr hjk.le)).2 hQr⟩
          · exact Or.inr hε
      split_ifs with hk
      · rw [Finset.card_insert_of_notMem (by simp), hcong]
      · rw [hcong, add_zero]
    by_cases hhit : ∃ r ≤ k, Q_growth r ωSeq
    · obtain ⟨r, hrk, hQr⟩ := hhit
      have hempty : { w | Z' (k + 1) (Function.update ωSeq k w) = Z' k ωSeq } = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [hsplit w, ite_eq_left (Or.inl ⟨r, hrk, (hQ_upd w r hrk).2 hQr⟩)]
        omega
      rw [hempty, measureReal_empty]
      exact sub_nonneg.2 hp₁.le
    · have hno_k : ∀ r ≤ k, ¬ Q_growth r ωSeq := fun r hrk hQr ↦ hhit ⟨r, hrk, hQr⟩
      have hRI : ¬ (∃ r ≤ k,
          1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e I))) :=
        hRI_of_not_Q ωSeq k hno_k
      have hnot_next : ¬ (∃ r ≤ k,
          1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r)
            (e (nextStage k ωSeq)))) :=
        not_apply_card_filter_Icc_add_one _ (hR_anti ωSeq k) hI_pos hRI
      set x_k := polyakFMIter f g hL x₀ ωSeq k
      set i_k := nextStage k ωSeq
      have hprob_xk : P.real (sublevelSet f x_k (e i_k)) ≤ 1 - Γ := by
        have hnot : ¬ (1 - Γ ≤ P.real (sublevelSet f x_k (e i_k))) :=
          fun h ↦ hnot_next ⟨k, le_rfl, h⟩
        exact (not_le.1 hnot).le
      have heps_upd : ∀ w, polyakFMEps f g hL x₀ (Function.update ωSeq k w) k =
          batchMaxVal f hL w x_k := by
        intro w
        rw [polyakFMEps_def, Function.update_self, hiter_upd w k le_rfl]
      have hsub : { w | Z' (k + 1) (Function.update ωSeq k w) = Z' k ωSeq } ⊆
          { w | batchMaxVal f hL w x_k ≤ e i_k } := by
        intro w hw
        rw [Set.mem_ofPred_eq, hsplit w] at hw
        rw [Set.mem_ofPred_eq]
        by_contra! hgt
        have hcond : (∃ r ≤ k, Q_growth r (Function.update ωSeq k w)) ∨
            e (nextStage k (Function.update ωSeq k w)) ≤
              polyakFMEps f g hL x₀ (Function.update ωSeq k w) k :=
          Or.inr (by rw [hstage_upd w, heps_upd w]; exact hgt.le)
        rw [ite_eq_left hcond] at hw
        omega
      calc (Measure.pi fun _ : Fin L ↦ P).real
            { w | Z' (k + 1) (Function.update ωSeq k w) = Z' k ωSeq }
          ≤ (Measure.pi fun _ : Fin L ↦ P).real { w | batchMaxVal f hL w x_k ≤ e i_k } :=
            measureReal_mono hsub
        _ = (P.real (sublevelSet f x_k (e i_k))) ^ L := prob_batchMaxVal_le f hL P x_k (e i_k)
        _ ≤ (1 - Γ) ^ L := pow_le_pow_left₀ measureReal_nonneg hprob_xk L
        _ = 1 - p := by simp [p]
  have hQ_dom : ∀ k ωSeq, (∀ j ≤ k, ¬ Q_growth j ωSeq) → Z' k ωSeq < M_star' := by
    intro k ωSeq hno
    set A : Finset ℕ := (Finset.range k).filter
      (fun j ↦ e (nextStage j ωSeq) ≤ polyakFMEps f g hL x₀ ωSeq j)
    have hZ'_eq : Z' k ωSeq = A.card := by
      dsimp [Z', A]
      congr 1
      refine Finset.filter_congr fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.1 hj
      have hnot : ¬ (∃ r ≤ j, Q_growth r ωSeq) := fun ⟨r, hrj, hQr⟩ ↦
        hno r (le_trans hrj hjk.le) hQr
      simp [hnot]
    have hnext_mem : ∀ j ≤ k, nextStage j ωSeq ∈ Finset.Icc 1 I := by
      intro j hjk
      have hRIj := hRI_of_not_Q ωSeq j (fun r hrj ↦ hno r (le_trans hrj hjk))
      have hleI := card_filter_Icc_add_one_le
        (fun i ↦ ∃ r ≤ j,
          1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e i)))
        hI_pos hRIj
      exact Finset.mem_Icc.2 ⟨Nat.le_add_left 1 _, hleI⟩
    let r_start : ℕ → ℕ := fun m ↦
      if m = 0 then 0
      else if h : ∃ r ≤ k,
          1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e m))
        then Nat.find h
        else k
    let distSeq : ℕ → ℝ := fun m ↦
      if m = 0 then dist₀
      else if h : ∃ r ≤ k,
          1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e m))
        then Metric.infDist (polyakFMIter f g hL x₀ ωSeq (Nat.find h)) (feasibleSet f)
        else (e m / μ_g) ^ (1 / d)
    have hdist_eq : ∀ m : ℕ,
        (m = 0 ∨ ∃ r ≤ k,
          1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e m))) →
        distSeq m = Metric.infDist (polyakFMIter f g hL x₀ ωSeq (r_start m)) (feasibleSet f) := by
      intro m hm
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [distSeq, r_start, dist₀]
      · obtain ⟨r, hrk, hr⟩ := hm.resolve_left hm0
        have hex : ∃ r ≤ k,
            1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e m)) :=
          ⟨r, hrk, hr⟩
        simp only [distSeq, r_start, ite_eq_right hm0, dite_eq_left hex]
    have hr_start_le : ∀ {i j : ℕ}, i ∈ Finset.Icc 1 I → j ≤ k → nextStage j ωSeq = i →
        r_start (i - 1) ≤ j ∧
          distSeq (i - 1) =
            Metric.infDist (polyakFMIter f g hL x₀ ωSeq (r_start (i - 1))) (feasibleSet f) := by
      intro i j hi hjk hji
      rw [Finset.mem_Icc] at hi
      rcases eq_or_lt_of_le hi.1 with rfl | hi2
      · refine ⟨Nat.zero_le j, ?_⟩
        exact hdist_eq 0 (Or.inl rfl)
      · have hm0 : i - 1 ≠ 0 := by omega
        have hpos : 1 ≤ stage j ωSeq := by
          dsimp [nextStage] at hji
          omega
        have hRj : ∃ r ≤ j,
            1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e (stage j ωSeq))) :=
          apply_card_filter_Icc_of_pos _ (hR_anti ωSeq j) hpos
        have hst_eq : stage j ωSeq = i - 1 := by
          dsimp [nextStage] at hji
          omega
        rw [hst_eq] at hRj
        obtain ⟨r, hrj, hr⟩ := hRj
        have hex : ∃ r ≤ k,
            1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq r) (e (i - 1))) :=
          ⟨r, le_trans hrj hjk, hr⟩
        have hfind_le : Nat.find hex ≤ r := Nat.find_min' hex ⟨le_trans hrj hjk, hr⟩
        refine ⟨le_trans ?_ (le_trans hfind_le hrj), hdist_eq (i - 1) (Or.inr hex)⟩
        simp only [r_start, ite_eq_right hm0, dite_eq_left hex, le_rfl]
    have hbucket_le : ∀ i ∈ Finset.Icc 1 I,
        (A.filter (fun j ↦ nextStage j ωSeq = i)).card ≤
          Nat.floor ((M * distSeq (i - 1) / e i) ^ 2) := by
      intro i hi
      set B := A.filter (fun j ↦ nextStage j ωSeq = i)
      rcases B.eq_empty_or_nonempty with hB | ⟨j₀, hj₀⟩
      · simp [hB]
      · have hj₀A : j₀ ∈ A := (Finset.mem_filter.1 hj₀).1
        have hj₀_lt : j₀ < k := Finset.mem_range.1 (Finset.mem_filter.1 hj₀A).1
        have hj₀_eq : nextStage j₀ ωSeq = i := (Finset.mem_filter.1 hj₀).2
        obtain ⟨hr_j₀, hdist_eq_i⟩ := hr_start_le hi hj₀_lt.le hj₀_eq
        have hsub : B ⊆ (Finset.Ico (r_start (i - 1)) k).filter
            (fun j ↦ e i ≤ polyakFMEps f g hL x₀ ωSeq j) := by
          intro j hj
          obtain ⟨hjA, hji⟩ := Finset.mem_filter.1 hj
          obtain ⟨hj_range, hj_eps⟩ := Finset.mem_filter.1 hjA
          have hjk : j < k := Finset.mem_range.1 hj_range
          have hr_j := (hr_start_le hi hjk.le hji).1
          rw [hji] at hj_eps
          exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hr_j, hjk⟩, hj_eps⟩
        have hle_ico := card_filter_Ico_polyakFMEps_le hf_conv hg_sub hz₀ hM_pos hLip hL ωSeq
          (alignedDyadicLevel_pos (M := M) (dist₀ := dist₀) hε₀ i) (le_trans hr_j₀ hj₀_lt.le)
        rw [← hdist_eq_i] at hle_ico
        exact (Finset.card_le_card hsub).trans hle_ico
    set i_act := nextStage k ωSeq
    have hi_act_mem : i_act ∈ Finset.Icc 1 I := hnext_mem k le_rfl
    have hbucket_act_lt :
        (A.filter (fun j ↦ nextStage j ωSeq = i_act)).card <
          Nat.floor ((M * distSeq (i_act - 1) / e i_act) ^ 2) := by
      obtain ⟨hr_k, hdist_eq_act⟩ := hr_start_le hi_act_mem le_rfl rfl
      have hRIk := hRI_of_not_Q ωSeq k hno
      have hnot_act := not_apply_card_filter_Icc_add_one _ (hR_anti ωSeq k) hI_pos hRIk
      have hprob_lt : P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) (e i_act)) < 1 := by
        have hnot : ¬ (1 - Γ ≤
            P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) (e i_act))) :=
          fun h ↦ hnot_act ⟨k, le_rfl, h⟩
        exact lt_of_lt_of_le (not_le.1 hnot) (sub_le_self 1 hΓ₀.le)
      have hsub : A.filter (fun j ↦ nextStage j ωSeq = i_act) ⊆
          (Finset.Ico (r_start (i_act - 1)) k).filter
            (fun j ↦ e i_act ≤ polyakFMEps f g hL x₀ ωSeq j) := by
        intro j hj
        obtain ⟨hjA, hji⟩ := Finset.mem_filter.1 hj
        obtain ⟨hj_range, hj_eps⟩ := Finset.mem_filter.1 hjA
        have hjk : j < k := Finset.mem_range.1 hj_range
        have hr_j := (hr_start_le hi_act_mem hjk.le hji).1
        rw [hji] at hj_eps
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hr_j, hjk⟩, hj_eps⟩
      have hlt_ico := card_filter_Ico_polyakFMEps_lt_of_prob_lt P hf_conv hg_sub hz₀ hM_pos hLip
        hL ωSeq (alignedDyadicLevel_pos (M := M) (dist₀ := dist₀) hε₀ i_act) hr_k hprob_lt
      rw [← hdist_eq_act] at hlt_ico
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hlt_ico
    have hfiber : A.card = ∑ i ∈ Finset.Icc 1 I,
        (A.filter (fun j ↦ nextStage j ωSeq = i)).card := by
      refine Finset.card_eq_sum_card_fiberwise fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      exact Finset.mem_coe.2 (hnext_mem j hjk.le)
    have hsum_lt : A.card < ∑ i ∈ Finset.Icc 1 I,
        Nat.floor ((M * distSeq (i - 1) / e i) ^ 2) := by
      rw [hfiber, ← Finset.add_sum_erase (Finset.Icc 1 I)
          (fun i ↦ (A.filter (fun j ↦ nextStage j ωSeq = i)).card) hi_act_mem,
        ← Finset.add_sum_erase (Finset.Icc 1 I)
          (fun i ↦ Nat.floor ((M * distSeq (i - 1) / e i) ^ 2)) hi_act_mem]
      have hrest_le : ∑ i ∈ (Finset.Icc 1 I).erase i_act,
          (A.filter (fun j ↦ nextStage j ωSeq = i)).card ≤
          ∑ i ∈ (Finset.Icc 1 I).erase i_act,
          Nat.floor ((M * distSeq (i - 1) / e i) ^ 2) :=
        Finset.sum_le_sum fun i hi ↦ hbucket_le i (Finset.mem_erase.1 hi).2
      omega
    have hseq : ∀ i, 2 ≤ i → i ≤ dyadicNumStages M dist₀ ε →
        0 ≤ distSeq (i - 1) ∧
          distSeq (i - 1) ≤ (alignedDyadicLevel M dist₀ ε (i - 1) / μ_g) ^ (1 / d) := by
      intro i hi2 _
      have hm0 : i - 1 ≠ 0 := by omega
      dsimp only [distSeq, e]
      rw [ite_eq_right hm0]
      split_ifs with hex
      · obtain ⟨hrk, hr⟩ := Nat.find_spec hex
        have hr_ball : polyakFMIter f g hL x₀ ωSeq (Nat.find hex) ∈
            Metric.closedBall z₀ ‖x₀ - z₀‖ :=
          polyakFMIter_mem_closedBall hg_sub hL x₀ ωSeq hz₀_feas (Nat.find hex)
        have hfr_meas : Measurable (fun ω ↦
            f ω (polyakFMIter f g hL x₀ ωSeq (Nat.find hex))) :=
          hf_meas.comp (measurable_id.prodMk measurable_const)
        exact ⟨Metric.infDist_nonneg, hgrowth.infDist_le hr_ball hfr_meas hΓΔ
          (alignedDyadicLevel_pos hε₀ (i - 1)).le hr⟩
      · exact ⟨Real.rpow_nonneg
          (div_nonneg (alignedDyadicLevel_pos hε₀ (i - 1)).le hμ.le) _, le_rfl⟩
    have hstage_sum := aligned_dyadic_floor_stage_sum_le_floor hM_pos hε₀ hε₁ hμ hd
      distSeq (by simp [distSeq]) hseq
    have hrhs_eq : 4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
        growthMinFactor M d ε dist₀) = p * E' := by
      dsimp [E', dist₀]
      rw [growthIterBound_def]
      have hp_ne : p ≠ 0 := hp₀.ne'
      field_simp
    rw [hrhs_eq] at hstage_sum
    exact hZ'_eq ▸ lt_of_lt_of_le hsum_lt hstage_sum
  have hbounds := hittingTime_bounds_of_adapted_counter
    (fun _ : ℕ ↦ Measure.pi fun _ : Fin L ↦ P) Z' M_star' hM_star'_pos hp₀ hp₁ hE'
    hZ'_meas hZ'_dep hZ'_mono hZ'_prob Q_growth hQ_meas hQ_dom
  simpa only [polyakFMMeasure_def] using hbounds

/-- Almost-sure finiteness of the first hitting time of
`1 - Γ ≤ P.real (sublevelSet f x_k ε) ∧ infDist x_k X_Ω ≤ (ε / μ_g)^(1 / d)` for `PolyakFM`
under `HasHolderGrowth`. -/
theorem polyakFM_growth_ae_finite
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (hg_meas : Measurable (Function.uncurry g))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L)
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f))
    {μ_g d Δ : ℝ} (hgrowth : HasHolderGrowth P f z₀ x₀ μ_g d Δ) (hΓΔ : Γ < Δ) :
    let τ' := firstHitENat fun k ωSeq ↦
      1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε) ∧
        Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f) ≤ (ε / μ_g) ^ (1 / d)
    ∀ᵐ ωSeq ∂(polyakFMMeasure P L), τ' ωSeq ≠ ⊤ :=
  (polyakFM_growth_hittingTime_bounds P f hf_conv hf_meas g hg_sub hg_meas hz₀ hLip hL
    hΓ₀ hΓ₁ hε₀ hε₁ hgrowth hΓΔ).1

/-- Lebesgue integral upper bound on the `ℕ∞`-valued first hitting time for `PolyakFM` under
`HasHolderGrowth`. -/
theorem polyakFM_growth_lintegral_iter_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (hg_meas : Measurable (Function.uncurry g))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L)
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f))
    {μ_g d Δ : ℝ} (hgrowth : HasHolderGrowth P f z₀ x₀ μ_g d Δ) (hΓΔ : Γ < Δ) :
    let E' : ℝ := growthIterBound M μ_g d ε (Metric.infDist x₀ (feasibleSet f)) (1 - (1 - Γ) ^ L)
    let τ' := firstHitENat fun k ωSeq ↦
      1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε) ∧
        Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f) ≤ (ε / μ_g) ^ (1 / d)
    ∫⁻ ωSeq, (τ' ωSeq : ℝ≥0∞) ∂(polyakFMMeasure P L) ≤ ENNReal.ofReal E' :=
  (polyakFM_growth_hittingTime_bounds P f hf_conv hf_meas g hg_sub hg_meas hz₀ hLip hL
    hΓ₀ hΓ₁ hε₀ hε₁ hgrowth hΓΔ).2.1

/-- Expected iteration upper bound `growthIterBound M μ_g d ε (infDist x₀ X_Ω) p` for `PolyakFM`
under `HasHolderGrowth`. -/
theorem polyakFM_growth_expected_iter_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (hg_meas : Measurable (Function.uncurry g))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L)
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f))
    {μ_g d Δ : ℝ} (hgrowth : HasHolderGrowth P f z₀ x₀ μ_g d Δ) (hΓΔ : Γ < Δ) :
    let E' : ℝ := growthIterBound M μ_g d ε (Metric.infDist x₀ (feasibleSet f)) (1 - (1 - Γ) ^ L)
    let τ' := firstHitENat fun k ωSeq ↦
      1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε) ∧
        Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f) ≤ (ε / μ_g) ^ (1 / d)
    ∫ ωSeq, ((τ' ωSeq).toNat : ℝ) ∂(polyakFMMeasure P L) ≤ E' :=
  (polyakFM_growth_hittingTime_bounds P f hf_conv hf_meas g hg_sub hg_meas hz₀ hLip hL
    hΓ₀ hΓ₁ hε₀ hε₁ hgrowth hΓΔ).2.2.1

/-- Geometric tail concentration inequality for the first hitting time of `PolyakFM` under
`HasHolderGrowth`. -/
theorem polyakFM_growth_concentration
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    (hg_meas : Measurable (Function.uncurry g))
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {L : ℕ} (hL : 1 ≤ L)
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f))
    {μ_g d Δ : ℝ} (hgrowth : HasHolderGrowth P f z₀ x₀ μ_g d Δ) (hΓΔ : Γ < Δ) :
    let p : ℝ := 1 - (1 - Γ) ^ L
    let E' : ℝ := growthIterBound M μ_g d ε (Metric.infDist x₀ (feasibleSet f)) p
    let τ' := firstHitENat fun k ωSeq ↦
      1 - Γ ≤ P.real (sublevelSet f (polyakFMIter f g hL x₀ ωSeq k) ε) ∧
        Metric.infDist (polyakFMIter f g hL x₀ ωSeq k) (feasibleSet f) ≤ (ε / μ_g) ^ (1 / d)
    ∀ k : ℕ, 2 * E' ≤ k →
      (polyakFMMeasure P L).real { ωSeq | τ' ωSeq = k } ≤
        (1 / 2) * (1 / (1 + (1 / 2) * (p / (1 - p)))) ^ (k - Nat.ceil (2 * E')) :=
  (polyakFM_growth_hittingTime_bounds P f hf_conv hf_meas g hg_sub hg_meas hz₀ hLip hL
    hΓ₀ hΓ₁ hε₀ hε₁ hgrowth hΓΔ).2.2.2

end GrowthConvergence

end Papers.arxiv_2108_12029
