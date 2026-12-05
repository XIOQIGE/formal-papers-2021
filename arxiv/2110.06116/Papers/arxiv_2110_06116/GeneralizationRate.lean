module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Dai, Xiaotong Shen, Wei Pan, "Two-level
   monotonic multistage recommender systems", arXiv:2110.06116 (v1),
   https://arxiv.org/abs/2110.06116, DOI: https://doi.org/10.1214/21-EJS1924. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06116.BayesConsistency
public import Papers.arxiv_2110_06116.SharpRate
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Generalization Error Bound (Theorem 1)

This module formalizes **Theorem 1** from Section 4 and Appendix B of
Ben Dai, Xiaotong Shen, and Wei Pan, *Two-level monotonic multistage recommender systems*
(`arXiv:2110.06116v1`), under standard Lean axioms. The asymptotic rate verification
`\eqref{thm:rate}`, minimax specialization, and non-vacuity witness live in
`Papers.arxiv_2110_06116.RateSpecializations`.

## Main declarations

* `Papers.arxiv_2110_06116.theorem1DecayRate`,
  `Papers.arxiv_2110_06116.theorem1DecayRate_pos`
* `Papers.arxiv_2110_06116.theorem1_generalization_bound_explicit`,
  `Papers.arxiv_2110_06116.theorem1_generalization_bound_le_explicit`
* `Papers.arxiv_2110_06116.theorem1_generalization_bound`,
  `Papers.arxiv_2110_06116.theorem1_generalization_bound_le`

## Source correspondence

Corresponds to `arXiv_sub.tex` (`arXiv:2110.06116v1`):
* Theorem 1 (`\label{theorem1}`, lines 508–515; Appendix lines 746–791).

## Formalization notes

See `Papers/arxiv_2110_06116/README.md` (`## Formalization Notes`) for the minor source slips
repaired in Section 4 (using $c_1$ from Assumption A on line 512 and $J_\lambda(\bar{\bff}) \le
\epsilon_{nm}^2 / 4$ for the $v = 0$ peeling lower bound at line 760).
-/

public section

namespace Papers.arxiv_2110_06116

open MeasureTheory ProbabilityTheory BigOperators Real Set
open scoped Papers.arxiv_2110_06116

/-! ### 1. Shell Exponent Reduction and Dyadic Peeling -/

private lemma shell_exponent_bound {M_loss c₂ μVar δ X_base : ℝ}
    (hM_pos : 0 < M_loss) (hc2_pos : 0 < c₂) (hμ0 : 0 ≤ μVar) (_hμ2 : μVar ≤ 2)
    {v : ℝ} (_hv_nn : 0 ≤ v) (hv_M : v ≤ M_loss ^ 2) (hv_c2 : v ≤ c₂ * (4 * δ) ^ μVar)
    (hδ_pos : 0 < δ) {k : ℝ} (hk_ge1 : 1 ≤ k)
    (hlamJ_M : X_base ≤ M_loss) (hlamJ_pos : 0 < X_base) (hδ_ge : k * X_base ≤ δ) :
    let q : ℝ := min 1 μVar
    let C₀ : ℝ := max (8 * c₂ * 4 ^ μVar * M_loss ^ (μVar - q) + 22 * M_loss ^ (2 - q))
      (30 * M_loss ^ (2 - q))
    k * X_base ^ (2 - q) / C₀ ≤ δ ^ 2 / (8 * v + 22 * M_loss * δ) := by
  intro q C₀
  have hk_nn : 0 ≤ k := zero_le_one.trans hk_ge1
  have hq_nn : 0 ≤ q := le_min zero_le_one hμ0
  have hq_one : q ≤ 1 := min_le_left 1 μVar
  have hq_μ : q ≤ μVar := min_le_right 1 μVar
  have h2q_ge1 : 1 ≤ 2 - q := by linarith
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hden_pos : 0 < 8 * v + 22 * M_loss * δ := by positivity
  rcases le_total δ M_loss with hδ_le | hδ_gt
  · have hr_pos : 0 < δ / M_loss := div_pos hδ_pos hM_pos
    have hr_le : δ / M_loss ≤ 1 := (div_le_one hM_pos).mpr hδ_le
    have h4δ_eq : (4 * δ) ^ μVar = 4 ^ μVar * M_loss ^ μVar * (δ / M_loss) ^ μVar := by
      calc (4 * δ) ^ μVar = (4 * M_loss * (δ / M_loss)) ^ μVar := by
            congr 1; field_simp [hM_pos.ne']
        _ = (4 * M_loss) ^ μVar * (δ / M_loss) ^ μVar :=
            mul_rpow (by positivity) hr_pos.le
        _ = 4 ^ μVar * M_loss ^ μVar * (δ / M_loss) ^ μVar := by
            rw [mul_rpow (by norm_num) hM_pos.le]
    have hr_pow_μ : (δ / M_loss) ^ μVar ≤ (δ / M_loss) ^ q :=
      rpow_le_rpow_of_exponent_ge hr_pos hr_le hq_μ
    have hr_pow_1 : (δ / M_loss) ^ (1 : ℝ) ≤ (δ / M_loss) ^ q :=
      rpow_le_rpow_of_exponent_ge hr_pos hr_le hq_one
    have hv_bound : v ≤ c₂ * 4 ^ μVar * M_loss ^ μVar * (δ / M_loss) ^ q := by
      refine hv_c2.trans ?_
      rw [h4δ_eq, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hr_pow_μ (by positivity)
    have hMδ_bound : M_loss * δ = M_loss ^ (2 : ℝ) * (δ / M_loss) ^ (1 : ℝ) := by
      rw [rpow_one, rpow_two]; field_simp [hM_pos.ne']
    have hden_le : 8 * v + 22 * M_loss * δ ≤
        (8 * c₂ * 4 ^ μVar * M_loss ^ μVar + 22 * M_loss ^ (2 : ℝ)) * (δ / M_loss) ^ q := by
      have h22 : 22 * (M_loss * δ) ≤ 22 * (M_loss ^ (2 : ℝ) * (δ / M_loss) ^ q) :=
        mul_le_mul_of_nonneg_left (hMδ_bound ▸ mul_le_mul_of_nonneg_left hr_pow_1 (by positivity))
          (by norm_num)
      linarith
    have hM_mul : M_loss ^ μVar = M_loss ^ q * M_loss ^ (μVar - q) := by
      rw [← rpow_add hM_pos, add_sub_cancel]
    have hM2_mul : M_loss ^ (2 : ℝ) = M_loss ^ q * M_loss ^ (2 - q) := by
      rw [← rpow_add hM_pos, add_sub_cancel]
    have hcoeff_eq : 8 * c₂ * 4 ^ μVar * M_loss ^ μVar + 22 * M_loss ^ (2 : ℝ) =
        M_loss ^ q * (8 * c₂ * 4 ^ μVar * M_loss ^ (μVar - q) + 22 * M_loss ^ (2 - q)) := by
      rw [hM_mul, hM2_mul]; ring
    have hcoeff_le : 8 * c₂ * 4 ^ μVar * M_loss ^ μVar + 22 * M_loss ^ (2 : ℝ) ≤
        M_loss ^ q * C₀ := by
      rw [hcoeff_eq]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have hδ_pow_eq : δ ^ 2 / (δ / M_loss) ^ q = M_loss ^ q * δ ^ (2 - q) := by
      rw [div_rpow hδ_pos.le hM_pos.le]
      have h1 : δ ^ (2 - q + q) = δ ^ (2 - q) * δ ^ q := rpow_add hδ_pos _ _
      rw [show 2 - q + q = 2 by ring, rpow_two] at h1
      rw [h1]
      field_simp [(rpow_pos_of_pos hδ_pos q).ne', (rpow_pos_of_pos hM_pos q).ne']
    have hstep1 : δ ^ (2 - q) / C₀ ≤ δ ^ 2 / (8 * v + 22 * M_loss * δ) := by
      rw [div_le_div_iff₀ hC₀_pos hden_pos]
      have hdiv_ne : (δ / M_loss) ^ q ≠ 0 := by positivity
      calc δ ^ (2 - q) * (8 * v + 22 * M_loss * δ)
          ≤ δ ^ (2 - q) * ((M_loss ^ q * C₀) * (δ / M_loss) ^ q) := by
            gcongr
            exact hden_le.trans (mul_le_mul_of_nonneg_right hcoeff_le (by positivity))
        _ = C₀ * (M_loss ^ q * δ ^ (2 - q) * (δ / M_loss) ^ q) := by ring
        _ = C₀ * δ ^ 2 := by rw [← hδ_pow_eq, div_mul_cancel₀ _ hdiv_ne]
        _ = δ ^ 2 * C₀ := by ring
    have hk_pow : k * X_base ^ (2 - q) ≤ δ ^ (2 - q) := by
      have hk_le : k ≤ k ^ (2 - q) := by
        have : k ^ (1 : ℝ) ≤ k ^ (2 - q) := rpow_le_rpow_of_exponent_le hk_ge1 h2q_ge1
        simpa using this
      calc k * X_base ^ (2 - q) ≤ k ^ (2 - q) * X_base ^ (2 - q) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = (k * X_base) ^ (2 - q) := (mul_rpow hk_nn hlamJ_pos.le).symm
        _ ≤ δ ^ (2 - q) := rpow_le_rpow (by positivity) hδ_ge (by linarith)
    exact (div_le_div_of_nonneg_right hk_pow hC₀_pos.le).trans hstep1
  · have hden_le : 8 * v + 22 * M_loss * δ ≤ 30 * M_loss * δ := by
      have hv_Mδ : v ≤ M_loss * δ := hv_M.trans (by nlinarith)
      linarith
    have hstep1 : δ / (30 * M_loss) ≤ δ ^ 2 / (8 * v + 22 * M_loss * δ) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith
    have hM_ratio : X_base ^ (2 - q) / M_loss ^ (2 - q) ≤ X_base / M_loss := by
      rw [← div_rpow hlamJ_pos.le hM_pos.le]
      have hle1 : X_base / M_loss ≤ 1 := (div_le_one hM_pos).mpr hlamJ_M
      simpa using rpow_le_rpow_of_exponent_ge (div_pos hlamJ_pos hM_pos) hle1 h2q_ge1
    have hk_bound : k * X_base ^ (2 - q) / C₀ ≤ δ / (30 * M_loss) := by
      have hC₀_ge : 30 * M_loss ^ (2 - q) ≤ C₀ := le_max_right _ _
      calc k * X_base ^ (2 - q) / C₀
          ≤ k * X_base ^ (2 - q) / (30 * M_loss ^ (2 - q)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hC₀_ge
        _ = (k / 30) * (X_base ^ (2 - q) / M_loss ^ (2 - q)) := by ring
        _ ≤ (k / 30) * (X_base / M_loss) :=
            mul_le_mul_of_nonneg_left hM_ratio (by positivity)
        _ = (k * X_base) / (30 * M_loss) := by ring
        _ ≤ δ / (30 * M_loss) := div_le_div_of_nonneg_right hδ_ge (by positivity)
    exact hk_bound.trans hstep1

private lemma nat_dyadic_shell {x : ℝ} (hx : 1 ≤ x) :
    ∃ u : ℕ, 1 ≤ u ∧ (2 : ℝ) ^ (u - 1) ≤ x ∧ x ≤ (2 : ℝ) ^ u := by
  let k : ℕ := Nat.floor x
  have hk_pos : 0 < k := Nat.floor_pos.mpr hx
  let u : ℕ := Nat.log 2 k + 1
  refine ⟨u, by omega, ?_, ?_⟩
  · have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk_pos.ne'
    have h1R : (2 : ℝ) ^ (u - 1) ≤ (k : ℝ) := by
      have : u - 1 = Nat.log 2 k := by omega
      rw [this]
      exact_mod_cast h1
    exact h1R.trans (Nat.floor_le (by linarith))
  · have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have h2' : (k : ℝ) + 1 ≤ (2 : ℝ) ^ u := by
      have hk_le : k + 1 ≤ 2 ^ u := h2
      exact_mod_cast hk_le
    exact (Nat.lt_floor_add_one x).le.trans h2'

private lemma nat_le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega

private lemma marginalMeanExpectation_euclidExcessContrast_sq_le {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} (hn : 0 < n) (hm : 0 < m)
    {V : ℝ → ℝ} (hV_nn : ∀ u, 0 ≤ V u) {B : ℝ} (hB : 0 ≤ B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (y : EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K))) :
    marginalMeanExpectation (pairSampleMeasure μ)
      (fun s ↦ euclidExcessContrast (K := K) V B w X θBar y s ^ 2) ≤
      (B * weightSum w) ^ 2 := by
  let P := pairSampleMeasure μ
  let M_loss : ℝ := B * weightSum w
  let N : ℝ := ((n * m : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
  have hN_card : (Fintype.card (Fin n × Fin m) : ℝ) = N := by simp [N]
  rw [marginalMeanExpectation_def]
  calc (Fintype.card (Fin n × Fin m) : ℝ)⁻¹ *
        ∑ k : Fin n × Fin m,
          ∫ s, euclidExcessContrast (K := K) V B w X θBar y s ^ 2 ∂P k
      ≤ (Fintype.card (Fin n × Fin m) : ℝ)⁻¹ *
        ∑ _k : Fin n × Fin m, M_loss ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
        calc ∫ s, euclidExcessContrast (K := K) V B w X θBar y s ^ 2 ∂P k
            ≤ ∫ _s : PairSample n m T, M_loss ^ 2 ∂P k :=
              integral_mono Integrable.of_finite (integrable_const _) fun s ↦ by
                rw [← sq_abs, euclidExcessContrast_def]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (abs_excessContrast_le hB hV_nn hw X θBar _ s) 2
          _ = M_loss ^ 2 := by simp
    _ = M_loss ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN_card, ← mul_assoc,
          inv_mul_cancel₀ hN_pos.ne', one_mul]

private lemma theorem1_zero_shell_prob_bound {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : Kbar ≤ K)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar} (hθBar : θBar.IsNonneg)
    {μVar c₂ : ℝ} (hBvar : AssumptionBVariance (K := K) V B w μ X θBar μVar c₂)
    {lam JBar epsSq : ℝ} (hlam : 0 < lam) (hJBar_ge : max (paramSqNorm θBar) 1 ≤ JBar)
    (heps : 0 < epsSq) (hlamJ_eps : lam * JBar ≤ epsSq / 4)
    (heps_rate : SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w μVar c₂ lam JBar
      epsSq)
    (hlamJ_M : lam * JBar ≤ B * weightSum w)
    (u' : ℕ) :
    let M_loss : ℝ := B * weightSum w
    let q : ℝ := min 1 μVar
    let C₀ : ℝ := max (8 * c₂ * 4 ^ μVar * M_loss ^ (μVar - q) + 22 * M_loss ^ (2 - q))
      (30 * M_loss ^ (2 - q))
    let X_exp : ℝ := (1 / C₀) * ((n * m : ℕ) : ℝ) * (lam * JBar) ^ (2 - q)
    (Measure.pi (pairSampleMeasure μ)).real
      {x : (Fin n × Fin m) → PairSample n m T |
        shellZeroThreshold epsSq (u' + 1) ≤
          nonIIDSupExcess (euclidExcessContrast (K := K) V B w X θBar ''
            excessShellZero (K := K) V B w μ X θBar epsSq JBar (u' + 1))
            (pairSampleMeasure μ) x} ≤
      Real.exp (-X_exp) * (Real.exp (-X_exp)) ^ u' := by
  intro M_loss q C₀ X_exp
  obtain ⟨hμ0, hμ2, hc2_pos, hB_bound⟩ := assumptionBVariance_iff.mp hBvar
  have hM_pos : 0 < M_loss := mul_pos hB hw_pos
  have hJBar_pos : 0 < JBar := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans hJBar_ge)
  let P := pairSampleMeasure μ
  let N : ℝ := ((n * m : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
  have hN_card : (Fintype.card (Fin n × Fin m) : ℝ) = N := by simp [N]
  let δ := shellZeroThreshold epsSq (u' + 1)
  let Θ := excessShellZero (K := K) V B w μ X θBar epsSq JBar (u' + 1)
  let ℱ := euclidExcessContrast (K := K) V B w X θBar '' Θ
  have hδ_pos : 0 < δ := shellZeroThreshold_pos heps (u' + 1)
  by_cases hne : ℱ.Nonempty
  · have hsep : HasCountablePointwiseDense ℱ :=
      hasCountablePointwiseDense_image_of_continuous Θ _
        (continuous_euclidExcessContrast hLip.continuous B w X θBar)
    have hmeas : ∀ f ∈ ℱ, Measurable f := fun _ _ ↦ measurable_of_countable _
    have hbdd : ∀ f ∈ ℱ, ∀ s : PairSample n m T, |f s| ≤ M_loss := by
      rintro _ ⟨y, _, rfl⟩ s
      rw [euclidExcessContrast_def]
      exact abs_excessContrast_le hB.le hV_nn hw X θBar _ s
    let v_var : ℝ := min (M_loss ^ 2) (c₂ * (4 * δ) ^ μVar)
    have hv_nn : 0 ≤ v_var := le_min (sq_nonneg _) (mul_nonneg hc2_pos.le (by positivity))
    have hv_var : ∀ f ∈ ℱ, marginalMeanExpectation P (fun s ↦ f s ^ 2) ≤ v_var := by
      rintro _ ⟨y, hy, rfl⟩
      refine le_min
        (marginalMeanExpectation_euclidExcessContrast_sq_le hn hm hV_nn hB.le hw μ X θBar y) ?_
      rw [euclidExcessContrast_def, marginalMeanExpectation_excessContrast_sq]
      dsimp only [Θ] at hy
      rw [excessShellZero_def] at hy
      obtain ⟨θ', hθ', hy'⟩ := hy
      have hsym' : (paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y = θ' := by
        rw [← hy', Equiv.symm_apply_apply]
      rw [hsym']
      rw [excessShellZeroParamSet_def] at hθ'
      have hu4 : (2 : ℝ) ^ (u' + 1) * epsSq = 4 * δ := by
        simp only [δ]
        rw [shellZeroThreshold_def]
        have hpow : (2 : ℝ) ^ ((u' + 1 : ℕ) : ℤ) =
            (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (((u' + 1 : ℕ) : ℤ) - 2) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        rw [← zpow_natCast (2 : ℝ) (u' + 1), hpow]
        norm_num; ring
      have hcost_le := hθ'.2.2.1
      exact hB_bound (4 * δ) (by linarith) θ' hθ'.1 (by linarith)
    have : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
    have hrad := lemma_entropy_zero_shell_sharp hn hm hK hLip hV_nn hB hw hw_pos μ hX
      hθBar hBvar hlam hJBar_ge heps heps_rate (by omega : 1 ≤ u' + 1)
    have hbousq := measureReal_nonIIDSupExcess_ge_le_of_four_mul_rademacher_le P hne hsep
      hmeas hM_pos.le hv_nn hbdd hv_var hδ_pos hrad
    rw [hN_card] at hbousq
    have hk_ge : ((u' + 1 : ℕ) : ℝ) * (lam * JBar) ≤ δ := by
      cases u' with
      | zero =>
        simp only [δ, zero_add, shellZeroThreshold_one, Nat.cast_one, one_mul]
        linarith
      | succ u'' =>
        have hpow : ((u'' + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (u'' + 2) := by
          exact_mod_cast nat_le_two_pow (u'' + 2)
        have h4 : (2 : ℝ) ^ (u'' + 2) * (lam * JBar) ≤ (2 : ℝ) ^ u'' * epsSq := by
          rw [show u'' + 2 = u'' + 1 + 1 from rfl, pow_succ, pow_succ]
          calc (2 : ℝ) ^ u'' * 2 * 2 * (lam * JBar)
              = (2 : ℝ) ^ u'' * (4 * (lam * JBar)) := by ring
            _ ≤ (2 : ℝ) ^ u'' * epsSq :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc ((u'' + 1 + 1 : ℕ) : ℝ) * (lam * JBar)
            ≤ (2 : ℝ) ^ (u'' + 2) * (lam * JBar) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ ≤ (2 : ℝ) ^ u'' * epsSq := h4
          _ = δ := by
              simp only [δ]
              have hu_sub : u'' + 1 + 1 - 2 = u'' := by omega
              rw [shellZeroThreshold_eq_of_two_le (by omega), hu_sub]
    have hexp_bound := shell_exponent_bound hM_pos hc2_pos hμ0 hμ2 hv_nn
      (min_le_left _ _) (min_le_right _ _) hδ_pos
      (by exact_mod_cast Nat.succ_pos u') hlamJ_M
      (mul_pos hlam hJBar_pos) hk_ge
    dsimp only at hexp_bound
    have hmul_N : ((u' + 1 : ℕ) : ℝ) * X_exp ≤ N * δ ^ 2 / (8 * v_var + 22 * M_loss * δ) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_bound hN_pos.le
      calc ((u' + 1 : ℕ) : ℝ) * X_exp =
        N * (((u' + 1 : ℕ) : ℝ) * (lam * JBar) ^ (2 - q) / C₀) := by
            dsimp only [X_exp]; ring
        _ ≤ N * (δ ^ 2 / (8 * v_var + 22 * M_loss * δ)) := h1
        _ = N * δ ^ 2 / (8 * v_var + 22 * M_loss * δ) := by ring
    refine hbousq.trans ((Real.exp_le_exp.mpr (neg_le_neg hmul_N)).trans_eq ?_)
    rw [Nat.cast_succ, add_mul, one_mul, neg_add, Real.exp_add, ← Real.exp_nat_mul,
      mul_neg, mul_comm]
  · have hℱ_empty : ℱ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hempty_ev : {x : (Fin n × Fin m) → PairSample n m T |
        δ ≤ nonIIDSupExcess ℱ P x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        hℱ_empty, nonIIDSupExcess_empty]
      exact hδ_pos
    change (Measure.pi P).real {x : (Fin n × Fin m) → PairSample n m T |
        δ ≤ nonIIDSupExcess ℱ P x} ≤ _
    rw [hempty_ev, measureReal_empty]
    positivity

private lemma theorem1_pos_shell_prob_bound {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : Kbar ≤ K)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar} (hθBar : θBar.IsNonneg)
    {μVar c₂ : ℝ} (hBvar : AssumptionBVariance (K := K) V B w μ X θBar μVar c₂)
    {lam JBar epsSq : ℝ} (hlam : 0 < lam) (hJBar_ge : max (paramSqNorm θBar) 1 ≤ JBar)
    (heps : 0 < epsSq) (hlamJ_eps : lam * JBar ≤ epsSq / 4)
    (heps_rate : SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w μVar c₂ lam JBar
      epsSq)
    (hlamJ_M : lam * JBar ≤ B * weightSum w)
    (u' v' : ℕ) :
    let M_loss : ℝ := B * weightSum w
    let q : ℝ := min 1 μVar
    let C₀ : ℝ := max (8 * c₂ * 4 ^ μVar * M_loss ^ (μVar - q) + 22 * M_loss ^ (2 - q))
      (30 * M_loss ^ (2 - q))
    let X_exp : ℝ := (1 / C₀) * ((n * m : ℕ) : ℝ) * (lam * JBar) ^ (2 - q)
    (Measure.pi (pairSampleMeasure μ)).real
      {x : (Fin n × Fin m) → PairSample n m T |
        shellThreshold epsSq lam JBar (u' + 1) (v' + 1) ≤
          nonIIDSupExcess (euclidExcessContrast (K := K) V B w X θBar ''
            excessShell (K := K) V B w μ X θBar epsSq JBar (u' + 1) (v' + 1))
            (pairSampleMeasure μ) x} ≤
      (Real.exp (-X_exp) * (Real.exp (-X_exp)) ^ u') * (Real.exp (-X_exp)) ^ v' := by
  intro M_loss q C₀ X_exp
  obtain ⟨hμ0, hμ2, hc2_pos, hB_bound⟩ := assumptionBVariance_iff.mp hBvar
  have hM_pos : 0 < M_loss := mul_pos hB hw_pos
  have hJBar_pos : 0 < JBar := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans hJBar_ge)
  let P := pairSampleMeasure μ
  let N : ℝ := ((n * m : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
  have hN_card : (Fintype.card (Fin n × Fin m) : ℝ) = N := by simp [N]
  let δ := shellThreshold epsSq lam JBar (u' + 1) (v' + 1)
  let Θ := excessShell (K := K) V B w μ X θBar epsSq JBar (u' + 1) (v' + 1)
  let ℱ := euclidExcessContrast (K := K) V B w X θBar '' Θ
  have hδ_pos : 0 < δ := shellThreshold_pos heps hlam.le hJBar_pos.le (u' + 1) (v' + 1)
  by_cases hne : ℱ.Nonempty
  · have hsep : HasCountablePointwiseDense ℱ :=
      hasCountablePointwiseDense_image_of_continuous Θ _
        (continuous_euclidExcessContrast hLip.continuous B w X θBar)
    have hmeas : ∀ f ∈ ℱ, Measurable f := fun _ _ ↦ measurable_of_countable _
    have hbdd : ∀ f ∈ ℱ, ∀ s : PairSample n m T, |f s| ≤ M_loss := by
      rintro _ ⟨y, _, rfl⟩ s
      rw [euclidExcessContrast_def]
      exact abs_excessContrast_le hB.le hV_nn hw X θBar _ s
    let v_var : ℝ := min (M_loss ^ 2) (c₂ * (4 * δ) ^ μVar)
    have hv_nn : 0 ≤ v_var := le_min (sq_nonneg _) (mul_nonneg hc2_pos.le (by positivity))
    have hv_var : ∀ f ∈ ℱ, marginalMeanExpectation P (fun s ↦ f s ^ 2) ≤ v_var := by
      rintro _ ⟨y, hy, rfl⟩
      refine le_min
        (marginalMeanExpectation_euclidExcessContrast_sq_le hn hm hV_nn hB.le hw μ X θBar y) ?_
      rw [euclidExcessContrast_def, marginalMeanExpectation_excessContrast_sq]
      dsimp only [Θ] at hy
      rw [excessShell_def] at hy
      obtain ⟨θ', hθ', hy'⟩ := hy
      have hsym' : (paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y = θ' := by
        rw [← hy', Equiv.symm_apply_apply]
      rw [hsym']
      rw [excessShellParamSet_def] at hθ'
      have hu_pow : (2 : ℝ) ^ (u' + 1) * epsSq = 2 * ((2 : ℝ) ^ u' * epsSq) := by
        rw [pow_succ]; ring
      have hv_nn_term : 0 ≤ lam * ((2 : ℝ) ^ v' - 1) * JBar :=
        mul_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))
          hJBar_pos.le
      have hle4 : (2 : ℝ) ^ (u' + 1) * epsSq ≤ 4 * δ := by
        dsimp only [δ]
        rw [shellThreshold_def]
        have hu1 : u' + 1 - 1 = u' := by omega
        have hv1 : v' + 1 - 1 = v' := by omega
        have hu_nn : 0 ≤ (2 : ℝ) ^ u' * epsSq := by positivity
        rw [hu1, hv1]
        linarith [hu_pow, hv_nn_term, hu_nn]
      exact hB_bound (4 * δ) (by linarith) θ' hθ'.1 (hθ'.2.2.1.trans hle4)
    have : Nonempty (Fin n × Fin m) := ⟨(⟨0, hn⟩, ⟨0, hm⟩)⟩
    have hrad := lemma_entropy_shell_sharp hn hm hK hLip hV_nn hB hw hw_pos μ hX
      hθBar hBvar hlam hJBar_ge heps heps_rate (by omega : 1 ≤ u' + 1) (by omega : 1 ≤ v' + 1)
    have hbousq := measureReal_nonIIDSupExcess_ge_le_of_four_mul_rademacher_le P hne hsep
      hmeas hM_pos.le hv_nn hbdd hv_var hδ_pos hrad
    rw [hN_card] at hbousq
    have hk_ge : ((u' + 1 + v' : ℕ) : ℝ) * (lam * JBar) ≤ δ := by
      have hu_pow : ((u' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ u' * 4 := by
        have h2uR : ((u' + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (u' + 1) := by
          exact_mod_cast nat_le_two_pow (u' + 1)
        rw [pow_succ] at h2uR
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ u' by positivity]
      have hv_pow : (v' : ℝ) ≤ (2 : ℝ) ^ v' - 1 := by
        have hv_ind : ∀ k : ℕ, k ≤ 2 ^ k - 1 := fun k ↦ by
          induction k with
          | zero => norm_num
          | succ k ih =>
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
            rw [pow_succ]; omega
        have hleR : (v' : ℝ) ≤ ((2 ^ v' - 1 : ℕ) : ℝ) := by exact_mod_cast hv_ind v'
        rw [Nat.cast_sub (Nat.one_le_pow v' 2 (by norm_num))] at hleR
        simpa using hleR
      have hcast : ((u' + 1 + v' : ℕ) : ℝ) = ((u' + 1 : ℕ) : ℝ) + (v' : ℝ) := by
        push_cast; ring
      rw [hcast, add_mul]
      dsimp only [δ]
      rw [shellThreshold_def]
      have h1 : ((u' + 1 : ℕ) : ℝ) * (lam * JBar) ≤ (2 : ℝ) ^ u' * epsSq := by
        calc ((u' + 1 : ℕ) : ℝ) * (lam * JBar) ≤ ((2 : ℝ) ^ u' * 4) * (lam * JBar) :=
              mul_le_mul_of_nonneg_right hu_pow (by positivity)
          _ = (2 : ℝ) ^ u' * (4 * (lam * JBar)) := by ring
          _ ≤ (2 : ℝ) ^ u' * epsSq := by gcongr; linarith
      have h2 : (v' : ℝ) * (lam * JBar) ≤ lam * ((2 : ℝ) ^ v' - 1) * JBar := by
        calc (v' : ℝ) * (lam * JBar) ≤ ((2 : ℝ) ^ v' - 1) * (lam * JBar) :=
              mul_le_mul_of_nonneg_right hv_pow (by positivity)
          _ = lam * ((2 : ℝ) ^ v' - 1) * JBar := by ring
      have hu_sub : u' + 1 - 1 = u' := by omega
      have hv_sub : v' + 1 - 1 = v' := by omega
      rw [hu_sub, hv_sub]
      linarith
    have hexp_bound := shell_exponent_bound hM_pos hc2_pos hμ0 hμ2 hv_nn
      (min_le_left _ _) (min_le_right _ _) hδ_pos
      (by exact_mod_cast (by omega : 1 ≤ u' + 1 + v')) hlamJ_M
      (mul_pos hlam hJBar_pos) hk_ge
    dsimp only at hexp_bound
    have hmul_N : ((u' + 1 + v' : ℕ) : ℝ) * X_exp ≤
        N * δ ^ 2 / (8 * v_var + 22 * M_loss * δ) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_bound hN_pos.le
      calc ((u' + 1 + v' : ℕ) : ℝ) * X_exp =
            N * (((u' + 1 + v' : ℕ) : ℝ) * (lam * JBar) ^ (2 - q) / C₀) := by
            dsimp only [X_exp]; ring
        _ ≤ N * (δ ^ 2 / (8 * v_var + 22 * M_loss * δ)) := h1
        _ = N * δ ^ 2 / (8 * v_var + 22 * M_loss * δ) := by ring
    refine hbousq.trans ((Real.exp_le_exp.mpr (neg_le_neg hmul_N)).trans_eq ?_)
    have hcast : ((u' + 1 + v' : ℕ) : ℝ) = (1 : ℝ) + (u' : ℝ) + (v' : ℝ) := by
      push_cast; ring
    rw [hcast, add_mul, add_mul, one_mul, neg_add, neg_add, Real.exp_add, Real.exp_add,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_neg, mul_neg]
  · have hℱ_empty : ℱ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hempty_ev : {x : (Fin n × Fin m) → PairSample n m T |
        δ ≤ nonIIDSupExcess ℱ P x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        hℱ_empty, nonIIDSupExcess_empty]
      exact hδ_pos
    change (Measure.pi P).real {x : (Fin n × Fin m) → PairSample n m T |
        δ ≤ nonIIDSupExcess ℱ P x} ≤ _
    rw [hempty_ev, measureReal_empty]
    positivity

private lemma theorem1_surrogate_tail {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : Kbar ≤ K)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar} (hθBar : θBar.IsNonneg)
    (hB_bar : ∀ i j, ∀ p ∈ stagePairs T, ∀ y : ℝ, (y = 1 ∨ y = -1) →
      V (y * latentPairScore θBar (X i j) p.1 p.2) ≤ B)
    {μVar c₂ : ℝ} (hBvar : AssumptionBVariance (K := K) V B w μ X θBar μVar c₂)
    {lam JBar epsSq : ℝ} (hlam : 0 < lam) (hJBar_ge : max (paramSqNorm θBar) 1 ≤ JBar)
    (heps : 0 < epsSq) (hlamJ_eps : lam * JBar ≤ epsSq / 4)
    (heps_rate : SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w μVar c₂ lam JBar
      epsSq)
    (θHat : (Fin n → Fin m → PairObservation T) → LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (hθHat_nn : ∀ Z, (θHat Z).IsNonneg)
    (hθHat_min : ∀ Z (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K), θ.IsNonneg →
      empiricalRegLoss V w lam lam lam X Z (θHat Z) ≤
        empiricalRegLoss V w lam lam lam X Z θ) :
    let M_loss : ℝ := B * weightSum w
    let q : ℝ := min 1 μVar
    let C₀ : ℝ := max (8 * c₂ * 4 ^ μVar * M_loss ^ (μVar - q) + 22 * M_loss ^ (2 - q))
      (30 * M_loss ^ (2 - q))
    (Measure.pi (pairSampleMeasure μ)).real
      {x : (Fin n × Fin m) → PairSample n m T |
        epsSq ≤
          truncPopulationSurrogateCost V B w μ
              (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar)} ≤
      6 * Real.exp (-(1 / C₀) * ((n * m : ℕ) : ℝ) * (lam * JBar) ^ (2 - q)) := by
  intro M_loss q C₀
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨hμ0, hμ2, hc2_pos, hB_bound⟩ := assumptionBVariance_iff.mp hBvar
  have hM_pos : 0 < M_loss := mul_pos hB hw_pos
  have hJBar_pos : 0 < JBar := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans hJBar_ge)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let P := pairSampleMeasure μ
  let N : ℝ := ((n * m : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
  have hN_card : (Fintype.card (Fin n × Fin m) : ℝ) = N := by simp [N]
  let c₄ : ℝ := 1 / C₀
  let X_exp : ℝ := c₄ * N * (lam * JBar) ^ (2 - q)
  have hX_pos : 0 < X_exp := by positivity
  let Bad := {x : (Fin n × Fin m) → PairSample n m T |
    epsSq ≤
      truncPopulationSurrogateCost V B w μ
          (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar)}
  have htrunc_bounds : ∀ (K' : ℕ) (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K'),
      0 ≤ truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) ∧
      truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) ≤ M_loss := fun K' θ ↦ by
    simp only [truncPopulationSurrogateCost_def, populationSurrogateCost_def,
      ← truncObsSurrogateLoss_def]
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ integral_nonneg fun z ↦
          truncObsSurrogateLoss_nonneg hB.le hV_nn hw _ z)
    · have hsum : ∑ i : Fin n, ∑ j : Fin m,
          ∫ z, truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) z ∂(μ i j) ≤
          (n * m : ℕ) * M_loss := by
        calc ∑ i : Fin n, ∑ j : Fin m,
              ∫ z, truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) z ∂(μ i j)
            ≤ ∑ _i : Fin n, ∑ _j : Fin m, M_loss := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              calc ∫ z, truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) z ∂(μ i j)
                  ≤ ∫ _z : PairObservation T, M_loss ∂(μ i j) :=
                    integral_mono Integrable.of_finite (integrable_const _) fun z ↦
                      truncObsSurrogateLoss_le_bound hB.le hV_nn hw _ z
                _ = M_loss := by simp
          _ = (n * m : ℕ) * M_loss := by
              simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      calc ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            ∫ z, truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) z ∂(μ i j)
          ≤ N⁻¹ * (N * M_loss) := by gcongr
        _ = M_loss := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  rcases lt_or_ge M_loss epsSq with hM_lt | heps_M
  · have hempty : Bad = ∅ := by
      ext x
      simp only [Bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h1 := (htrunc_bounds K (θHat (fun i j ↦ (x (i, j)).2))).2
      have h2 := (htrunc_bounds Kbar θBar).1
      linarith
    change (Measure.pi P).real Bad ≤ _
    rw [hempty, measureReal_empty]
    positivity
  · have hlamJ_M : lam * JBar ≤ M_loss := by linarith
    rcases le_total (Real.exp (-X_exp)) (1 / 2) with h_small | h_large
    · let GoodSample : Set ((Fin n × Fin m) → PairSample n m T) :=
        {x | ∀ k : Fin n × Fin m, (x k).1 = k}
      have hGood_compl : (Measure.pi P).real GoodSampleᶜ = 0 := by
        have hsub : GoodSampleᶜ ⊆ ⋃ k : Fin n × Fin m, {x | (x k).1 ≠ k} := by
          intro x hx
          simp only [GoodSample, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
          exact Set.mem_iUnion.mpr hx
        have hzero : ∀ k : Fin n × Fin m, (Measure.pi P) {x | (x k).1 ≠ k} = 0 := fun k ↦ by
          have hcoord : {x : (Fin n × Fin m) → PairSample n m T | (x k).1 ≠ k} =
              Set.univ.pi (fun i ↦ if i =
                k then {s : PairSample n m T | s.1 ≠ k} else Set.univ) := by
            ext x
            simp
          rw [hcoord, Measure.pi_pi]
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          simp only [↓reduceIte, P]
          rw [pairSampleMeasure_def]
          have hm_pair : Measurable (fun z : PairObservation T ↦ (k, z)) :=
            measurable_const.prodMk measurable_id
          have hs_eq : {s : PairSample n m T | s.1 ≠ k} =
              Prod.fst ⁻¹' ({k}ᶜ : Set (Fin n × Fin m)) := rfl
          rw [hs_eq, Measure.map_apply hm_pair ((measurableSet_singleton k).compl.preimage
            measurable_fst)]
          have hpre : (fun z : PairObservation T ↦ (k, z)) ⁻¹'
              (Prod.fst ⁻¹' ({k}ᶜ : Set (Fin n × Fin m))) = ∅ := by
            ext z; simp
          rw [hpre, measure_empty]
        have hpi_zero : (Measure.pi P) GoodSampleᶜ = 0 :=
          measure_mono_null hsub (measure_iUnion_null hzero)
        simp [measureReal_def, hpi_zero]
      let E_zero : ℕ → Set ((Fin n × Fin m) → PairSample n m T) := fun u' ↦
        {x | shellZeroThreshold epsSq (u' + 1) ≤
          nonIIDSupExcess (euclidExcessContrast (K := K) V B w X θBar ''
            excessShellZero (K := K) V B w μ X θBar epsSq JBar (u' + 1)) P x}
      let E_pos : ℕ × ℕ → Set ((Fin n × Fin m) → PairSample n m T) := fun uv' ↦
        {x | shellThreshold epsSq lam JBar (uv'.1 + 1) (uv'.2 + 1) ≤
          nonIIDSupExcess (euclidExcessContrast (K := K) V B w X θBar ''
            excessShell (K := K) V B w μ X θBar epsSq JBar (uv'.1 + 1) (uv'.2 + 1)) P x}
      have hBad_cover :
          Bad ∩ GoodSample ⊆ (⋃ u' : ℕ, E_zero u') ∪ (⋃ uv' : ℕ × ℕ, E_pos uv') := by
        intro x ⟨hx_bad, hx_good⟩
        let Zx : Fin n → Fin m → PairObservation T := fun i j ↦ (x (i, j)).2
        let θ := θHat Zx
        have hθ_nn : θ.IsNonneg := hθHat_nn Zx
        have hΔ_ge : epsSq ≤ truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) := hx_bad
        have hratio_ge : 1 ≤ (truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar)) / epsSq :=
          (one_le_div heps).mpr hΔ_ge
        obtain ⟨u, hu1, hu_lo, hu_hi⟩ := nat_dyadic_shell hratio_ge
        obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
        have hu_lo' : (2 : ℝ) ^ u' * epsSq ≤
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
              truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) := by
          simpa using (le_div_iff₀ heps).mp hu_lo
        have hu_hi' : truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ≤
            (2 : ℝ) ^ (u' + 1) * epsSq :=
          (div_le_iff₀ heps).mp hu_hi
        have hemp_min : empiricalRegLoss V w lam lam lam X Zx θ ≤
            empiricalRegLoss V w lam lam lam X Zx (embedRank K θBar) :=
          hθHat_min Zx (embedRank K θBar) (embedRank_isNonneg K hθBar)
        rw [empiricalRegLoss_eq_sum_obsSurrogateLoss, empiricalRegLoss_eq_sum_obsSurrogateLoss,
          regPenalty_same, regPenalty_same, paramSqNorm_embedRank hK] at hemp_min
        have htrunc_hat :
            ∑ i : Fin n, ∑ j : Fin m,
              truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) (Zx i j) ≤
            ∑ i : Fin n, ∑ j : Fin m,
              obsSurrogateLoss V w (latentPairScore θ (X i j)) (Zx i j) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hsc : latentScoreFamily X θ i j = latentPairScore θ (X i j) := by
            ext t' t; exact latentScoreFamily_apply X θ i j t' t
          rw [hsc]
          exact truncObsSurrogateLoss_le_obsSurrogateLoss hw _ _
        have htrunc_bar :
            ∑ i : Fin n, ∑ j : Fin m,
              obsSurrogateLoss V w (latentPairScore (embedRank K θBar) (X i j)) (Zx i j) =
            ∑ i : Fin n, ∑ j : Fin m,
              truncObsSurrogateLoss V B w (latentScoreFamily X θBar i j) (Zx i j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hsc1 : latentPairScore (embedRank K θBar) (X i j) =
              latentPairScore θBar (X i j) := by
            ext t' t; exact latentPairScore_embedRank hK θBar (X i j) t' t
          have hsc2 : latentScoreFamily X θBar i j = latentPairScore θBar (X i j) := by
            ext t' t; exact latentScoreFamily_apply X θBar i j t' t
          rw [hsc1, hsc2]
          exact (truncObsSurrogateLoss_eq_of_le w _ (hB_bar i j) (Zx i j)).symm
        have hemp_trunc : ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) (Zx i j) +
              lam * paramSqNorm θ ≤
            ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              truncObsSurrogateLoss V B w (latentScoreFamily X θBar i j) (Zx i j) +
              lam * paramSqNorm θBar := by
          have h1 := mul_le_mul_of_nonneg_left htrunc_hat
            (by positivity : (0 : ℝ) ≤ ((n * m : ℕ) : ℝ)⁻¹)
          rw [htrunc_bar] at hemp_min
          linarith
        have hemp_exp_eq : empiricalExpectation x (excessContrast V B w X θBar θ) =
            ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              truncObsSurrogateLoss V B w (latentScoreFamily X θBar i j) (Zx i j) -
            ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
              truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) (Zx i j) := by
          rw [empiricalExpectation_def, Fintype.sum_prod_type, hN_card]
          have hsum_sub : (∑ i : Fin n, ∑ j : Fin m,
                excessContrast V B w X θBar θ (x (i, j))) =
              (∑ i : Fin n, ∑ j : Fin m,
                truncObsSurrogateLoss V B w (latentScoreFamily X θBar i j) (Zx i j)) -
              (∑ i : Fin n, ∑ j : Fin m,
                truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) (Zx i j)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hgood : (x (i, j)).1 = (i, j) := hx_good (i, j)
            simp only [excessContrast_def, hgood, Zx]
          rw [hsum_sub]; ring
        have hmargin_eq : marginalMeanExpectation P (excessContrast V B w X θBar θ) =
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) -
              truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) :=
          marginalMeanExpectation_excessContrast V B w μ X θBar θ
        have hpeel_le :
            (truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
                truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar)) +
              lam * (paramSqNorm θ - paramSqNorm θBar) ≤
            empiricalExpectation x (excessContrast V B w X θBar θ) -
              marginalMeanExpectation P (excessContrast V B w X θBar θ) := by
          linarith
        have hf_eq : excessContrast V B w X θBar θ =
            euclidExcessContrast (K := K) V B w X θBar
              (paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ) := by
          simp [euclidExcessContrast_def]
        have hbdd_eval : ∀ (Θ : Set (EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K)))),
            BddAbove ((fun f ↦ empiricalExpectation x f - marginalMeanExpectation P f) ''
              (euclidExcessContrast (K := K) V B w X θBar '' Θ)) := fun Θ ↦ by
          refine ⟨2 * M_loss, ?_⟩
          rintro _ ⟨_, ⟨y, _, rfl⟩, rfl⟩
          have h1 : |empiricalExpectation x (euclidExcessContrast V B w X θBar y)| ≤ M_loss := by
            rw [empiricalExpectation_def, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
            calc (Fintype.card (Fin n × Fin m) : ℝ)⁻¹ *
                  |∑ k : Fin n × Fin m, euclidExcessContrast V B w X θBar y (x k)|
                ≤ (Fintype.card (Fin n × Fin m) : ℝ)⁻¹ *
                  ∑ k : Fin n × Fin m, |euclidExcessContrast V B w X θBar y (x k)| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
              _ ≤ (Fintype.card (Fin n × Fin m) : ℝ)⁻¹ * ∑ _k : Fin n × Fin m, M_loss :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
                    rw [euclidExcessContrast_def]
                    exact abs_excessContrast_le hB.le hV_nn hw X θBar _ (x k)) (by positivity)
              _ = M_loss := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN_card, ← mul_assoc,
                    inv_mul_cancel₀ hN_pos.ne', one_mul]
          have h2 : |marginalMeanExpectation P (euclidExcessContrast V B w X θBar y)| ≤ M_loss := by
            rw [marginalMeanExpectation_def, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
            calc (Fintype.card (Fin n × Fin m) : ℝ)⁻¹ *
                  |∑ k : Fin n × Fin m, ∫ s, euclidExcessContrast V B w X θBar y s ∂P k|
                ≤ (Fintype.card (Fin n × Fin m) : ℝ)⁻¹ *
                  ∑ k : Fin n × Fin m, |∫ s, euclidExcessContrast V B w X θBar y s ∂P k| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
              _ ≤ (Fintype.card (Fin n × Fin m) : ℝ)⁻¹ * ∑ _k : Fin n × Fin m, M_loss := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
                  calc |∫ s, euclidExcessContrast V B w X θBar y s ∂P k|
                      ≤ ∫ s, |euclidExcessContrast V B w X θBar y s| ∂P k := by
                        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                          (fun s ↦ euclidExcessContrast V B w X θBar y s)
                    _ ≤ ∫ _s : PairSample n m T, M_loss ∂P k :=
                        integral_mono Integrable.of_finite (integrable_const _) fun s ↦ by
                          rw [euclidExcessContrast_def]
                          exact abs_excessContrast_le hB.le hV_nn hw X θBar _ s
                    _ = M_loss := by simp
              _ = M_loss := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN_card, ← mul_assoc,
                    inv_mul_cancel₀ hN_pos.ne', one_mul]
          linarith [abs_sub_le (empiricalExpectation x (euclidExcessContrast V B w X θBar y))
            0 (marginalMeanExpectation P (euclidExcessContrast V B w X θBar y)),
            abs_le.mp h1, abs_le.mp h2]
        rcases le_or_gt (paramSqNorm θ) JBar with hJ_le | hJ_gt
        · refine Or.inl (Set.mem_iUnion.mpr ⟨u', ?_⟩)
          simp only [E_zero, Set.mem_ofPred_eq]
          have hmem_shell : paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ ∈
              excessShellZero (K := K) V B w μ X θBar epsSq JBar (u' + 1) := by
            rw [excessShellZero_def]
            refine ⟨θ, ?_, rfl⟩
            rw [excessShellZeroParamSet_def]
            exact ⟨hθ_nn, by simpa using hu_lo', hu_hi', hJ_le⟩
          have hmem_F : excessContrast V B w X θBar θ ∈
              euclidExcessContrast (K := K) V B w X θBar ''
                excessShellZero (K := K) V B w μ X θBar epsSq JBar (u' + 1) :=
            ⟨_, hmem_shell, hf_eq.symm⟩
          have hδ_le : shellZeroThreshold epsSq (u' + 1) ≤
              (truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
                truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar)) +
                lam * (paramSqNorm θ - paramSqNorm θBar) := by
            have hbar_le : lam * paramSqNorm θBar ≤ epsSq / 4 := by
              have h1 : paramSqNorm θBar ≤ JBar := (le_max_left _ 1).trans hJBar_ge
              have h2 : lam * paramSqNorm θBar ≤ lam * JBar :=
                mul_le_mul_of_nonneg_left h1 hlam.le
              linarith
            have hθ_nn_norm : 0 ≤ paramSqNorm θ := paramSqNorm_nonneg θ
            have hlam_theta : 0 ≤ lam * paramSqNorm θ := mul_nonneg hlam.le hθ_nn_norm
            have hsub_ge : (2 : ℝ) ^ u' * epsSq - epsSq / 4 ≤
                (truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
                  truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar)) +
                  lam * (paramSqNorm θ - paramSqNorm θBar) := by
              linarith
            have hthresh_le : shellZeroThreshold epsSq (u' + 1) ≤
                (2 : ℝ) ^ u' * epsSq - epsSq / 4 := by
              cases u' with
              | zero => rw [zero_add, shellZeroThreshold_one]; norm_num; linarith
              | succ u'' =>
                rw [shellZeroThreshold_eq_of_two_le (by omega)]
                have hu_sub : u'' + 1 + 1 - 2 = u'' := by omega
                rw [hu_sub, pow_succ]
                have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ u'' := one_le_pow₀ (by norm_num)
                have h_quarter : epsSq / 4 ≤ (2 : ℝ) ^ u'' * epsSq := by
                  calc epsSq / 4 ≤ 1 * epsSq := by linarith
                    _ ≤ (2 : ℝ) ^ u'' * epsSq := mul_le_mul_of_nonneg_right h2_ge heps.le
                linarith
            exact hthresh_le.trans hsub_ge
          exact hδ_le.trans (hpeel_le.trans (le_nonIIDSupExcess (hbdd_eval _) hmem_F))
        · have hv_ratio : 1 ≤ paramSqNorm θ / JBar := (one_le_div hJBar_pos).mpr hJ_gt.le
          obtain ⟨v, hv1, hv_lo, hv_hi⟩ := nat_dyadic_shell hv_ratio
          obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
          have hv_lo' : (2 : ℝ) ^ v' * JBar ≤ paramSqNorm θ := by
            simpa using (le_div_iff₀ hJBar_pos).mp hv_lo
          have hv_hi' : paramSqNorm θ ≤ (2 : ℝ) ^ (v' + 1) * JBar :=
            (div_le_iff₀ hJBar_pos).mp hv_hi
          refine Or.inr (Set.mem_iUnion.mpr ⟨(u', v'), ?_⟩)
          simp only [E_pos, Set.mem_ofPred_eq]
          have hmem_shell : paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ ∈
              excessShell (K := K) V B w μ X θBar epsSq JBar (u' + 1) (v' + 1) := by
            rw [excessShell_def]
            refine ⟨θ, ?_, rfl⟩
            rw [excessShellParamSet_def]
            exact ⟨hθ_nn, by simpa using hu_lo', hu_hi', by simpa using hv_lo', hv_hi'⟩
          have hmem_F : excessContrast V B w X θBar θ ∈
              euclidExcessContrast (K := K) V B w X θBar ''
                excessShell (K := K) V B w μ X θBar epsSq JBar (u' + 1) (v' + 1) :=
            ⟨_, hmem_shell, hf_eq.symm⟩
          have hδ_le : shellThreshold epsSq lam JBar (u' + 1) (v' + 1) ≤
              (truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
                truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar)) +
                lam * (paramSqNorm θ - paramSqNorm θBar) := by
            rw [shellThreshold_def]
            have hu1' : u' + 1 - 1 = u' := by omega
            have hv1' : v' + 1 - 1 = v' := by omega
            rw [hu1', hv1']
            have hbar_le : paramSqNorm θBar ≤ JBar := (le_max_left _ 1).trans hJBar_ge
            have hdiff : ((2 : ℝ) ^ v' - 1) * JBar ≤ paramSqNorm θ - paramSqNorm θBar := by
              linarith
            have hmul := mul_le_mul_of_nonneg_left hdiff hlam.le
            linarith
          exact hδ_le.trans (hpeel_le.trans (le_nonIIDSupExcess (hbdd_eval _) hmem_F))
      have hE_zero_bound : ∀ u' : ℕ,
          (Measure.pi P).real (E_zero u') ≤ Real.exp (-X_exp) * (Real.exp (-X_exp)) ^ u' :=
        fun u' ↦ theorem1_zero_shell_prob_bound hn hm hK hLip hV_nn hB hw hw_pos μ hX
          hθBar hBvar hlam hJBar_ge heps hlamJ_eps heps_rate hlamJ_M u'
      have hE_pos_bound : ∀ uv' : ℕ × ℕ,
          (Measure.pi P).real (E_pos uv') ≤
            (Real.exp (-X_exp) * (Real.exp (-X_exp)) ^ uv'.1) * (Real.exp (-X_exp)) ^ uv'.2 :=
        fun ⟨u', v'⟩ ↦ theorem1_pos_shell_prob_bound hn hm hK hLip hV_nn hB hw hw_pos μ hX
          hθBar hBvar hlam hJBar_ge heps hlamJ_eps heps_rate hlamJ_M u' v'
      let r : ℝ := Real.exp (-X_exp)
      have hr_nn : 0 ≤ r := (Real.exp_pos _).le
      have hr_lt1 : r < 1 := lt_of_le_of_lt h_small (by norm_num)
      have hgeom : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr_nn hr_lt1
      have hgeom_mul : Summable (fun u' : ℕ ↦ r * r ^ u') := hgeom.mul_left r
      have htsum_zero : (∑' u' : ℕ, r * r ^ u') = r / (1 - r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
        ring
      have hprod_sum : Summable (fun uv' : ℕ × ℕ ↦ (r * r ^ uv'.1) * r ^ uv'.2) :=
        hgeom_mul.mul_of_nonneg hgeom (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      have htsum_pos :
          (∑' uv' : ℕ × ℕ, (r * r ^ uv'.1) * r ^ uv'.2) = (r / (1 - r)) * (1 / (1 - r)) := by
        rw [hprod_sum.tsum_prod]
        simp_rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
        rw [tsum_mul_right, htsum_zero]
        ring
      have hUnion_zero : (Measure.pi P).real (⋃ u' : ℕ, E_zero u') ≤ 2 * r := by
        have h1 : (Measure.pi P).real (⋃ u' : ℕ, E_zero u') ≤ ∑' u' : ℕ, r * r ^ u' := by
          rw [measureReal_def]
          refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ ↦ by positivity) ?_
          calc (Measure.pi P) (⋃ u' : ℕ, E_zero u') ≤ ∑' u' : ℕ, (Measure.pi P) (E_zero u') :=
                measure_iUnion_le E_zero
            _ ≤ ∑' u' : ℕ, ENNReal.ofReal (r * r ^ u') := by
                refine tsum_le_tsum fun u' ↦ ?_
                rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi P) (E_zero u'))]
                exact ENNReal.ofReal_le_ofReal (hE_zero_bound u')
            _ = ENNReal.ofReal (∑' u' : ℕ, r * r ^ u') :=
                (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom_mul).symm
        rw [htsum_zero] at h1
        have h1mr : 1 / 2 ≤ 1 - r := by linarith
        have hr2 : r / (1 - r) ≤ 2 * r := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        exact h1.trans hr2
      have hUnion_pos : (Measure.pi P).real (⋃ uv' : ℕ × ℕ, E_pos uv') ≤ 4 * r := by
        have h1 : (Measure.pi P).real (⋃ uv' : ℕ × ℕ, E_pos uv') ≤
            ∑' uv' : ℕ × ℕ, (r * r ^ uv'.1) * r ^ uv'.2 := by
          rw [measureReal_def]
          refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ ↦ by positivity) ?_
          calc (Measure.pi P) (⋃ uv' : ℕ × ℕ, E_pos uv') ≤
                ∑' uv' : ℕ × ℕ, (Measure.pi P) (E_pos uv') :=
                measure_iUnion_le E_pos
            _ ≤ ∑' uv' : ℕ × ℕ, ENNReal.ofReal ((r * r ^ uv'.1) * r ^ uv'.2) := by
                refine tsum_le_tsum fun uv' ↦ ?_
                rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi P) (E_pos uv'))]
                exact ENNReal.ofReal_le_ofReal (hE_pos_bound uv')
            _ = ENNReal.ofReal (∑' uv' : ℕ × ℕ, (r * r ^ uv'.1) * r ^ uv'.2) :=
                (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hprod_sum).symm
        rw [htsum_pos] at h1
        have hr2 : r / (1 - r) ≤ 2 * r := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have hinv2 : 1 / (1 - r) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have hprod4 : (r / (1 - r)) * (1 / (1 - r)) ≤ (2 * r) * 2 :=
          mul_le_mul hr2 hinv2 (by positivity) (by positivity)
        linarith
      have hBad_split : Bad ⊆ (Bad ∩ GoodSample) ∪ GoodSampleᶜ := fun x hx ↦ by
        by_cases hg : x ∈ GoodSample
        · exact Or.inl ⟨hx, hg⟩
        · exact Or.inr hg
      calc (Measure.pi P).real Bad
          ≤ (Measure.pi P).real ((Bad ∩ GoodSample) ∪ GoodSampleᶜ) := measureReal_mono hBad_split
        _ ≤ (Measure.pi P).real (Bad ∩ GoodSample) + (Measure.pi P).real GoodSampleᶜ :=
            measureReal_union_le _ _
        _ = (Measure.pi P).real (Bad ∩ GoodSample) := by rw [hGood_compl, add_zero]
        _ ≤ (Measure.pi P).real ((⋃ u' : ℕ, E_zero u') ∪ (⋃ uv' : ℕ × ℕ, E_pos uv')) :=
            measureReal_mono hBad_cover
        _ ≤ (Measure.pi P).real (⋃ u' : ℕ, E_zero u') +
              (Measure.pi P).real (⋃ uv' : ℕ × ℕ, E_pos uv') :=
            measureReal_union_le _ _
        _ ≤ 2 * r + 4 * r := add_le_add hUnion_zero hUnion_pos
        _ = 6 * Real.exp (-c₄ * ((n * m : ℕ) : ℝ) * (lam * JBar) ^ (2 - q)) := by
            dsimp only [r, X_exp, c₄, N]; ring_nf
    · have hexp_ge : 1 ≤ 6 * Real.exp (-X_exp) := by
        have : 1 / 2 ≤ Real.exp (-X_exp) := h_large
        linarith
      exact (measureReal_mono (Set.subset_univ _)).trans
        (probReal_univ.le.trans (by simpa [X_exp, c₄, N] using hexp_ge))

/-- Exponential decay constant $c_4 > 0$ in **Theorem 1**, depending only
on $(B, w, \mu_{\mathrm{var}}, c_2)$. -/
noncomputable def theorem1DecayRate {T : ℕ} (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μVar c₂ : ℝ) : ℝ :=
  let M_loss : ℝ := B * weightSum w
  let q : ℝ := min 1 μVar
  1 / max (8 * c₂ * 4 ^ μVar * M_loss ^ (μVar - q) + 22 * M_loss ^ (2 - q))
    (30 * M_loss ^ (2 - q))

/-- Positivity of the exponential decay constant `theorem1DecayRate` in **Theorem 1**. -/
theorem theorem1DecayRate_pos {T : ℕ} {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw_pos : 0 < weightSum w)
    (μVar c₂ : ℝ) :
    0 < theorem1DecayRate B w μVar c₂ := by
  dsimp only [theorem1DecayRate]
  have hM_pos : 0 < B * weightSum w := mul_pos hB hw_pos
  have hden_pos : 0 < max
      (8 * c₂ * 4 ^ μVar * (B * weightSum w) ^ (μVar - min 1 μVar) +
        22 * (B * weightSum w) ^ (2 - min 1 μVar))
      (30 * (B * weightSum w) ^ (2 - min 1 μVar)) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  exact div_pos zero_lt_one hden_pos

/-- Explicit-constant version of **Theorem 1** (`\label{theorem1}`, `\eqref{thm:rate}`):
exponential upper-tail bound on excess misclassification regret $e(\hat{\bff}) - e(\bar{\bff})$
with prefactor $6$ and decay rate `theorem1DecayRate`. -/
theorem theorem1_generalization_bound_explicit {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : Kbar ≤ K)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar} (hθBar : θBar.IsNonneg)
    (hB_bar : ∀ i j, ∀ p ∈ stagePairs T, ∀ y : ℝ, (y = 1 ∨ y = -1) →
      V (y * latentPairScore θBar (X i j) p.1 p.2) ≤ B)
    {α c₁ : ℝ} (hAconv : AssumptionAConversion (K := K) V B w μ X θBar α c₁)
    {μVar c₂ : ℝ} (hBvar : AssumptionBVariance (K := K) V B w μ X θBar μVar c₂)
    {lam JBar epsSq : ℝ} (hlam : 0 < lam) (hJBar_ge : max (paramSqNorm θBar) 1 ≤ JBar)
    (heps : 0 < epsSq) (heps_B : epsSq ≤ B) (hlamJ_eps : lam * JBar ≤ epsSq / 4)
    (heps_rate : SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w μVar c₂ lam JBar
      epsSq)
    (θHat : (Fin n → Fin m → PairObservation T) → LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (hθHat_nn : ∀ Z, (θHat Z).IsNonneg)
    (hθHat_min : ∀ Z (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K), θ.IsNonneg →
      empiricalRegLoss V w lam lam lam X Z (θHat Z) ≤
        empiricalRegLoss V w lam lam lam X Z θ) :
    (Measure.pi (pairSampleMeasure μ)).real
      {x : (Fin n × Fin m) → PairSample n m T |
        c₁ * epsSq ^ α <
          scoreMisclassError w μ (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
            scoreMisclassError w μ (latentScoreFamily X θBar)} ≤
      6 * Real.exp (-theorem1DecayRate B w μVar c₂ * ((n * m : ℕ) : ℝ) *
        (lam * JBar) ^ (2 - min 1 μVar)) := by
  obtain ⟨_, _, hA_bound⟩ := assumptionAConversion_iff.mp hAconv
  have hsub :
      {x : (Fin n × Fin m) → PairSample n m T |
        c₁ * epsSq ^ α <
          scoreMisclassError w μ (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
            scoreMisclassError w μ (latentScoreFamily X θBar)} ⊆
      {x : (Fin n × Fin m) → PairSample n m T |
        epsSq ≤
          truncPopulationSurrogateCost V B w μ
              (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar)} := by
    intro x hx
    by_contra hnot
    have hlt : truncPopulationSurrogateCost V B w μ
          (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ≤ epsSq :=
      (not_le.mp hnot).le
    have hle := hA_bound epsSq heps heps_B (θHat (fun i j ↦ (x (i, j)).2))
      (hθHat_nn _) hlt
    exact (not_lt.mpr hle) hx
  exact (measureReal_mono hsub).trans (theorem1_surrogate_tail hn hm hK hLip hV_nn hB hw hw_pos μ
    hX hθBar hB_bar hBvar hlam hJBar_ge heps hlamJ_eps heps_rate θHat hθHat_nn hθHat_min)

/-- Non-strict explicit-constant version of **Theorem 1** when
$\alpha > 0$: $\mathbb{P}(e(\hat{\bff}) - e(\bar{\bff}) \ge c_1 (\epsilon_{nm}^2)^\alpha) \le
6 \exp(-c_4 nm (\lambda \bar{J})^{2 - \min(1, \mu_{\mathrm{var}})})$ with
$c_4 = \mathrm{theorem1DecayRate}(B, w, \mu_{\mathrm{var}}, c_2)$. -/
theorem theorem1_generalization_bound_le_explicit {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : Kbar ≤ K)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar} (hθBar : θBar.IsNonneg)
    (hB_bar : ∀ i j, ∀ p ∈ stagePairs T, ∀ y : ℝ, (y = 1 ∨ y = -1) →
      V (y * latentPairScore θBar (X i j) p.1 p.2) ≤ B)
    {α c₁ : ℝ} (hα : 0 < α) (hAconv : AssumptionAConversion (K := K) V B w μ X θBar α c₁)
    {μVar c₂ : ℝ} (hBvar : AssumptionBVariance (K := K) V B w μ X θBar μVar c₂)
    {lam JBar epsSq : ℝ} (hlam : 0 < lam) (hJBar_ge : max (paramSqNorm θBar) 1 ≤ JBar)
    (heps : 0 < epsSq) (heps_B : epsSq ≤ B) (hlamJ_eps : lam * JBar ≤ epsSq / 4)
    (heps_rate : SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w μVar c₂ lam JBar
      epsSq)
    (θHat : (Fin n → Fin m → PairObservation T) → LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (hθHat_nn : ∀ Z, (θHat Z).IsNonneg)
    (hθHat_min : ∀ Z (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K), θ.IsNonneg →
      empiricalRegLoss V w lam lam lam X Z (θHat Z) ≤
        empiricalRegLoss V w lam lam lam X Z θ) :
    (Measure.pi (pairSampleMeasure μ)).real
      {x : (Fin n × Fin m) → PairSample n m T |
        c₁ * epsSq ^ α ≤
          scoreMisclassError w μ (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
            scoreMisclassError w μ (latentScoreFamily X θBar)} ≤
      6 * Real.exp (-theorem1DecayRate B w μVar c₂ * ((n * m : ℕ) : ℝ) *
        (lam * JBar) ^ (2 - min 1 μVar)) := by
  obtain ⟨_, hc1_pos, hA_bound⟩ := assumptionAConversion_iff.mp hAconv
  have hsub :
      {x : (Fin n × Fin m) → PairSample n m T |
        c₁ * epsSq ^ α ≤
          scoreMisclassError w μ (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
            scoreMisclassError w μ (latentScoreFamily X θBar)} ⊆
      {x : (Fin n × Fin m) → PairSample n m T |
        epsSq ≤
          truncPopulationSurrogateCost V B w μ
              (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar)} := by
    intro x hx
    by_contra hnot
    have hlt : truncPopulationSurrogateCost V B w μ
          (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) < epsSq :=
      not_le.mp hnot
    let ε' : ℝ := max (truncPopulationSurrogateCost V B w μ
          (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar)) (epsSq / 2)
    have hε'_pos : 0 < ε' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hε'_lt : ε' < epsSq := max_lt hlt (by linarith)
    have hε'_B : ε' ≤ B := hε'_lt.le.trans heps_B
    have hle := hA_bound ε' hε'_pos hε'_B (θHat (fun i j ↦ (x (i, j)).2))
      (hθHat_nn _) (le_max_left _ _)
    have hstrict : c₁ * ε' ^ α < c₁ * epsSq ^ α :=
      mul_lt_mul_of_pos_left (rpow_lt_rpow hε'_pos.le hε'_lt hα) hc1_pos
    have hx' : c₁ * epsSq ^ α ≤
        scoreMisclassError w μ (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
          scoreMisclassError w μ (latentScoreFamily X θBar) := hx
    linarith
  exact (measureReal_mono hsub).trans (theorem1_surrogate_tail hn hm hK hLip hV_nn hB hw hw_pos μ
    hX hθBar hB_bar hBvar hlam hJBar_ge heps hlamJ_eps heps_rate θHat hθHat_nn hθHat_min)

/-- **Theorem 1 (`\label{theorem1}`, `\eqref{thm:rate}`)**: exponential upper-tail bound on
excess misclassification regret $e(\hat{\bff}) - e(\bar{\bff})$ for any empirical global minimizer
$\hat{\theta}$ of `\eqref{model}` with $K \ge \bar{K}$ under Assumptions A and B, with uniform
constants $c_3, c_4 > 0$ depending only on $(B, w, \mu_{\mathrm{var}}, c_2)$. -/
theorem theorem1_generalization_bound {T : ℕ} {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w) {μVar c₂ : ℝ} :
    ∃ c₃ > 0, ∃ c₄ > 0,
      ∀ {n m p₁ p₂ d₁ d₂ K Kbar : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ},
        0 < n → 0 < m → Kbar ≤ K →
        ∀ {V : ℝ → ℝ} {L_V : NNReal}, LipschitzWith L_V V → (∀ u, 0 ≤ V u) →
        ∀ (μ : Fin n → Fin m → Measure (PairObservation T))
          [∀ i j, IsProbabilityMeasure (μ i j)]
          {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat},
          (∀ i j, (X i j).IsUnitScaled) →
        ∀ {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar}, θBar.IsNonneg →
          (∀ i j, ∀ p ∈ stagePairs T, ∀ y : ℝ, (y = 1 ∨ y = -1) →
            V (y * latentPairScore θBar (X i j) p.1 p.2) ≤ B) →
        ∀ {α c₁ : ℝ}, AssumptionAConversion (K := K) V B w μ X θBar α c₁ →
          AssumptionBVariance (K := K) V B w μ X θBar μVar c₂ →
        ∀ {lam JBar epsSq : ℝ}, 0 < lam → max (paramSqNorm θBar) 1 ≤ JBar →
          0 < epsSq → epsSq ≤ B → lam * JBar ≤ epsSq / 4 →
          SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w μVar c₂ lam JBar epsSq →
        ∀ (θHat : (Fin n → Fin m → PairObservation T) →
            LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K),
          (∀ Z, (θHat Z).IsNonneg) →
          (∀ Z (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K), θ.IsNonneg →
            empiricalRegLoss V w lam lam lam X Z (θHat Z) ≤
              empiricalRegLoss V w lam lam lam X Z θ) →
          (Measure.pi (pairSampleMeasure μ)).real
            {x : (Fin n × Fin m) → PairSample n m T |
              c₁ * epsSq ^ α <
                scoreMisclassError w μ (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
                  scoreMisclassError w μ (latentScoreFamily X θBar)} ≤
            c₃ * Real.exp (-c₄ * ((n * m : ℕ) : ℝ) * (lam * JBar) ^ (2 - min 1 μVar)) := by
  exact ⟨6, by norm_num, theorem1DecayRate B w μVar c₂, theorem1DecayRate_pos hB hw_pos μVar c₂,
    fun hn hm hK ↦ fun hLip hV_nn μ ↦ fun hX ↦ fun hθBar hB_bar ↦ fun hAconv hBvar ↦
      fun hlam hJBar_ge heps heps_B hlamJ_eps heps_rate θHat hθHat_nn hθHat_min ↦
        theorem1_generalization_bound_explicit hn hm hK hLip hV_nn hB hw hw_pos μ hX hθBar hB_bar
          hAconv hBvar hlam hJBar_ge heps heps_B hlamJ_eps heps_rate θHat hθHat_nn hθHat_min⟩

/-- Non-strict regret threshold version of **Theorem 1** when $\alpha > 0$:
$\mathbb{P}(e(\hat{\bff}) - e(\bar{\bff}) \ge c_1 (\epsilon_{nm}^2)^\alpha) \le
c_3 \exp(-c_4 nm (\lambda \bar{J})^{2 - \min(1, \mu_{\mathrm{var}})})$ with uniform constants
$c_3, c_4 > 0$ depending only on $(B, w, \mu_{\mathrm{var}}, c_2)$. -/
theorem theorem1_generalization_bound_le {T : ℕ} {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w) {μVar c₂ : ℝ} :
    ∃ c₃ > 0, ∃ c₄ > 0,
      ∀ {n m p₁ p₂ d₁ d₂ K Kbar : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ},
        0 < n → 0 < m → Kbar ≤ K →
        ∀ {V : ℝ → ℝ} {L_V : NNReal}, LipschitzWith L_V V → (∀ u, 0 ≤ V u) →
        ∀ (μ : Fin n → Fin m → Measure (PairObservation T))
          [∀ i j, IsProbabilityMeasure (μ i j)]
          {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat},
          (∀ i j, (X i j).IsUnitScaled) →
        ∀ {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar}, θBar.IsNonneg →
          (∀ i j, ∀ p ∈ stagePairs T, ∀ y : ℝ, (y = 1 ∨ y = -1) →
            V (y * latentPairScore θBar (X i j) p.1 p.2) ≤ B) →
        ∀ {α c₁ : ℝ}, 0 < α → AssumptionAConversion (K := K) V B w μ X θBar α c₁ →
          AssumptionBVariance (K := K) V B w μ X θBar μVar c₂ →
        ∀ {lam JBar epsSq : ℝ}, 0 < lam → max (paramSqNorm θBar) 1 ≤ JBar →
          0 < epsSq → epsSq ≤ B → lam * JBar ≤ epsSq / 4 →
          SharpRateCondition n m p₁ p₂ d₁ d₂ T K nCat mCat L_V B w μVar c₂ lam JBar epsSq →
        ∀ (θHat : (Fin n → Fin m → PairObservation T) →
            LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K),
          (∀ Z, (θHat Z).IsNonneg) →
          (∀ Z (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K), θ.IsNonneg →
            empiricalRegLoss V w lam lam lam X Z (θHat Z) ≤
              empiricalRegLoss V w lam lam lam X Z θ) →
          (Measure.pi (pairSampleMeasure μ)).real
            {x : (Fin n × Fin m) → PairSample n m T |
              c₁ * epsSq ^ α ≤
                scoreMisclassError w μ (latentScoreFamily X (θHat (fun i j ↦ (x (i, j)).2))) -
                  scoreMisclassError w μ (latentScoreFamily X θBar)} ≤
            c₃ * Real.exp (-c₄ * ((n * m : ℕ) : ℝ) * (lam * JBar) ^ (2 - min 1 μVar)) := by
  exact ⟨6, by norm_num, theorem1DecayRate B w μVar c₂, theorem1DecayRate_pos hB hw_pos μVar c₂,
    fun hn hm hK ↦ fun hLip hV_nn μ ↦ fun hX ↦ fun hθBar hB_bar ↦ fun hα hAconv hBvar ↦
      fun hlam hJBar_ge heps heps_B hlamJ_eps heps_rate θHat hθHat_nn hθHat_min ↦
        theorem1_generalization_bound_le_explicit hn hm hK hLip hV_nn hB hw hw_pos μ hX hθBar
          hB_bar hα hAconv hBvar hlam hJBar_ge heps heps_B hlamJ_eps heps_rate θHat hθHat_nn
          hθHat_min⟩

end Papers.arxiv_2110_06116

