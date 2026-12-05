module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_00539.SgdMartingale

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Calculus.Gradient

/-!
# Almost-Sure Convergence of Stochastic Gradient Descent

Almost-sure gradient convergence `∇ F(x_k) → 0`, the main convergence theorems for stochastic
gradient descent on Euclidean balls and on `ℝ^n`, the expected-objective formulation in terms of
`sgdExpectedObj`, and a concrete non-degenerate joint-satisfiability witness on an infinite product
probability space with a non-Dirac noise law, formalizing `` and
`` of Hao Wu, *A Stochastic Gradient Descent Theorem and the Back-Propagation
Algorithm* (`main.tex`, lines 101–137 and 249–292,
`arXiv:2104.00539v1`).

## Main declarations

- `Papers.arxiv_2104_00539.sgdExpectedObj`, `Papers.arxiv_2104_00539.sgdExpectedObj_def`,
  `Papers.arxiv_2104_00539.sgdExpectedObj_eq_integral`: expected objective
  `F(x) = ∫ y' in Metric.eball 0 ρ, f x y' ∂μ` and its agreement with `∫ y', f x y' ∂μ` when
  `μ (Metric.eball 0 ρ) = 1`.
- `Papers.arxiv_2104_00539.pos_of_measure_eball_eq_one`: positivity `0 < ρ` deduced automatically
  from `μ (Metric.eball 0 ρ) = 1`.
- `Papers.arxiv_2104_00539.sgd_ae_tendsto_grad_zero`: almost-sure convergence `∇ F(x_k) → 0`.
- `Papers.arxiv_2104_00539.sgd_convergence_of_radius`,
  `Papers.arxiv_2104_00539.sgd_convergence`, and
  `Papers.arxiv_2104_00539.sgd_convergence_expectedObj`: almost-sure convergence of `F(x_k)`,
  almost-sure convergence `∇ F(x_k) → 0`, and stationarity of every cluster point of `{x_k}`.
- `Papers.arxiv_2104_00539.exists_sgd_convergence_witness`: concrete non-degenerate instantiation
  of all hypotheses and conclusions of `sgd_convergence` on `f x y' = ‖x - y'‖^2` with a two-point
  non-Dirac probability measure and harmonic Robbins–Monro step sizes.

## Source correspondence

- `` in `main.tex` (lines 249–288):
  `sgd_ae_tendsto_grad_zero`.
- `` (lines 101–137, 290–292):
  `sgdExpectedObj`, `sgdExpectedObj_eq_integral`, `pos_of_measure_eball_eq_one`,
  `sgd_convergence_of_radius`, `sgd_convergence`, `sgd_convergence_expectedObj`,
  `exists_sgd_convergence_witness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory InnerProductSpace

namespace Papers.arxiv_2104_00539

/-! ### Expected objective definition and ball-measure positivity -/

section ExpectedObj

/-- Expected objective `F(x) = ∫ y' in Metric.eball 0 ρ, f x y' ∂μ` over the open extended
Euclidean ball `Metric.eball 0 ρ`. -/
noncomputable def sgdExpectedObj {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin m))) (ρ : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y' in Metric.eball 0 ρ, f x y' ∂μ

/-- Definitional expansion of `sgdExpectedObj`. -/
theorem sgdExpectedObj_def {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin m))) (ρ : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sgdExpectedObj μ ρ f x = ∫ y' in Metric.eball 0 ρ, f x y' ∂μ := by
  rfl

/-- When `μ` is a probability measure supported on `Metric.eball 0 ρ`
(`μ (Metric.eball 0 ρ) = 1`), `sgdExpectedObj μ ρ f x` equals the full Bochner integral
`∫ y', f x y' ∂μ`. -/
theorem sgdExpectedObj_eq_integral {n m : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure μ] {ρ : ℝ≥0∞} (hμ : μ (Metric.eball 0 ρ) = 1)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sgdExpectedObj μ ρ f x = ∫ y', f x y' ∂μ := by
  rw [sgdExpectedObj_def]
  exact setIntegral_eball_eq_integral hμ (fun y' ↦ f x y')

/-- Any measure `μ` assigning unit mass `μ (Metric.eball 0 ρ) = 1` to `Metric.eball 0 ρ`
forces `0 < ρ`, because `Metric.eball 0 0 = ∅` has measure `0`. -/
theorem pos_of_measure_eball_eq_one {m : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin m))}
    {ρ : ℝ≥0∞} (hμ : μ (Metric.eball 0 ρ) = 1) :
    0 < ρ := by
  refine pos_iff_ne_zero.mpr fun hρ ↦ ?_
  subst hρ
  simp at hμ

end ExpectedObj

/-! ### Deterministic pathwise upcrossing lemma and almost-sure gradient convergence -/

section GradientConvergence

private lemma sum_Ico_succ_sub {E : Type*} [AddCommGroup E] (g : ℕ → E) {p q : ℕ} (hpq : p ≤ q) :
    ∑ k ∈ Finset.Ico p q, (g (k + 1) - g k) = g q - g p := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ m hpm ih =>
    rw [Finset.sum_Ico_succ_top hpm, ih]
    abel

private lemma exists_ge_lt_of_not_summable_of_summable_mul_sq {a u : ℕ → ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_ns : ¬ Summable a)
    (hsum : Summable (fun k ↦ a k * u k ^ 2)) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ p ≥ N, u p < δ := by
  by_contra hge
  push Not at hge
  have hsum_shift : Summable (fun k ↦ δ ^ 2 * a (k + N)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg δ) (ha_pos _).le)
      (fun k ↦ ?_) ((summable_nat_add_iff N).mpr hsum)
    have hsq_k : δ ^ 2 ≤ u (k + N) ^ 2 :=
      pow_le_pow_left₀ hδ.le (hge (k + N) (Nat.le_add_left N k)) 2
    rw [mul_comm (δ ^ 2)]
    exact mul_le_mul_of_nonneg_left hsq_k (ha_pos (k + N)).le
  exact ha_ns ((summable_nat_add_iff N).mp
    ((summable_mul_left_iff (sq_pos_of_pos hδ).ne').mp hsum_shift))

private lemma tendsto_grad_zero_of_path_convergent {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}
    {a : ℕ → ℝ} {φ M : ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_ns : ¬ Summable a) (ha_sq : Summable (fun k ↦ a k ^ 2))
    (hφ_pos : 0 < φ)
    (hx_step : ∀ k, x (k + 1) = x k - (a k / φ) • g (x k) (y k))
    (hg_le : ∀ k, ‖g (x k) (y k)‖ ≤ φ)
    (hF_lip : ∀ j k, ‖gradient F (x j) - gradient F (x k)‖ ≤ M * ‖x j - x k‖)
    (hstep_F : ∀ k, F (x (k + 1)) ≤ F (x k) -
      (a k / φ) * ⟪gradient F (x k), g (x k) (y k)⟫_ℝ + M / 2 * a k ^ 2)
    (hsum_grad : Summable (fun k ↦ a k * ‖gradient F (x k)‖ ^ 2))
    {S_u L : ℝ}
    (hS_u : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      a k * ⟪gradient F (x k), g (x k) (y k) - gradient F (x k)⟫_ℝ) atTop (𝓝 S_u))
    (hL : Tendsto (fun k ↦ F (x k)) atTop (𝓝 L)) :
    Tendsto (fun k ↦ gradient F (x k)) atTop (𝓝 0) := by
  classical
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM'_ge : M ≤ M' := le_max_left M 1
  have hF_lip' : ∀ j k, ‖gradient F (x j) - gradient F (x k)‖ ≤ M' * ‖x j - x k‖ := fun j k ↦
    (hF_lip j k).trans (mul_le_mul_of_nonneg_right hM'_ge (norm_nonneg _))
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    IsRobbinsMonroStepSize.tendsto_zero
      (isRobbinsMonroStepSize_iff.mpr ⟨fun k ↦ (ha_pos k).le, ha_ns, ha_sq⟩)
  let η : ℝ := (δ ^ 2 / 4) * (δ / M') / (3 * φ)
  have hη : 0 < η := by positivity
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp (ha_zero.const_mul M')) (δ / 2) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq η hη
  let U : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N,
    a k * ⟪gradient F (x k), g (x k) (y k) - gradient F (x k)⟫_ℝ
  obtain ⟨K₃, hK₃⟩ := Metric.cauchySeq_iff.mp hS_u.cauchySeq (φ * η) (mul_pos hφ_pos hη)
  obtain ⟨K₄, hK₄⟩ :=
    Metric.cauchySeq_iff.mp ha_sq.tendsto_sum_tsum_nat.cauchySeq (2 * η / M') (by positivity)
  let K := max (max K₁ K₂) (max K₃ K₄)
  obtain ⟨p₀, hp₀K, hp₀_lt⟩ :=
    exists_ge_lt_of_not_summable_of_summable_mul_sq ha_pos ha_ns hsum_grad hδ K
  obtain ⟨q, hq_ge, hq_dist⟩ := hnot (p₀ + 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hq_dist
  have hq_big : 2 * δ ≤ ‖gradient F (x q)‖ := by dsimp only [δ]; linarith
  have hp₀_lt_q : p₀ < q := hq_ge
  let S_p := (Finset.Ico p₀ q).filter fun k ↦ ‖gradient F (x k)‖ < δ
  have hS_p_ne : S_p.Nonempty :=
    ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hp₀_lt_q⟩, hp₀_lt⟩⟩
  let p : ℕ := S_p.max' hS_p_ne
  have hp_mem := Finset.mem_filter.mp (S_p.max'_mem hS_p_ne)
  have hp₀_le_p : p₀ ≤ p := (Finset.mem_Ico.mp hp_mem.1).1
  have hp_lt_q : p < q := (Finset.mem_Ico.mp hp_mem.1).2
  have hp_small : ‖gradient F (x p)‖ < δ := hp_mem.2
  have hp_ge_K : K ≤ p := hp₀K.trans hp₀_le_p
  have ha_p_small : a p * M' < δ / 2 := by
    have h := hK₁ p (hp_ge_K.trans' (le_trans (le_max_left K₁ K₂) (le_max_left _ _)))
    rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hM'.le (ha_pos p).le)] at h
    linarith
  have hstep_norm : ∀ k, ‖x (k + 1) - x k‖ ≤ a k := fun k ↦ by
    rw [hx_step k, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg (ha_pos k).le hφ_pos.le)]
    have hdiv : ‖g (x k) (y k)‖ / φ ≤ 1 := (div_le_one hφ_pos).mpr (hg_le k)
    calc (a k / φ) * ‖g (x k) (y k)‖ = a k * (‖g (x k) (y k)‖ / φ) := by ring
      _ ≤ a k * 1 := mul_le_mul_of_nonneg_left hdiv (ha_pos k).le
      _ = a k := mul_one _
  have hp1_lt_q : p + 1 < q := by
    by_contra hnot_lt
    have heq : p + 1 = q := Nat.le_antisymm hp_lt_q (le_of_not_gt hnot_lt)
    have hdiff := norm_sub_norm_le (gradient F (x q)) (gradient F (x p))
    have hstep_pq : ‖gradient F (x q) - gradient F (x p)‖ ≤ M' * a p := by
      rw [← heq]
      exact (hF_lip' (p + 1) p).trans (mul_le_mul_of_nonneg_left (hstep_norm p) hM'.le)
    linarith
  have hk_ge_half : ∀ k ∈ Finset.Ico p q, δ / 2 ≤ ‖gradient F (x k)‖ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    by_cases hkp : k = p
    · subst hkp
      have hp1_ge_δ : δ ≤ ‖gradient F (x (p + 1))‖ := by
        by_contra hlt
        push Not at hlt
        have hmem_S : p + 1 ∈ S_p := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hp₀_le_p.trans (Nat.le_succ p), hp1_lt_q⟩, hlt⟩
        exact Nat.not_succ_le_self p (S_p.le_max' (p + 1) hmem_S)
      have hdiff := norm_sub_norm_le (gradient F (x (p + 1))) (gradient F (x p))
      have hstep_p : ‖gradient F (x (p + 1)) - gradient F (x p)‖ ≤ a p * M' := by
        calc ‖gradient F (x (p + 1)) - gradient F (x p)‖
            ≤ M' * ‖x (p + 1) - x p‖ := hF_lip' (p + 1) p
          _ ≤ M' * a p := mul_le_mul_of_nonneg_left (hstep_norm p) hM'.le
          _ = a p * M' := by ring
      linarith
    · have hk_ge_δ : δ ≤ ‖gradient F (x k)‖ := by
        by_contra hlt
        push Not at hlt
        have hmem_S : k ∈ S_p := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hp₀_le_p.trans hk.1, hk.2⟩, hlt⟩
        exact hkp (le_antisymm (S_p.le_max' k hmem_S) hk.1)
      linarith
  have hsum_a_lb : δ / M' < ∑ k ∈ Finset.Ico p q, a k := by
    have h2 := norm_sub_norm_le (gradient F (x q)) (gradient F (x p))
    have htele : x q - x p = ∑ k ∈ Finset.Ico p q, (x (k + 1) - x k) :=
      (sum_Ico_succ_sub x hp_lt_q.le).symm
    have h3 : ‖gradient F (x q) - gradient F (x p)‖ ≤ M' * ∑ k ∈ Finset.Ico p q, a k := by
      refine (hF_lip' q p).trans (mul_le_mul_of_nonneg_left ?_ hM'.le)
      rw [htele]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hstep_norm k)
    exact (div_lt_iff₀' hM').mpr (by linarith)
  have hsum_step : F (x q) - F (x p) ≤
      -(1 / φ) * (U q - U p) - (1 / φ) * ∑ k ∈ Finset.Ico p q, a k * ‖gradient F (x k)‖ ^ 2 +
        M' / 2 * ∑ k ∈ Finset.Ico p q, a k ^ 2 := by
    have hteleF : F (x q) - F (x p) = ∑ k ∈ Finset.Ico p q, (F (x (k + 1)) - F (x k)) :=
      (sum_Ico_succ_sub (fun k ↦ F (x k)) hp_lt_q.le).symm
    have hteleU : U q - U p = ∑ k ∈ Finset.Ico p q,
        a k * ⟪gradient F (x k), g (x k) (y k) - gradient F (x k)⟫_ℝ :=
      (Finset.sum_Ico_eq_sub _ hp_lt_q.le).symm
    rw [hteleF, hteleU, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsk := hstep_F k
    have hsplit : (a k / φ) * ⟪gradient F (x k), g (x k) (y k)⟫_ℝ =
        (1 / φ) * (a k * ⟪gradient F (x k), g (x k) (y k) - gradient F (x k)⟫_ℝ) +
        (1 / φ) * (a k * ‖gradient F (x k)‖ ^ 2) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have hM_sq : M / 2 * a k ^ 2 ≤ M' / 2 * a k ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM'_ge zero_le_two) (sq_nonneg _)
    linarith
  have hsum_grad_lb : (δ ^ 2 / 4) * ∑ k ∈ Finset.Ico p q, a k ≤
      ∑ k ∈ Finset.Ico p q, a k * ‖gradient F (x k)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hsq_k : δ ^ 2 / 4 ≤ ‖gradient F (x k)‖ ^ 2 := by
      have hk_half := hk_ge_half k hk
      nlinarith [norm_nonneg (gradient F (x k))]
    rw [mul_comm (δ ^ 2 / 4)]
    exact mul_le_mul_of_nonneg_left hsq_k (ha_pos k).le
  have hp_ge_K₂ : K₂ ≤ p := (le_max_right K₁ K₂).trans ((le_max_left _ _).trans hp_ge_K)
  have hp_ge_K₃ : K₃ ≤ p := (le_max_left K₃ K₄).trans ((le_max_right _ _).trans hp_ge_K)
  have hp_ge_K₄ : K₄ ≤ p := (le_max_right K₃ K₄).trans ((le_max_right _ _).trans hp_ge_K)
  have hF_diff_lt : F (x p) - F (x q) < η := by
    have h := hK₂ p hp_ge_K₂ q (hp_ge_K₂.trans hp_lt_q.le)
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans_lt h
  have hU_diff_lt : -(1 / φ) * (U q - U p) < η := by
    have h := hK₃ q (hp_ge_K₃.trans hp_lt_q.le) p hp_ge_K₃
    rw [Real.dist_eq] at h
    have hneg : -(U q - U p) < η * φ := by linarith [(neg_le_abs _).trans_lt h]
    have heq : -(1 / φ) * (U q - U p) = (-(U q - U p)) / φ := by ring
    rw [heq]
    exact (div_lt_iff₀ hφ_pos).mpr hneg
  have hA2_diff_lt : M' / 2 * ∑ k ∈ Finset.Ico p q, a k ^ 2 < η := by
    have h := hK₄ q (hp_ge_K₄.trans hp_lt_q.le) p hp_ge_K₄
    rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hp_lt_q.le,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
    have hmul : M' / 2 * ∑ k ∈ Finset.Ico p q, a k ^ 2 < M' / 2 * (2 * η / M') :=
      mul_lt_mul_of_pos_left h (div_pos hM' zero_lt_two)
    have heq : M' / 2 * (2 * η / M') = η := by field_simp [hM'.ne']
    exact hmul.trans_eq heq
  have hsum_a_ub : ((δ ^ 2 / 4) / φ) * ∑ k ∈ Finset.Ico p q, a k < 3 * η := by
    have h1 : (1 / φ) * ((δ ^ 2 / 4) * ∑ k ∈ Finset.Ico p q, a k) ≤
        (1 / φ) * ∑ k ∈ Finset.Ico p q, a k * ‖gradient F (x k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_grad_lb (div_nonneg one_pos.le hφ_pos.le)
    have heq : ((δ ^ 2 / 4) / φ) * ∑ k ∈ Finset.Ico p q, a k =
        (1 / φ) * ((δ ^ 2 / 4) * ∑ k ∈ Finset.Ico p q, a k) := by ring
    linarith
  have h3η : 3 * η = ((δ ^ 2 / 4) / φ) * (δ / M') := by
    dsimp only [η]; field_simp [hφ_pos.ne', hM'.ne']
  rw [h3η] at hsum_a_ub
  exact lt_irrefl _ (hsum_a_lb.trans (lt_of_mul_lt_mul_left hsum_a_ub (by positivity)))

/-- Almost-sure convergence of `∇ F(x_k)` to `0` for stochastic gradient descent iterates under
Robbins–Monro step sizes `0 < a_k`, `¬ Summable a`, and `Summable (fun k ↦ a k ^ 2)`. -/
theorem sgd_ae_tendsto_grad_zero {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {ρ : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {a : ℕ → ℝ} {R₀ φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (ha_pos : ∀ k, 0 < a k) (ha_ns : ¬ Summable a) (ha_sq : Summable (fun k ↦ a k ^ 2))
    (hR₀ : 0 < R₀)
    (hf_meas : ∀ x, AEStronglyMeasurable (fun y' ↦ f x y') μ)
    (hf_c1 : ∀ y' ∈ Metric.eball 0 ρ,
      ContDiffOn ℝ 1 (fun x ↦ f x y') (Metric.ball 0 (sgdRadius x₀ a R₀)))
    {C₀ C₁ M : ℝ} (hM : 0 ≤ M)
    (hf_bdd : ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀), ∀ y' ∈ Metric.eball 0 ρ, |f x y'| ≤ C₀)
    (hgrad_bdd : ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀), ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun z ↦ f z y') x‖ ≤ C₁)
    (hgrad_lip : ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      ∀ x' ∈ Metric.ball 0 (sgdRadius x₀ a R₀), ∀ y' ∈ Metric.eball 0 ρ,
        ‖gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x'‖ ≤ M * ‖x - x'‖)
    (hcoer : ∀ x, R₀ ≤ ‖x‖ → ∀ y' ∈ Metric.eball 0 ρ,
      0 ≤ ⟪x, gradient (fun z ↦ f z y') x⟫_ℝ)
    (hφ_pos : 0 < φ) (hφ_ge : sgdGradSup f (sgdRadius x₀ a R₀) ρ ≤ φ)
    (hy_meas : ∀ k, Measurable (y k)) (hy_mem : ∀ k ω, y k ω ∈ Metric.eball 0 ρ)
    (hy_indep : iIndepFun y P) (hy_map : ∀ k, Measure.map (y k) P = μ) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ gradient (fun z ↦ ∫ y', f z y' ∂μ)
      (sgdIter f a φ (fun j ↦ y j ω) x₀ k)) atTop (𝓝 0) := by
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ sgdIter f a φ (fun j ↦ y j ω) x₀ k
  have hf_diff : ∀ y' ∈ Metric.eball 0 ρ, ∀ z ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      DifferentiableAt ℝ (fun w ↦ f w y') z := fun y' hy' z hz ↦
    ((hf_c1 y' hy').differentiableOn one_ne_zero z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hF_lip_on := integral_gradient_lipschitzOn hμ hM (fun z _ ↦ hf_meas z) hf_diff
    ⟨C₀, hf_bdd⟩ ⟨C₁, hgrad_bdd⟩ hgrad_lip
  have hmart := sgd_ae_tendsto_centered_grad_sum hμ ha_pos ha_sq hR₀ hf_meas hf_c1 hf_bdd
    hgrad_bdd hcoer hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map
  have hsum_grad := sgd_ae_summable_grad_sq hμ ha_pos ha_sq hR₀ hf_meas hf_c1 hf_bdd
    hgrad_bdd hcoer hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map hM hgrad_lip
  have hobj := sgd_ae_tendsto_obj hμ ha_pos ha_sq hR₀ hf_meas hf_c1 hf_bdd hgrad_bdd
    hcoer hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map hM hgrad_lip
  filter_upwards [hsum_grad, hmart, hobj] with ω hsum_ω ⟨S_u, hS_u⟩ ⟨L, hL⟩
  have hx_mem : ∀ k, x k ω ∈ Metric.ball 0 (sgdRadius x₀ a R₀) := fun k ↦
    sgdIter_mem_ball ha_pos ha_sq hR₀ hcoer ⟨C₁, hgrad_bdd⟩ hφ_pos hφ_ge (fun j ↦ hy_mem j ω) k
  have hF_lip : ∀ j k,
      ‖gradient (fun z ↦ ∫ y', f z y' ∂μ) (x j ω) -
        gradient (fun z ↦ ∫ y', f z y' ∂μ) (x k ω)‖ ≤ M * ‖x j ω - x k ω‖ := fun j k ↦ by
    have hdist := hF_lip_on.dist_le_mul (x j ω) (hx_mem j) (x k ω) (hx_mem k)
    rwa [dist_eq_norm, dist_eq_norm] at hdist
  exact tendsto_grad_zero_of_path_convergent
    (F := fun z ↦ ∫ y', f z y' ∂μ) (g := fun z y' ↦ gradient (fun w ↦ f w y') z)
    (x := fun k ↦ x k ω) (y := fun k ↦ y k ω)
    ha_pos ha_ns ha_sq hφ_pos
    (fun k ↦ sgdIter_succ f a φ (fun j ↦ y j ω) x₀ k)
    (fun k ↦ (norm_gradient_le_sgdGradSup ⟨C₁, hgrad_bdd⟩ (hx_mem k) (hy_mem k ω)).trans hφ_ge)
    hF_lip
    (fun k ↦ sgd_descent_step hμ ha_pos ha_sq hR₀ hM (fun z _ ↦ hf_meas z) hf_diff ⟨C₀, hf_bdd⟩
      ⟨C₁, hgrad_bdd⟩ hgrad_lip hcoer hφ_pos hφ_ge (fun j ↦ hy_mem j ω) k)
    hsum_ω hS_u hL

end GradientConvergence

/-! ### Main stochastic gradient descent convergence theorems -/

section MainTheorems

/-- Almost-sure convergence of stochastic gradient descent on a fixed open ball `Metric.ball 0 r`
with `r > sgdRadius x₀ a R₀`: `F(x_k)` converges almost surely to a finite limit, `∇ F(x_k) → 0`
almost surely, and every cluster point of `{x_k}` is a stationary point of `F` almost surely.
Note that `0 < ρ` holds automatically from `hμ : μ (Metric.eball 0 ρ) = 1` via
`pos_of_measure_eball_eq_one`. -/
theorem sgd_convergence_of_radius {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {ρ : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.eball 0 ρ) = 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {a : ℕ → ℝ} {R₀ φ r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (ha_pos : ∀ k, 0 < a k) (ha_ns : ¬ Summable a) (ha_sq : Summable (fun k ↦ a k ^ 2))
    (hR₀ : 0 < R₀) (hr : sgdRadius x₀ a R₀ < r)
    (hf_meas : ∀ x, AEStronglyMeasurable (fun y' ↦ f x y') μ)
    (hf_c1 : ∀ y' ∈ Metric.eball 0 ρ, ContDiffOn ℝ 1 (fun x ↦ f x y') (Metric.ball 0 r))
    (hf_bdd : ∃ C₀ : ℝ, ∀ x ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ, |f x y'| ≤ C₀)
    (hgrad_bdd : ∃ C₁ : ℝ, ∀ x ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun z ↦ f z y') x‖ ≤ C₁)
    (hgrad_lip : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Metric.ball 0 r, ∀ x' ∈ Metric.ball 0 r,
      ∀ y' ∈ Metric.eball 0 ρ,
        ‖gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x'‖ ≤ M * ‖x - x'‖)
    (hcoer : ∀ x, R₀ ≤ ‖x‖ → ∀ y' ∈ Metric.eball 0 ρ,
      0 ≤ ⟪x, gradient (fun z ↦ f z y') x⟫_ℝ)
    (hφ_pos : 0 < φ) (hφ_ge : sgdGradSup f (sgdRadius x₀ a R₀) ρ ≤ φ)
    (hy_meas : ∀ k, Measurable (y k)) (hy_mem : ∀ k ω, y k ω ∈ Metric.eball 0 ρ)
    (hy_indep : iIndepFun y P) (hy_map : ∀ k, Measure.map (y k) P = μ) :
    (∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k ↦ ∫ y', f (sgdIter f a φ (fun j ↦ y j ω) x₀ k) y' ∂μ) atTop (𝓝 L)) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun k ↦ gradient (fun z ↦ ∫ y', f z y' ∂μ)
        (sgdIter f a φ (fun j ↦ y j ω) x₀ k)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ sgdIter f a φ (fun j ↦ y j ω) x₀ k) →
        gradient (fun z ↦ ∫ y', f z y' ∂μ) xStar = 0) := by
  obtain ⟨C₀, hC₀⟩ := hf_bdd
  obtain ⟨C₁, hC₁⟩ := hgrad_bdd
  obtain ⟨M, hM, hM_lip⟩ := hgrad_lip
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (sgdRadius x₀ a R₀) ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball hr.le
  have hf_c1_R₁ : ∀ y' ∈ Metric.eball 0 ρ,
      ContDiffOn ℝ 1 (fun x ↦ f x y') (Metric.ball 0 (sgdRadius x₀ a R₀)) :=
    fun y' hy' ↦ (hf_c1 y' hy').mono hsub
  have hf_bdd_R₁ : ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      ∀ y' ∈ Metric.eball 0 ρ, |f x y'| ≤ C₀ := fun x hx ↦ hC₀ x (hsub hx)
  have hgrad_bdd_R₁ : ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      ∀ y' ∈ Metric.eball 0 ρ, ‖gradient (fun z ↦ f z y') x‖ ≤ C₁ := fun x hx ↦ hC₁ x (hsub hx)
  have hgrad_lip_R₁ : ∀ x ∈ Metric.ball 0 (sgdRadius x₀ a R₀),
      ∀ x' ∈ Metric.ball 0 (sgdRadius x₀ a R₀), ∀ y' ∈ Metric.eball 0 ρ,
        ‖gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x'‖ ≤ M * ‖x - x'‖ :=
    fun x hx x' hx' ↦ hM_lip x (hsub hx) x' (hsub hx')
  have hobj := sgd_ae_tendsto_obj hμ ha_pos ha_sq hR₀ hf_meas hf_c1_R₁ hf_bdd_R₁
    hgrad_bdd_R₁ hcoer hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map hM.le hgrad_lip_R₁
  have hgrad_zero := sgd_ae_tendsto_grad_zero hμ ha_pos ha_ns ha_sq hR₀ hf_meas hf_c1_R₁ hM.le
    hf_bdd_R₁ hgrad_bdd_R₁ hgrad_lip_R₁ hcoer hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map
  have hf_diff_r : ∀ y' ∈ Metric.eball 0 ρ, ∀ z ∈ Metric.ball 0 r,
      DifferentiableAt ℝ (fun w ↦ f w y') z := fun y' hy' z hz ↦
    ((hf_c1 y' hy').differentiableOn one_ne_zero z hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hgradF_cont : ContinuousOn (gradient (fun z ↦ ∫ y', f z y' ∂μ)) (Metric.ball 0 r) :=
    (integral_gradient_lipschitzOn hμ hM.le (fun z _ ↦ hf_meas z) hf_diff_r ⟨C₀, hC₀⟩
      ⟨C₁, hC₁⟩ hM_lip).continuousOn
  refine ⟨hobj, hgrad_zero, ?_⟩
  filter_upwards [hgrad_zero] with ω hω xStar hxStar
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := hxStar.tendsto_subseq
  have hx_closed : ∀ k,
      sgdIter f a φ (fun j ↦ y j ω) x₀ k ∈ Metric.closedBall 0 (sgdRadius x₀ a R₀) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (sgdIter_norm_lt ha_pos ha_sq hR₀ hcoer ⟨C₁, hgrad_bdd_R₁⟩ hφ_pos hφ_ge
      (fun j ↦ hy_mem j ω) k).le
  have hxStar_closed : xStar ∈ Metric.closedBall 0 (sgdRadius x₀ a R₀) :=
    Metric.isClosed_closedBall.mem_of_tendsto hψ_lim (Eventually.of_forall fun j ↦ hx_closed (ψ j))
  have hcont_at : ContinuousAt (gradient (fun z ↦ ∫ y', f z y' ∂μ)) xStar :=
    hgradF_cont.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hr hxStar_closed))
  exact tendsto_nhds_unique (hcont_at.tendsto.comp hψ_lim) (hω.comp hψ_mono.tendsto_atTop)

section GlobalConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ} {ρ : ℝ≥0∞}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure μ]
  (hμ : μ (Metric.eball 0 ρ) = 1)
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
  {a : ℕ → ℝ} {R₀ φ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
  {y : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
  (ha_pos : ∀ k, 0 < a k) (ha_ns : ¬ Summable a) (ha_sq : Summable (fun k ↦ a k ^ 2))
  (hR₀ : 0 < R₀)
  (hf_meas : ∀ x, AEStronglyMeasurable (fun y' ↦ f x y') μ)
  (hf_c1 : ∀ y' ∈ Metric.eball 0 ρ, ContDiff ℝ 1 (fun x ↦ f x y'))
  (hf_bdd : ∀ r : ℝ, 0 < r →
    ∃ C₀ : ℝ, ∀ x ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ, |f x y'| ≤ C₀)
  (hgrad_bdd : ∀ r : ℝ, 0 < r →
    ∃ C₁ : ℝ, ∀ x ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun z ↦ f z y') x‖ ≤ C₁)
  (hgrad_lip : ∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 < M ∧
    ∀ x ∈ Metric.ball 0 r, ∀ x' ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 ρ,
      ‖gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x'‖ ≤ M * ‖x - x'‖)
  (hcoer : ∀ x, R₀ ≤ ‖x‖ → ∀ y' ∈ Metric.eball 0 ρ,
    0 ≤ ⟪x, gradient (fun z ↦ f z y') x⟫_ℝ)
  (hφ_pos : 0 < φ) (hφ_ge : sgdGradSup f (sgdRadius x₀ a R₀) ρ ≤ φ)
  (hy_meas : ∀ k, Measurable (y k)) (hy_mem : ∀ k ω, y k ω ∈ Metric.eball 0 ρ)
  (hy_indep : iIndepFun y P) (hy_map : ∀ k, Measure.map (y k) P = μ)

include hμ ha_pos ha_ns ha_sq hR₀ hf_meas hf_c1 hf_bdd hgrad_bdd hgrad_lip hcoer hφ_pos hφ_ge
  hy_meas hy_mem hy_indep hy_map

/-- Almost-sure convergence of stochastic gradient descent for `F(x) = ∫ y', f x y' ∂μ`:
1. `{F(x_k)}` converges almost surely to a finite limit;
2. `{∇ F(x_k)}` converges almost surely to `0`;
3. every limit point `xStar` of `{x_k}` satisfies `∇ F(xStar) = 0` almost surely.
Note that `0 < ρ` holds automatically from `hμ : μ (Metric.eball 0 ρ) = 1` via
`pos_of_measure_eball_eq_one`. -/
theorem sgd_convergence :
    (∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k ↦ ∫ y', f (sgdIter f a φ (fun j ↦ y j ω) x₀ k) y' ∂μ) atTop (𝓝 L)) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun k ↦ gradient (fun z ↦ ∫ y', f z y' ∂μ)
        (sgdIter f a φ (fun j ↦ y j ω) x₀ k)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ sgdIter f a φ (fun j ↦ y j ω) x₀ k) →
        gradient (fun z ↦ ∫ y', f z y' ∂μ) xStar = 0) := by
  let r := sgdRadius x₀ a R₀ + 1
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (sgdRadius_nonneg x₀ a R₀) one_pos
  exact sgd_convergence_of_radius hμ ha_pos ha_ns ha_sq hR₀ (lt_add_one _) hf_meas
    (fun y' hy' ↦ (hf_c1 y' hy').contDiffOn) (hf_bdd r hr_pos) (hgrad_bdd r hr_pos)
    (hgrad_lip r hr_pos) hcoer hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map

/-- Almost-sure convergence of stochastic gradient descent stated directly in terms of
`sgdExpectedObj μ ρ f` (`F(x) = ∫ y' in Metric.eball 0 ρ, f x y' ∂μ`):
1. `{sgdExpectedObj μ ρ f (x_k)}` converges almost surely to a finite limit;
2. `{∇ (sgdExpectedObj μ ρ f) (x_k)}` converges almost surely to `0`;
3. every limit point `xStar` of `{x_k}` satisfies `∇ (sgdExpectedObj μ ρ f) xStar = 0` almost
   surely.
Note that `0 < ρ` holds automatically from `hμ : μ (Metric.eball 0 ρ) = 1` via
`pos_of_measure_eball_eq_one`. -/
theorem sgd_convergence_expectedObj :
    (∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun k ↦ sgdExpectedObj μ ρ f (sgdIter f a φ (fun j ↦ y j ω) x₀ k)) atTop (𝓝 L)) ∧
    (∀ᵐ ω ∂P,
      Tendsto (fun k ↦ gradient (sgdExpectedObj μ ρ f)
        (sgdIter f a φ (fun j ↦ y j ω) x₀ k)) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∀ xStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt xStar atTop (fun k ↦ sgdIter f a φ (fun j ↦ y j ω) x₀ k) →
        gradient (sgdExpectedObj μ ρ f) xStar = 0) := by
  have hF : sgdExpectedObj μ ρ f = fun z ↦ ∫ y', f z y' ∂μ :=
    funext (sgdExpectedObj_eq_integral hμ f)
  rw [hF]
  exact sgd_convergence hμ ha_pos ha_ns ha_sq hR₀ hf_meas hf_c1 hf_bdd hgrad_bdd hgrad_lip hcoer
    hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map

end GlobalConvergence

end MainTheorems

/-! ### Non-degenerate joint-satisfiability witness -/

section Witness

private lemma norm_le_one_of_mem_eball_one {m : ℕ} {y' : EuclideanSpace ℝ (Fin m)}
    (hy' : y' ∈ Metric.eball 0 1) : ‖y'‖ ≤ 1 := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one] at hy'
  exact ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hy').le

private lemma norm_euclideanSpace_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Concrete non-degenerate joint-satisfiability witness for `sgd_convergence` on
`EuclideanSpace ℝ (Fin 1)` with quadratic loss `f x y' = ‖x - y'‖ ^ 2`, radius `ρ = 1`, the
non-Dirac two-point probability measure
`μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac y₁`
(`y₁ = WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)`), Robbins–Monro harmonic step sizes
`a k = 1 / ((k : ℝ) + 1)`, nonzero initial iterate `x₀ ≠ 0`, and infinite product sample space
`Ω = ℕ → ↥(Metric.eball (0 : EuclideanSpace ℝ (Fin 1)) 1)`. -/
theorem exists_sgd_convergence_witness :
    let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac y₁
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x y' ↦ ‖x - y'‖ ^ 2
    let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let Ω : Type := ℕ → ↥(Metric.eball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure μ)
      (y : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (R₀ φ : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      μ (Metric.eball 0 1) = 1 ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), μ ≠ Measure.dirac z) ∧
      x₀ ≠ 0 ∧
      (∀ k, 0 < a k) ∧ ¬ Summable a ∧ Summable (fun k ↦ a k ^ 2) ∧
      0 < R₀ ∧
      (∀ x, AEStronglyMeasurable (fun y' ↦ f x y') μ) ∧
      (∀ y' ∈ Metric.eball 0 1, ContDiff ℝ 1 (fun x ↦ f x y')) ∧
      (∀ r : ℝ, 0 < r → ∃ C₀ : ℝ, ∀ x ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 1, |f x y'| ≤ C₀) ∧
      (∀ r : ℝ, 0 < r → ∃ C₁ : ℝ, ∀ x ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 1,
        ‖gradient (fun z ↦ f z y') x‖ ≤ C₁) ∧
      (∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Metric.ball 0 r, ∀ x' ∈ Metric.ball 0 r,
        ∀ y' ∈ Metric.eball 0 1,
          ‖gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x'‖ ≤ M * ‖x - x'‖) ∧
      (∀ x, R₀ ≤ ‖x‖ → ∀ y' ∈ Metric.eball 0 1, 0 ≤ ⟪x, gradient (fun z ↦ f z y') x⟫_ℝ) ∧
      0 < φ ∧ sgdGradSup f (sgdRadius x₀ a R₀) 1 ≤ φ ∧
      (∀ k, Measurable (y k)) ∧ (∀ k ω, y k ω ∈ Metric.eball 0 1) ∧
      iIndepFun y P ∧ (∀ k, Measure.map (y k) P = μ) ∧
      (∀ᵐ ω ∂P, ∃ L : ℝ,
        Tendsto (fun k ↦ sgdExpectedObj μ 1 f (sgdIter f a φ (fun j ↦ y j ω) x₀ k)) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun k ↦ gradient (sgdExpectedObj μ 1 f)
          (sgdIter f a φ (fun j ↦ y j ω) x₀ k)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, ∀ xStar : EuclideanSpace ℝ (Fin 1),
        MapClusterPt xStar atTop (fun k ↦ sgdIter f a φ (fun j ↦ y j ω) x₀ k) →
          gradient (sgdExpectedObj μ 1 f) xStar = 0) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let y₁ : E₁ := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let μ : Measure E₁ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac y₁
  let f : E₁ → E₁ → ℝ := fun x y' ↦ ‖x - y'‖ ^ 2
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let B := ↥(Metric.eball (0 : E₁) 1)
  have hy₁_norm : ‖y₁‖ = 1 / 2 := by
    rw [norm_euclideanSpace_fin_one]
    norm_num [y₁]
  have h0_mem : (0 : E₁) ∈ Metric.eball (0 : E₁) 1 := by simp
  have hy₁_mem : y₁ ∈ Metric.eball (0 : E₁) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, hy₁_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  let b₀ : B := ⟨0, h0_mem⟩
  let b₁ : B := ⟨y₁, hy₁_mem⟩
  let ν : Measure B := (2⁻¹ : ℝ≥0∞) • Measure.dirac b₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac b₁
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]
  have hmap_ν : Measure.map Subtype.val ν = μ := by
    dsimp only [ν, μ]
    rw [Measure.map_add _ _ measurable_subtype_coe, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' measurable_subtype_coe b₀,
      Measure.map_dirac' measurable_subtype_coe b₁] <;>
      exact measurable_subtype_coe.aemeasurable
  have hμ_ball : μ (Metric.eball 0 1) = 1 := by
    simp only [μ, add_apply, smul_apply,
      Measure.dirac_apply' _ Metric.isOpen_eball.measurableSet,
      Set.indicator_of_mem h0_mem, Set.indicator_of_mem hy₁_mem, Pi.one_apply, smul_eq_mul,
      mul_one, ENNReal.inv_two_add_inv_two]
  have hμ_non_dirac : ∀ z : E₁, μ ≠ Measure.dirac z := by
    intro z hz
    have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ by
      have hn : ‖y₁‖ = 0 := by simp [h0]
      linarith [hy₁_norm]
    have hval := congrArg (fun m : Measure E₁ ↦ m ({0} : Set E₁)) hz
    have h0_not : y₁ ∉ ({0} : Set E₁) := Set.mem_singleton_iff.not.mpr hy₁_ne
    simp only [μ, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : E₁)),
      Set.indicator_of_mem (Set.mem_singleton (0 : E₁)), Set.indicator_of_notMem h0_not,
      Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at hval
    by_cases hz0 : z = 0
    · subst hz0
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at hval
      have hmul := congrArg ((2 : ℝ≥0∞) * ·) hval
      rw [ENNReal.mul_inv_cancel two_ne_zero (by simp), mul_one] at hmul
      norm_num at hmul
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hz0)] at hval
      have htop : (2 : ℝ≥0∞) = ⊤ := ENNReal.inv_eq_zero.mp hval
      simp at htop
  let P : Measure (ℕ → B) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let y : ℕ → (ℕ → B) → E₁ := fun k ω ↦ (ω k : E₁)
  have hy_meas : ∀ k, Measurable (y k) := fun k ↦
    measurable_subtype_coe.comp (measurable_pi_apply k)
  have hy_mem : ∀ k ω, y k ω ∈ Metric.eball 0 1 := fun k ω ↦ (ω k).2
  have hy_indep : iIndepFun y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ (b : B) ↦ (b : E₁))
      (fun _ ↦ measurable_subtype_coe)
  have hy_map : ∀ k, Measure.map (y k) P = μ := fun k ↦ by
    change Measure.map (Subtype.val ∘ fun ω : ℕ → B ↦ ω k) P = μ
    rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply k)]
    dsimp only [P]
    rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k, hmap_ν]
  have hrm : IsRobbinsMonroStepSize a := isRobbinsMonroStepSize_one_div_succ
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp only [a]; positivity
  have ha_ns : ¬ Summable a := hrm.not_summable
  have ha_sq : Summable (fun k ↦ a k ^ 2) := hrm.summable_sq
  let x₀ : E₁ := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖x₀‖ = 1 := by rw [norm_euclideanSpace_fin_one]; norm_num [x₀]
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hgrad_f : ∀ x y' : E₁, gradient (fun z ↦ f z y') x = (2 : ℝ) • (x - y') :=
    fun x y' ↦ (TauCeti.hasGradientAt_norm_sq_sub y' x).gradient
  have hf_meas : ∀ x : E₁, AEStronglyMeasurable (fun y' ↦ f x y') μ := fun x ↦
    (((continuous_const.sub continuous_id).norm.pow 2) :
      Continuous (fun y' ↦ f x y')).aestronglyMeasurable
  have hf_c1 : ∀ y' ∈ Metric.eball (0 : E₁) 1, ContDiff ℝ 1 (fun x ↦ f x y') := fun y' _ ↦
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hf_bdd : ∀ r : ℝ, 0 < r →
      ∃ C₀ : ℝ, ∀ x ∈ Metric.ball (0 : E₁) r, ∀ y' ∈ Metric.eball 0 1, |f x y'| ≤ C₀ := by
    intro r _
    refine ⟨(r + 1) ^ 2, fun x hx y' hy' ↦ ?_⟩
    have hx_le : ‖x‖ ≤ r := (by simpa only [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < r).le
    have hy_le : ‖y'‖ ≤ 1 := norm_le_one_of_mem_eball_one hy'
    have hsub : ‖x - y'‖ ≤ r + 1 := (norm_sub_le x y').trans (add_le_add hx_le hy_le)
    dsimp only [f]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
  have hgrad_bdd : ∀ r : ℝ, 0 < r →
      ∃ C₁ : ℝ, ∀ x ∈ Metric.ball (0 : E₁) r, ∀ y' ∈ Metric.eball 0 1,
        ‖gradient (fun z ↦ f z y') x‖ ≤ C₁ := by
    intro r _
    refine ⟨2 * (r + 1), fun x hx y' hy' ↦ ?_⟩
    have hx_le : ‖x‖ ≤ r := (by simpa only [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < r).le
    have hy_le : ‖y'‖ ≤ 1 := norm_le_one_of_mem_eball_one hy'
    rw [hgrad_f, norm_smul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le x y').trans (add_le_add hx_le hy_le)) zero_le_two
  have hgrad_lip : ∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 < M ∧
      ∀ x ∈ Metric.ball (0 : E₁) r, ∀ x' ∈ Metric.ball 0 r, ∀ y' ∈ Metric.eball 0 1,
        ‖gradient (fun w ↦ f w y') x - gradient (fun w ↦ f w y') x'‖ ≤ M * ‖x - x'‖ := by
    intro _ _
    refine ⟨2, zero_lt_two, fun x _ x' _ y' _ ↦ ?_⟩
    rw [hgrad_f, hgrad_f, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg zero_le_two]
  have hcoer : ∀ x : E₁, 1 ≤ ‖x‖ → ∀ y' ∈ Metric.eball 0 1,
      0 ≤ ⟪x, gradient (fun z ↦ f z y') x⟫_ℝ := by
    intro x hx y' hy'
    have hy_le : ‖y'‖ ≤ 1 := norm_le_one_of_mem_eball_one hy'
    rw [hgrad_f, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪x, y'⟫_ℝ ≤ ‖x‖ * ‖y'‖ := real_inner_le_norm x y'
    have hmul : ‖x‖ * ‖y'‖ ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    linarith
  let R₁ := sgdRadius x₀ a 1
  have hR₁_pos : 0 < R₁ := sgdRadius_pos x₀ one_pos (fun k ↦ (ha_pos k).le) ha_sq
  let φ : ℝ := 2 * (R₁ + 1) + 1
  have hφ_pos : 0 < φ := by dsimp only [φ]; linarith
  have hφ_ge : sgdGradSup f R₁ 1 ≤ φ := by
    rw [sgdGradSup_def]
    refine csSup_le ⟨0, (0, 0), ⟨Metric.mem_ball_self hR₁_pos, h0_mem⟩, ?_⟩ ?_
    · dsimp only
      rw [hgrad_f]
      simp
    · rintro _ ⟨⟨x, y'⟩, ⟨hx, hy'⟩, rfl⟩
      dsimp only at hx hy' ⊢
      have hx_le : ‖x‖ ≤ R₁ :=
        (by simpa only [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < R₁).le
      have hy_le : ‖y'‖ ≤ 1 := norm_le_one_of_mem_eball_one hy'
      rw [hgrad_f, norm_smul, Real.norm_of_nonneg zero_le_two]
      have hsub : ‖x - y'‖ ≤ R₁ + 1 := (norm_sub_le x y').trans (add_le_add hx_le hy_le)
      dsimp only [φ]
      linarith
  have hconv := sgd_convergence_expectedObj hμ_ball ha_pos ha_ns ha_sq one_pos hf_meas hf_c1
    hf_bdd hgrad_bdd hgrad_lip hcoer hφ_pos hφ_ge hy_meas hy_mem hy_indep hy_map
  exact ⟨P, inferInstance, hμ_prob, y, 1, φ, x₀, hμ_ball, hμ_non_dirac, hx₀_ne, ha_pos, ha_ns,
    ha_sq, one_pos, hf_meas, hf_c1, hf_bdd, hgrad_bdd, hgrad_lip, hcoer, hφ_pos, hφ_ge, hy_meas,
    hy_mem, hy_indep, hy_map, hconv.1, hconv.2.1, hconv.2.2⟩

end Witness

end Papers.arxiv_2104_00539
