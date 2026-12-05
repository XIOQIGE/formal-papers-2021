module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaine Chen, Nico Temme, "A distribution
   function from population genetics statistics using Stirling numbers of the first kind:
   Asymptotics, inversion and numerical evaluation", arXiv:2111.11221,
   https://arxiv.org/abs/2111.11221, DOI: https://doi.org/10.1090/mcom/3711. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11221.ContourRemainder
public import Mathlib.Analysis.SpecialFunctions.Stirling

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Complete Asymptotic Expansion and Saddle-Point Contour Bounds

This module formalizes the complex-phase incomplete-beta and $f(t)$ contour representations
(``, ``), Section 2/Figure 1 boundary and monotonicity
properties of $S'_{n,m}(\theta)$ and $T'_{n,m}(\theta)$ (``,
``), the full recursive integration-by-parts expansion of Theorem 5.1
(``, ``–``), and a universal saddle-point
circle-integral bound for the kernel $((t + 1)^n / t^m)$ on $|t| = t_0 = m / (n - m)$, following
Swaine L. Chen and Nico M. Temme (`arXiv:2111.11221v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_11221.regularizedIncompleteBeta_eq_complexChi_circleIntegral` /
  `stirlingSumS_succ_eq_temmeF_circleIntegral`: Section 3 contour identities via $\chi(\tau)$
  and $f(t)$.
* `Papers.arxiv_2111_11221.stirlingSumS_zero_one` / `stirlingSumT_diag_and_init_values` /
  `stirlingSumS_antitone_m` / `stirlingSumS_succ_m_lt`: Section 2 and Figure 1 boundary values,
  complementary table entries, and monotonicity in $m$.
* `Papers.arxiv_2111_11221.circleIntegral_saddleKernel_mul_temmeCoeffG_step` /
  `remainderR_eq_asymptoticExpansion` / `remainderR_eq_leading_add_one` /
  `norm_remainderR_sub_truncation_le`: Theorem 5.1 integration-by-parts asymptotic expansion and
  truncation remainder bound.
* `Papers.arxiv_2111_11221.norm_circleIntegral_saddleKernel_le`: universal Gaussian-plus-Stirling
  saddle-point bound on $|t| = t_0$.

## Source correspondence

* `SumAsy02-Rev.tex`, ``, ``,
  ``, ``, ``, ``,
  ``–`` (`arXiv:2111.11221v1`).

## Formalization Notes

* Line 175 of `SumAsy02-Rev.tex` remarks that $S'_{n,0}(\theta) = S'_{n,1}(\theta) = 1$ for
  $n = 0, 1$, whereas $S'_{0,1}(\theta) = 0$ (`stirlingSumS_zero_one`; $S'_{n,1}(\theta) = 1$
  holds for $n \ge 1$).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11221

open Filter MeasureTheory Topology

/-! ### Section 3 contour identities with `χ(τ)` (``, ``) -/

private lemma two_pi_I_ne_zero' : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma natCast_sub_ne_zero' {n m : ℕ} (hmn : m < n) : (n : ℂ) - (m : ℂ) ≠ 0 := by
  have h : (0 : ℝ) < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmn)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.ofReal_ne_zero]
  exact h.ne'

private lemma sphere_zero_ne_zero' {r : ℝ} (hr : 0 < r) {t : ℂ}
    (ht : t ∈ Metric.sphere (0 : ℂ) r) : t ≠ 0 := by
  intro h0
  subst h0
  rw [Metric.mem_sphere, dist_zero_right, norm_zero] at ht
  exact hr.ne ht

private lemma exp_neg_chi_eq (n m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Complex.exp (-(chi n m τ : ℂ)) = (τ : ℂ) ^ m / (1 + (τ : ℂ)) ^ n := by
  rw [chi_def, show -(((n : ℝ) * Real.log (τ + 1) - (m : ℝ) * Real.log τ : ℝ) : ℂ) =
      (m : ℂ) * (Real.log τ : ℂ) - (n : ℂ) * (Real.log (τ + 1) : ℂ) by push_cast; ring,
    Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp, Real.exp_log hτ,
    Real.exp_log (by linarith : 0 < τ + 1)]
  push_cast
  rw [add_comm (1 : ℂ) (τ : ℂ)]

/-- Contour representation of the regularized incomplete beta function in terms of the complex
exponential `exp (-χ(τ))` for `1 ≤ m ≤ n` and `0 < τ < σ` (``). -/
theorem regularizedIncompleteBeta_eq_complexChi_circleIntegral {n m : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) {τ σ : ℝ} (hτ : 0 < τ) (hτσ : τ < σ) :
    ((TauCeti.regularizedIncompleteBeta m ((n : ℝ) - m + 1) (τ / (1 + τ)) : ℝ) : ℂ) =
      (Complex.exp (-(chi n m τ : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * (1 / (t - (τ : ℂ))) := by
  rw [exp_neg_chi_eq n m hτ]
  exact regularizedIncompleteBeta_eq_circleIntegral_gt hm hmn hτ hτσ

/-- Transformed pole-carrying contour representation of `S'_{n+1,m+1}(θ)` in terms of `temmeF`
on any circle `C(0, σ)` enclosing `τ = tauParam n m θ` inside `temmeGDomain n m θ`
(``). -/
theorem stirlingSumS_succ_eq_temmeF_circleIntegral {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {θ σ : ℝ} (hθ : 0 < θ) (hτσ : tauParam n m θ < σ)
    (hdom : Metric.closedBall (0 : ℂ) σ ⊆ temmeGDomain n m θ) :
    ((stirlingSumS (n + 1) (m + 1) θ : ℝ) : ℂ) =
      (Complex.exp (-(chi n m (tauParam n m θ) : ℂ)) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * temmeF n m θ t := by
  set τ := tauParam n m θ
  have hτ : 0 < τ := (tauParam_spec hm hmn hθ).1
  have hσ : 0 < σ := hτ.trans hτσ
  have hsplit := (stirlingSumS_succ_and_T_succ_eq_incompleteBeta_add_remainderR hm hmn hθ).2.2.1
  have hbeta := regularizedIncompleteBeta_eq_complexChi_circleIntegral hm hmn.le hτ hτσ
  have hrem := remainderR_eq_circleIntegral hm hmn hθ hσ hdom
  have hτ_ne : ∀ t ∈ Metric.sphere (0 : ℂ) σ, t ≠ (τ : ℂ) := fun t ht heq ↦ by
    rw [heq, mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hτ.le] at ht
    exact hτσ.ne ht
  have hcongr : Set.EqOn
      (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * temmeF n m θ t)
      (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * temmeG n m θ t +
        ((t + 1) ^ n / t ^ m) * (1 / (t - (τ : ℂ))))
      (Metric.sphere (0 : ℂ) σ) := fun t ht ↦ by
    dsimp only; rw [temmeG_of_ne n m θ (hτ_ne t ht)]; ring
  have hint_G : CircleIntegrable (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * temmeG n m θ t) 0 σ := by
    refine ContinuousOn.circleIntegrable hσ.le fun t ht ↦ ?_
    have ht_ne := sphere_zero_ne_zero' hσ ht
    exact ((((analyticAt_id.add analyticAt_const).pow n).div (analyticAt_id.pow m)
      (pow_ne_zero m ht_ne)).mul
      (analyticOnNhd_temmeG hm hmn hθ t
        (hdom (Metric.sphere_subset_closedBall ht)))).continuousAt.continuousWithinAt
  have hint_pole : CircleIntegrable
      (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * (1 / (t - (τ : ℂ)))) 0 σ := by
    refine ContinuousOn.circleIntegrable hσ.le fun t ht ↦ ?_
    have ht_ne := sphere_zero_ne_zero' hσ ht
    exact ((((continuousAt_id.add continuousAt_const).pow n).div (continuousAt_id.pow m)
      (pow_ne_zero m ht_ne)).mul (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (hτ_ne t ht)))).continuousWithinAt
  rw [hsplit, Complex.ofReal_add, hbeta, hrem, circleIntegral.integral_congr hσ.le hcongr,
    circleIntegral.integral_add hint_G hint_pole]
  ring

/-! ### Section 2 and Figure 1 boundary values, `T'_{n,m}`, and `m`-monotonicity -/

/-- Exact value `S'_{0,1}(θ) = 0` for `θ > 0` (clarifying `SumAsy02-Rev.tex:175`). -/
theorem stirlingSumS_zero_one {θ : ℝ} (hθ : 0 < θ) : stirlingSumS 0 1 θ = 0 := by
  have hT : stirlingSumT 0 1 θ = 1 := by
    rw [stirlingSumT_eq_sum_stirlingFirst, Finset.range_one, Finset.sum_singleton,
      Nat.stirlingFirst_self, Nat.cast_one, pow_zero, mul_one, ascPochhammer_zero,
      Polynomial.eval_one, div_one]
  linarith [stirlingSumT_eq_one_sub 0 1 hθ]

/-- Diagonal formula `T'_{n+1,n+1}(θ) = 1 - θ^{n+1} / (θ)_{n+1}` and initial values of `T'_{n,m}`
for `0 ≤ m ≤ n ≤ 2` (`θ > 0`). -/
theorem stirlingSumT_diag_and_init_values {θ : ℝ} (hθ : 0 < θ) :
    (∀ n : ℕ,
      stirlingSumT (n + 1) (n + 1) θ =
        1 - θ ^ (n + 1) / (ascPochhammer ℝ (n + 1)).eval θ) ∧
      stirlingSumT 0 0 θ = 0 ∧ stirlingSumT 1 0 θ = 0 ∧ stirlingSumT 1 1 θ = 0 ∧
      stirlingSumT 2 0 θ = 0 ∧ stirlingSumT 2 1 θ = 0 ∧ stirlingSumT 2 2 θ = 1 / (θ + 1) := by
  have hinit := stirlingSumS_init_values hθ
  refine ⟨fun n ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stirlingSumT_eq_one_sub (n + 1) (n + 1) hθ, (stirlingSumS_rec n hθ).2]
  · rw [stirlingSumT_eq_one_sub 0 0 hθ, hinit.1, sub_self]
  · rw [stirlingSumT_eq_one_sub 1 0 hθ, hinit.2.1, sub_self]
  · rw [stirlingSumT_eq_one_sub 1 1 hθ, hinit.2.2.1, sub_self]
  · rw [stirlingSumT_eq_one_sub 2 0 hθ, hinit.2.2.2.1, sub_self]
  · rw [stirlingSumT_eq_one_sub 2 1 hθ, hinit.2.2.2.2.1, sub_self]
  · rw [stirlingSumT_eq_one_sub 2 2 hθ, hinit.2.2.2.2.2]
    have hθ1 : θ + 1 ≠ 0 := by linarith
    field_simp; ring

private lemma stirlingFirst_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    0 < Nat.stirlingFirst n m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp [Nat.stirlingFirst_self]
    · by_cases hm1 : m = 1
      · subst hm1; rw [Nat.stirlingFirst_one_right]; exact Nat.factorial_pos n
      · rw [Nat.stirlingFirst_succ_left n m (by omega)]
        exact Nat.add_pos_right _ (ih (by omega) (by omega))

/-- Monotone non-increase of `m ↦ S'_{n,m}(θ)` on `ℕ` for `θ > 0` (``). -/
theorem stirlingSumS_antitone_m (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Antitone (fun m ↦ stirlingSumS n m θ) := by
  intro m₁ m₂ hm
  dsimp only
  rw [stirlingSumS_eq_sum_stirlingFirst, stirlingSumS_eq_sum_stirlingFirst]
  refine div_le_div_of_nonneg_right ?_ (ascPochhammer_pos n θ hθ).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hm)
    fun _ _ _ ↦ by positivity

/-- Strict single-step decrease `S'_{n,m+1}(θ) < S'_{n,m}(θ)` for `1 ≤ m ≤ n` and `θ > 0`
(``). -/
theorem stirlingSumS_succ_m_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    stirlingSumS n (m + 1) θ < stirlingSumS n m θ := by
  rw [stirlingSumS_eq_sum_stirlingFirst, stirlingSumS_eq_sum_stirlingFirst]
  refine div_lt_div_of_pos_right ?_ (ascPochhammer_pos n θ hθ)
  have hIcc : Finset.Icc m n = insert m (Finset.Icc (m + 1) n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hm_not : m ∉ Finset.Icc (m + 1) n := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hm_not, lt_add_iff_pos_left]
  exact mul_pos (Nat.cast_pos.mpr (stirlingFirst_pos hm hmn)) (pow_pos hθ m)

/-- Strict antitone decrease of `m ↦ S'_{n,m}(θ)` on `1 ≤ m ≤ n` for `θ > 0`
(``). -/
theorem strictAntiOn_stirlingSumS_m (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    StrictAntiOn (fun m ↦ stirlingSumS n m θ) (Set.Icc 1 n) := fun _ hm₁ _ _ hlt ↦
  (stirlingSumS_antitone_m n hθ hlt).trans_lt (stirlingSumS_succ_m_lt hm₁.1 hm₁.2 hθ)

/-! ### Theorem 5.1 (``, ``–``) -/

private lemma hasDerivAt_saddleKernel_mul_aux {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ σ : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hdom : Metric.closedBall (0 : ℂ) σ ⊆ temmeGDomain n m θ)
    (k : ℕ) {t : ℂ} (ht : t ∈ Metric.sphere (0 : ℂ) σ) :
    HasDerivAt
      (fun w : ℂ ↦ ((w + 1) ^ n / w ^ m) * (w * (1 + w) * temmeCoeffH n m θ k w))
      (((n : ℂ) - (m : ℂ)) * (((t + 1) ^ n / t ^ m) *
          ((t - (saddlePointT0 n m : ℂ)) * temmeCoeffH n m θ k t)) -
        ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ (k + 1) t) t := by
  set t₀ : ℂ := (saddlePointT0 n m : ℂ)
  set Q : ℂ → ℂ := fun w ↦ w * (1 + w) * temmeCoeffH n m θ k w
  have htm_ne : t ^ m ≠ 0 := pow_ne_zero m (sphere_zero_ne_zero' hσ ht)
  have hH_an :=
    analyticOnNhd_temmeCoeffH hm hmn hθ k t (hdom (Metric.sphere_subset_closedBall ht))
  have hQ_an : AnalyticAt ℂ Q t :=
    (analyticAt_id.mul (analyticAt_const.add analyticAt_id)).mul hH_an
  have hQ_deriv : HasDerivAt Q (-temmeCoeffG n m θ (k + 1) t) t := by
    have hd := hQ_an.differentiableAt.hasDerivAt
    rwa [show deriv Q t = -temmeCoeffG n m θ (k + 1) t by rw [temmeCoeffG_succ]; ring] at hd
  have hnum : HasDerivAt (fun w : ℂ ↦ (w + 1) ^ n) ((n : ℂ) * (t + 1) ^ (n - 1) * 1) t :=
    ((hasDerivAt_id' t).add_const 1).fun_pow n
  have hden : HasDerivAt (fun w : ℂ ↦ w ^ m) ((m : ℂ) * t ^ (m - 1)) t := by
    simpa using (hasDerivAt_id' t).fun_pow m
  refine ((hnum.fun_div hden htm_ne).mul hQ_deriv).congr_deriv ?_
  have hn_pow : (t + 1) ^ n = (t + 1) ^ (n - 1) * (1 + t) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    rw [hd, Nat.add_sub_cancel, pow_succ, add_comm t 1]
  have hm_pow : t ^ m = t ^ (m - 1) * t := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hm
    rw [hd, Nat.add_sub_cancel, pow_succ]
  have hnm_ne := natCast_sub_ne_zero' hmn
  have ht₀_eq : t₀ = (m : ℂ) / ((n : ℂ) - (m : ℂ)) := by
    simp only [t₀, saddlePointT0_def]; push_cast; rfl
  dsimp only [Q]
  rw [ht₀_eq, mul_one]
  have halg1 : ((n : ℂ) * (t + 1) ^ (n - 1) * t ^ m - (t + 1) ^ n * ((m : ℂ) * t ^ (m - 1))) *
      (t * (1 + t)) = ((n : ℂ) * t - (m : ℂ) * (1 + t)) * (t + 1) ^ n * t ^ m := by
    calc ((n : ℂ) * (t + 1) ^ (n - 1) * t ^ m - (t + 1) ^ n * ((m : ℂ) * t ^ (m - 1))) *
          (t * (1 + t))
        = (n : ℂ) * t * ((t + 1) ^ (n - 1) * (1 + t)) * t ^ m -
            (m : ℂ) * (1 + t) * (t + 1) ^ n * (t ^ (m - 1) * t) := by ring
      _ = ((n : ℂ) * t - (m : ℂ) * (1 + t)) * (t + 1) ^ n * t ^ m := by
          rw [← hn_pow, ← hm_pow]; ring
  calc ((n : ℂ) * (t + 1) ^ (n - 1) * t ^ m - (t + 1) ^ n * ((m : ℂ) * t ^ (m - 1))) /
        (t ^ m) ^ 2 * (t * (1 + t) * temmeCoeffH n m θ k t) +
        ((t + 1) ^ n / t ^ m) * -temmeCoeffG n m θ (k + 1) t
      = (((n : ℂ) * (t + 1) ^ (n - 1) * t ^ m - (t + 1) ^ n * ((m : ℂ) * t ^ (m - 1))) *
          (t * (1 + t))) / (t ^ m) ^ 2 * temmeCoeffH n m θ k t -
          ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ (k + 1) t := by ring
    _ = (((n : ℂ) * t - (m : ℂ) * (1 + t)) * (t + 1) ^ n * t ^ m) / (t ^ m) ^ 2 *
          temmeCoeffH n m θ k t - ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ (k + 1) t := by
        rw [halg1]
    _ = ((n : ℂ) - (m : ℂ)) * (((t + 1) ^ n / t ^ m) *
          ((t - (m : ℂ) / ((n : ℂ) - (m : ℂ))) * temmeCoeffH n m θ k t)) -
          ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ (k + 1) t := by
        field_simp; ring

/-- Integration-by-parts step for Theorem 5.1 (``–``). -/
theorem circleIntegral_saddleKernel_mul_temmeCoeffG_step {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (hdom : Metric.closedBall (0 : ℂ) σ ⊆ temmeGDomain n m θ) (k : ℕ) :
    (∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ k t) =
      2 * (Real.pi : ℂ) * Complex.I * (n.choose (m - 1) : ℂ) *
          temmeCoeffG n m θ k (saddlePointT0 n m : ℂ) +
        (1 / ((n : ℂ) - (m : ℂ))) *
          ∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ (k + 1) t := by
  set t₀ : ℂ := (saddlePointT0 n m : ℂ)
  have hnm_ne := natCast_sub_ne_zero' hmn
  have hker_cont : ContinuousOn (fun t : ℂ ↦ (t + 1) ^ n / t ^ m) (Metric.sphere (0 : ℂ) σ) :=
    ((continuousOn_id.add continuousOn_const).pow n).div (continuousOn_id.pow m)
      fun t ht ↦ pow_ne_zero m (sphere_zero_ne_zero' hσ ht)
  have hint_const : CircleIntegrable
      (fun t : ℂ ↦ temmeCoeffG n m θ k t₀ * ((t + 1) ^ n / t ^ m)) 0 σ :=
    (continuousOn_const.mul hker_cont).circleIntegrable hσ.le
  have hint_H : CircleIntegrable
      (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * ((t - t₀) * temmeCoeffH n m θ k t)) 0 σ :=
    (hker_cont.mul ((continuousOn_id.sub continuousOn_const).mul fun t ht ↦
      (analyticOnNhd_temmeCoeffH hm hmn hθ k t
        (hdom (Metric.sphere_subset_closedBall ht))).continuousAt.continuousWithinAt)
      ).circleIntegrable hσ.le
  have hint_Gk1 : CircleIntegrable
      (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ (k + 1) t) 0 σ :=
    (hker_cont.mul fun t ht ↦
      (analyticOnNhd_temmeCoeffG hm hmn hθ (k + 1) t
        (hdom (Metric.sphere_subset_closedBall ht))).continuousAt.continuousWithinAt
      ).circleIntegrable hσ.le
  have hsplit : (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ k t) =
      fun t : ℂ ↦ temmeCoeffG n m θ k t₀ * ((t + 1) ^ n / t ^ m) +
        ((t + 1) ^ n / t ^ m) * ((t - t₀) * temmeCoeffH n m θ k t) := by
    funext t
    have hsub := sub_smul_dslope (temmeCoeffG n m θ k) t₀ t
    rw [← temmeCoeffH_def, smul_eq_mul] at hsub
    rw [show temmeCoeffG n m θ k t = temmeCoeffG n m θ k t₀ + (t - t₀) * temmeCoeffH n m θ k t by
      linear_combination -hsub]
    ring
  have hibp_zero :
      (∮ t in C(0, σ),
        ((n : ℂ) - (m : ℂ)) * (((t + 1) ^ n / t ^ m) *
          ((t - t₀) * temmeCoeffH n m θ k t)) -
        ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ (k + 1) t) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hσ.le fun t ht ↦
      (hasDerivAt_saddleKernel_mul_aux hm hmn hθ hσ hdom k ht).hasDerivWithinAt
  have hint_Hm : CircleIntegrable
      (fun t : ℂ ↦ ((n : ℂ) - (m : ℂ)) * (((t + 1) ^ n / t ^ m) *
        ((t - t₀) * temmeCoeffH n m θ k t))) 0 σ := by
    simpa [smul_eq_mul] using hint_H.const_fun_smul (a := (n : ℂ) - (m : ℂ))
  rw [circleIntegral.integral_sub hint_Hm hint_Gk1,
    circleIntegral.integral_const_mul, sub_eq_zero] at hibp_zero
  have hibp : (∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * ((t - t₀) * temmeCoeffH n m θ k t)) =
      (1 / ((n : ℂ) - (m : ℂ))) *
        ∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ (k + 1) t := by
    apply mul_left_cancel₀ hnm_ne
    rw [hibp_zero]; field_simp
  have hchoose := choose_pred_eq_circleIntegral n hm hσ
  have hpi := two_pi_I_ne_zero'
  have hker_int : (∮ t in C(0, σ), (t + 1) ^ n / t ^ m) =
      2 * (Real.pi : ℂ) * Complex.I * (n.choose (m - 1) : ℂ) := by
    calc (∮ t in C(0, σ), (t + 1) ^ n / t ^ m)
        = (2 * (Real.pi : ℂ) * Complex.I) *
            ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ t in C(0, σ), (t + 1) ^ n / t ^ m) := by
          field_simp
      _ = 2 * (Real.pi : ℂ) * Complex.I * (n.choose (m - 1) : ℂ) := by rw [← hchoose]
  rw [hsplit, circleIntegral.integral_add hint_const hint_H, circleIntegral.integral_const_mul,
    hker_int, hibp]
  ring

/-- Theorem 5.1 (``, ``): complete finite asymptotic expansion
of `R'_{n+1,m+1}(θ)` to order `N` with exact remainder contour integral. -/
theorem remainderR_eq_asymptoticExpansion (N : ℕ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (hdom : Metric.closedBall (0 : ℂ) σ ⊆ temmeGDomain n m θ) :
    ((remainderR n m θ : ℝ) : ℂ) =
      Complex.exp (-(chi n m (tauParam n m θ) : ℂ)) * (n.choose (m - 1) : ℂ) *
          ∑ k ∈ Finset.range N, temmeCoeffG n m θ k (saddlePointT0 n m : ℂ) /
            ((n : ℂ) - (m : ℂ)) ^ k +
        (Complex.exp (-(chi n m (tauParam n m θ) : ℂ)) /
          (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) - (m : ℂ)) ^ N)) *
          ∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ N t := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero, mul_one,
      temmeCoeffG_zero]
    exact remainderR_eq_circleIntegral hm hmn hθ hσ hdom
  | succ N ih =>
    have hstep := circleIntegral_saddleKernel_mul_temmeCoeffG_step hm hmn hθ hσ hdom N
    have hnm_ne := natCast_sub_ne_zero' hmn
    have hpi := two_pi_I_ne_zero'
    rw [ih, hstep, Finset.sum_range_succ, pow_succ]
    field_simp; ring

/-- First-step asymptotic expansion `N = 1` of Theorem 5.1 (``). -/
theorem remainderR_eq_leading_add_one {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ σ : ℝ}
    (hθ : 0 < θ) (hσ : 0 < σ) (hdom : Metric.closedBall (0 : ℂ) σ ⊆ temmeGDomain n m θ) :
    ((remainderR n m θ : ℝ) : ℂ) =
      temmeG n m θ (saddlePointT0 n m : ℂ) *
          Complex.exp (-(chi n m (tauParam n m θ) : ℂ)) * (n.choose (m - 1) : ℂ) +
        (Complex.exp (-(chi n m (tauParam n m θ) : ℂ)) /
          (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) - (m : ℂ)))) *
          ∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ 1 t := by
  have h1 := remainderR_eq_asymptoticExpansion 1 hm hmn hθ hσ hdom
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one, pow_one,
    temmeCoeffG_zero] at h1
  rw [h1]; ring

/-- Explicit remainder norm bound for the `N`-term asymptotic expansion over `Metric.sphere 0 σ`
(``). -/
theorem norm_remainderR_sub_truncation_le (N : ℕ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {θ σ M : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (hdom : Metric.closedBall (0 : ℂ) σ ⊆ temmeGDomain n m θ)
    (hM : ∀ t ∈ Metric.sphere (0 : ℂ) σ, ‖temmeCoeffG n m θ N t‖ ≤ M) :
    ‖((remainderR n m θ : ℝ) : ℂ) -
        Complex.exp (-(chi n m (tauParam n m θ) : ℂ)) * (n.choose (m - 1) : ℂ) *
          ∑ k ∈ Finset.range N, temmeCoeffG n m θ k (saddlePointT0 n m : ℂ) /
            ((n : ℂ) - (m : ℂ)) ^ k‖ ≤
      Real.exp (-chi n m (tauParam n m θ)) * ((σ + 1) ^ n / σ ^ (m - 1)) * M /
        ((n : ℝ) - (m : ℝ)) ^ N := by
  have hσ_mem : (σ : ℂ) ∈ Metric.sphere (0 : ℂ) σ := by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hσ.le]
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM (σ : ℂ) hσ_mem)
  have hdiff : ((remainderR n m θ : ℝ) : ℂ) -
      Complex.exp (-(chi n m (tauParam n m θ) : ℂ)) * (n.choose (m - 1) : ℂ) *
        ∑ k ∈ Finset.range N, temmeCoeffG n m θ k (saddlePointT0 n m : ℂ) /
          ((n : ℂ) - (m : ℂ)) ^ k =
      (Complex.exp (-(chi n m (tauParam n m θ) : ℂ)) /
        (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) - (m : ℂ)) ^ N)) *
        ∮ t in C(0, σ), ((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ N t := by
    rw [remainderR_eq_asymptoticExpansion N hm hmn hθ hσ hdom]; ring
  have hker_bound : ∀ t ∈ Metric.sphere (0 : ℂ) σ,
      ‖((t + 1) ^ n / t ^ m) * temmeCoeffG n m θ N t‖ ≤ ((σ + 1) ^ n / σ ^ m) * M := fun t ht ↦ by
    have ht_norm : ‖t‖ = σ := by simpa [Metric.mem_sphere, dist_zero_right] using ht
    have hpow_num : ‖t + 1‖ ^ n ≤ (σ + 1) ^ n :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le t 1).trans (by rw [ht_norm, norm_one])) n
    rw [norm_mul, norm_div, norm_pow, norm_pow, ht_norm]
    exact mul_le_mul (div_le_div_of_nonneg_right hpow_num (pow_nonneg hσ.le m)) (hM t ht)
      (norm_nonneg _) (div_nonneg (pow_nonneg (by positivity) n) (pow_nonneg hσ.le m))
  have hint_le := circleIntegral.norm_integral_le_of_norm_le_const hσ.le hker_bound
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmn)
  have hpre_norm :
      ‖Complex.exp (-(chi n m (tauParam n m θ) : ℂ)) /
        (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) - (m : ℂ)) ^ N)‖ =
      Real.exp (-chi n m (tauParam n m θ)) / (2 * Real.pi * ((n : ℝ) - (m : ℝ)) ^ N) := by
    have hsub_norm : ‖(n : ℂ) - (m : ℂ)‖ = (n : ℝ) - (m : ℝ) := by
      rw [show (n : ℂ) - (m : ℂ) = (((n : ℝ) - (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hnm_pos.le]
    rw [norm_div, Complex.norm_exp, show (-(chi n m (tauParam n m θ) : ℂ)).re =
      -chi n m (tauParam n m θ) by simp]
    simp [hsub_norm]
  rw [hdiff, norm_mul, hpre_norm]
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
  have hσ_pow : σ ^ m = σ ^ (m - 1) * σ := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hm
    rw [hd, Nat.add_sub_cancel, pow_succ]
  rw [hσ_pow]
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hnm0 : ((n : ℝ) - (m : ℝ)) ^ N ≠ 0 := (pow_pos hnm_pos N).ne'
  field_simp

/-! ### Universal saddle-point circle integral bound (``) -/

private lemma norm_circleMap_add_one_pow_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {α : ℝ}
    (hα : |α| ≤ Real.pi) :
    ‖circleMap 0 (saddlePointT0 n m) α + 1‖ ^ n ≤
      (saddlePointT0 n m + 1) ^ n *
        Real.exp (-(2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) / (Real.pi ^ 2 * (n : ℝ))) * α ^ 2) := by
  set t₀ := saddlePointT0 n m
  have ht₀ : 0 < t₀ := saddlePointT0_pos hm hmn
  have hnm : 0 < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmn)
  have hnorm_sq : ‖circleMap 0 t₀ α + 1‖ ^ 2 = (t₀ + 1) ^ 2 - 2 * t₀ * (1 - Real.cos α) := by
    have hcm : circleMap 0 t₀ α + 1 =
        ((t₀ * Real.cos α + 1 : ℝ) : ℂ) + ((t₀ * Real.sin α : ℝ) : ℂ) * Complex.I := by
      simp only [circleMap, zero_add, Complex.exp_mul_I]; push_cast; ring
    rw [hcm, Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow]
    linear_combination t₀ ^ 2 * (Real.cos_sq_add_sin_sq α)
  have h1cos : 2 / Real.pi ^ 2 * α ^ 2 ≤ 1 - Real.cos α := by
    linarith [Real.cos_le_one_sub_mul_cos_sq hα]
  have hsq_le : ‖circleMap 0 t₀ α + 1‖ ^ 2 ≤
      (t₀ + 1) ^ 2 * (1 - (4 * t₀ / (Real.pi ^ 2 * (t₀ + 1) ^ 2)) * α ^ 2) := by
    have hmul : 2 * t₀ * (2 / Real.pi ^ 2 * α ^ 2) ≤ 2 * t₀ * (1 - Real.cos α) :=
      mul_le_mul_of_nonneg_left h1cos (by positivity)
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have ht1 : t₀ + 1 ≠ 0 := (by linarith : 0 < t₀ + 1).ne'
    calc ‖circleMap 0 t₀ α + 1‖ ^ 2
        = (t₀ + 1) ^ 2 - 2 * t₀ * (1 - Real.cos α) := hnorm_sq
      _ ≤ (t₀ + 1) ^ 2 - 2 * t₀ * (2 / Real.pi ^ 2 * α ^ 2) := by linarith
      _ = (t₀ + 1) ^ 2 * (1 - (4 * t₀ / (Real.pi ^ 2 * (t₀ + 1) ^ 2)) * α ^ 2) := by
          field_simp; ring
  have hsq_exp : ‖circleMap 0 t₀ α + 1‖ ^ 2 ≤
      (t₀ + 1) ^ 2 * Real.exp (-(4 * t₀ / (Real.pi ^ 2 * (t₀ + 1) ^ 2)) * α ^ 2) := by
    have hexp_sub : 1 - (4 * t₀ / (Real.pi ^ 2 * (t₀ + 1) ^ 2)) * α ^ 2 ≤
        Real.exp (-(4 * t₀ / (Real.pi ^ 2 * (t₀ + 1) ^ 2)) * α ^ 2) := by
      simpa [neg_mul] using
        Real.one_sub_le_exp_neg (4 * t₀ / (Real.pi ^ 2 * (t₀ + 1) ^ 2) * α ^ 2)
    exact hsq_le.trans (mul_le_mul_of_nonneg_left hexp_sub (sq_nonneg _))
  have hb_eq : (n : ℝ) * (4 * t₀ / (Real.pi ^ 2 * (t₀ + 1) ^ 2)) =
      2 * (2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) / (Real.pi ^ 2 * (n : ℝ))) := by
    have ht1_eq : t₀ + 1 = (n : ℝ) / ((n : ℝ) - (m : ℝ)) := by
      rw [show t₀ = (m : ℝ) / ((n : ℝ) - (m : ℝ)) from saddlePointT0_def n m]
      field_simp; ring
    rw [ht1_eq, show t₀ = (m : ℝ) / ((n : ℝ) - (m : ℝ)) from saddlePointT0_def n m]
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 1 ≤ n)).ne'
    have hnm0 : (n : ℝ) - (m : ℝ) ≠ 0 := hnm.ne'
    field_simp; ring
  have hpow_sq :
      (‖circleMap 0 t₀ α + 1‖ ^ n) ^ 2 ≤
        ((t₀ + 1) ^ n *
          Real.exp (-(2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) /
            (Real.pi ^ 2 * (n : ℝ))) * α ^ 2)) ^ 2 := by
    calc (‖circleMap 0 t₀ α + 1‖ ^ n) ^ 2
        = (‖circleMap 0 t₀ α + 1‖ ^ 2) ^ n := by ring
      _ ≤ ((t₀ + 1) ^ 2 *
            Real.exp (-(4 * t₀ / (Real.pi ^ 2 * (t₀ + 1) ^ 2)) * α ^ 2)) ^ n :=
          pow_le_pow_left₀ (sq_nonneg _) hsq_exp n
      _ = ((t₀ + 1) ^ n) ^ 2 *
            Real.exp (-((n : ℝ) * (4 * t₀ / (Real.pi ^ 2 * (t₀ + 1) ^ 2)) * α ^ 2)) := by
          rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul, ← Real.exp_nat_mul]; congr 2; ring
      _ = ((t₀ + 1) ^ n *
            Real.exp (-(2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) /
              (Real.pi ^ 2 * (n : ℝ))) * α ^ 2)) ^ 2 := by
          rw [hb_eq, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  exact le_of_sq_le_sq hpow_sq (by positivity)

private lemma factorial_le_exp_mul_sqrt_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hanti : Stirling.stirlingSeq (j + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hanti
  have hk_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hden_pos :
      0 < Real.sqrt (2 * (j + 1 : ℕ)) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) := by
    positivity
  refine ((div_le_iff₀ hden_pos).mp hanti).trans_eq ?_
  rw [Real.sqrt_mul zero_le_two]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp

private lemma exp_one_sq_lt_eight : (Real.exp 1) ^ 2 < 8 := by
  have hb := Real.exp_bound' zero_le_one le_rfl zero_lt_three
  have he : Real.exp 1 ≤ 49 / 18 := by
    refine hb.trans_eq ?_
    rw [show (3 : ℕ) = 1 + 1 + 1 by rfl]
    repeat rw [Finset.sum_range_succ]
    simp [Nat.factorial]; norm_num
  linarith [pow_le_pow_left₀ (Real.exp_pos 1).le he 2, show (49 / 18 : ℝ) ^ 2 < 8 by norm_num]

private lemma saddleKernel_bound_le_four_mul_choose {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (saddlePointT0 n m / saddlePointT0 n m ^ m) * (saddlePointT0 n m + 1) ^ n / (2 * Real.pi) *
        Real.sqrt (Real.pi / (2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) / (Real.pi ^ 2 * (n : ℝ)))) ≤
      4 * (n.choose (m - 1) : ℝ) := by
  set ν : ℕ := n - m
  have hν_pos : 1 ≤ ν := by omega
  have hnm_eq : (ν : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn.le
  have hn_add : m + ν = n := by omega
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hν_r : (0 : ℝ) < ν := Nat.cast_pos.mpr hν_pos
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi_r : 0 < Real.pi := Real.pi_pos
  have he_r : 0 < Real.exp 1 := Real.exp_pos 1
  have ht₀_eq : saddlePointT0 n m = (m : ℝ) / (ν : ℝ) := by rw [saddlePointT0_def, hnm_eq]
  have ht1_eq : saddlePointT0 n m + 1 = (n : ℝ) / (ν : ℝ) := by
    rw [ht₀_eq]
    have hν0 : (ν : ℝ) ≠ 0 := hν_r.ne'
    have hn_cast : (n : ℝ) = (m : ℝ) + (ν : ℝ) := by exact_mod_cast hn_add.symm
    field_simp; linarith
  have hker_eq : (saddlePointT0 n m / saddlePointT0 n m ^ m) * (saddlePointT0 n m + 1) ^ n =
      ((m : ℝ) / (ν : ℝ)) * ((n : ℝ) ^ n / ((m : ℝ) ^ m * (ν : ℝ) ^ ν)) := by
    rw [ht1_eq, ht₀_eq, div_pow, div_pow, show (ν : ℝ) ^ n = (ν : ℝ) ^ m * (ν : ℝ) ^ ν by
      rw [← pow_add, hn_add]]
    have hm0 : (m : ℝ) ≠ 0 := hm_r.ne'
    have hν0 : (ν : ℝ) ≠ 0 := hν_r.ne'
    field_simp
  have hgauss_eq :
      (1 / (2 * Real.pi)) *
          Real.sqrt (Real.pi / (2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) / (Real.pi ^ 2 * (n : ℝ)))) =
        (1 / 4) *
          (Real.sqrt (2 * Real.pi * (n : ℝ)) / (Real.sqrt (m : ℝ) * Real.sqrt (ν : ℝ))) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [← hnm_eq]
    simp only [mul_pow, div_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hm0 : (m : ℝ) ≠ 0 := hm_r.ne'
    have hν0 : (ν : ℝ) ≠ 0 := hν_r.ne'
    have hpi0 : Real.pi ≠ 0 := hpi_r.ne'
    field_simp; ring
  have hchoose_real :
      (n.choose (m - 1) : ℝ) * (m.factorial : ℝ) * (((ν : ℝ) + 1) * (ν.factorial : ℝ)) =
        (m : ℝ) * (n.factorial : ℝ) := by
    have hnat : n.choose (m - 1) * m.factorial * ((ν + 1) * ν.factorial) = m * n.factorial := by
      have hcomb := Nat.add_choose_mul_factorial_mul_factorial (ν + 1) (m - 1)
      rw [show ν + 1 + (m - 1) = n by omega] at hcomb
      calc n.choose (m - 1) * m.factorial * ((ν + 1) * ν.factorial)
          = n.choose (m - 1) * (m * (m - 1).factorial) * (ν + 1).factorial := by
            rw [← Nat.mul_factorial_pred (by omega : m ≠ 0), Nat.factorial_succ]
        _ = m * (n.choose (m - 1) * (ν + 1).factorial * (m - 1).factorial) := by ring
        _ = m * n.factorial := by rw [hcomb]
    exact_mod_cast hnat
  have hden_le : (m.factorial : ℝ) * (((ν : ℝ) + 1) * (ν.factorial : ℝ)) ≤
      2 * (Real.exp 1) ^ 2 * (ν : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (ν : ℝ) *
        ((m : ℝ) ^ m * (ν : ℝ) ^ ν / (Real.exp 1) ^ n) := by
    have h1 : (ν : ℝ) + 1 ≤ 2 * (ν : ℝ) := by
      linarith [show (1 : ℝ) ≤ (ν : ℝ) from by exact_mod_cast hν_pos]
    have hm_f := factorial_le_exp_mul_sqrt_mul_pow hm
    have hν_f := factorial_le_exp_mul_sqrt_mul_pow hν_pos
    have he_pow : (Real.exp 1) ^ m * (Real.exp 1) ^ ν = (Real.exp 1) ^ n := by
      rw [← pow_add, hn_add]
    refine (mul_le_mul hm_f (mul_le_mul h1 hν_f (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    rw [div_pow, div_pow, ← he_pow]; ring
  have hlow : (m : ℝ) * Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) ^ n / (Real.exp 1) ^ n) ≤
      (n.choose (m - 1) : ℝ) * (16 * (ν : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (ν : ℝ) *
        ((m : ℝ) ^ m * (ν : ℝ) ^ ν / (Real.exp 1) ^ n)) := by
    have hn_f := Stirling.le_factorial_stirling n
    have he2 : 2 * (Real.exp 1) ^ 2 ≤ 16 := by linarith [exp_one_sq_lt_eight]
    have hfac_nn : 0 ≤ (n.choose (m - 1) : ℝ) * (ν : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (ν : ℝ) *
        ((m : ℝ) ^ m * (ν : ℝ) ^ ν / (Real.exp 1) ^ n) := by positivity
    calc (m : ℝ) * Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) ^ n / (Real.exp 1) ^ n)
        = (m : ℝ) * (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
          rw [div_pow]; ring
      _ ≤ (m : ℝ) * (n.factorial : ℝ) := mul_le_mul_of_nonneg_left hn_f hm_r.le
      _ = (n.choose (m - 1) : ℝ) * ((m.factorial : ℝ) * (((ν : ℝ) + 1) * (ν.factorial : ℝ))) := by
          linarith [hchoose_real]
      _ ≤ (n.choose (m - 1) : ℝ) * (2 * (Real.exp 1) ^ 2 * (ν : ℝ) * Real.sqrt (m : ℝ) *
            Real.sqrt (ν : ℝ) * ((m : ℝ) ^ m * (ν : ℝ) ^ ν / (Real.exp 1) ^ n)) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)
      _ ≤ (n.choose (m - 1) : ℝ) * (16 * (ν : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (ν : ℝ) *
            ((m : ℝ) ^ m * (ν : ℝ) ^ ν / (Real.exp 1) ^ n)) := by nlinarith [he2, hfac_nn]
  have hD_pos : 0 < 4 * (ν : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (ν : ℝ) *
      ((m : ℝ) ^ m * (ν : ℝ) ^ ν / (Real.exp 1) ^ n) := by positivity
  have hdiv := div_le_div_of_nonneg_right hlow hD_pos.le
  have hν0 : (ν : ℝ) ≠ 0 := hν_r.ne'
  have hm0 : (m : ℝ) ^ m ≠ 0 := (pow_pos hm_r m).ne'
  have hνm0 : (ν : ℝ) ^ ν ≠ 0 := (pow_pos hν_r ν).ne'
  have hsm0 : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_r).ne'
  have hsν0 : Real.sqrt (ν : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hν_r).ne'
  have hen0 : (Real.exp 1) ^ n ≠ 0 := (pow_pos he_r n).ne'
  calc (saddlePointT0 n m / saddlePointT0 n m ^ m) * (saddlePointT0 n m + 1) ^ n / (2 * Real.pi) *
        Real.sqrt (Real.pi / (2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) / (Real.pi ^ 2 * (n : ℝ))))
      = ((saddlePointT0 n m / saddlePointT0 n m ^ m) * (saddlePointT0 n m + 1) ^ n) *
          ((1 / (2 * Real.pi)) *
            Real.sqrt (Real.pi / (2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) /
              (Real.pi ^ 2 * (n : ℝ))))) := by ring
    _ = ((m : ℝ) / (ν : ℝ)) * ((n : ℝ) ^ n / ((m : ℝ) ^ m * (ν : ℝ) ^ ν)) *
          ((1 / 4) *
            (Real.sqrt (2 * Real.pi * (n : ℝ)) / (Real.sqrt (m : ℝ) * Real.sqrt (ν : ℝ)))) := by
        rw [hker_eq, hgauss_eq]
    _ = ((m : ℝ) * Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) ^ n / (Real.exp 1) ^ n)) /
          (4 * (ν : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (ν : ℝ) *
            ((m : ℝ) ^ m * (ν : ℝ) ^ ν / (Real.exp 1) ^ n)) := by field_simp
    _ ≤ ((n.choose (m - 1) : ℝ) * (16 * (ν : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (ν : ℝ) *
          ((m : ℝ) ^ m * (ν : ℝ) ^ ν / (Real.exp 1) ^ n))) /
          (4 * (ν : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (ν : ℝ) *
            ((m : ℝ) ^ m * (ν : ℝ) ^ ν / (Real.exp 1) ^ n)) := hdiv
    _ = 4 * (n.choose (m - 1) : ℝ) := by field_simp; norm_num

/-- Universal saddle-point circle-integral bound for `1 ≤ m < n` on `C(0, t_0)` with
`t_0 = m / (n - m)` (``). -/
theorem norm_circleIntegral_saddleKernel_le {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {F : ℂ → ℂ} (hFc : ContinuousOn F (Metric.sphere (0 : ℂ) (saddlePointT0 n m)))
    {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ t ∈ Metric.sphere (0 : ℂ) (saddlePointT0 n m), ‖F t‖ ≤ M) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(0, saddlePointT0 n m), ((t + 1) ^ n / t ^ m) * F t‖ ≤
      4 * (n.choose (m - 1) : ℝ) * M := by
  set t₀ := saddlePointT0 n m
  have ht₀ : 0 < t₀ := saddlePointT0_pos hm hmn
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi_r : 0 < Real.pi := Real.pi_pos
  have hnm : 0 < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmn)
  set b : ℝ := 2 * (m : ℝ) * ((n : ℝ) - (m : ℝ)) / (Real.pi ^ 2 * (n : ℝ))
  have hb : 0 < b := div_pos (mul_pos (mul_pos two_pos hm_r) hnm) (mul_pos (pow_pos hpi_r 2) hn_r)
  have hFc_int : CircleIntegrable (fun t : ℂ ↦ ((t + 1) ^ n / t ^ m) * F t) 0 t₀ :=
    (ContinuousOn.mul
      (((continuousOn_id.add continuousOn_const).pow n).div (continuousOn_id.pow m)
        fun t ht ↦ pow_ne_zero m (sphere_zero_ne_zero' ht₀ ht))
      hFc).circleIntegrable ht₀.le
  have hnorm_le :
      ‖∮ t in C(0, t₀), ((t + 1) ^ n / t ^ m) * F t‖ ≤
        (t₀ / t₀ ^ m * M) * ∫ α in (0 : ℝ)..2 * Real.pi, ‖circleMap 0 t₀ α + 1‖ ^ n := by
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hFc_int.out.norm ?_ fun α _ ↦ ?_
    · exact ((continuous_circleMap 0 t₀ |>.add continuous_const).norm.pow n |>.const_mul
        (t₀ / t₀ ^ m * M)).intervalIntegrable 0 (2 * Real.pi)
    · have hderiv_norm : ‖deriv (circleMap 0 t₀) α‖ = t₀ := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
          abs_of_pos ht₀]
      have hden_norm : ‖(circleMap 0 t₀ α) ^ m‖ = t₀ ^ m := by
        rw [norm_pow, norm_circleMap_zero, abs_of_pos ht₀]
      rw [smul_eq_mul, norm_mul, hderiv_norm, norm_mul, norm_div, norm_pow, hden_norm]
      have hpt : t₀ * (‖circleMap 0 t₀ α + 1‖ ^ n / t₀ ^ m * ‖F (circleMap 0 t₀ α)‖) ≤
          t₀ * (‖circleMap 0 t₀ α + 1‖ ^ n / t₀ ^ m * M) := by
        gcongr
        exact hF _ (circleMap_mem_sphere 0 ht₀.le α)
      exact hpt.trans_eq (by ring)
  have hper : Function.Periodic (fun α : ℝ ↦ ‖circleMap 0 t₀ α + 1‖ ^ n) (2 * Real.pi) :=
    fun α ↦ by dsimp only; rw [periodic_circleMap]
  have hshift : (∫ α in (0 : ℝ)..2 * Real.pi, ‖circleMap 0 t₀ α + 1‖ ^ n) =
      ∫ α in (-Real.pi)..Real.pi, ‖circleMap 0 t₀ α + 1‖ ^ n := by
    simpa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      hper.intervalIntegral_add_eq 0 (-Real.pi)
  have hgauss_on :
      (∫ α in (-Real.pi)..Real.pi, ‖circleMap 0 t₀ α + 1‖ ^ n) ≤
        (t₀ + 1) ^ n * ∫ α in (-Real.pi)..Real.pi, Real.exp (-b * α ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) ?_ ?_ fun α hα ↦ ?_
    · exact ((continuous_circleMap 0 t₀ |>.add continuous_const).norm.pow n).intervalIntegrable
        (-Real.pi) Real.pi
    · exact (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_id.pow 2).const_mul (-b)))).intervalIntegrable (-Real.pi) Real.pi
    · exact norm_circleMap_add_one_pow_le hm hmn (abs_le.mpr hα)
  have hgauss_full :
      (∫ α in (-Real.pi)..Real.pi, Real.exp (-b * α ^ 2)) ≤ Real.sqrt (Real.pi / b) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_gaussian b]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hpre : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by simp
  rw [norm_mul, hpre]
  have hcomb : (1 / (2 * Real.pi)) * ‖∮ t in C(0, t₀), ((t + 1) ^ n / t ^ m) * F t‖ ≤
      ((t₀ / t₀ ^ m) * (t₀ + 1) ^ n / (2 * Real.pi) * Real.sqrt (Real.pi / b)) * M := by
    calc (1 / (2 * Real.pi)) * ‖∮ t in C(0, t₀), ((t + 1) ^ n / t ^ m) * F t‖
        ≤ (1 / (2 * Real.pi)) *
            ((t₀ / t₀ ^ m * M) * ∫ α in (-Real.pi)..Real.pi, ‖circleMap 0 t₀ α + 1‖ ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity); rwa [← hshift]
      _ ≤ (1 / (2 * Real.pi)) *
            ((t₀ / t₀ ^ m * M) *
              ((t₀ + 1) ^ n * ∫ α in (-Real.pi)..Real.pi, Real.exp (-b * α ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgauss_on (by positivity))
            (by positivity)
      _ ≤ (1 / (2 * Real.pi)) *
            ((t₀ / t₀ ^ m * M) * ((t₀ + 1) ^ n * Real.sqrt (Real.pi / b))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgauss_full (by positivity)) (by positivity))
            (by positivity)
      _ = ((t₀ / t₀ ^ m) * (t₀ + 1) ^ n / (2 * Real.pi) * Real.sqrt (Real.pi / b)) * M := by ring
  exact hcomb.trans (mul_le_mul_of_nonneg_right (saddleKernel_bound_le_four_mul_choose hm hmn) hM)

end Papers.arxiv_2111_11221
