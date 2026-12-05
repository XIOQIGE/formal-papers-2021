module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Shafaet Islam, Qiqi Wang,
   "Scheduled Relaxation Jacobi schemes for non-elliptic partial differential equations",
   arXiv:2112.06854v1, https://arxiv.org/abs/2112.06854. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_06854.EllipseOptimization

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stiffness Comparison and Nonsymmetric SRJ Schemes

Formalization of Appendix B (*Comparison of SRJ schemes for solving stiff systems*) and Appendix C
(*SRJ schemes for nonsymmetric matrices*) of Mohammad Shafaet Islam and Qiqi Wang, *"Scheduled
Relaxation Jacobi schemes for non-elliptic partial differential equations"* (`arXiv:2112.06854v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2112.06854».srjSchemeSlope`, `Papers.«arxiv-2112.06854».srjSchemeSlope_eq_sum`,
  `Papers.«arxiv-2112.06854».srjSchemeSlope_jacobi`,
  `Papers.«arxiv-2112.06854».exists_stiff_interval_lt_of_slope_gt`,
  `Papers.«arxiv-2112.06854».exists_stiff_interval_lt_jacobi_of_slope_gt`:
  Stiffness slope $G_M'(1) = \sum_{i=1}^M \omega_i$, unrelaxed $M$-step Jacobi slope $M$, local
  stiffness ordering $|G_{\omega_2}(\lambda)| < |G_{\omega_1}(\lambda)| < 1$ on $(1 - \delta, 1)$
  when $0 < G_{\omega_1}'(1) < G_{\omega_2}'(1)$, and local acceleration $|G_M(\lambda; \omega)| <
  |\lambda^M| < 1$ over $M$-step Jacobi whenever $M < G_M'(1)$.
- `Papers.«arxiv-2112.06854».strictAntiOn_srjChebyshevSlope_c`,
  `Papers.«arxiv-2112.06854».srjAspectRatioValue`,
  `Papers.«arxiv-2112.06854».strictAnti_srjChebyshevSlope_aspectRatioValue`:
  Strict decrease of the Manteuffel–Chebyshev SRJ slope at $\lambda = 1$ in the aspect ratio
  $c \in [0, 1)$ for every $M \ge 2$, and across $c \in \{0, 1/10, 1/5, 1/3, 1/2\}$.
- `Papers.«arxiv-2112.06854».srjAppendixCScheme`, `Papers.«arxiv-2112.06854».srjTable5Slope`,
  `Papers.«arxiv-2112.06854».srjAppendixCScheme_length`,
  `Papers.«arxiv-2112.06854».srjAppendixCScheme_weights_gt_half`,
  `Papers.«arxiv-2112.06854».srjAppendixCScheme_slope_gt_jacobi`,
  `Papers.«arxiv-2112.06854».srjAppendixCScheme_stiff_acceleration`,
  `Papers.«arxiv-2112.06854».srjAppendixCScheme_slope_approx_table5`,
  `Papers.«arxiv-2112.06854».srjTable5Slope_mono_M_and_anti_c`:
  Complete encoding and verification of all 95 nonsymmetric SRJ schedules ($M \in \{2, \dots, 20\}$,
  $c \in \{0, 1/10, 1/5, 1/3, 1/2\}$) and all 95 Table 5 slopes.

## Source correspondence

- `appendix2-comparison.tex` (`\label{sec:scheme-slope}`,
  `\label{tab:slope_table}`): `srjSchemeSlope`, `srjSchemeSlope_eq_sum`, `srjSchemeSlope_jacobi`,
  `exists_stiff_interval_lt_of_slope_gt`, `exists_stiff_interval_lt_jacobi_of_slope_gt`,
  `strictAntiOn_srjChebyshevSlope_c`, `srjTable5Slope`, `srjAppendixCScheme_slope_gt_jacobi`,
  `srjAppendixCScheme_stiff_acceleration`, `srjAppendixCScheme_slope_approx_table5`,
  `srjTable5Slope_mono_M_and_anti_c`.
- `appendix3-srjSchemes.tex` (`\label{sec:all-srj-schemes}`,
  `\label{tab:srj-schemes-c0}`–`\label{tab:srj-schemes-c1_2}`): `srjAppendixCScheme`,
  `srjAppendixCScheme_length`, `srjAppendixCScheme_weights_gt_half`.

-/

public section

namespace Papers.arxiv_2112_06854

open Polynomial Set

/-! ### 1. Stiffness Slope Metric and Local Asymptotic Acceleration Over Jacobi -/

section StiffnessSlopeAndJacobiComparison

/-- Slope $G_M'(1)$ of an SRJ amplification polynomial at $\lambda = 1$, characterizing asymptotic
convergence acceleration on stiff linear systems whose largest real eigenvalue approaches $1$. -/
noncomputable def srjSchemeSlope (ω : List ℝ) : ℝ :=
  (Polynomial.derivative (srjAmplificationPoly ω)).eval 1

theorem srjSchemeSlope_def (ω : List ℝ) :
    srjSchemeSlope ω = (Polynomial.derivative (srjAmplificationPoly ω)).eval 1 := by rfl

/-- The stiffness slope $G_M'(1)$ equals the sum of the SRJ relaxation weights. -/
@[simp, grind =]
theorem srjSchemeSlope_eq_sum (ω : List ℝ) : srjSchemeSlope ω = ω.sum := by
  rw [srjSchemeSlope_def, Polynomial.derivative_srjAmplificationPoly_eval_one]

/-- Unrelaxed $M$-step Jacobi iteration ($\omega = [1, \dots, 1]$, $G_M(\lambda) = \lambda^M$) has
stiffness slope $M$ at $\lambda = 1$. -/
@[grind =]
theorem srjSchemeSlope_jacobi (M : ℕ) : srjSchemeSlope (List.replicate M 1) = (M : ℝ) := by simp

/-- Higher positive slope at $\lambda = 1$ yields strictly smaller amplification magnitude in a
stiff neighborhood $(1 - \delta, 1)$ below $\lambda = 1$: if $0 < G_{\omega_1}'(1) <
G_{\omega_2}'(1)$, then $|G_{\omega_2}(x)| < |G_{\omega_1}(x)| < 1$ for all $x \in (1 - \delta, 1)$.
-/
theorem exists_stiff_interval_lt_of_slope_gt {ω₁ ω₂ : List ℝ}
    (hpos : 0 < srjSchemeSlope ω₁) (hlt : srjSchemeSlope ω₁ < srjSchemeSlope ω₂) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo (1 - δ) 1,
      |(srjAmplificationPoly ω₂).eval x| < |(srjAmplificationPoly ω₁).eval x| ∧
        |(srjAmplificationPoly ω₁).eval x| < 1 := by
  let P₁ := srjAmplificationPoly ω₁
  let P₂ := srjAmplificationPoly ω₂
  have hP₁_one : P₁.eval 1 = 1 := srjAmplificationPoly_eval_one ω₁
  have hP₂_one : P₂.eval 1 = 1 := srjAmplificationPoly_eval_one ω₂
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (P₂.hasDerivAt 1).continuousAt
    (1 / 2) (by norm_num)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    ((Polynomial.derivative P₁).hasDerivAt 1).continuousAt (srjSchemeSlope ω₁ / 2) (half_pos hpos)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp
    ((Polynomial.derivative (P₂ - P₁)).hasDerivAt 1).continuousAt
    ((srjSchemeSlope ω₂ - srjSchemeSlope ω₁) / 2) (half_pos (sub_pos.mpr hlt))
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos), fun x ⟨hx_lo, hx_hi⟩ ↦ ?_⟩
  have hδ₁_le : min δ₁ (min δ₂ δ₃) ≤ δ₁ := min_le_left _ _
  have hδ₂_le : min δ₁ (min δ₂ δ₃) ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃_le : min δ₁ (min δ₂ δ₃) ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hP₂_pos : 0 < P₂.eval x := by
    have h := hδ₁ (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_hi)]; linarith)
    rw [Real.dist_eq, hP₂_one, abs_lt] at h; linarith
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ P₁.eval t)
    (fun t ↦ (Polynomial.derivative P₁).eval t) hx_hi
    (fun t _ ↦ (P₁.hasDerivAt t).continuousAt.continuousWithinAt) (fun t _ ↦ P₁.hasDerivAt t)
  have hdP₁_c₁ : 0 < (Polynomial.derivative P₁).eval c₁ := by
    have h := hδ₂ (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc₁_mem.2)]; linarith [hc₁_mem.1])
    rw [Real.dist_eq, show (Polynomial.derivative P₁).eval 1 = srjSchemeSlope ω₁ from rfl,
      abs_lt] at h
    linarith
  have hP₁_lt_one : P₁.eval x < 1 := by
    have hmul := mul_pos hdP₁_c₁ (sub_pos.mpr hx_hi)
    rw [hc₁_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hx_hi.ne'), hP₁_one] at hmul; linarith
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (P₂ - P₁).eval t)
    (fun t ↦ (Polynomial.derivative (P₂ - P₁)).eval t) hx_hi
    (fun t _ ↦ ((P₂ - P₁).hasDerivAt t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (P₂ - P₁).hasDerivAt t)
  have hd_diff_pos : 0 < (Polynomial.derivative (P₂ - P₁)).eval c₂ := by
    have h := hδ₃ (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc₂_mem.2)]; linarith [hc₂_mem.1])
    have h1 : (Polynomial.derivative (P₂ - P₁)).eval 1 = srjSchemeSlope ω₂ - srjSchemeSlope ω₁ := by
      rw [derivative_sub, eval_sub]; rfl
    rw [Real.dist_eq, h1, abs_lt] at h; linarith
  have hP₂_lt_P₁ : P₂.eval x < P₁.eval x := by
    have hmul := mul_pos hd_diff_pos (sub_pos.mpr hx_hi)
    rw [hc₂_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hx_hi.ne'), eval_sub, eval_sub, hP₂_one,
      hP₁_one, sub_self, zero_sub, neg_pos, sub_neg] at hmul
    exact hmul
  have hP₁_pos : 0 < P₁.eval x := hP₂_pos.trans hP₂_lt_P₁
  exact ⟨by rwa [abs_of_pos hP₂_pos, abs_of_pos hP₁_pos], by rwa [abs_of_pos hP₁_pos]⟩

/-- Local stiffness acceleration over $M$-step Jacobi: if $1 \le M$ and $M < G_M'(1)$, there exists
$\delta > 0$ such that $|G_M(x; \omega)| < |x^M| < 1$ for every stiff eigenvalue
$x \in (1 - \delta, 1)$. -/
theorem exists_stiff_interval_lt_jacobi_of_slope_gt {M : ℕ} (hM : 1 ≤ M) {ω : List ℝ}
    (hslope : (M : ℝ) < srjSchemeSlope ω) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo (1 - δ) 1,
      |(srjAmplificationPoly ω).eval x| < |x ^ M| ∧ |x ^ M| < 1 := by
  have hjac_pos : 0 < srjSchemeSlope (List.replicate M 1) := by
    rw [srjSchemeSlope_jacobi]; exact Nat.cast_pos.mpr hM
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_stiff_interval_lt_of_slope_gt (ω₂ := ω) hjac_pos
    (by rwa [srjSchemeSlope_jacobi])
  exact ⟨δ, hδ_pos, fun x hx ↦ by
    simpa only [srjAmplificationPoly_replicate_one, eval_pow, eval_X] using hδ x hx⟩

end StiffnessSlopeAndJacobiComparison

/-! ### 2. Analytic Stiffness Tradeoff in the Ellipse Aspect Ratio $c$ -/

section AnalyticSlopeAntitoneInC

/-- Symmetric Chebyshev node-pairing identity: for $1 \le M$ and $c \in [0, 1)$, twice the slope of
`srjChebyshevPoly M c` at $\lambda = 1$ equals the sum of positive rational nodal pairs
$2 d / (d^2 - (f(M, c) \cos \theta_k)^2)$ where $d = 1 - x_c(M)$. -/
private lemma two_mul_srjChebyshevSlope_eq_paired_sum {M : ℕ} (hM : 1 ≤ M) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    2 * (Polynomial.derivative (srjChebyshevPoly M c)).eval 1 =
      ∑ k : Fin M,
        2 * (1 - srjEllipseCenter M) /
          ((1 - srjEllipseCenter M) ^ 2 -
            (srjFocalDistance M c *
              Real.cos ((2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))) ^ 2) := by
  rw [(srjChebyshevPoly_eq_srjAmplificationPoly hM hc0 hc1).1,
    Polynomial.derivative_srjAmplificationPoly_eval_one, List.sum_ofFn]
  let d : ℝ := 1 - srjEllipseCenter M
  let f : ℝ := srjFocalDistance M c
  let θ : Fin M → ℝ := fun k ↦ (2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ))
  let rev : Fin M ≃ Fin M :=
    { toFun := fun k ↦ ⟨M - 1 - k.1, by omega⟩
      invFun := fun k ↦ ⟨M - 1 - k.1, by omega⟩
      left_inv := fun k ↦ by ext; dsimp; omega
      right_inv := fun k ↦ by ext; dsimp; omega }
  have ha_pos : 0 < srjEllipseSemiMajor M := srjEllipseSemiMajor_pos hM
  have ha_lt_d : srjEllipseSemiMajor M < d := by
    dsimp [d]; rw [srjEllipseCenter_def, srjEllipseSemiMajor_def]; linarith [srjLambdaMax_lt_one hM]
  have hf_nonneg : 0 ≤ f := by dsimp [f]; rw [srjFocalDistance_eq hM]; positivity
  have hf_le_a : f ≤ srjEllipseSemiMajor M := by
    dsimp [f]; rw [srjFocalDistance_eq hM]
    have hs_le : Real.sqrt (1 - c ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg c])
    nlinarith
  have hrev_sum := Equiv.sum_comp rev (fun k : Fin M ↦ srjChebyshevWeight M c k.1)
  have htwo : 2 * ∑ k : Fin M, srjChebyshevWeight M c k.1 =
      ∑ k : Fin M, (srjChebyshevWeight M c k.1 + srjChebyshevWeight M c (rev k).1) := by
    calc 2 * ∑ k : Fin M, srjChebyshevWeight M c k.1
      _ = (∑ k : Fin M, srjChebyshevWeight M c k.1) +
            ∑ k : Fin M, srjChebyshevWeight M c k.1 := two_mul _
      _ = (∑ k : Fin M, srjChebyshevWeight M c k.1) +
            ∑ k : Fin M, srjChebyshevWeight M c (rev k).1 := by rw [hrev_sum]
      _ = ∑ k : Fin M, (srjChebyshevWeight M c k.1 + srjChebyshevWeight M c (rev k).1) :=
            Finset.sum_add_distrib.symm
  rw [htwo]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hM_ne : (2 : ℝ) * (M : ℝ) ≠ 0 := by positivity
  have hrev_val : ((rev k).1 : ℝ) = (M : ℝ) - 1 - (k.1 : ℝ) := by
    dsimp [rev]; rw [Nat.cast_sub (by omega : k.1 ≤ M - 1), Nat.cast_sub hM, Nat.cast_one]
  have hcos_rev : Real.cos (θ (rev k)) = -Real.cos (θ k) := by
    rw [show θ (rev k) = Real.pi - θ k by dsimp [θ]; rw [hrev_val]; field_simp [hM_ne]; ring,
      Real.cos_pi_sub]
  let u : ℝ := f * Real.cos (θ k)
  have hu_abs : |u| < d := by
    have hle : |u| ≤ f := by
      dsimp [u]; rw [abs_mul, abs_of_nonneg hf_nonneg]
      exact mul_le_of_le_one_right hf_nonneg (Real.abs_cos_le_one _)
    linarith
  have hden1 : d - u ≠ 0 := by linarith [(abs_lt.mp hu_abs).2]
  have hden2 : d + u ≠ 0 := by linarith [(abs_lt.mp hu_abs).1]
  have hden3 : d ^ 2 - u ^ 2 ≠ 0 := by
    have hmul : (d - u) * (d + u) ≠ 0 := mul_ne_zero hden1 hden2
    rwa [show (d - u) * (d + u) = d ^ 2 - u ^ 2 by ring] at hmul
  have hw1 : srjChebyshevWeight M c k.1 = (d - u)⁻¹ := by
    rw [srjChebyshevWeight_def, manteuffelWeight_def, ← srjFocalDistance_def]
    dsimp [d, f, u, θ]; ring_nf
  have hw2 : srjChebyshevWeight M c (rev k).1 = (d + u)⁻¹ := by
    rw [srjChebyshevWeight_def, manteuffelWeight_def, ← srjFocalDistance_def]
    change (1 - (srjEllipseCenter M + f * Real.cos (θ (rev k))))⁻¹ = (d + u)⁻¹
    rw [hcos_rev]; dsimp [d, u]; ring_nf
  rw [hw1, hw2]
  change (d - u)⁻¹ + (d + u)⁻¹ = 2 * d / (d ^ 2 - u ^ 2)
  field_simp [hden1, hden2, hden3]; ring

/-- Analytic stiffness tradeoff in aspect ratio $c$: for every $M \ge 2$, the slope at $\lambda = 1$
of the Manteuffel–Chebyshev SRJ amplification polynomial `srjChebyshevPoly M c` is strictly
decreasing on $c \in [0, 1)$. -/
theorem strictAntiOn_srjChebyshevSlope_c {M : ℕ} (hM : 2 ≤ M) :
    StrictAntiOn (fun c : ℝ ↦ (Polynomial.derivative (srjChebyshevPoly M c)).eval 1)
      (Set.Ico 0 1) := by
  have hM1 : 1 ≤ M := by omega
  intro c₁ hc₁ c₂ hc₂ hc_lt
  rcases Set.mem_Ico.mp hc₁ with ⟨hc₁0, hc₁1⟩
  rcases Set.mem_Ico.mp hc₂ with ⟨hc₂0, hc₂1⟩
  let d : ℝ := 1 - srjEllipseCenter M
  let a : ℝ := srjEllipseSemiMajor M
  let θ : Fin M → ℝ := fun k ↦ (2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (M : ℝ))
  have ha_pos : 0 < a := srjEllipseSemiMajor_pos hM1
  have ha_lt_d : a < d := by
    dsimp [a, d]; rw [srjEllipseCenter_def, srjEllipseSemiMajor_def]
    linarith [srjLambdaMax_lt_one hM1]
  have hs_pos₂ : 0 < Real.sqrt (1 - c₂ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hs_lt : Real.sqrt (1 - c₂ ^ 2) < Real.sqrt (1 - c₁ ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hf₂_pos : 0 < srjFocalDistance M c₂ := by
    rw [srjFocalDistance_eq hM1]; exact mul_pos ha_pos hs_pos₂
  have hf_lt : srjFocalDistance M c₂ < srjFocalDistance M c₁ := by
    rw [srjFocalDistance_eq hM1, srjFocalDistance_eq hM1]; exact mul_lt_mul_of_pos_left hs_lt ha_pos
  have hf₁_le_a : srjFocalDistance M c₁ ≤ a := by
    rw [srjFocalDistance_eq hM1]
    have hs₁_le : Real.sqrt (1 - c₁ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg c₁])
    dsimp [a]; nlinarith
  have hf_sq_lt : srjFocalDistance M c₂ ^ 2 < srjFocalDistance M c₁ ^ 2 := by nlinarith
  have hu₁_sq_lt (k : Fin M) : (srjFocalDistance M c₁ * Real.cos (θ k)) ^ 2 < d ^ 2 := by
    have hcos_sq : Real.cos (θ k) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (Real.abs_cos_le_one (θ k))]
    have hf₁_pos : 0 < srjFocalDistance M c₁ := hf₂_pos.trans hf_lt
    have h1 : (srjFocalDistance M c₁ * Real.cos (θ k)) ^ 2 ≤ srjFocalDistance M c₁ ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (srjFocalDistance M c₁)]
    nlinarith
  have hterm_le : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      2 * d / (d ^ 2 - (srjFocalDistance M c₂ * Real.cos (θ k)) ^ 2) ≤
        2 * d / (d ^ 2 - (srjFocalDistance M c₁ * Real.cos (θ k)) ^ 2) := fun k _ ↦ by
    have hu_sq_le : (srjFocalDistance M c₂ * Real.cos (θ k)) ^ 2 ≤
        (srjFocalDistance M c₁ * Real.cos (θ k)) ^ 2 := by
      rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right hf_sq_lt.le (sq_nonneg _)
    have hd_pos : 0 < d := ha_pos.trans ha_lt_d
    exact div_le_div_of_nonneg_left (by positivity) (by linarith [hu₁_sq_lt k]) (by linarith)
  let k₀ : Fin M := ⟨0, by omega⟩
  have hθ₀_lt : θ k₀ < Real.pi / 2 := by
    dsimp [θ, k₀]; rw [Nat.cast_zero, mul_zero, zero_add, one_mul]
    have hM_ge : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have hcos₀_pos : 0 < Real.cos (θ k₀) :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ, k₀]; linarith [Real.pi_pos,
      (by positivity : 0 < (2 * (0 : ℝ) + 1) * Real.pi / (2 * (M : ℝ)))], hθ₀_lt⟩
  have hterm_lt :
      2 * d / (d ^ 2 - (srjFocalDistance M c₂ * Real.cos (θ k₀)) ^ 2) <
        2 * d / (d ^ 2 - (srjFocalDistance M c₁ * Real.cos (θ k₀)) ^ 2) := by
    have hu_sq_lt : (srjFocalDistance M c₂ * Real.cos (θ k₀)) ^ 2 <
        (srjFocalDistance M c₁ * Real.cos (θ k₀)) ^ 2 := by
      rw [mul_pow, mul_pow]; exact mul_lt_mul_of_pos_right hf_sq_lt (sq_pos_of_pos hcos₀_pos)
    have hd_pos : 0 < d := ha_pos.trans ha_lt_d
    exact div_lt_div_of_pos_left (by positivity) (by linarith [hu₁_sq_lt k₀]) (by linarith)
  have hsum_lt := Finset.sum_lt_sum hterm_le ⟨k₀, Finset.mem_univ k₀, hterm_lt⟩
  have heq₁ := two_mul_srjChebyshevSlope_eq_paired_sum hM1 hc₁0 hc₁1
  have heq₂ := two_mul_srjChebyshevSlope_eq_paired_sum hM1 hc₂0 hc₂1
  dsimp [d, θ] at hsum_lt; linarith

/-- The five tabulated ellipse aspect ratios $c \in \{0, 1/10, 1/5, 1/3, 1/2\}$ indexed by
`Fin 5`. -/
noncomputable def srjAspectRatioValue (cIdx : Fin 5) : ℝ :=
  match cIdx with | 0 => 0 | 1 => 1 / 10 | 2 => 1 / 5 | 3 => 1 / 3 | 4 => 1 / 2

theorem srjAspectRatioValue_def (cIdx : Fin 5) :
    srjAspectRatioValue cIdx =
      match cIdx with | 0 => 0 | 1 => 1 / 10 | 2 => 1 / 5 | 3 => 1 / 3 | 4 => 1 / 2 := by rfl

/-- For every $M \ge 2$, the analytic Manteuffel–Chebyshev stiffness slope is strictly decreasing
across the five aspect ratios $c \in \{0, 1/10, 1/5, 1/3, 1/2\}$. -/
theorem strictAnti_srjChebyshevSlope_aspectRatioValue {M : ℕ} (hM : 2 ≤ M) :
    StrictAnti (fun cIdx : Fin 5 ↦
      (Polynomial.derivative (srjChebyshevPoly M (srjAspectRatioValue cIdx))).eval 1) := by
  have hc_mono : StrictMono srjAspectRatioValue := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [srjAspectRatioValue]
  have hc_mem : ∀ i : Fin 5, srjAspectRatioValue i ∈ Set.Ico (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> norm_num [srjAspectRatioValue]
  exact fun i j hij ↦ strictAntiOn_srjChebyshevSlope_c hM (hc_mem i) (hc_mem j) (hc_mono hij)

end AnalyticSlopeAntitoneInC

/-! ### 3. Complete Tabulation and Verification of All 95 Nonsymmetric SRJ Schemes -/

section AppendixCSchemesAndTable5Slopes

/-- All 95 nonsymmetric SRJ parameter schedules from Appendix C (`cIdx = 0, 1, 2, 3, 4`
corresponding to $c = 0, 1/10, 1/5, 1/3, 1/2$, and $M \in \{2, \dots, 20\}$, returning `[]` for
$M \notin [2, 20]$). -/
def srjAppendixCScheme (cIdx : Fin 5) (M : ℕ) : List ℝ :=
  match cIdx with
  | 0 => match M with
    | 2 => [0.5690356, 1.70710677]
    | 3 => [3.49402001, 0.53277775, 0.9245737]
    | 4 => [0.70836006, 1.46555904, 6.00294106, 0.51881773]
    | 5 => [2.17132943, 0.97045898, 0.51215172, 9.23070087, 0.62486987]
    | 6 => [0.78456896, 3.03760966, 13.17650299, 0.50847872, 1.30215429, 0.58365629]
    | 7 => [0.50624677, 0.98455485, 1.69891723, 0.69311373, 17.84007874, 4.063045, 0.56014437]
    | 8 => [5.24709171, 23.2213142, 0.83002589, 0.54540533, 0.50479132, 0.64064728, 1.22055571,
        2.15908451]
    | 9 => [0.60746266, 0.50379038, 1.49082726, 6.58949616, 0.99056048, 0.74168003, 0.53553197,
        2.68192018, 29.3201555]
    | 10 => [0.50307289, 0.85987944, 36.13657316, 0.58501073, 0.68577217, 1.17301688,
        3.26705563, 8.09012714, 1.79453894, 0.52858345]
    | 11 => [9.74878298, 3.91423663, 43.67026622, 0.52350202, 0.77740428, 0.99363986,
        0.64784306, 0.56904981, 1.37652217, 2.13122571, 0.50254084]
    | 12 => [0.51967186, 0.502136, 1.60062418, 0.88089529, 1.14212703, 0.5572681, 11.56563689,
        0.7214957, 0.62078228, 4.62343187, 2.50067832, 51.92170993]
    | 13 => [5.39452922, 60.89068271, 13.54056493, 0.51671135, 0.68157772, 0.54830598,
        0.80462771, 0.99542885, 1.84503098, 0.60071874, 2.90272506, 0.50182066, 1.30484854]
    | 14 => [0.51437483, 0.50157028, 1.12052206, 1.4815068, 0.75022361, 70.57717917,
        3.33726813, 0.89647097, 0.58538736, 0.5413206, 6.22748084, 15.67354847, 2.10956602,
        0.65193728]
    | 15 => [0.50136817, 80.98119527, 0.82600199, 1.25587196, 0.62924226, 2.39411386,
        17.96457474, 3.80424262, 0.7098291, 1.6719108, 0.57338285, 7.12225455, 0.99655627,
        0.51249792, 0.53576477]
    | 16 => [92.10272776, 20.4136347, 4.30360397, 0.67888335, 0.53126985, 8.07882802,
        0.61143075, 0.56379208, 0.90846298, 1.10458234, 0.50120269, 0.51096714, 1.87593302,
        1.40127987, 2.69859625, 0.77372736]
    | 17 => [0.50106549, 0.65457349, 4.83532073, 103.94177396, 1.22034776, 0.55599891,
        0.99731168, 0.5275797, 1.5566107, 0.59716511, 0.8432046, 0.5097021, 3.02295855,
        23.02072172, 0.73369365, 2.0934855, 9.09718533]
    | 18 => [0.50095048, 0.50864452, 116.49833154, 0.54957426, 1.34371329, 3.36716161,
        0.70224149, 25.78583082, 1.72176974, 0.52451158, 0.58554342, 0.91797527, 1.09234748,
        2.32450583, 0.63507926, 0.79326944, 10.17731485, 5.3993702]
    | 19 => [3.73117675, 5.99573557, 0.75405501, 129.77239844, 0.99784208, 0.5442113,
        11.31920792, 0.50085313, 2.56894868, 1.47457999, 0.50775129, 0.6191755, 0.85733643,
        1.19342964, 1.89668891, 0.52193218, 28.70895814, 0.57593767, 0.67700928]
    | 20 => [0.50077028, 0.5069904, 1.30047524, 12.52311806, 1.6129012, 143.76536998,
        1.08267819, 31.7907227, 4.11506368, 0.519743, 0.53968667, 6.62454016, 2.08135409,
        2.82683304, 0.92571219, 0.72260429, 0.56790042, 0.60601294, 0.65641482, 0.80975928]
    | _ => []
  | 1 => match M with
    | 2 => [0.56998789, 1.69859189]
    | 3 => [0.53391192, 3.44601684, 0.92457397]
    | 4 => [0.52000846, 5.84801488, 1.46164411, 0.70927878]
    | 5 => [0.97045893, 8.85298484, 2.15794431, 0.51336698, 0.62598727]
    | 6 => [3.00593438, 12.40210949, 0.78535133, 0.58484042, 1.30000478, 0.50970689]
    | 7 => [16.43010567, 4.0003348, 1.69275624, 0.56135711, 0.98455299, 0.69414294, 0.50748255]
    | 8 => [0.50603201, 20.86770462, 5.13612346, 0.83069204, 1.21911816, 2.14633476,
        0.54663294, 0.64177848]
    | 9 => [25.6439171, 6.40794264, 0.5050344, 0.74261526, 2.6591608, 0.53676794, 0.99056047,
        1.48706252, 0.60864258]
    | 10 => [30.68829417, 1.17192817, 1.78726047, 0.52982376, 0.50431918, 0.86044488,
        7.8099309, 3.22986843, 0.68683046, 0.58621444]
    | 11 => [0.50378925, 35.93393042, 0.99363246, 0.57027053, 0.64897316, 0.52474653,
        3.85735463, 9.33630714, 0.7782492, 1.37385524, 2.11904043]
    | 12 => [0.50338573, 41.31741418, 0.52091877, 0.62195236, 4.54033478, 0.55849849,
        0.88139433, 1.1412681, 10.98051128, 0.72248676, 2.48180885, 1.59573262]
    | 13 => [0.60191355, 0.68265354, 2.87506858, 5.27753675, 0.54954273, 0.50307142, 0.51796,
        1.30280397, 12.73581301, 46.78097204, 0.80539615, 1.8371467, 0.99541991]
    | 14 => [0.50282191, 52.2735576, 1.11983233, 14.595698, 0.58660159, 0.75115784, 0.65307138,
        1.47791449, 0.89692809, 6.06783403, 0.51562534, 3.29845681, 2.09783992, 0.54256332]
    | 15 => [0.51374938, 1.66627373, 6.90948562, 0.53701048, 0.82671796, 0.50262045,
        0.63040987, 16.55218436, 57.74880892, 3.75132855, 0.99656637, 0.57460771, 1.25425115,
        0.71085879, 2.37743854]
    | 16 => [0.53251634, 1.10397129, 0.77459073, 0.50245545, 1.86764801, 63.16776026,
        0.67996696, 0.56502152, 0.612616, 1.39841661, 0.51221886, 0.90885822, 7.80091195,
        2.67565505, 18.59768396, 4.23314259]
    | 17 => [4.74387164, 8.74143558, 0.59837029, 0.52882897, 0.50231873, 0.73467077,
        0.55723606, 2.08203762, 0.6557056, 0.84386349, 0.99731915, 1.21899192, 0.51095483,
        20.72672602, 68.50019668, 2.99252749, 1.55226259]
    | 18 => [0.5022041, 0.55081535, 1.34139356, 0.58675992, 3.32758594, 73.7175464, 1.71554614,
        1.09183698, 0.52576209, 2.30913802, 0.70328863, 0.63624059, 0.79408952, 22.93016201,
        5.28260568, 9.72872304, 0.50989774, 0.91834936]
    | 19 => [1.1922696, 1.47107281, 0.754984, 0.5090049, 5.84897369, 0.50210705, 0.85794803,
        0.67810534, 1.88818571, 3.68068961, 10.76141436, 0.52318366, 25.20121758, 0.62035781,
        0.99785036, 0.57716248, 78.79939956, 2.54886524, 0.54545533]
    | 20 => [27.53285347, 83.72975055, 0.65754366, 11.83795003, 0.54093216, 0.81052691,
        1.60793981, 6.44250844, 4.05164906, 0.50202419, 0.50824398, 0.72360616, 0.92605018,
        0.5209947, 1.29850579, 1.08222029, 0.56913027, 2.8011136, 0.60720895, 2.0700968]
    | _ => []
  | 2 => match M with
    | 2 => [1.67329868, 0.57289381]
    | 3 => [3.30826695, 0.5373787, 0.92457405]
    | 4 => [0.52365056, 0.71207692, 1.44990317, 5.42377641]
    | 5 => [0.51708553, 0.62939828, 7.87621952, 2.11836778, 0.97045893]
    | 6 => [10.52706852, 2.91384798, 1.29353361, 0.78773197, 0.58845872, 0.51346561]
    | 7 => [0.51126504, 0.69728394, 3.82161829, 1.67437171, 0.56506573, 0.98455481, 13.25519709]
    | 8 => [0.83271745, 0.64523131, 4.82675295, 0.55038743, 2.10859708, 1.21478179, 0.50982969,
        15.96393814]
    | 9 => [0.99054685, 0.50884231, 0.54054782, 0.61224365, 0.74545738, 1.47574166, 2.59243292,
        18.58247992, 5.91397015]
    | 10 => [0.50813454, 0.6900735, 1.1686967, 0.533621, 21.06405733, 0.58990017, 7.06842827,
        1.76565972, 0.86219325, 3.1223753]
    | 11 => [0.50761003, 0.65242796, 23.38109951, 0.57400444, 8.27539085, 0.52855467,
        2.08301117, 0.99363078, 1.36587294, 3.69478206, 0.78083252]
    | 12 => [1.13872598, 0.52473523, 2.42647806, 0.72552509, 0.50721069, 0.56226476, 9.5212926,
        25.52113096, 0.62553501, 0.88294173, 1.58117851, 4.30608714]
    | 13 => [1.81376857, 10.79255978, 27.48184901, 4.95240233, 2.79456256, 1.29671323,
        0.6859496, 0.60557162, 0.80775937, 0.55332843, 0.52178179, 0.50689955, 0.9954343]
    | 14 => [0.51945011, 0.50665244, 1.11768542, 0.54635948, 1.46703489, 3.18587451,
        5.63006462, 2.06294125, 0.7539773, 12.07727937, 0.59030279, 0.89827566, 29.26841843,
        0.65651632]
    | 15 => [13.36645552, 30.89028993, 0.71398235, 0.50645307, 0.82887223, 0.51757784,
        0.57834595, 0.63396522, 1.24931321, 0.54081793, 6.33555139, 1.64934075, 2.32817313,
        0.99656232, 3.59938118]
    | 16 => [0.91008368, 32.35924423, 0.56878365, 0.61624256, 0.51604983, 2.6086148,
        1.38986873, 0.68328291, 1.10216036, 7.06508676, 0.77723577, 0.50628973, 4.0331308,
        1.84305372, 14.64832029, 0.536331]
    | 17 => [0.60204809, 33.68750902, 1.5391942, 0.56101623, 0.73763853, 0.50615441,
        1.21487444, 0.51478793, 2.90385064, 0.65915403, 15.91870643, 0.99732293, 7.81500258,
        4.48656154, 2.04803864, 0.53264945, 0.84585323]
    | 18 => [17.16755739, 8.58203324, 0.50604092, 1.33437917, 0.70647254, 2.26371203,
        0.91946802, 34.88850558, 3.21303678, 4.95751243, 0.51373245, 0.52958669, 0.63978006,
        1.69691089, 0.59047345, 0.55460818, 1.09026941, 0.79657302]
    | 19 => [0.99785451, 0.54925773, 18.39057107, 0.52701147, 9.36281884, 0.51284094,
        2.48979141, 1.18873926, 5.4448419, 35.97445695, 3.53558757, 1.8628211, 1.4605054,
        0.68144074, 0.62396284, 0.75780222, 0.85979157, 0.58090237, 0.50594485]
    | 20 => [0.57288937, 36.95702075, 0.61086135, 0.50586281, 0.66098678, 3.87084352,
        1.29256497, 2.03669706, 0.81285875, 0.72665698, 10.15421635, 19.58334469, 1.59307571,
        1.08082848, 0.51208106, 5.94715006, 0.54474155, 2.72591983, 0.5248249, 0.92707131]
    | _ => []
  | 3 => match M with
    | 2 => [0.58009423, 1.61475671]
    | 3 => [0.54601048, 3.01484954, 0.92457408]
    | 4 => [0.53273474, 4.60959599, 0.71897996, 1.42207901]
    | 5 => [2.02782143, 6.20847021, 0.52636835, 0.97045884, 0.63786073]
    | 6 => [0.79358883, 1.27804404, 2.71159702, 0.52285298, 7.69468612, 0.59745813]
    | 7 => [9.01421102, 0.70504972, 3.44669363, 1.63122788, 0.57430277, 0.5207143, 0.98455473]
    | 8 => [0.83769031, 1.20435204, 0.65379547, 2.02203906, 0.55974784, 0.51931866, 4.20943149,
        10.15428711]
    | 9 => [0.5183584, 0.62120265, 0.54998076, 1.44897399, 0.99056019, 0.7524925, 11.12451034,
        2.44332527, 4.97973358]
    | 10 => [0.51766971, 5.74097156, 11.94430379, 0.86647514, 1.71513908, 1.16092303,
        0.69810077, 2.88849809, 0.5430979, 0.59907044]
    | 11 => [0.58330617, 1.34685534, 0.53806264, 0.66100147, 0.78720632, 6.48228504,
        12.63494347, 0.51715946, 2.00027229, 3.35099357, 0.9936465]
    | 12 => [7.19345185, 13.21763033, 2.301418, 0.51677077, 0.53426362, 0.73301243, 0.88670167,
        0.6344228, 1.54674947, 3.82533345, 1.13253407, 0.57164568]
    | 13 => [2.61594525, 0.51646796, 0.53132553, 0.69409679, 7.86844778, 0.61465857,
        4.30651387, 0.81354555, 0.99544263, 13.71084518, 1.28204135, 0.56276371, 1.75922945]
    | 14 => [14.12921075, 1.11258401, 1.44134806, 2.94184398, 0.55583452, 4.78908121,
        0.51622752, 0.66508152, 0.90163402, 8.50561058, 0.76097013, 1.9828288, 0.59952601,
        0.52900621]
    | 15 => [14.48642564, 9.10177106, 0.55031875, 0.51603341, 0.58765634, 0.52714239,
        0.83417426, 1.23747314, 0.72170963, 5.26980847, 0.99656684, 1.60955139, 0.64279542,
        2.21639217, 3.27638036]
    | 16 => [0.78377061, 0.62526217, 0.52562193, 0.54585339, 1.09781681, 1.78590467,
        14.79284308, 0.57816083, 2.4586654, 0.91310944, 9.65718979, 1.36954054, 3.61745717,
        0.51587446, 0.69150587, 5.74512382]
    | 17 => [0.52436516, 10.17291044, 0.61119272, 0.51574268, 1.96968648, 6.21210459,
        1.20494873, 0.99732608, 0.66770064, 15.05697411, 2.7084423, 0.74496189, 0.54218565,
        3.96308173, 1.50827045, 0.57043683, 0.85073018]
    | 18 => [0.80268015, 0.92219534, 4.31145962, 1.08646238, 0.53913484, 2.96453265,
        0.71434257, 0.56406383, 0.52331433, 0.64856217, 15.28572255, 2.16021516, 6.66831474,
        10.65068252, 1.31758874, 1.65317168, 0.5156322, 0.59971285]
    | 19 => [0.51553868, 7.1121415, 0.76474781, 11.09221356, 4.66077265, 0.52242668,
        0.63291549, 15.48494337, 1.8037996, 0.99785572, 2.35677891, 3.22588957, 1.18021839,
        0.55874009, 0.53656909, 0.86430683, 1.43538507, 0.59021236, 0.68969701]
    | 20 => [0.61994079, 0.5542447, 0.92956967, 0.66952289, 0.58225288, 0.73419468, 0.52167002,
        15.65937926, 3.49151906, 5.00938372, 1.27833205, 1.95972847, 0.51545881, 11.49957143,
        7.54235807, 0.53439011, 1.07745477, 1.55800776, 2.5586843, 0.81859311]
    | _ => []
  | 4 => match M with
    | 2 => [0.59563557, 1.50541872]
    | 3 => [0.56484541, 0.9245688, 2.54605612]
    | 4 => [0.73375507, 3.51442902, 1.36762629, 0.55263795]
    | 5 => [0.65617571, 0.54674458, 0.9704589, 4.31270689, 1.86254927]
    | 6 => [1.24704532, 2.37008646, 0.80603023, 0.61704862, 4.9370665, 0.54348006]
    | 7 => [0.54149044, 0.59447669, 5.41652909, 1.54840168, 0.9845544, 0.72173662, 2.86349551]
    | 8 => [0.54019056, 5.78430508, 3.32624599, 0.67231978, 0.58023364, 1.86326932, 0.84820779,
        1.18325486]
    | 9 => [6.06843828, 3.74978583, 0.5392957, 0.99056864, 2.18266908, 1.39632673, 0.64065916,
        0.57065124, 0.76751184]
    | 10 => [0.56388951, 6.29037877, 0.61905175, 4.13107823, 0.53865334, 2.49956211, 1.6191135,
        0.7153856, 1.14510986, 0.87552324]
    | 11 => [0.67952702, 6.46575637, 1.84779287, 0.53817747, 0.99364015, 0.8007591, 2.80842724,
        0.55893338, 0.60360767, 1.30897648, 4.47091216]
    | 12 => [6.60623628, 3.10568012, 0.59215413, 0.89462012, 0.74905399, 0.65370652,
        4.77144259, 0.53781461, 1.11986881, 2.07889593, 0.55519275, 1.47989517]
    | 13 => [2.30978735, 1.25268301, 0.58341686, 0.82583806, 3.38846892, 1.65574798,
        5.03656248, 0.99544475, 0.63442357, 6.71996498, 0.53753215, 0.71164398, 0.55229695]
    | 14 => [0.5500114, 6.81350362, 0.77590957, 0.53730728, 1.10217112, 0.57658532, 1.83507103,
        1.39055807, 2.53760691, 0.68356729, 5.26917182, 3.65606827, 0.90860206, 0.61962197]
    | 15 => [5.47370042, 6.89103876, 0.84546621, 0.54816904, 2.76076389, 0.53712712,
        0.66195405, 0.99643676, 0.73825278, 0.60796165, 1.21381076, 3.90725337, 1.53236617,
        0.57115304, 2.01615777]
    | 16 => [0.56673831, 0.6448415, 0.53697797, 0.7976593, 5.6558776, 4.13962774, 1.6777469,
        0.91941575, 2.97955895, 6.95497755, 0.59864266, 1.08883637, 0.54667133, 1.32911154,
        2.19646221, 0.70920553]
    | 17 => [0.86073193, 5.80924455, 0.9978438, 3.18482579, 2.3803012, 7.01207131, 0.53685725,
        4.36359145, 0.76081671, 1.44933689, 0.54542277, 1.82234187, 0.56313151, 0.63115087,
        0.59100793, 1.18398732, 0.6860663]
    | 18 => [4.56120355, 0.56009249, 5.95395338, 0.61982757, 0.8157569, 1.97175496, 3.3908333,
        1.07890479, 0.58477151, 0.73119493, 0.92774785, 2.55624736, 1.56992948, 1.28360488,
        7.05683188, 0.53675096, 0.54439601, 0.6676193]
    | 19 => [4.74590573, 0.53666476, 2.12088425, 0.54351562, 3.58685822, 0.57950529,
        6.08052385, 0.70750994, 0.87388224, 0.77954849, 1.69284254, 0.65233427, 7.09590848,
        0.9977728, 2.73045577, 1.38567105, 0.55756252, 0.61053146, 1.16304593]
    | 20 => [2.90348415, 0.63969696, 0.93492526, 1.25009592, 7.13078781, 4.92003011, 0.830678,
        0.60269106, 0.6879351, 6.19014037, 1.07030842, 1.81807115, 3.7710704, 0.55540038,
        0.53658931, 0.7504016, 1.48936404, 0.54277116, 0.5750778, 2.26815286]
    | _ => []

/-- All 95 three-decimal stiffness slopes reported in Appendix B (`cIdx = 0, 1, 2, 3, 4` for
$c = 0, 1/10, 1/5, 1/3, 1/2$, and $M \in \{2, \dots, 20\}$). -/
def srjTable5Slope (cIdx : Fin 5) (M : ℕ) : ℝ :=
  match M with
  | 2 => match cIdx with | 0 => 2.276 | 1 => 2.269 | 2 => 2.246 | 3 => 2.195 | 4 => 2.101
  | 3 => match cIdx with | 0 => 4.951 | 1 => 4.905 | 2 => 4.770 | 3 => 4.485 | 4 => 4.035
  | 4 => match cIdx with | 0 => 8.696 | 1 => 8.539 | 2 => 8.109 | 3 => 7.283 | 4 => 6.168
  | 5 => match cIdx with | 0 => 13.510 | 1 => 13.121 | 2 => 12.112 | 3 => 10.371 | 4 => 8.349
  | 6 => match cIdx with | 0 => 19.393 | 1 => 18.588 | 2 => 16.624 | 3 => 13.598 | 4 => 10.521
  | 7 => match cIdx with | 0 => 26.346 | 1 => 24.871 | 2 => 21.509 | 3 => 16.877 | 4 => 12.671
  | 8 => match cIdx with | 0 => 34.369 | 1 => 31.894 | 2 => 26.652 | 3 => 20.161 | 4 => 14.798
  | 9 => match cIdx with | 0 => 43.461 | 1 => 39.582 | 2 => 31.962 | 3 => 23.429 | 4 => 16.906
  | 10 => match cIdx with | 0 => 53.624 | 1 => 47.855 | 2 => 37.373 | 3 => 26.674 | 4 => 18.998
  | 11 => match cIdx with | 0 => 64.855 | 1 => 56.640 | 2 => 42.837 | 3 => 29.896 | 4 => 21.077
  | 12 => match cIdx with | 0 => 77.156 | 1 => 65.866 | 2 => 48.323 | 3 => 33.094 | 4 => 23.145
  | 13 => match cIdx with | 0 => 90.528 | 1 => 75.465 | 2 => 53.809 | 3 => 36.271 | 4 => 25.204
  | 14 => match cIdx with | 0 => 104.968 | 1 => 85.380 | 2 => 59.281 | 3 => 39.431 | 4 => 27.256
  | 15 => match cIdx with | 0 => 120.479 | 1 => 95.552 | 2 => 64.735 | 3 => 42.574 | 4 => 29.302
  | 16 => match cIdx with | 0 => 137.059 | 1 => 105.933 | 2 => 70.164 | 3 => 45.704 | 4 => 31.342
  | 17 => match cIdx with | 0 => 154.709 | 1 => 116.487 | 2 => 75.570 | 3 => 48.821 | 4 => 33.379
  | 18 => match cIdx with | 0 => 173.428 | 1 => 127.172 | 2 => 80.951 | 3 => 51.928 | 4 => 35.411
  | 19 => match cIdx with | 0 => 193.217 | 1 => 137.958 | 2 => 86.307 | 3 => 55.025 | 4 => 37.441
  | 20 => match cIdx with | 0 => 214.079 | 1 => 148.821 | 2 => 91.640 | 3 => 58.114 | 4 => 39.468
  | _ => 0

/-- Every scheme in Appendix C ($c \in \{0, 1/10, 1/5, 1/3, 1/2\}$, $M \in \{2, \dots, 20\}$)
contains exactly $M$ relaxation parameters. -/
theorem srjAppendixCScheme_length (cIdx : Fin 5) {M : ℕ} (hM : M ∈ Finset.Icc 2 20) :
    (srjAppendixCScheme cIdx M).length = M := by
  rcases Finset.mem_Icc.mp hM with ⟨hM1, hM2⟩
  fin_cases cIdx <;> interval_cases M <;> rfl

private lemma srjAppendixCScheme_c0_bounds {M : ℕ} (hM : M ∈ Finset.Icc 2 20) :
    (∀ w ∈ srjAppendixCScheme 0 M, 1 / 2 < w) ∧
      |(srjAppendixCScheme 0 M).sum - srjTable5Slope 0 M| < 1 / 1000 := by
  rcases Finset.mem_Icc.mp hM with ⟨hM1, hM2⟩
  interval_cases M <;> norm_num [srjAppendixCScheme, srjTable5Slope]

private lemma srjAppendixCScheme_c1_bounds {M : ℕ} (hM : M ∈ Finset.Icc 2 20) :
    (∀ w ∈ srjAppendixCScheme 1 M, 1 / 2 < w) ∧
      |(srjAppendixCScheme 1 M).sum - srjTable5Slope 1 M| < 1 / 1000 := by
  rcases Finset.mem_Icc.mp hM with ⟨hM1, hM2⟩
  interval_cases M <;> norm_num [srjAppendixCScheme, srjTable5Slope]

private lemma srjAppendixCScheme_c2_bounds {M : ℕ} (hM : M ∈ Finset.Icc 2 20) :
    (∀ w ∈ srjAppendixCScheme 2 M, 1 / 2 < w) ∧
      |(srjAppendixCScheme 2 M).sum - srjTable5Slope 2 M| < 1 / 1000 := by
  rcases Finset.mem_Icc.mp hM with ⟨hM1, hM2⟩
  interval_cases M <;> norm_num [srjAppendixCScheme, srjTable5Slope]

private lemma srjAppendixCScheme_c3_bounds {M : ℕ} (hM : M ∈ Finset.Icc 2 20) :
    (∀ w ∈ srjAppendixCScheme 3 M, 1 / 2 < w) ∧
      |(srjAppendixCScheme 3 M).sum - srjTable5Slope 3 M| < 1 / 1000 := by
  rcases Finset.mem_Icc.mp hM with ⟨hM1, hM2⟩
  interval_cases M <;> norm_num [srjAppendixCScheme, srjTable5Slope]

private lemma srjAppendixCScheme_c4_bounds {M : ℕ} (hM : M ∈ Finset.Icc 2 20) :
    (∀ w ∈ srjAppendixCScheme 4 M, 1 / 2 < w) ∧
      |(srjAppendixCScheme 4 M).sum - srjTable5Slope 4 M| < 1 / 1000 := by
  rcases Finset.mem_Icc.mp hM with ⟨hM1, hM2⟩
  interval_cases M <;> norm_num [srjAppendixCScheme, srjTable5Slope]

/-- Every relaxation weight across all 95 nonsymmetric SRJ schemes strictly exceeds $1/2$. -/
theorem srjAppendixCScheme_weights_gt_half (cIdx : Fin 5) {M : ℕ} (hM : M ∈ Finset.Icc 2 20) :
    ∀ w ∈ srjAppendixCScheme cIdx M, 1 / 2 < w := by
  fin_cases cIdx
  · exact (srjAppendixCScheme_c0_bounds hM).1
  · exact (srjAppendixCScheme_c1_bounds hM).1
  · exact (srjAppendixCScheme_c2_bounds hM).1
  · exact (srjAppendixCScheme_c3_bounds hM).1
  · exact (srjAppendixCScheme_c4_bounds hM).1

/-- Every three-decimal slope in Table 5 agrees with the exact sum of the corresponding Appendix C
SRJ weights to within $10^{-3}$. -/
theorem srjAppendixCScheme_slope_approx_table5 (cIdx : Fin 5) {M : ℕ}
    (hM : M ∈ Finset.Icc 2 20) :
    |srjSchemeSlope (srjAppendixCScheme cIdx M) - srjTable5Slope cIdx M| < 1 / 1000 := by
  rw [srjSchemeSlope_eq_sum]
  fin_cases cIdx
  · exact (srjAppendixCScheme_c0_bounds hM).2
  · exact (srjAppendixCScheme_c1_bounds hM).2
  · exact (srjAppendixCScheme_c2_bounds hM).2
  · exact (srjAppendixCScheme_c3_bounds hM).2
  · exact (srjAppendixCScheme_c4_bounds hM).2

/-- Every one of the 95 nonsymmetric SRJ schemes has stiffness slope strictly greater than $M$,
strictly dominating $M$ steps of unrelaxed Jacobi iteration. -/
theorem srjAppendixCScheme_slope_gt_jacobi (cIdx : Fin 5) {M : ℕ} (hM : M ∈ Finset.Icc 2 20) :
    (M : ℝ) < srjSchemeSlope (srjAppendixCScheme cIdx M) := by
  have happrox := srjAppendixCScheme_slope_approx_table5 cIdx hM
  have htab : (M : ℝ) + 1 / 1000 < srjTable5Slope cIdx M := by
    rcases Finset.mem_Icc.mp hM with ⟨hM1, hM2⟩
    fin_cases cIdx <;> interval_cases M <;> norm_num [srjTable5Slope]
  rw [abs_lt] at happrox
  linarith

/-- Consequently, every one of the 95 Appendix C SRJ schemes strictly accelerates standard $M$-step
Jacobi iteration in a stiff neighborhood $(1 - \delta, 1)$ near $\lambda = 1$. -/
theorem srjAppendixCScheme_stiff_acceleration (cIdx : Fin 5) {M : ℕ}
    (hM : M ∈ Finset.Icc 2 20) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo (1 - δ) 1,
      |(srjAmplificationPoly (srjAppendixCScheme cIdx M)).eval x| < |x ^ M| ∧ |x ^ M| < 1 := by
  have hM1 : 1 ≤ M := by rw [Finset.mem_Icc] at hM; omega
  exact exists_stiff_interval_lt_jacobi_of_slope_gt hM1 (srjAppendixCScheme_slope_gt_jacobi cIdx hM)

private lemma strictMonoOn_Icc_of_lt_succ {f : ℕ → ℝ} {a b : ℕ}
    (hstep : ∀ m, a ≤ m → m < b → f m < f (m + 1)) :
    StrictMonoOn f (Finset.Icc a b : Set ℕ) := by
  have haux : ∀ m n, a ≤ m → n ≤ b → m < n → f m < f n := by
    intro m n hm
    induction n with
    | zero => intro _ hmn; omega
    | succ k ih =>
      intro hkb hmn
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hmk
      · exact hstep m hm (by omega)
      · exact (ih (by omega) hmk).trans (hstep k (by omega) (by omega))
  intro m hm n hn hmn
  rw [Finset.coe_Icc, Set.mem_Icc] at hm hn
  exact haux m n hm.1 hn.2 hmn

private lemma strictAnti_fin5_of_steps {g : Fin 5 → ℝ}
    (h01 : g 1 < g 0) (h12 : g 2 < g 1) (h23 : g 3 < g 2) (h34 : g 4 < g 3) :
    StrictAnti g := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢ <;>
    first | exact absurd hij (by decide) | linarith

private lemma srjTable5Slope_step_M (cIdx : Fin 5) {m : ℕ} (hm_lo : 2 ≤ m) (hm_hi : m < 20) :
    srjTable5Slope cIdx m + 2 / 1000 < srjTable5Slope cIdx (m + 1) := by
  fin_cases cIdx <;> interval_cases m <;> norm_num [srjTable5Slope]

private lemma srjTable5Slope_step_c {M : ℕ} (hM : M ∈ Finset.Icc 2 20) :
    srjTable5Slope 1 M + 2 / 1000 < srjTable5Slope 0 M ∧
      srjTable5Slope 2 M + 2 / 1000 < srjTable5Slope 1 M ∧
      srjTable5Slope 3 M + 2 / 1000 < srjTable5Slope 2 M ∧
      srjTable5Slope 4 M + 2 / 1000 < srjTable5Slope 3 M := by
  rcases Finset.mem_Icc.mp hM with ⟨hM1, hM2⟩
  interval_cases M <;> norm_num [srjTable5Slope]

/-- Both the tabulated Table 5 slopes and the exact Appendix C stiffness slopes are strictly
increasing in $M \in \{2, \dots, 20\}$ for every fixed $c$, and strictly decreasing across
$c \in \{0, 1/10, 1/5, 1/3, 1/2\}$ for every fixed $M \in \{2, \dots, 20\}$. -/
theorem srjTable5Slope_mono_M_and_anti_c :
    (∀ cIdx : Fin 5, StrictMonoOn (srjTable5Slope cIdx) (Finset.Icc 2 20 : Set ℕ)) ∧
      (∀ cIdx : Fin 5,
        StrictMonoOn (fun M ↦ srjSchemeSlope (srjAppendixCScheme cIdx M))
          (Finset.Icc 2 20 : Set ℕ)) ∧
      (∀ M ∈ Finset.Icc 2 20, StrictAnti (fun cIdx : Fin 5 ↦ srjTable5Slope cIdx M)) ∧
      (∀ M ∈ Finset.Icc 2 20,
        StrictAnti (fun cIdx : Fin 5 ↦ srjSchemeSlope (srjAppendixCScheme cIdx M))) := by
  refine ⟨fun cIdx ↦ strictMonoOn_Icc_of_lt_succ fun m hm1 hm2 ↦ ?_,
    fun cIdx ↦ strictMonoOn_Icc_of_lt_succ fun m hm1 hm2 ↦ ?_,
    fun M hM ↦ ?_, fun M hM ↦ ?_⟩
  · linarith [srjTable5Slope_step_M cIdx hm1 hm2]
  · have hgap := srjTable5Slope_step_M cIdx hm1 hm2
    have ha1 := srjAppendixCScheme_slope_approx_table5 (M := m) cIdx
      (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)
    have ha2 := srjAppendixCScheme_slope_approx_table5 (M := m + 1) cIdx
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [abs_lt] at ha1 ha2
    linarith
  · obtain ⟨h01, h12, h23, h34⟩ := srjTable5Slope_step_c hM
    exact strictAnti_fin5_of_steps (by linarith) (by linarith) (by linarith) (by linarith)
  · obtain ⟨h01, h12, h23, h34⟩ := srjTable5Slope_step_c hM
    have ha0 := (abs_lt.mp (srjAppendixCScheme_slope_approx_table5 0 hM))
    have ha1 := (abs_lt.mp (srjAppendixCScheme_slope_approx_table5 1 hM))
    have ha2 := (abs_lt.mp (srjAppendixCScheme_slope_approx_table5 2 hM))
    have ha3 := (abs_lt.mp (srjAppendixCScheme_slope_approx_table5 3 hM))
    have ha4 := (abs_lt.mp (srjAppendixCScheme_slope_approx_table5 4 hM))
    exact strictAnti_fin5_of_steps (by linarith) (by linarith) (by linarith) (by linarith)

/-- Verification of Section 3's Table 3 (`srjTable3M2`, $M = 2$) against the stiffness metric and
Table 5: every row has length $2$, weights $> 1/2$, slope $> 2$ matching Table 5 within $10^{-3}$,
and strictly decreasing slope across $c \in \{0, 1/10, 1/5, 1/3, 1/2\}$. -/
theorem srjTable3M2_props :
    (∀ idx : Fin 5, (srjTable3M2 idx).length = 2 ∧
      (∀ w ∈ srjTable3M2 idx, 1 / 2 < w) ∧
      (2 : ℝ) < srjSchemeSlope (srjTable3M2 idx) ∧
      |srjSchemeSlope (srjTable3M2 idx) - srjTable5Slope idx 2| < 1 / 1000) ∧
    StrictAnti (fun idx : Fin 5 ↦ srjSchemeSlope (srjTable3M2 idx)) := by
  refine ⟨fun idx ↦ ?_,
    strictAnti_fin5_of_steps (by norm_num [srjTable3M2_zero, srjTable3M2_one])
      (by norm_num [srjTable3M2_one, srjTable3M2_two])
      (by norm_num [srjTable3M2_two, srjTable3M2_three])
      (by norm_num [srjTable3M2_three, srjTable3M2_four])⟩
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, srjTable3M2_zero, srjTable3M2_one,
      srjTable3M2_two, srjTable3M2_three, srjTable3M2_four, srjTable5Slope, srjSchemeSlope_eq_sum,
      List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] <;>
    norm_num

/-- Verification of Section 3's Table 4 (`srjTable4M5`, $M = 5$) against the stiffness metric and
Table 5: every row has length $5$, weights $> 1/2$, slope $> 5$ matching Table 5 within $10^{-3}$,
and strictly decreasing slope across $c \in \{0, 1/10, 1/5, 1/3, 1/2\}$. -/
theorem srjTable4M5_props :
    (∀ idx : Fin 5, (srjTable4M5 idx).length = 5 ∧
      (∀ w ∈ srjTable4M5 idx, 1 / 2 < w) ∧
      (5 : ℝ) < srjSchemeSlope (srjTable4M5 idx) ∧
      |srjSchemeSlope (srjTable4M5 idx) - srjTable5Slope idx 5| < 1 / 1000) ∧
    StrictAnti (fun idx : Fin 5 ↦ srjSchemeSlope (srjTable4M5 idx)) := by
  refine ⟨fun idx ↦ ?_,
    strictAnti_fin5_of_steps (by norm_num [srjTable4M5_zero, srjTable4M5_one])
      (by norm_num [srjTable4M5_one, srjTable4M5_two])
      (by norm_num [srjTable4M5_two, srjTable4M5_three])
      (by norm_num [srjTable4M5_three, srjTable4M5_four])⟩
  fin_cases idx <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, srjTable4M5_zero, srjTable4M5_one,
      srjTable4M5_two, srjTable4M5_three, srjTable4M5_four, srjTable5Slope, srjSchemeSlope_eq_sum,
      List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.sum_cons, List.sum_nil] <;>
    norm_num

/-- Definitional identity between `srjAppendixCScheme 4 7` (`c = 1/2, M = 7` in Appendix C) and
`srjOptimizedM7Half` in Section 3.2 Figure 6. -/
@[simp] theorem srjAppendixCScheme_four_seven :
    srjAppendixCScheme 4 7 = srjOptimizedM7Half := by
  rw [srjOptimizedM7Half_def]; rfl

/-- The tabulated $M = 7, c = 1/2$ schedule `srjAppendixCScheme 4 7` satisfies
$\|G_7(z; \omega)\| < 1$ across the entire complex ellipse $\mathcal{E}(7, 1/2)$. -/
theorem srjAppendixCScheme_four_seven_lt_one_on_halfEllipse {z : ℂ}
    (hz : z ∈ srjEllipse 7 (1 / 2)) :
    ‖(srjAmplificationPoly ((srjAppendixCScheme 4 7).map Complex.ofReal)).eval z‖ < 1 := by
  rw [srjAppendixCScheme_four_seven]
  exact norm_eval_srjOptimizedM7Half_lt_one hz

end AppendixCSchemesAndTable5Slopes

end Papers.arxiv_2112_06854

end
