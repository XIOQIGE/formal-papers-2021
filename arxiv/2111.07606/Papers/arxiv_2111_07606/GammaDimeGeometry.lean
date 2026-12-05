module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio A. Letizia, Andrea M. Tonello,
   "Discriminative Mutual Information Estimation for the Design of Channel Capacity Driven
   Autoencoders", arXiv:2111.07606 (v1), https://arxiv.org/abs/2111.07606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07606.GammaDime

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Pointwise Geometry, Curvature Regimes, and Benchmarks for $\gamma$-DIME

This module formalizes the pointwise optimization landscape, global/local concavity–convexity
regimes, derivative flatness ordering from Figure 1 (``, `pics/gammaDIME.pdf`),
and binary-channel non-vacuity benchmarks of `arXiv:2111.07606v1` under standard Lean axioms:

1. **Pointwise curves and global maximizer**: `gammaDimePointwise`, `gammaDimeNormalized`, first
   derivatives, critical-point characterization `deriv_gammaDimeNormalized_eq_zero_iff` at
   $d^* = R^{1/\gamma}$, global optimality `gammaDimeNormalized_le_opt`, peak values $-1/\gamma$ at
   $R = 1$ (`gammaDimeNormalized_figure_peaks`), and second derivative $-\gamma < 0$ at $d^* = 1$.
2. **Figure 1 (`pics/gammaDIME.pdf`) concavity–convexity regimes and slope ordering**:
   * Second-derivative numerator `deriv_deriv_gammaDimeNormalized_eq_div_sq`:
     $d^2 \frac{d^2}{dd^2}(j_\gamma(R,d)/\gamma) = -R + (1-\gamma)d^\gamma$.
   * For $\gamma \ge 1$: global strict concavity `strictConcaveOn_gammaDimeNormalized_of_one_le` on
     $(0, \infty)$.
   * For $0 < \gamma < 1$: inflection point `gammaDimeInflection γ R := (R / (1 - γ)) ^ (1 / γ)`
     (`256 / 81` at $\gamma = 1/4, R = 1$), strict concavity on `(0, gammaDimeInflection γ R)`
     (`strictConcaveOn_gammaDimeNormalized_Ioo`), and strict convexity on
     `(gammaDimeInflection γ R, ∞)` (`strictConvexOn_gammaDimeNormalized_Ioi`).
   * Slope flatness ordering `abs_deriv_gammaDimeNormalized_lt`: larger $\gamma > 0$ produces
     strictly steeper $|(j_\gamma(1,d)/\gamma)'|$ for every $d > 0, d \ne 1$.
3. **Binary-channel non-vacuity benchmarks**: `gammaDimeJointBound_optDisc_diagonalBoolMeasure`,
   `gammaDimeChannelBound_optDisc_uniformBoolMeasure_id`, `correlatedBoolMeasure`, and
   `exists_positive_channel_gammaDime_witness`.

## Main declarations

* `Papers.arxiv_2111_07606.gammaDimePointwise`, `Papers.arxiv_2111_07606.gammaDimeNormalized`,
  `Papers.arxiv_2111_07606.gammaDimeNormalized_le_opt`,
  `Papers.arxiv_2111_07606.gammaDimeNormalized_figure_peaks`,
  `Papers.arxiv_2111_07606.second_deriv_gammaDimeNormalized_at_one`
* `Papers.arxiv_2111_07606.deriv_deriv_gammaDimeNormalized_eq_div_sq`,
  `Papers.arxiv_2111_07606.strictConcaveOn_gammaDimeNormalized_of_one_le`,
  `Papers.arxiv_2111_07606.gammaDimeInflection`,
  `Papers.arxiv_2111_07606.strictConcaveOn_gammaDimeNormalized_Ioo`,
  `Papers.arxiv_2111_07606.strictConvexOn_gammaDimeNormalized_Ioi`,
  `Papers.arxiv_2111_07606.abs_deriv_gammaDimeNormalized_lt`
* `Papers.arxiv_2111_07606.correlatedBoolMeasure`,
  `Papers.arxiv_2111_07606.exists_positive_channel_gammaDime_witness`

## Source correspondence

* `Theory.tex`: Section IV `` and
  ``.
* `pics/gammaDIME.pdf`: Figure 1 curves $J_\gamma(D)/\gamma$ for
  $\gamma \in \{0.25, 0.5, 1, 2, 3, 5, 10\}$ at $R = 1$.

## Formalization Notes

None in this module (see `Papers/arxiv_2111_07606/Errata.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2111_07606

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section PointwiseConcavity

/-- The pointwise $\gamma$-DIME integrand $j_\gamma(R, d) = \gamma R \log d - d^\gamma$ at
density ratio $R$ and discriminator value $d > 0$. -/
noncomputable def gammaDimePointwise (γ R d : ℝ) : ℝ := γ * R * Real.log d - d ^ γ

/-- Definitional unfolding of `gammaDimePointwise`. -/
theorem gammaDimePointwise_def (γ R d : ℝ) :
    gammaDimePointwise γ R d = γ * R * Real.log d - d ^ γ := by rfl

/-- The normalized pointwise $\gamma$-DIME curve
$j_\gamma(R, d) / \gamma = R \log d - d^\gamma / \gamma$ plotted as $J_\gamma(D) / \gamma$. -/
noncomputable def gammaDimeNormalized (γ R d : ℝ) : ℝ := R * Real.log d - d ^ γ / γ

/-- Definitional unfolding of `gammaDimeNormalized`. -/
theorem gammaDimeNormalized_def (γ R d : ℝ) :
    gammaDimeNormalized γ R d = R * Real.log d - d ^ γ / γ := by rfl

/-- For $\gamma \ne 0$, `gammaDimePointwise` is $\gamma$ times `gammaDimeNormalized`. -/
theorem gammaDimePointwise_eq_mul_normalized {γ : ℝ} (hγ : γ ≠ 0) (R d : ℝ) :
    gammaDimePointwise γ R d = γ * gammaDimeNormalized γ R d := by
  rw [gammaDimePointwise_def, gammaDimeNormalized_def]; field_simp [hγ]

/-- First derivative of `gammaDimePointwise γ R` at $d > 0$:
$\frac{\partial}{\partial d} j_\gamma(R, d) = \frac{\gamma R}{d} - \gamma d^{\gamma - 1}$. -/
theorem hasDerivAt_gammaDimePointwise (γ R : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (gammaDimePointwise γ R) (γ * R / d - γ * d ^ (γ - 1)) d := by
  unfold gammaDimePointwise
  have h1 : HasDerivAt (fun u : ℝ ↦ γ * R * Real.log u) (γ * R / d) d := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hd.ne').const_mul (γ * R)
  exact h1.sub (Real.hasDerivAt_rpow_const (Or.inl hd.ne'))

/-- First derivative of `gammaDimeNormalized γ R` at $d > 0$ when $\gamma \ne 0$:
$\frac{\partial}{\partial d}\bigl(j_\gamma(R, d) / \gamma\bigr) = \frac{R}{d} - d^{\gamma - 1}$. -/
theorem hasDerivAt_gammaDimeNormalized {γ : ℝ} (hγ : γ ≠ 0) (R : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (gammaDimeNormalized γ R) (R / d - d ^ (γ - 1)) d := by
  unfold gammaDimeNormalized
  have h1 : HasDerivAt (fun u : ℝ ↦ R * Real.log u) (R / d) d := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hd.ne').const_mul R
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ γ / γ) (d ^ (γ - 1)) d := by
    convert (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hd.ne')).div_const γ using 1
    rw [mul_div_cancel_left₀ _ hγ]
  exact h1.sub h2

private lemma rpow_gamma_eq_iff_eq_rpow_one_div {γ R d : ℝ}
    (hγ : 0 < γ) (hR : 0 < R) (hd : 0 < d) : d ^ γ = R ↔ d = R ^ (1 / γ) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← h, ← Real.rpow_mul hd.le, mul_one_div_cancel hγ.ne', Real.rpow_one]
  · rintro rfl; rw [← Real.rpow_mul hR.le, one_div_mul_cancel hγ.ne', Real.rpow_one]

/-- **Critical point characterization of the normalized $\gamma$-DIME curve**: for $\gamma > 0$,
$R > 0$, and $d > 0$, the derivative $R / d - d^{\gamma - 1}$ vanishes iff $d = R^{1 / \gamma}$. -/
theorem deriv_gammaDimeNormalized_eq_zero_iff {γ R d : ℝ}
    (hγ : 0 < γ) (hR : 0 < R) (hd : 0 < d) :
    R / d - d ^ (γ - 1) = 0 ↔ d = R ^ (1 / γ) := by
  rw [sub_eq_zero, div_eq_iff hd.ne',
    show d ^ (γ - 1) * d = d ^ γ by rw [← Real.rpow_add_one hd.ne', sub_add_cancel],
    eq_comm, rpow_gamma_eq_iff_eq_rpow_one_div hγ hR hd]

/-- Value of `gammaDimePointwise` at $d^* = R^{1/\gamma}$:
$j_\gamma(R, R^{1/\gamma}) = R \log R - R$. -/
theorem gammaDimePointwise_opt {γ R : ℝ} (hγ : γ ≠ 0) (hR : 0 < R) :
    gammaDimePointwise γ R (R ^ (1 / γ)) = R * Real.log R - R := by
  rw [gammaDimePointwise_def, Real.log_rpow hR, ← Real.rpow_mul hR.le,
    one_div_mul_cancel hγ, Real.rpow_one]; field_simp [hγ]

/-- Value of `gammaDimeNormalized` at $d^* = R^{1/\gamma}$: $(R \log R - R) / \gamma$. -/
theorem gammaDimeNormalized_opt {γ R : ℝ} (hγ : γ ≠ 0) (hR : 0 < R) :
    gammaDimeNormalized γ R (R ^ (1 / γ)) = (R * Real.log R - R) / γ := by
  rw [gammaDimeNormalized_def, Real.log_rpow hR, ← Real.rpow_mul hR.le,
    one_div_mul_cancel hγ, Real.rpow_one]; field_simp [hγ]

/-- **Strict global maximality of $d^* = R^{1/\gamma}$ for `gammaDimePointwise`**. -/
theorem gammaDimePointwise_le_opt {γ R d : ℝ} (hγ : 0 < γ) (hR : 0 < R) (hd : 0 < d) :
    gammaDimePointwise γ R d ≤ gammaDimePointwise γ R (R ^ (1 / γ)) := by
  have hkl := TauCeti.mul_sub_exp_sub_one_le_klFun hR.le (Real.log d * γ)
  rw [InformationTheory.klFun_apply, Real.exp_mul, Real.exp_log hd] at hkl
  rw [gammaDimePointwise_opt hγ.ne' hR, gammaDimePointwise_def]; linarith

/-- Equality holds in `gammaDimePointwise_le_opt` iff $d = R^{1/\gamma}$. -/
theorem gammaDimePointwise_eq_opt_iff {γ R d : ℝ} (hγ : 0 < γ) (hR : 0 < R) (hd : 0 < d) :
    gammaDimePointwise γ R d = gammaDimePointwise γ R (R ^ (1 / γ)) ↔ d = R ^ (1 / γ) := by
  have hkl := TauCeti.mul_sub_exp_sub_one_eq_klFun_iff hR.le (Real.log d * γ)
  rw [InformationTheory.klFun_apply, Real.exp_mul, Real.exp_log hd] at hkl
  rw [gammaDimePointwise_opt hγ.ne' hR, gammaDimePointwise_def,
    ← rpow_gamma_eq_iff_eq_rpow_one_div hγ hR hd]
  refine ⟨fun h ↦ (hkl.mp (by linarith)).symm, fun h ↦ ?_⟩
  have h' := hkl.mpr h.symm; linarith

/-- **Strict global maximality of $d^* = R^{1/\gamma}$ for `gammaDimeNormalized`**. -/
theorem gammaDimeNormalized_le_opt {γ R d : ℝ} (hγ : 0 < γ) (hR : 0 < R) (hd : 0 < d) :
    gammaDimeNormalized γ R d ≤ gammaDimeNormalized γ R (R ^ (1 / γ)) := by
  have h := gammaDimePointwise_le_opt hγ hR hd
  rwa [gammaDimePointwise_eq_mul_normalized hγ.ne', gammaDimePointwise_eq_mul_normalized hγ.ne',
    mul_le_mul_iff_right₀ hγ] at h

/-- Equality holds in `gammaDimeNormalized_le_opt` iff $d = R^{1/\gamma}$. -/
theorem gammaDimeNormalized_eq_opt_iff {γ R d : ℝ} (hγ : 0 < γ) (hR : 0 < R) (hd : 0 < d) :
    gammaDimeNormalized γ R d = gammaDimeNormalized γ R (R ^ (1 / γ)) ↔ d = R ^ (1 / γ) := by
  rw [← mul_right_inj' hγ.ne', ← gammaDimePointwise_eq_mul_normalized hγ.ne',
    ← gammaDimePointwise_eq_mul_normalized hγ.ne', gammaDimePointwise_eq_opt_iff hγ hR hd]

/-- Peak value of the normalized $\gamma$-DIME curve at $R = 1$ and $D^* = 1$: $-1 / \gamma$. -/
@[simp, grind =]
theorem gammaDimeNormalized_one_one (γ : ℝ) : gammaDimeNormalized γ 1 1 = -1 / γ := by
  rw [gammaDimeNormalized_def, Real.log_one, mul_zero, Real.one_rpow, zero_sub, neg_div]

/-- At $R = 1$, `gammaDimeNormalized γ 1` attains its global maximum on $(0, \infty)$ at $d = 1$. -/
theorem gammaDimeNormalized_le_at_one {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) :
    gammaDimeNormalized γ 1 d ≤ gammaDimeNormalized γ 1 1 := by
  simpa using gammaDimeNormalized_le_opt hγ zero_lt_one hd

/-- At $R = 1$, `gammaDimeNormalized γ 1 d = gammaDimeNormalized γ 1 1` iff $d = 1$. -/
theorem gammaDimeNormalized_eq_at_one_iff {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) :
    gammaDimeNormalized γ 1 d = gammaDimeNormalized γ 1 1 ↔ d = 1 := by
  simpa using gammaDimeNormalized_eq_opt_iff hγ zero_lt_one hd

/-- Exact peak values of $J_\gamma(1)/\gamma = -1/\gamma$ for the seven parameters
$\gamma \in \{0.25, 0.5, 1, 2, 3, 5, 10\}$ plotted in `pics/gammaDIME.pdf`. -/
theorem gammaDimeNormalized_figure_peaks :
    gammaDimeNormalized (1 / 4) 1 1 = -4 ∧ gammaDimeNormalized (1 / 2) 1 1 = -2 ∧
      gammaDimeNormalized 1 1 1 = -1 ∧ gammaDimeNormalized 2 1 1 = -1 / 2 ∧
      gammaDimeNormalized 3 1 1 = -1 / 3 ∧ gammaDimeNormalized 5 1 1 = -1 / 5 ∧
      gammaDimeNormalized 10 1 1 = -1 / 10 := by
  simp only [gammaDimeNormalized_one_one]; norm_num

/-- Second derivative of `gammaDimeNormalized γ R` at $d > 0$ when $\gamma \ne 0$:
$-R / d^2 - (\gamma - 1) d^{\gamma - 2}$. -/
theorem hasDerivAt_deriv_gammaDimeNormalized {γ : ℝ} (hγ : γ ≠ 0) (R : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (deriv (gammaDimeNormalized γ R)) (-R / d ^ 2 - (γ - 1) * d ^ (γ - 2)) d := by
  have h1 : HasDerivAt (fun u : ℝ ↦ R / u) (-R / d ^ 2) d := by
    convert (hasDerivAt_inv hd.ne').const_mul R using 1
    · ext u; exact div_eq_mul_inv R u
    · ring
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (γ - 1)) ((γ - 1) * d ^ (γ - 2)) d := by
    rw [show γ - 2 = γ - 1 - 1 by ring]
    exact Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hd.ne')
  refine (h1.sub h2).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hd] with u hu using (hasDerivAt_gammaDimeNormalized hγ R hu).deriv

/-- Explicit formula for `deriv (deriv (gammaDimeNormalized γ R)) d` for $\gamma \ne 0, d > 0$. -/
theorem deriv_deriv_gammaDimeNormalized {γ : ℝ} (hγ : γ ≠ 0) (R : ℝ) {d : ℝ} (hd : 0 < d) :
    deriv (deriv (gammaDimeNormalized γ R)) d = -R / d ^ 2 - (γ - 1) * d ^ (γ - 2) :=
  (hasDerivAt_deriv_gammaDimeNormalized hγ R hd).deriv

/-- Factored form of the second derivative:
$\frac{d^2}{dd^2}(j_\gamma(R,d)/\gamma) = \frac{-R + (1 - \gamma) d^\gamma}{d^2}$ for
$\gamma \ne 0$ and $d > 0$. -/
theorem deriv_deriv_gammaDimeNormalized_eq_div_sq {γ : ℝ} (hγ : γ ≠ 0) (R : ℝ) {d : ℝ}
    (hd : 0 < d) :
    deriv (deriv (gammaDimeNormalized γ R)) d = (-R + (1 - γ) * d ^ γ) / d ^ 2 := by
  rw [deriv_deriv_gammaDimeNormalized hγ R hd]
  have hd2_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
  have hrpow : d ^ γ = d ^ (γ - 2) * d ^ 2 := by
    rw [← Real.rpow_two d, ← Real.rpow_add hd, sub_add_cancel]
  rw [hrpow]
  field_simp [hd2_ne]
  ring

/-- At $R = 1$ and $d^* = 1$, `deriv (deriv (gammaDimeNormalized γ 1)) 1 = -γ`. -/
theorem second_deriv_gammaDimeNormalized_at_one {γ : ℝ} (hγ : γ ≠ 0) :
    deriv (deriv (gammaDimeNormalized γ 1)) 1 = -γ := by
  rw [deriv_deriv_gammaDimeNormalized hγ 1 zero_lt_one]; simp; ring

/-- Strict negativity of `deriv (deriv (gammaDimeNormalized γ 1)) 1` for every $\gamma > 0$. -/
theorem second_deriv_gammaDimeNormalized_at_one_neg {γ : ℝ} (hγ : 0 < γ) :
    deriv (deriv (gammaDimeNormalized γ 1)) 1 < 0 := by
  rw [second_deriv_gammaDimeNormalized_at_one hγ.ne']; exact neg_lt_zero.mpr hγ

private lemma continuousOn_gammaDimeNormalized_of_subset {γ : ℝ} (hγ : γ ≠ 0) (R : ℝ)
    {D : Set ℝ} (hD : D ⊆ Set.Ioi 0) :
    ContinuousOn (gammaDimeNormalized γ R) D := fun _ hd ↦
  (hasDerivAt_gammaDimeNormalized hγ R (hD hd)).continuousAt.continuousWithinAt

/-- **Figure 1 global strict concavity regime ($\gamma \ge 1$)**: for $\gamma \ge 1$ and $R > 0$,
`gammaDimeNormalized γ R` is strictly concave on $(0, \infty)$. -/
theorem strictConcaveOn_gammaDimeNormalized_of_one_le {γ R : ℝ} (hγ : 1 ≤ γ) (hR : 0 < R) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (gammaDimeNormalized γ R) := by
  have hγ_ne : γ ≠ 0 := (zero_lt_one.trans_le hγ).ne'
  refine strictConcaveOn_of_deriv2_neg (convex_Ioi 0)
    (continuousOn_gammaDimeNormalized_of_subset hγ_ne R Subset.rfl) fun d hd ↦ ?_
  rw [interior_Ioi] at hd
  change deriv (deriv (gammaDimeNormalized γ R)) d < 0
  rw [deriv_deriv_gammaDimeNormalized_eq_div_sq hγ_ne R hd]
  have hnonpos : (1 - γ) * d ^ γ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hγ) (Real.rpow_nonneg hd.le γ)
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hd)

/-- **Figure 1 global concavity regime ($\gamma \ge 1$)**: `gammaDimeNormalized γ R` is concave
on $(0, \infty)$. -/
theorem concaveOn_gammaDimeNormalized_of_one_le {γ R : ℝ} (hγ : 1 ≤ γ) (hR : 0 < R) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (gammaDimeNormalized γ R) :=
  (strictConcaveOn_gammaDimeNormalized_of_one_le hγ hR).concaveOn

/-- The inflection radius $d_{\mathrm{infl}}(\gamma, R) = (R / (1 - \gamma))^{1/\gamma}$ where
$\frac{d^2}{dd^2}(j_\gamma(R,d)/\gamma)$ changes sign for $0 < \gamma < 1$ (`pics/gammaDIME.pdf`).
-/
noncomputable def gammaDimeInflection (γ R : ℝ) : ℝ := (R / (1 - γ)) ^ (1 / γ)

/-- Definitional unfolding of `gammaDimeInflection`. -/
theorem gammaDimeInflection_def (γ R : ℝ) :
    gammaDimeInflection γ R = (R / (1 - γ)) ^ (1 / γ) := by rfl

/-- At $\gamma = 1/4, R = 1$, the inflection point lies at $256 / 81 < 4$ inside $(0, 4]$. -/
theorem gammaDimeInflection_quarter_one :
    gammaDimeInflection (1 / 4) 1 = 256 / 81 := by
  rw [gammaDimeInflection_def]
  have h1 : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by norm_num
  have h2 : (1 : ℝ) / (1 / 4) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h1, h2, Real.rpow_natCast]
  norm_num

/-- **Figure 1 local strict concavity regime ($0 < \gamma < 1$)**: `gammaDimeNormalized γ R` is
strictly concave on $(0, (R/(1-\gamma))^{1/\gamma})$. -/
theorem strictConcaveOn_gammaDimeNormalized_Ioo {γ R : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hR : 0 < R) :
    StrictConcaveOn ℝ (Set.Ioo 0 (gammaDimeInflection γ R)) (gammaDimeNormalized γ R) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo _ _)
    (continuousOn_gammaDimeNormalized_of_subset hγ0.ne' R Set.Ioo_subset_Ioi_self) fun d hd ↦ ?_
  rw [interior_Ioo] at hd
  change deriv (deriv (gammaDimeNormalized γ R)) d < 0
  rw [deriv_deriv_gammaDimeNormalized_eq_div_sq hγ0.ne' R hd.1]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hrpow_infl : (gammaDimeInflection γ R) ^ γ = R / (1 - γ) := by
    rw [gammaDimeInflection_def, ← Real.rpow_mul (div_pos hR h1γ).le,
      one_div_mul_cancel hγ0.ne', Real.rpow_one]
  have hpow_lt : d ^ γ < R / (1 - γ) := by
    rw [← hrpow_infl]
    exact Real.rpow_lt_rpow hd.1.le hd.2 hγ0
  have hnum : (1 - γ) * d ^ γ < R := by rwa [lt_div_iff₀' h1γ] at hpow_lt
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hd.1)

/-- **Figure 1 strict convexity tail ($0 < \gamma < 1$)**: past the inflection point,
`gammaDimeNormalized γ R` is strictly convex on $((R/(1-\gamma))^{1/\gamma}, \infty)$. -/
theorem strictConvexOn_gammaDimeNormalized_Ioi {γ R : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hR : 0 < R) :
    StrictConvexOn ℝ (Set.Ioi (gammaDimeInflection γ R)) (gammaDimeNormalized γ R) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hinfl_pos : 0 < gammaDimeInflection γ R := by
    rw [gammaDimeInflection_def]
    exact Real.rpow_pos_of_pos (div_pos hR h1γ) _
  refine strictConvexOn_of_deriv2_pos (convex_Ioi _)
    (continuousOn_gammaDimeNormalized_of_subset hγ0.ne' R
      (fun d hd ↦ hinfl_pos.trans hd)) fun d hd ↦ ?_
  rw [interior_Ioi] at hd
  change 0 < deriv (deriv (gammaDimeNormalized γ R)) d
  have hd_pos : 0 < d := hinfl_pos.trans hd
  rw [deriv_deriv_gammaDimeNormalized_eq_div_sq hγ0.ne' R hd_pos]
  have hrpow_infl : (gammaDimeInflection γ R) ^ γ = R / (1 - γ) := by
    rw [gammaDimeInflection_def, ← Real.rpow_mul (div_pos hR h1γ).le,
      one_div_mul_cancel hγ0.ne', Real.rpow_one]
  have hpow_lt : R / (1 - γ) < d ^ γ := by
    rw [← hrpow_infl]
    exact Real.rpow_lt_rpow hinfl_pos.le hd hγ0
  have hnum : R < (1 - γ) * d ^ γ := by rwa [div_lt_iff₀' h1γ] at hpow_lt
  exact div_pos (by linarith) (sq_pos_of_pos hd_pos)

/-- **Figure 1 derivative flatness ordering**: at unit density ratio $R = 1$, for every
$0 < \gamma_1 < \gamma_2$ and every $d > 0$ with $d \ne 1$, larger $\gamma$ gives strictly larger
slope magnitude $|\frac{d}{dd}(J_\gamma(d)/\gamma)|$. -/
theorem abs_deriv_gammaDimeNormalized_lt {γ₁ γ₂ d : ℝ}
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂) (hd : 0 < d) (hd1 : d ≠ 1) :
    |deriv (gammaDimeNormalized γ₁ 1) d| < |deriv (gammaDimeNormalized γ₂ 1) d| := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγ
  rw [(hasDerivAt_gammaDimeNormalized hγ₁.ne' 1 hd).deriv,
    (hasDerivAt_gammaDimeNormalized hγ₂.ne' 1 hd).deriv]
  have hid (γ : ℝ) : |1 / d - d ^ (γ - 1)| = d⁻¹ * |1 - d ^ γ| := by
    have hlin : 1 / d - d ^ (γ - 1) = d⁻¹ * (1 - d ^ γ) := by
      rw [mul_sub, mul_one, one_div,
        show d⁻¹ * d ^ γ = d ^ (γ - 1) by
          rw [← Real.rpow_neg_one d, ← Real.rpow_add hd, neg_add_eq_sub]]
    rw [hlin, abs_mul, abs_of_pos (inv_pos.mpr hd)]
  rw [hid γ₁, hid γ₂]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hd)
  rcases lt_or_gt_of_ne hd1 with hlt | hgt
  · have hlt1 : d ^ γ₂ < d ^ γ₁ := Real.rpow_lt_rpow_of_exponent_gt hd hlt hγ
    have hle1 : d ^ γ₁ ≤ 1 := Real.rpow_le_one hd.le hlt.le hγ₁.le
    have hle2 : d ^ γ₂ ≤ 1 := hlt1.le.trans hle1
    rw [abs_of_nonneg (sub_nonneg.mpr hle1), abs_of_nonneg (sub_nonneg.mpr hle2)]
    linarith
  · have hgt1 : d ^ γ₁ < d ^ γ₂ := Real.rpow_lt_rpow_of_exponent_lt hgt hγ
    have hge1 : 1 ≤ d ^ γ₁ := Real.one_le_rpow hgt.le hγ₁.le
    have hge2 : 1 ≤ d ^ γ₂ := hge1.trans hgt1.le
    rw [abs_sub_comm 1 (d ^ γ₁), abs_sub_comm 1 (d ^ γ₂),
      abs_of_nonneg (sub_nonneg.mpr hge1), abs_of_nonneg (sub_nonneg.mpr hge2)]
    linarith

end PointwiseConcavity

section Benchmarks

private lemma prod_uniformBoolMeasure_singleton (p : Bool × Bool) :
    (InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure) {p} =
      (4 : ℝ≥0∞)⁻¹ := by
  rcases p with ⟨b₁, b₂⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    InformationTheory.uniformBoolMeasure_singleton, InformationTheory.uniformBoolMeasure_singleton,
    ← ENNReal.mul_inv (by simp) (by simp)]; norm_num

private lemma diagonalBoolMeasure_ac_fst_prod_snd :
    InformationTheory.diagonalBoolMeasure ≪
      InformationTheory.diagonalBoolMeasure.fst.prod InformationTheory.diagonalBoolMeasure.snd := by
  rw [InformationTheory.fst_diagonalBoolMeasure, InformationTheory.snd_diagonalBoolMeasure]
  refine TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun p ↦ ?_
  rw [prod_uniformBoolMeasure_singleton p]; simp

private lemma mutualInfo_diagonalBoolMeasure_ne_top :
    InformationTheory.mutualInfo InformationTheory.diagonalBoolMeasure ≠ ⊤ := by
  rw [InformationTheory.mutualInfo_diagonalBoolMeasure]
  exact ENNReal.ofReal_ne_top

private lemma uniformBoolMeasure_compProd_id :
    InformationTheory.uniformBoolMeasure ⊗ₘ Kernel.id = InformationTheory.diagonalBoolMeasure := by
  rw [Measure.compProd_id, InformationTheory.diagonalBoolMeasure_def]; rfl

private lemma uniformBoolMeasure_compProd_id_ac :
    (InformationTheory.uniformBoolMeasure ⊗ₘ Kernel.id) ≪
      (InformationTheory.uniformBoolMeasure ⊗ₘ Kernel.id).fst.prod
        (InformationTheory.uniformBoolMeasure ⊗ₘ Kernel.id).snd := by
  rw [uniformBoolMeasure_compProd_id]; exact diagonalBoolMeasure_ac_fst_prod_snd

private lemma channelMutualInfo_uniformBoolMeasure_id_ne_top :
    InformationTheory.channelMutualInfo InformationTheory.uniformBoolMeasure Kernel.id ≠ ⊤ := by
  rw [InformationTheory.channelMutualInfo_uniformBoolMeasure_id]
  exact ENNReal.ofReal_ne_top

/-- **Concrete $\gamma$-DIME benchmark on `diagonalBoolMeasure`**: for every $\gamma > 0$,
$\tilde{I}_{\gamma\mathrm{DIME}}(D^*) = \log 2 > 0$. -/
theorem gammaDimeJointBound_optDisc_diagonalBoolMeasure {γ : ℝ} (hγ : 0 < γ) :
    gammaDimeJointBound γ InformationTheory.diagonalBoolMeasure
      (gammaDimeJointOptDisc γ InformationTheory.diagonalBoolMeasure) = Real.log 2 := by
  rw [gammaDimeJointBound_optDisc_eq_toReal_mutualInfo hγ diagonalBoolMeasure_ac_fst_prod_snd
      mutualInfo_diagonalBoolMeasure_ne_top,
    InformationTheory.mutualInfo_diagonalBoolMeasure,
    ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]

/-- **Concrete channel $\gamma$-DIME benchmark on a noiseless binary channel**: for $\gamma > 0$,
`uniformBoolMeasure` across `Kernel.id` attains $\tilde{I}_{\gamma\mathrm{DIME}}(D^*) = \log 2$.
-/
theorem gammaDimeChannelBound_optDisc_uniformBoolMeasure_id {γ : ℝ} (hγ : 0 < γ) :
    gammaDimeChannelBound γ InformationTheory.uniformBoolMeasure Kernel.id
      (gammaDimeChannelOptDisc γ InformationTheory.uniformBoolMeasure Kernel.id) = Real.log 2 := by
  rw [gammaDimeChannelBound_optDisc_eq_toReal_channelMutualInfo hγ
      uniformBoolMeasure_compProd_id_ac channelMutualInfo_uniformBoolMeasure_id_ne_top,
    InformationTheory.channelMutualInfo_uniformBoolMeasure_id,
    ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]

/-- Full-support correlated binary joint probability measure on `Bool × Bool`, defined as the equal
mixture of `diagonalBoolMeasure` and `uniformBoolMeasure.prod uniformBoolMeasure`. -/
noncomputable def correlatedBoolMeasure : Measure (Bool × Bool) :=
  (2⁻¹ : ℝ≥0∞) • InformationTheory.diagonalBoolMeasure +
    (2⁻¹ : ℝ≥0∞) • (InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure)

/-- Definitional unfolding of `correlatedBoolMeasure`. -/
theorem correlatedBoolMeasure_def :
    correlatedBoolMeasure =
      (2⁻¹ : ℝ≥0∞) • InformationTheory.diagonalBoolMeasure +
        (2⁻¹ : ℝ≥0∞) •
          (InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure) := by rfl

/-- `correlatedBoolMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureCorrelatedBoolMeasure :
    IsProbabilityMeasure correlatedBoolMeasure where
  measure_univ := by
    simp [correlatedBoolMeasure, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]

private lemma fst_correlatedBoolMeasure :
    correlatedBoolMeasure.fst = InformationTheory.uniformBoolMeasure := by
  rw [Measure.fst, correlatedBoolMeasure_def, Measure.map_add _ _ measurable_fst,
    Measure.map_smul, Measure.map_smul, ← Measure.fst, ← Measure.fst,
    InformationTheory.fst_diagonalBoolMeasure, Measure.fst_prod, ← add_smul,
    ENNReal.inv_two_add_inv_two, one_smul] <;> fun_prop

private lemma snd_correlatedBoolMeasure :
    correlatedBoolMeasure.snd = InformationTheory.uniformBoolMeasure := by
  rw [Measure.snd, correlatedBoolMeasure_def, Measure.map_add _ _ measurable_snd,
    Measure.map_smul, Measure.map_smul, ← Measure.snd, ← Measure.snd,
    InformationTheory.snd_diagonalBoolMeasure, Measure.snd_prod, ← add_smul,
    ENNReal.inv_two_add_inv_two, one_smul] <;> fun_prop

private lemma correlatedBoolMeasure_singleton_pos (p : Bool × Bool) :
    0 < correlatedBoolMeasure {p} := by
  rw [correlatedBoolMeasure_def, add_apply, smul_apply, smul_apply,
    prod_uniformBoolMeasure_singleton p, smul_eq_mul]
  exact lt_of_lt_of_le (ENNReal.mul_pos (by simp) (by simp)) le_add_self

private lemma correlatedBoolMeasure_ac_fst_prod_snd :
    correlatedBoolMeasure ≪ correlatedBoolMeasure.fst.prod correlatedBoolMeasure.snd := by
  rw [fst_correlatedBoolMeasure, snd_correlatedBoolMeasure]
  refine TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun p ↦ ?_
  rw [prod_uniformBoolMeasure_singleton p]; simp

private lemma gammaDimeJointOptDisc_correlatedBoolMeasure_pos (γ : ℝ) (p : Bool × Bool) :
    0 < gammaDimeJointOptDisc γ correlatedBoolMeasure p := by
  rw [gammaDimeJointOptDisc_def, gammaDimeOptDisc_def]
  have hprod_ne : (correlatedBoolMeasure.fst.prod correlatedBoolMeasure.snd) {p} ≠ 0 := by
    rw [fst_correlatedBoolMeasure, snd_correlatedBoolMeasure, prod_uniformBoolMeasure_singleton p]
    simp
  have hrn : correlatedBoolMeasure.rnDeriv
      (correlatedBoolMeasure.fst.prod correlatedBoolMeasure.snd) p =
      correlatedBoolMeasure {p} /
        (correlatedBoolMeasure.fst.prod correlatedBoolMeasure.snd) {p} :=
    Measure.rnDeriv_eq_measure_singleton_div hprod_ne (measure_ne_top _ {p})
  have hpos : 0 < (correlatedBoolMeasure.rnDeriv
      (correlatedBoolMeasure.fst.prod correlatedBoolMeasure.snd) p).toReal := by
    rw [hrn]
    exact ENNReal.toReal_pos
      (ENNReal.div_ne_zero.mpr ⟨(correlatedBoolMeasure_singleton_pos p).ne', measure_ne_top _ {p}⟩)
      (ENNReal.div_ne_top (measure_ne_top _ {p}) hprod_ne)
  exact Real.rpow_pos_of_pos hpos _

private lemma mutualInfo_correlatedBoolMeasure_pos_and_ne_top :
    0 < (InformationTheory.mutualInfo correlatedBoolMeasure).toReal ∧
      InformationTheory.mutualInfo correlatedBoolMeasure ≠ ⊤ := by
  have hne_top : InformationTheory.mutualInfo correlatedBoolMeasure ≠ ⊤ := by
    rw [InformationTheory.mutualInfo_def]
    exact InformationTheory.klDiv_ne_top_iff.mpr
      ⟨correlatedBoolMeasure_ac_fst_prod_snd, Integrable.of_finite⟩
  have hne_prod : correlatedBoolMeasure ≠
      correlatedBoolMeasure.fst.prod correlatedBoolMeasure.snd := by
    intro heq
    have hval := congrArg (fun μ : Measure (Bool × Bool) ↦ μ {(false, true)}) heq
    rw [fst_correlatedBoolMeasure, snd_correlatedBoolMeasure,
      prod_uniformBoolMeasure_singleton, correlatedBoolMeasure_def, add_apply, smul_apply,
      smul_apply, InformationTheory.diagonalBoolMeasure_singleton,
      prod_uniformBoolMeasure_singleton] at hval
    have hval' : (2 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by simpa using hval
    have h1 := (ENNReal.mul_eq_right (a := 2⁻¹) (b := 4⁻¹) (by simp) (by simp)).mp hval'
    norm_num at h1
  have hpos : 0 < InformationTheory.mutualInfo correlatedBoolMeasure :=
    pos_iff_ne_zero.mpr fun h0 ↦ hne_prod (InformationTheory.mutualInfo_eq_zero_iff.mp h0)
  exact ⟨ENNReal.toReal_pos hpos.ne' hne_top, hne_top⟩

/-- **Joint intended-domain non-vacuity and strict-slack witness for $f$-DIME and $\gamma$-DIME**:
on `correlatedBoolMeasure` and `uniformBoolMeasure ⊗ₘ Kernel.id`, $D^*$ is strictly positive,
attains $I(\rho)$, and strictly dominates $D \equiv 1$ for every $\gamma > 0$. -/
theorem exists_positive_channel_gammaDime_witness {γ : ℝ} (hγ : 0 < γ) :
    let ρ₀ := InformationTheory.diagonalBoolMeasure
    ∃ (ρ : Measure (Bool × Bool)) (μ : Measure Bool) (κ : Kernel Bool Bool),
      IsProbabilityMeasure ρ ∧ IsProbabilityMeasure μ ∧ IsMarkovKernel κ ∧
      ρ ≪ ρ.fst.prod ρ.snd ∧ InformationTheory.mutualInfo ρ ≠ ⊤ ∧
      0 < (InformationTheory.mutualInfo ρ).toReal ∧
      (∀ z : Bool × Bool, 0 < gammaDimeJointOptDisc γ ρ z) ∧
      Integrable (fun z ↦ Real.log (gammaDimeJointOptDisc γ ρ z)) ρ ∧
      Integrable (fun z ↦ (gammaDimeJointOptDisc γ ρ z) ^ γ) (ρ.fst.prod ρ.snd) ∧
      gammaDimeJointBound γ ρ (gammaDimeJointOptDisc γ ρ) =
        (InformationTheory.mutualInfo ρ).toReal ∧
      gammaDimeJointBound γ ρ (fun _ ↦ 1) <
        gammaDimeJointBound γ ρ (gammaDimeJointOptDisc γ ρ) ∧
      gammaDimeChannelBound γ μ κ (gammaDimeChannelOptDisc γ μ κ) =
        (InformationTheory.channelMutualInfo μ κ).toReal ∧
      gammaDimeChannelBound γ μ κ (gammaDimeChannelOptDisc γ μ κ) = Real.log 2 ∧
      fDimeEstimator (scaledKlInvDeriv γ) ρ₀
        (fun z ↦ scaledKlDeriv γ (ρ₀.rnDeriv (ρ₀.fst.prod ρ₀.snd) z).toReal) = Real.log 2 ∧
      fDimeEstimator ganInvDeriv ρ₀
        (fun z ↦ Real.log (ganOptDisc ρ₀ (ρ₀.fst.prod ρ₀.snd) z)) = Real.log 2 := by
  intro ρ₀
  obtain ⟨hpos_corr, hfin_corr⟩ := mutualInfo_correlatedBoolMeasure_pos_and_ne_top
  refine ⟨correlatedBoolMeasure, InformationTheory.uniformBoolMeasure, Kernel.id,
    inferInstance, inferInstance, inferInstance, correlatedBoolMeasure_ac_fst_prod_snd,
    hfin_corr, hpos_corr, gammaDimeJointOptDisc_correlatedBoolMeasure_pos γ,
    Integrable.of_finite, Integrable.of_finite,
    gammaDimeJointBound_optDisc_eq_toReal_mutualInfo hγ correlatedBoolMeasure_ac_fst_prod_snd
      hfin_corr, ?_,
    gammaDimeChannelBound_optDisc_eq_toReal_channelMutualInfo hγ
      uniformBoolMeasure_compProd_id_ac channelMutualInfo_uniformBoolMeasure_id_ne_top,
    gammaDimeChannelBound_optDisc_uniformBoolMeasure_id hγ, ?_, ?_⟩
  · rw [gammaDimeJointBound_def, gammaDimeJointValue_def, ← gammaDimeBound_def,
      gammaDimeBound_const_one,
      gammaDimeJointBound_optDisc_eq_toReal_mutualInfo hγ correlatedBoolMeasure_ac_fst_prod_snd
        hfin_corr]
    exact hpos_corr
  · rw [(fDimeEstimator_opt_eq_toReal_mutualInfo
      (fun r hr ↦ (scaledKlInvDeriv_comp_deriv hγ.ne' hr 0).1)
      ρ₀ diagonalBoolMeasure_ac_fst_prod_snd mutualInfo_diagonalBoolMeasure_ne_top).2,
      InformationTheory.mutualInfo_diagonalBoolMeasure,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  · rw [fDimeEstimator_ganInvDeriv_opt_eq_toReal_mutualInfo
      ρ₀ diagonalBoolMeasure_ac_fst_prod_snd mutualInfo_diagonalBoolMeasure_ne_top,
      InformationTheory.mutualInfo_diagonalBoolMeasure,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]

end Benchmarks

end Papers.arxiv_2111_07606
