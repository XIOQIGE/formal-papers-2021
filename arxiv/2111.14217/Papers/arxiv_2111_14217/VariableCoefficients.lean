module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anıl Zenginoğlu, "A Null Infinity Layer for
   Wave Scattering", arXiv:2111.14217, https://arxiv.org/abs/2111.14217, DOI:
   https://doi.org/10.1137/25m1760404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14217.NullInfinityCompactification
public import Papers.arxiv_2111_14217.SimpleCompactification

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Specific Free Functions and Variable-Coefficient Helmholtz Compactification

Formalization of Subsections 3.1 and 3.2 of Anıl Zenginoğlu, *A Null Infinity Layer for Wave
Scattering* (`arXiv:2111.14217`, `helmholtz.tex`, lines 219–252),
proved under standard Lean axioms.

## Main declarations

* Outer-boundary regularity criteria (`isBigO_one_sub_sq_div_of_isBigO`,
  `tendsto_one_div_mul_sq_of_tendsto`).
* Trigonometric compactification family (`tanMetricFactor`, `tanBoost`,
  `deriv_tan_inv_eq_tanMetricFactor`, `tanMetricFactor_mul_deriv_simpleHeight_eq_tanBoost`,
  `one_sub_tanBoost_sq_div_tanMetricFactor`, `tendsto_one_sub_tanBoost_sq_div_tanMetricFactor`,
  `tanMetricFactor_mul_tan_sq`, `tendsto_tanMetricFactor_mul_tan_sq`,
  `erratum_tan_Gg_sq_counterexample`, `nicGeneralOp_zero_tan_eq_transformedHelmholtz1DOp`,
  `isValidBoost_simpleHeight_arctan`).
* Rational hyperboloidal compactification family (`sqrt_nicMetricFactor_eq_nicOmega`,
  `one_sub_nicBoost_sq_div_nicMetricFactor`, `tendsto_one_sub_nicBoost_sq_div_nicMetricFactor`,
  `nicMetricFactor_mul_nicMap_sq`, `tendsto_nicMetricFactor_mul_nicMap_sq`,
  `erratum_nicBoost_exponent_counterexample`, `isValidBoost_nicHeight_nicInvMap`).
* Variable-coefficient 1D Helmholtz compactification (`varCoeffHelmholtz1DOp`, `varCoeffRescale`,
  `varCoeffCompactOp`, `varCoeffCompactOp_varCoeffRescale`,
  `varCoeffCompactOp_varCoeffRescale_eq_zero_iff`, `erratum_varCoeff_Hrho_counterexample`,
  `isBigO_varCoeff_coeffs_of_falloff`).

## Source correspondence

* `helmholtz.tex`, Subsection 3.1 (lines 219–240): general
  outer-boundary regularity criterion (line 221), trigonometric choice $g(\rho) = \tan \rho$
  (lines 222–225), and rational hyperboloidal choice `\eqref{eq:g}`–`\eqref{eq:hyp_specific}`
  (lines 226–240), together with verification of the radial boost condition `\eqref{eq:h_cond}`.
* `helmholtz.tex`, Subsection 3.2 (lines 241–252): 1D
  variable-coefficient Helmholtz equation (line 246), phase rescaling $u = e^{-i h(x)} U$ with
  inversion $x = 1 / \rho$ (lines 247–248), and asymptotic fall-off conditions at spatial infinity
  (line 249).

## Formalization Notes

* `helmholtz.tex`, line 224: prints $G g^2 = \sin \rho$ for $G(\rho) = \cos^2 \rho$ and
  $g(\rho) = \tan \rho$, whereas $G(\rho) g(\rho)^2 = \sin^2 \rho$ (`tanMetricFactor_mul_tan_sq`);
  refuted at $\rho = \pi / 6 \in (0, \pi / 2)$ in `erratum_tan_Gg_sq_counterexample`.
* `helmholtz.tex`, line 231: prints $H(\rho) \equiv G(\rho) \frac{dh(\rho)}{d\rho} =
  1 - \frac{\Omega(\rho)}{K}$, omitting the square on $\Omega(\rho)$ (which is correctly retained
  in `\eqref{eq:hyp_specific}`); refuted at $K = 1$, $\rho = 1 / 2 \in (0, 1)$ in
  `erratum_nicBoost_exponent_counterexample`.
* `helmholtz.tex`, line 248: prints $+ H_\rho a$ instead of $- i H_\rho a$ in the zeroth-order
  potential bracket of the compactified variable-coefficient equation; refuted under all standing
  and asymptotic fall-off assumptions of Subsection 3.2 in `erratum_varCoeff_Hrho_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_14217

open Asymptotics Filter Metric Real Set Topology

/-! ### 1. General Outer-Boundary Regularity Criterion -/

/-- When $1 - H(\rho)^2 = O(G(\rho))$ as $\rho \to S^-$, the quotient $(1 - H(\rho)^2) / G(\rho)$
remains bounded as $\rho \to S^-$. -/
theorem isBigO_one_sub_sq_div_of_isBigO {G H : ℝ → ℝ} {S : ℝ}
    (hHG : (fun ρ ↦ 1 - H ρ ^ 2) =O[𝓝[<] S] G) :
    (fun ρ ↦ (1 - H ρ ^ 2) / G ρ) =O[𝓝[<] S] fun _ : ℝ ↦ (1 : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := isBigO_iff'.mp hHG
  refine isBigO_iff'.mpr ⟨c, hc_pos, hc.mono fun ρ hρ ↦ ?_⟩
  by_cases hG : G ρ = 0
  · simp [hG, hc_pos.le]
  · rwa [norm_div, norm_one, mul_one, div_le_iff₀ (norm_pos_iff.mpr hG)]

/-- When $G(\rho) g(\rho)^2 \to L \ne 0$ as $\rho \to S^-$, the angular/centrifugal factor
$1 / (G(\rho) g(\rho)^2)$ converges to $1 / L$ as $\rho \to S^-$. -/
theorem tendsto_one_div_mul_sq_of_tendsto {g G : ℝ → ℝ} {S L : ℝ}
    (hGg : Tendsto (fun ρ ↦ G ρ * g ρ ^ 2) (𝓝[<] S) (𝓝 L)) (hL : L ≠ 0) :
    Tendsto (fun ρ ↦ 1 / ((G ρ : ℂ) * (g ρ : ℂ) ^ 2)) (𝓝[<] S) (𝓝 (1 / (L : ℂ))) := by
  have hcast : Tendsto (fun ρ ↦ (G ρ : ℂ) * (g ρ : ℂ) ^ 2) (𝓝[<] S) (𝓝 (L : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_pow] using
      (Complex.continuous_ofReal.tendsto L).comp hGg
  exact tendsto_const_nhds.div hcast (Complex.ofReal_ne_zero.mpr hL)

/-! ### 2. Trigonometric Compactification Family -/

/-- Inverse Jacobian factor $G(\rho) = \cos^2 \rho$ for the compactification
$g(\rho) = \tan \rho$. -/
def tanMetricFactor (ρ : ℝ) : ℝ := Real.cos ρ ^ 2

theorem tanMetricFactor_def : tanMetricFactor = fun ρ ↦ Real.cos ρ ^ 2 := by rfl

@[simp]
theorem tanMetricFactor_apply (ρ : ℝ) : tanMetricFactor ρ = Real.cos ρ ^ 2 := by rfl

/-- Boost profile $H(\rho) = \sin^2 \rho$ associated with $g(\rho) = \tan \rho$ and
$h(\rho) = \tan \rho - \rho$. -/
def tanBoost (ρ : ℝ) : ℝ := Real.sin ρ ^ 2

theorem tanBoost_def : tanBoost = fun ρ ↦ Real.sin ρ ^ 2 := by rfl

@[simp]
theorem tanBoost_apply (ρ : ℝ) : tanBoost ρ = Real.sin ρ ^ 2 := by rfl

private lemma cos_ne_zero_of_mem_Ico' {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) :
    Real.cos ρ ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hρ.1], hρ.2⟩).ne'

/-- On $[0, \pi / 2)$, the reciprocal derivative $(\tan' \rho)^{-1}$ equals `tanMetricFactor ρ`. -/
theorem deriv_tan_inv_eq_tanMetricFactor {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) :
    (deriv Real.tan ρ)⁻¹ = tanMetricFactor ρ := by
  rw [(Real.hasDerivAt_tan (cos_ne_zero_of_mem_Ico' hρ)).deriv, one_div, inv_inv,
    tanMetricFactor_apply]

/-- On $[0, \pi / 2)$, `tanMetricFactor ρ * deriv simpleHeight ρ` equals `tanBoost ρ`. -/
theorem tanMetricFactor_mul_deriv_simpleHeight_eq_tanBoost {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) :
    tanMetricFactor ρ * deriv simpleHeight ρ = tanBoost ρ := by
  have hcos : Real.cos ρ ≠ 0 := cos_ne_zero_of_mem_Ico' hρ
  have hd : deriv simpleHeight ρ = 1 / Real.cos ρ ^ 2 - 1 := by
    rw [funext simpleHeight_def, ((Real.hasDerivAt_tan hcos).fun_sub (hasDerivAt_id' ρ)).deriv]
  rw [tanMetricFactor_apply, tanBoost_apply, hd]
  field_simp [hcos]; linarith [Real.sin_sq_add_cos_sq ρ]

/-- On $[0, \pi / 2)$, $(1 - \sin^4 \rho) / \cos^2 \rho = 1 + \sin^2 \rho$. -/
theorem one_sub_tanBoost_sq_div_tanMetricFactor {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) :
    (1 - tanBoost ρ ^ 2) / tanMetricFactor ρ = 1 + Real.sin ρ ^ 2 := by
  rw [tanBoost_apply, tanMetricFactor_apply,
    div_eq_iff (pow_ne_zero 2 (cos_ne_zero_of_mem_Ico' hρ))]
  linear_combination -(1 + Real.sin ρ ^ 2) * Real.sin_sq_add_cos_sq ρ

/-- As $\rho \to (\pi / 2)^-$, $(1 - H(\rho)^2) / G(\rho) \to 2$ for the trigonometric family. -/
theorem tendsto_one_sub_tanBoost_sq_div_tanMetricFactor :
    Tendsto (fun ρ ↦ (1 - tanBoost ρ ^ 2) / tanMetricFactor ρ) (𝓝[<] (π / 2)) (𝓝 2) := by
  have hIoo : Ioo (0 : ℝ) (π / 2) ∈ 𝓝[<] (π / 2) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by positivity))) self_mem_nhdsWithin
  have hev : (fun ρ ↦ (1 - tanBoost ρ ^ 2) / tanMetricFactor ρ) =ᶠ[𝓝[<] (π / 2)]
      fun ρ ↦ 1 + Real.sin ρ ^ 2 := by
    filter_upwards [hIoo] with ρ hρ using one_sub_tanBoost_sq_div_tanMetricFactor ⟨hρ.1.le, hρ.2⟩
  have hcont : Continuous (fun ρ : ℝ ↦ 1 + Real.sin ρ ^ 2) :=
    continuous_const.add (Real.continuous_sin.pow 2)
  have ht := (hcont.continuousAt (x := π / 2)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (π / 2)))
  exact (by simpa [Real.sin_pi_div_two, show (1 : ℝ) + 1 = 2 by norm_num] using ht :
    Tendsto (fun ρ ↦ 1 + Real.sin ρ ^ 2) _ _).congr' hev.symm

/-- On $[0, \pi / 2)$, $\cos^2 \rho \cdot \tan^2 \rho = \sin^2 \rho$. -/
theorem tanMetricFactor_mul_tan_sq {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) :
    tanMetricFactor ρ * Real.tan ρ ^ 2 = Real.sin ρ ^ 2 := by
  rw [tanMetricFactor_apply, Real.tan_eq_sin_div_cos, div_pow,
    mul_div_cancel₀ _ (pow_ne_zero 2 (cos_ne_zero_of_mem_Ico' hρ))]

/-- As $\rho \to (\pi / 2)^-$, $G(\rho) g(\rho)^2 \to 1$ for the trigonometric family. -/
theorem tendsto_tanMetricFactor_mul_tan_sq :
    Tendsto (fun ρ ↦ tanMetricFactor ρ * Real.tan ρ ^ 2) (𝓝[<] (π / 2)) (𝓝 1) := by
  have hIoo : Ioo (0 : ℝ) (π / 2) ∈ 𝓝[<] (π / 2) :=
    inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by positivity))) self_mem_nhdsWithin
  have hev : (fun ρ ↦ tanMetricFactor ρ * Real.tan ρ ^ 2) =ᶠ[𝓝[<] (π / 2)]
      fun ρ ↦ Real.sin ρ ^ 2 := by
    filter_upwards [hIoo] with ρ hρ using tanMetricFactor_mul_tan_sq ⟨hρ.1.le, hρ.2⟩
  have hcont : Continuous (fun ρ : ℝ ↦ Real.sin ρ ^ 2) := Real.continuous_sin.pow 2
  have ht := (hcont.continuousAt (x := π / 2)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio (π / 2)))
  exact (by simpa [Real.sin_pi_div_two] using ht :
    Tendsto (fun ρ ↦ Real.sin ρ ^ 2) _ _).congr' hev.symm

/-- At $\rho = \pi / 6 \in (0, \pi / 2)$, $\cos^2 \rho \cdot \tan^2 \rho = 1 / 4 \ne 1 / 2 =
\sin \rho$. -/
theorem erratum_tan_Gg_sq_counterexample :
    π / 6 ∈ Ioo (0 : ℝ) (π / 2) ∧
      tanMetricFactor (π / 6) * Real.tan (π / 6) ^ 2 ≠ Real.sin (π / 6) := by
  have hmem : π / 6 ∈ Ioo (0 : ℝ) (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨hmem, ?_⟩
  rw [tanMetricFactor_mul_tan_sq ⟨hmem.1.le, hmem.2⟩, Real.sin_pi_div_six]; norm_num

/-- Specializing `nicGeneralOp` at $n = 0$ ($d = 1$) to $g = \tan$, $G = \cos^2$, and $H = \sin^2$
on a radially dependent profile recovers `transformedHelmholtz1DOp` across $[0, \pi / 2)$. -/
theorem nicGeneralOp_zero_tan_eq_transformedHelmholtz1DOp (k : ℝ) {u : ℝ → ℂ} {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) (π / 2)) (ω : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (hu : ContDiffAt ℝ 2 u ρ) :
    nicGeneralOp 0 k Real.tan tanMetricFactor tanBoost (fun s _ ↦ u s) ρ ω =
      transformedHelmholtz1DOp k u ρ := by
  have hdu_diff : DifferentiableAt ℝ (deriv u) ρ :=
    (hu.derivWithin (m := 1) (n := 2) (by norm_num)).differentiableAt one_ne_zero
  have hdG_real : HasDerivAt tanMetricFactor (-2 * Real.cos ρ * Real.sin ρ) ρ := by
    rw [tanMetricFactor_def]; convert (Real.hasDerivAt_cos ρ).fun_pow 2 using 1; ring
  have hdH : deriv tanBoost ρ = Real.sin (2 * ρ) := by
    have hd : HasDerivAt tanBoost (2 * Real.sin ρ * Real.cos ρ) ρ := by
      rw [tanBoost_def]; convert (Real.hasDerivAt_sin ρ).fun_pow 2 using 1; ring
    rw [hd.deriv, Real.sin_two_mul]
  have hd_prod : deriv (fun s ↦ ((Real.cos s) ^ 2 : ℂ) * deriv u s) ρ =
      ((-2 * Real.cos ρ * Real.sin ρ : ℝ) : ℂ) * deriv u ρ +
        ((Real.cos ρ) ^ 2 : ℂ) * deriv (deriv u) ρ := by
    have hc : HasDerivAt (fun s : ℝ ↦ ((Real.cos s) ^ 2 : ℂ))
        ((-2 * Real.cos ρ * Real.sin ρ : ℝ) : ℂ) ρ := by
      simpa only [tanMetricFactor_def, Complex.ofReal_pow] using hdG_real.ofReal_comp
    exact (hc.fun_mul hdu_diff.hasDerivAt).deriv
  have hdiv_c : (1 - (tanBoost ρ : ℂ) ^ 2) / (tanMetricFactor ρ : ℂ) =
      1 + (Real.sin ρ : ℂ) ^ 2 := by exact_mod_cast one_sub_tanBoost_sq_div_tanMetricFactor hρ
  rw [nicGeneralOp_apply, transformedHelmholtz1DOp_def, sphereLaplacianC_const, hdG_real.deriv,
    hdH, hd_prod, hdiv_c]
  simp only [tanMetricFactor_apply, tanBoost_apply, Nat.cast_zero, neg_zero, zero_mul, zero_div,
    mul_zero, add_zero, sub_zero, Complex.ofReal_pow]; ring

/-- In physical radial coordinates $r \ge 0$, the height function
$r \mapsto \mathrm{simpleHeight}(\arctan r) = r - \arctan r$ satisfies `IsValidBoost`. -/
theorem isValidBoost_simpleHeight_arctan :
    IsValidBoost (fun r ↦ simpleHeight (Real.arctan r)) := by
  let h_rad : ℝ → ℝ := fun r ↦ simpleHeight (Real.arctan r)
  have hh_eq : h_rad = fun r ↦ r - Real.arctan r := by
    ext r; simp only [h_rad, simpleHeight_def, Real.tan_arctan]
  have hd1_eq : deriv h_rad = fun r ↦ 1 - (1 + r ^ 2)⁻¹ := funext fun r ↦ by
    rw [hh_eq]; exact ((hasDerivAt_id' r).fun_sub (Real.hasDerivAt_arctan' r)).deriv
  have hd2_eq : deriv (deriv h_rad) = fun r ↦ 2 * r / (1 + r ^ 2) ^ 2 := by
    ext r; rw [hd1_eq]
    have hq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r := by
      convert (hasDerivAt_const r (1 : ℝ)).fun_add ((hasDerivAt_id' r).fun_pow 2) using 1
      norm_num
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - (1 + s ^ 2)⁻¹) (0 - -(2 * r) / (1 + r ^ 2) ^ 2) r :=
      (hasDerivAt_const r (1 : ℝ)).fun_sub (hq.inv (by positivity))
    rw [hd.deriv]; ring
  have h1_tendsto : Tendsto (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num)))
  rw [isValidBoost_iff, hd2_eq, hd1_eq]
  refine ⟨fun r _ ↦ by linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + r ^ 2)],
    by simpa using tendsto_const_nhds.sub h1_tendsto, ?_⟩
  refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun r _ ↦ by positivity) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 < r := by linarith
  calc 2 * r / (1 + r ^ 2) ^ 2 ≤ 2 * r / r ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    _ = 2 * r⁻¹ := by field_simp [hr0.ne']

/-! ### 3. Rational Hyperboloidal Compactification Family -/

/-- On $(-\infty, 1]$, $\sqrt{G(\rho)} = \Omega(\rho) = 1 - \rho$. -/
theorem sqrt_nicMetricFactor_eq_nicOmega {ρ : ℝ} (hρ : ρ ≤ 1) :
    Real.sqrt (nicMetricFactor ρ) = nicOmega ρ := by
  rw [nicMetricFactor_apply, nicOmega_apply, Real.sqrt_sq (by linarith)]

/-- For $\rho \ne 1$ and $K \ne 0$, $(1 - H(\rho)^2) / G(\rho) = 2 / K - \Omega(\rho)^2 / K^2$. -/
theorem one_sub_nicBoost_sq_div_nicMetricFactor {K ρ : ℝ} (hρ : ρ ≠ 1) (hK : K ≠ 0) :
    (1 - nicBoost K ρ ^ 2) / nicMetricFactor ρ = 2 / K - nicOmega ρ ^ 2 / K ^ 2 := by
  rw [nicBoost_apply, nicMetricFactor_apply, nicOmega_apply]
  field_simp [sub_ne_zero.mpr hρ.symm, hK]; ring

/-- As $\rho \to 1^-$ with $K \ne 0$, $(1 - H(\rho)^2) / G(\rho) \to 2 / K$. -/
theorem tendsto_one_sub_nicBoost_sq_div_nicMetricFactor {K : ℝ} (hK : K ≠ 0) :
    Tendsto (fun ρ ↦ (1 - nicBoost K ρ ^ 2) / nicMetricFactor ρ) (𝓝[<] 1) (𝓝 (2 / K)) := by
  have hev : (fun ρ ↦ (1 - nicBoost K ρ ^ 2) / nicMetricFactor ρ) =ᶠ[𝓝[<] 1]
      fun ρ ↦ 2 / K - (1 - ρ) ^ 2 / K ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    simpa only [nicOmega_apply] using
      one_sub_nicBoost_sq_div_nicMetricFactor (mem_Iio.mp hρ).ne hK
  have hcont : Continuous (fun ρ : ℝ ↦ 2 / K - (1 - ρ) ^ 2 / K ^ 2) :=
    continuous_const.sub (((continuous_const.sub continuous_id).pow 2).div_const (K ^ 2))
  have ht := (hcont.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  exact (by simpa using ht : Tendsto _ _ _).congr' hev.symm

/-- For $\rho \ne 1$, $G(\rho) g(\rho)^2 = \rho^2$. -/
theorem nicMetricFactor_mul_nicMap_sq {ρ : ℝ} (hρ : ρ ≠ 1) :
    nicMetricFactor ρ * nicMap ρ ^ 2 = ρ ^ 2 := by
  rw [nicMetricFactor_apply, nicMap_apply, div_pow,
    mul_div_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hρ.symm))]

/-- As $\rho \to 1^-$, $G(\rho) g(\rho)^2 \to 1$ for the rational compactification family. -/
theorem tendsto_nicMetricFactor_mul_nicMap_sq :
    Tendsto (fun ρ ↦ nicMetricFactor ρ * nicMap ρ ^ 2) (𝓝[<] 1) (𝓝 1) := by
  have hev : (fun ρ ↦ nicMetricFactor ρ * nicMap ρ ^ 2) =ᶠ[𝓝[<] 1] fun ρ ↦ ρ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ using
      nicMetricFactor_mul_nicMap_sq (mem_Iio.mp hρ).ne
  have ht := ((continuous_pow 2).continuousAt (x := (1 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio 1))
  exact (by simpa using ht : Tendsto (fun ρ : ℝ ↦ ρ ^ 2) _ _).congr' hev.symm

/-- At $K = 1 > 0$ and $\rho = 1 / 2 \in (0, 1)$, $G(\rho) h'(\rho) = 3 / 4 \ne 1 / 2 =
1 - \Omega(\rho) / K$. -/
theorem erratum_nicBoost_exponent_counterexample :
    (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      nicMetricFactor (1 / 2) * deriv (nicHeight 1) (1 / 2) ≠ 1 - nicOmega (1 / 2) / 1 := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [nicMetricFactor_mul_deriv_nicHeight_eq_nicBoost 1 (by norm_num : (1 / 2 : ℝ) ≠ 1),
    nicBoost_apply, nicOmega_apply]; norm_num

/-- For every $K > 0$, the physical radial height function
$r \mapsto \mathrm{nicHeight}\ K\ (\mathrm{nicInvMap}\ r)$ satisfies `IsValidBoost`. -/
theorem isValidBoost_nicHeight_nicInvMap {K : ℝ} (hK : 0 < K) :
    IsValidBoost (fun r ↦ nicHeight K (nicInvMap r)) := by
  let h_rad : ℝ → ℝ := fun r ↦ nicHeight K (nicInvMap r)
  have hh_eq : ∀ {r : ℝ}, -1 < r → h_rad r = r - K⁻¹ + K⁻¹ * (1 + r)⁻¹ := fun {r} hr ↦ by
    have h1 : 1 + r ≠ 0 := by linarith
    dsimp only [h_rad]; rw [nicHeight_apply, nicMap_nicInvMap (by linarith), nicInvMap_apply]
    field_simp [h1, hK.ne']; ring
  have hd1_on : ∀ {r : ℝ}, -1 < r → deriv h_rad r = 1 - K⁻¹ * ((1 + r) ^ 2)⁻¹ := fun {r} hr ↦ by
    have h1 : 1 + r ≠ 0 := by linarith
    have hev : h_rad =ᶠ[𝓝 r] fun s ↦ s - K⁻¹ + K⁻¹ * (1 + s)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hr] with s hs using hh_eq hs
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_id' r)
    have hd : HasDerivAt (fun s ↦ s - K⁻¹ + K⁻¹ * (1 + s)⁻¹)
        (1 - 0 + K⁻¹ * (-1 / (1 + r) ^ 2)) r :=
      ((hasDerivAt_id' r).fun_sub (hasDerivAt_const r K⁻¹)).fun_add
        ((hd_lin.inv h1).const_mul K⁻¹)
    rw [hev.deriv_eq, hd.deriv]; ring
  have hd2_on : ∀ {r : ℝ}, -1 < r → deriv (deriv h_rad) r = 2 * K⁻¹ * ((1 + r) ^ 3)⁻¹ :=
    fun {r} hr ↦ by
      have h1 : 1 + r ≠ 0 := by linarith
      have hev : deriv h_rad =ᶠ[𝓝 r] fun s ↦ 1 - K⁻¹ * ((1 + s) ^ 2)⁻¹ := by
        filter_upwards [Ioi_mem_nhds hr] with s hs using hd1_on hs
      have hd_sq : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + r)) r := by
        convert ((hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_id' r)).fun_pow 2 using 1
        norm_num
      have hd : HasDerivAt (fun s ↦ 1 - K⁻¹ * ((1 + s) ^ 2)⁻¹)
          (0 - K⁻¹ * (-(2 * (1 + r)) / ((1 + r) ^ 2) ^ 2)) r :=
        (hasDerivAt_const r (1 : ℝ)).fun_sub ((hd_sq.inv (pow_ne_zero 2 h1)).const_mul K⁻¹)
      rw [hev.deriv_eq, hd.deriv]; field_simp [h1]; ring
  have h1_atTop : Tendsto (fun r : ℝ ↦ 1 + r) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  rw [isValidBoost_iff]
  refine ⟨fun r hr ↦ ?_, ?_, ?_⟩
  · rw [hd1_on (by linarith)]; linarith [show 0 ≤ K⁻¹ * ((1 + r) ^ 2)⁻¹ by positivity]
  · have h0 : Tendsto (fun r : ℝ ↦ ((1 + r) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp h1_atTop)
    exact (by simpa using tendsto_const_nhds.sub (h0.const_mul K⁻¹) :
      Tendsto (fun r : ℝ ↦ 1 - K⁻¹ * ((1 + r) ^ 2)⁻¹) _ _).congr'
      ((eventually_gt_atTop (-1 : ℝ)).mono fun r hr ↦ (hd1_on hr).symm)
  · have h0 : Tendsto (fun r : ℝ ↦ ((1 + r) ^ 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp h1_atTop)
    exact (by simpa using h0.const_mul (2 * K⁻¹) :
      Tendsto (fun r : ℝ ↦ 2 * K⁻¹ * ((1 + r) ^ 3)⁻¹) _ _).congr'
      ((eventually_gt_atTop (-1 : ℝ)).mono fun r hr ↦ (hd2_on hr).symm)

/-! ### 4. Variable-Coefficient 1D Helmholtz Compactification -/

/-- One-dimensional variable-coefficient Helmholtz operator
$a(x) d_x^2 U + b(x) d_x U + c(x) U$. -/
def varCoeffHelmholtz1DOp (a b c U : ℝ → ℂ) (x : ℝ) : ℂ :=
  a x * deriv (deriv U) x + b x * deriv U x + c x * U x

theorem varCoeffHelmholtz1DOp_def (a b c U : ℝ → ℂ) :
    varCoeffHelmholtz1DOp a b c U = fun x ↦
      a x * deriv (deriv U) x + b x * deriv U x + c x * U x := by rfl

@[simp]
theorem varCoeffHelmholtz1DOp_apply (a b c U : ℝ → ℂ) (x : ℝ) :
    varCoeffHelmholtz1DOp a b c U x =
      a x * deriv (deriv U) x + b x * deriv U x + c x * U x := by rfl

/-- Phase rescaling and inversion $u(\rho) = e^{-i h(1 / \rho)} U(1 / \rho)$ mapping spatial
infinity $x \to +\infty$ to the origin $\rho \to 0^+$. -/
def varCoeffRescale (h : ℝ → ℝ) (U : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (h (1 / ρ) : ℂ)) * U (1 / ρ)

theorem varCoeffRescale_def (h : ℝ → ℝ) (U : ℝ → ℂ) :
    varCoeffRescale h U = fun ρ ↦
      Complex.exp (-Complex.I * (h (1 / ρ) : ℂ)) * U (1 / ρ) := by rfl

@[simp]
theorem varCoeffRescale_apply (h : ℝ → ℝ) (U : ℝ → ℂ) (ρ : ℝ) :
    varCoeffRescale h U ρ =
      Complex.exp (-Complex.I * (h (1 / ρ) : ℂ)) * U (1 / ρ) := by rfl

/-- Compactified variable-coefficient 1D Helmholtz operator in $\rho = 1 / x$ with boost
$H(x) = h'(x)$, carrying the true $-i H_\rho a$ potential term. -/
def varCoeffCompactOp (a b c : ℝ → ℂ) (H : ℝ → ℝ) (u : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  a (1 / ρ) * (ρ : ℂ) ^ 2 * deriv (deriv u) ρ +
    (2 * a (1 / ρ) * (ρ : ℂ) - b (1 / ρ) - 2 * Complex.I * a (1 / ρ) * (H (1 / ρ) : ℂ)) *
      deriv u ρ +
    ((c (1 / ρ) - a (1 / ρ) * (H (1 / ρ) : ℂ) ^ 2) / (ρ : ℂ) ^ 2 +
      Complex.I * (H (1 / ρ) : ℂ) * (b (1 / ρ) / (ρ : ℂ) ^ 2) -
      Complex.I * ((deriv (fun s ↦ H (1 / s)) ρ : ℝ) : ℂ) * a (1 / ρ)) * u ρ

theorem varCoeffCompactOp_def (a b c : ℝ → ℂ) (H : ℝ → ℝ) (u : ℝ → ℂ) :
    varCoeffCompactOp a b c H u = fun ρ ↦
      a (1 / ρ) * (ρ : ℂ) ^ 2 * deriv (deriv u) ρ +
        (2 * a (1 / ρ) * (ρ : ℂ) - b (1 / ρ) - 2 * Complex.I * a (1 / ρ) * (H (1 / ρ) : ℂ)) *
          deriv u ρ +
        ((c (1 / ρ) - a (1 / ρ) * (H (1 / ρ) : ℂ) ^ 2) / (ρ : ℂ) ^ 2 +
          Complex.I * (H (1 / ρ) : ℂ) * (b (1 / ρ) / (ρ : ℂ) ^ 2) -
          Complex.I * ((deriv (fun s ↦ H (1 / s)) ρ : ℝ) : ℂ) * a (1 / ρ)) * u ρ := by rfl

@[simp]
theorem varCoeffCompactOp_apply (a b c : ℝ → ℂ) (H : ℝ → ℝ) (u : ℝ → ℂ) (ρ : ℝ) :
    varCoeffCompactOp a b c H u ρ =
      a (1 / ρ) * (ρ : ℂ) ^ 2 * deriv (deriv u) ρ +
        (2 * a (1 / ρ) * (ρ : ℂ) - b (1 / ρ) - 2 * Complex.I * a (1 / ρ) * (H (1 / ρ) : ℂ)) *
          deriv u ρ +
        ((c (1 / ρ) - a (1 / ρ) * (H (1 / ρ) : ℂ) ^ 2) / (ρ : ℂ) ^ 2 +
          Complex.I * (H (1 / ρ) : ℂ) * (b (1 / ρ) / (ρ : ℂ) ^ 2) -
          Complex.I * ((deriv (fun s ↦ H (1 / s)) ρ : ℝ) : ℂ) * a (1 / ρ)) * u ρ := by rfl

private lemma hasDerivAt_one_div {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / s ^ 2) s := by
  simpa only [one_div, neg_div] using hasDerivAt_inv hs

private lemma hasDerivAt_comp_inv {w : ℝ → ℂ} {s : ℝ} (hs : s ≠ 0)
    (hw : DifferentiableAt ℝ w (1 / s)) :
    HasDerivAt (fun t ↦ w (1 / t)) (((-1 / s ^ 2 : ℝ) : ℂ) * deriv w (1 / s)) s := by
  simpa [Function.comp_def, Complex.real_smul] using
    (hw.hasFDerivAt.comp s (hasDerivAt_one_div hs).hasFDerivAt).hasDerivAt

/-- Exact conjugation identity on $(0, \infty)$: `varCoeffCompactOp` applied to
`varCoeffRescale h U` equals $\rho^{-2} e^{-i h(1 / \rho)}$ times `varCoeffHelmholtz1DOp` at
$x = 1 / \rho$. -/
theorem varCoeffCompactOp_varCoeffRescale (a b c : ℝ → ℂ) {h H : ℝ → ℝ} {U : ℝ → ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hh : ContDiffAt ℝ 2 h (1 / ρ)) (hU : ContDiffAt ℝ 2 U (1 / ρ))
    (hH : H =ᶠ[𝓝 (1 / ρ)] deriv h) :
    varCoeffCompactOp a b c H (varCoeffRescale h U) ρ =
      (1 / (ρ : ℂ) ^ 2) * Complex.exp (-Complex.I * (h (1 / ρ) : ℂ)) *
        varCoeffHelmholtz1DOp a b c U (1 / ρ) := by
  let E : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * (h (1 / s) : ℂ))
  let u : ℝ → ℂ := varCoeffRescale h U
  have hinv_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ 1 / s) ρ := by
    simpa only [one_div] using contDiffAt_inv ℝ hρ.ne'
  have hu_cd : ContDiffAt ℝ 2 u ρ := by
    change ContDiffAt ℝ 2 (fun s ↦ Complex.exp (-Complex.I * (h (1 / s) : ℂ)) * U (1 / s)) ρ
    exact (Complex.contDiff_exp.contDiffAt.comp ρ
      (contDiff_const.contDiffAt.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp ρ (hh.comp ρ hinv_cd)))).mul
      (hU.comp ρ hinv_cd)
  have hH_comp_ev : (fun s : ℝ ↦ H (1 / s)) =ᶠ[𝓝 ρ] fun s : ℝ ↦ deriv h (1 / s) :=
    hinv_cd.continuousAt.eventually hH
  have hdh_diff : DifferentiableAt ℝ (deriv h) (1 / ρ) :=
    (hh.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hH_comp_diff : DifferentiableAt ℝ (fun s : ℝ ↦ H (1 / s)) ρ :=
    (hdh_diff.comp ρ (hasDerivAt_one_div hρ.ne').differentiableAt).congr_of_eventuallyEq
      hH_comp_ev
  have hdU_diff : DifferentiableAt ℝ (deriv U) (1 / ρ) :=
    (hU.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hE_deriv : ∀ {s : ℝ}, s ≠ 0 → DifferentiableAt ℝ h (1 / s) →
      HasDerivAt E ((Complex.I * ((deriv h (1 / s) / s ^ 2 : ℝ) : ℂ)) * E s) s :=
    fun {s} hs hhs ↦ by
      have h1 : HasDerivAt (fun t ↦ h (1 / t)) (deriv h (1 / s) * (-1 / s ^ 2)) s :=
        hhs.hasDerivAt.comp s (hasDerivAt_one_div hs)
      convert (h1.ofReal_comp.const_mul (-Complex.I)).cexp using 1
      dsimp only [E]; push_cast; ring
  have hflux_ev :
      (fun s : ℝ ↦ (s : ℂ) ^ 2 * deriv u s - Complex.I * (H (1 / s) : ℂ) * u s) =ᶠ[𝓝 ρ]
        fun s : ℝ ↦ -E s * deriv U (1 / s) := by
    filter_upwards [Ioi_mem_nhds hρ, hH_comp_ev,
      hinv_cd.continuousAt.eventually
        ((hh.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by norm_num)),
      hinv_cd.continuousAt.eventually
        ((hU.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by norm_num))]
      with s hs hHs hhs hUs
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hdu : deriv u s = (Complex.I * ((deriv h (1 / s) / s ^ 2 : ℝ) : ℂ)) * E s * U (1 / s) +
        E s * (((-1 / s ^ 2 : ℝ) : ℂ) * deriv U (1 / s)) :=
      ((hE_deriv hs.ne' hhs).fun_mul (hasDerivAt_comp_inv hs.ne' hUs)).deriv
    simp only [u, varCoeffRescale_apply, E] at hdu ⊢
    rw [hdu, hHs]; push_cast; field_simp [hs_ne]; ring
  have hflux_at : (ρ : ℂ) ^ 2 * deriv u ρ - Complex.I * (H (1 / ρ) : ℂ) * u ρ =
      -E ρ * deriv U (1 / ρ) := hflux_ev.self_of_nhds
  have hH_at : deriv h (1 / ρ) = H (1 / ρ) := hH_comp_ev.self_of_nhds.symm
  have hflux_deriv : 2 * (ρ : ℂ) * deriv u ρ + (ρ : ℂ) ^ 2 * deriv (deriv u) ρ -
      (Complex.I * ((deriv (fun s ↦ H (1 / s)) ρ : ℝ) : ℂ) * u ρ +
        Complex.I * (H (1 / ρ) : ℂ) * deriv u ρ) =
      -((Complex.I * ((H (1 / ρ) / ρ ^ 2 : ℝ) : ℂ)) * E ρ) * deriv U (1 / ρ) +
        (-E ρ) * (((-1 / ρ ^ 2 : ℝ) : ℂ) * deriv (deriv U) (1 / ρ)) := by
    have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (ρ : ℂ)) ρ := by
      convert (Complex.ofRealCLM.hasDerivAt (x := ρ)).fun_pow 2 using 1 <;>
        [ext s; skip] <;> simp [Complex.ofRealCLM_apply]
    have hdu_diff := (hu_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hL := (hsq.fun_mul hdu_diff.hasDerivAt).fun_sub
      ((hH_comp_diff.hasDerivAt.ofReal_comp.const_mul Complex.I).fun_mul
        (hu_cd.differentiableAt (by norm_num)).hasDerivAt)
    have hE_ρ : HasDerivAt E ((Complex.I * ((H (1 / ρ) / ρ ^ 2 : ℝ) : ℂ)) * E ρ) ρ := by
      rw [← hH_at]
      exact hE_deriv hρ.ne' (hh.differentiableAt (by norm_num))
    have hR := hE_ρ.neg.fun_mul (hasDerivAt_comp_inv hρ.ne' hdU_diff)
    exact hL.deriv.symm.trans (hflux_ev.deriv_eq.trans hR.deriv)
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hdU_eq : E ρ * deriv U (1 / ρ) =
      Complex.I * (H (1 / ρ) : ℂ) * u ρ - (ρ : ℂ) ^ 2 * deriv u ρ := by
    linear_combination hflux_at
  have hddU_eq : (1 / (ρ : ℂ) ^ 2) * E ρ * deriv (deriv U) (1 / ρ) =
      (ρ : ℂ) ^ 2 * deriv (deriv u) ρ +
        (2 * (ρ : ℂ) - 2 * Complex.I * (H (1 / ρ) : ℂ)) * deriv u ρ +
        (-(H (1 / ρ) : ℂ) ^ 2 / (ρ : ℂ) ^ 2 -
          Complex.I * ((deriv (fun s ↦ H (1 / s)) ρ : ℝ) : ℂ)) * u ρ := by
    push_cast at hflux_deriv
    have h1 : -((Complex.I * ((H (1 / ρ) : ℂ) / (ρ : ℂ) ^ 2)) * E ρ) * deriv U (1 / ρ) =
        -(Complex.I * (H (1 / ρ) : ℂ) / (ρ : ℂ) ^ 2) * (E ρ * deriv U (1 / ρ)) := by ring
    rw [h1, hdU_eq] at hflux_deriv
    field_simp [hρ_ne] at hflux_deriv ⊢
    linear_combination -hflux_deriv + ((H (1 / ρ) : ℂ) ^ 2 * u ρ) * Complex.I_sq
  have hu_at : u ρ = E ρ * U (1 / ρ) := rfl
  rw [varCoeffCompactOp_apply, varCoeffHelmholtz1DOp_apply]
  change a (1 / ρ) * (ρ : ℂ) ^ 2 * deriv (deriv u) ρ +
      (2 * a (1 / ρ) * (ρ : ℂ) - b (1 / ρ) - 2 * Complex.I * a (1 / ρ) * (H (1 / ρ) : ℂ)) *
        deriv u ρ +
      ((c (1 / ρ) - a (1 / ρ) * (H (1 / ρ) : ℂ) ^ 2) / (ρ : ℂ) ^ 2 +
        Complex.I * (H (1 / ρ) : ℂ) * (b (1 / ρ) / (ρ : ℂ) ^ 2) -
        Complex.I * ((deriv (fun s ↦ H (1 / s)) ρ : ℝ) : ℂ) * a (1 / ρ)) * u ρ =
    (1 / (ρ : ℂ) ^ 2) * E ρ *
      (a (1 / ρ) * deriv (deriv U) (1 / ρ) + b (1 / ρ) * deriv U (1 / ρ) +
        c (1 / ρ) * U (1 / ρ))
  have hRHS : (1 / (ρ : ℂ) ^ 2) * E ρ *
      (a (1 / ρ) * deriv (deriv U) (1 / ρ) + b (1 / ρ) * deriv U (1 / ρ) +
        c (1 / ρ) * U (1 / ρ)) =
      a (1 / ρ) * ((1 / (ρ : ℂ) ^ 2) * E ρ * deriv (deriv U) (1 / ρ)) +
        (b (1 / ρ) / (ρ : ℂ) ^ 2) * (E ρ * deriv U (1 / ρ)) +
        (c (1 / ρ) / (ρ : ℂ) ^ 2) * u ρ := by rw [hu_at]; ring
  rw [hRHS, hddU_eq, hdU_eq]; field_simp [hρ_ne]; ring

/-- Equivalence of the compactified variable-coefficient equation and the physical
variable-coefficient 1D Helmholtz equation on $(0, \infty)$. -/
theorem varCoeffCompactOp_varCoeffRescale_eq_zero_iff (a b c : ℝ → ℂ) {h H : ℝ → ℝ}
    {U : ℝ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hh : ContDiffAt ℝ 2 h (1 / ρ))
    (hU : ContDiffAt ℝ 2 U (1 / ρ)) (hH : H =ᶠ[𝓝 (1 / ρ)] deriv h) :
    varCoeffCompactOp a b c H (varCoeffRescale h U) ρ = 0 ↔
      varCoeffHelmholtz1DOp a b c U (1 / ρ) = 0 := by
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hfac_ne : (1 / (ρ : ℂ) ^ 2) * Complex.exp (-Complex.I * (h (1 / ρ) : ℂ)) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero (pow_ne_zero 2 hρ_ne)) (Complex.exp_ne_zero _)
  rw [varCoeffCompactOp_varCoeffRescale a b c hρ hh hU hH]
  exact mul_eq_zero_iff_left hfac_ne

/-- Concrete variable-coefficient solution on $(0, \infty)$ satisfying all standing regularity and
$O(x^{-2})$ fall-off conditions for which `varCoeffCompactOp` vanishes at $\rho = 1$, whereas the
expression replacing $-i H_\rho a$ by $+ H_\rho a$ evaluates to $-2 - 2 i \ne 0$. -/
theorem erratum_varCoeff_Hrho_counterexample :
    let a : ℝ → ℂ := fun _ ↦ 1
    let b : ℝ → ℂ := fun _ ↦ 0
    let h : ℝ → ℝ := fun x ↦ x + 1 / x
    let H : ℝ → ℝ := fun x ↦ 1 - 1 / x ^ 2
    let c : ℝ → ℂ := fun x ↦ ((1 - 1 / x ^ 2 : ℝ) : ℂ) ^ 2 - 2 * Complex.I / (x : ℂ) ^ 3
    let U : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((x + 1 / x : ℝ) : ℂ))
    let u : ℝ → ℂ := varCoeffRescale h U
    (∀ x > 0, varCoeffHelmholtz1DOp a b c U x = 0) ∧
      (b =O[atTop] fun x : ℝ ↦ x ^ (-2 : ℝ)) ∧
      ((fun x : ℝ ↦ c x - a x * (H x : ℂ) ^ 2) =O[atTop] fun x : ℝ ↦ x ^ (-2 : ℝ)) ∧
      varCoeffCompactOp a b c H u 1 = 0 ∧
      (a (1 / 1) * (1 : ℂ) ^ 2 * deriv (deriv u) 1 +
          (2 * a (1 / 1) * (1 : ℂ) - b (1 / 1) -
            2 * Complex.I * a (1 / 1) * (H (1 / 1) : ℂ)) * deriv u 1 +
          ((c (1 / 1) - a (1 / 1) * (H (1 / 1) : ℂ) ^ 2) / (1 : ℂ) ^ 2 +
            Complex.I * (H (1 / 1) : ℂ) * (b (1 / 1) / (1 : ℂ) ^ 2) +
            ((deriv (fun s ↦ H (1 / s)) 1 : ℝ) : ℂ) * a (1 / 1)) * u 1 =
        -2 - 2 * Complex.I ∧ (-2 - 2 * Complex.I : ℂ) ≠ 0) := by
  intro a b h H c U u
  have hh_deriv : ∀ {x : ℝ}, 0 < x → HasDerivAt h (H x) x := fun {x} hx ↦ by
    dsimp only [h, H]; convert (hasDerivAt_id' x).fun_add (hasDerivAt_one_div hx.ne') using 1; ring
  have hU_d1 : ∀ {x : ℝ}, 0 < x → HasDerivAt U (Complex.I * (H x : ℂ) * U x) x := fun {x} hx ↦ by
    simpa only [U, h, mul_comm (Complex.exp _), mul_assoc] using
      ((hh_deriv hx).ofReal_comp.const_mul Complex.I).cexp
  have hH_d1 : ∀ {x : ℝ}, 0 < x → HasDerivAt H (2 / x ^ 3) x := fun {x} hx ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).fun_pow 2 using 1; norm_num
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - (t ^ 2)⁻¹) (0 - -(2 * x) / (x ^ 2) ^ 2) x :=
      (hasDerivAt_const x (1 : ℝ)).fun_sub (hsq.inv (pow_ne_zero 2 hx.ne'))
    rw [show H = fun t : ℝ ↦ 1 - (t ^ 2)⁻¹ by ext t; simp [H, one_div]]
    convert hd using 1; field_simp [hx.ne']; ring
  have hsol : ∀ x > 0, varCoeffHelmholtz1DOp a b c U x = 0 := fun x hx ↦ by
    have hd1_ev : deriv U =ᶠ[𝓝 x] fun t ↦ Complex.I * (H t : ℂ) * U t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using (hU_d1 ht).deriv
    have hd2 : deriv (deriv U) x = (2 * Complex.I / (x : ℂ) ^ 3 - (H x : ℂ) ^ 2) * U x := by
      rw [hd1_ev.deriv_eq,
        (((hH_d1 hx).ofReal_comp.const_mul Complex.I).fun_mul (hU_d1 hx)).deriv]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hx.ne']
      linear_combination ((H x : ℂ) ^ 2 * (x : ℂ) ^ 3 * U x) * Complex.I_sq
    rw [varCoeffHelmholtz1DOp_apply, hd2]; simp only [a, b, c, H]; push_cast; ring
  have hb_bigO : b =O[atTop] fun x : ℝ ↦ x ^ (-2 : ℝ) := by
    simpa [b] using (isBigO_zero (fun x : ℝ ↦ x ^ (-2 : ℝ)) atTop)
  have hc_bigO : (fun x : ℝ ↦ c x - a x * (H x : ℂ) ^ 2) =O[atTop]
      fun x : ℝ ↦ x ^ (-2 : ℝ) := by
    refine isBigO_iff'.mpr ⟨2, by norm_num, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
    have hx0 : 0 < x := by linarith
    have hdiff : c x - a x * (H x : ℂ) ^ 2 = -2 * Complex.I / (x : ℂ) ^ 3 := by
      simp only [c, a, H]; ring
    rw [hdiff, norm_div, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      norm_pow, Complex.norm_of_nonneg hx0.le, Real.rpow_neg hx0.le, Real.rpow_two,
      Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg x)), div_le_iff₀ (pow_pos hx0 3)]
    calc (2 : ℝ) = 2 * ((x ^ 2)⁻¹ * x ^ 2) := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hx0.ne')]; ring
      _ ≤ 2 * (x ^ 2)⁻¹ * x ^ 3 := by
        nlinarith [show x ^ 2 ≤ x ^ 3 by nlinarith, inv_pos.mpr (pow_pos hx0 2)]
  have hh_cd1 : ContDiffAt ℝ 2 h (1 / 1) := by
    rw [show (1 : ℝ) / 1 = 1 by norm_num, show h = fun x : ℝ ↦ x + x⁻¹ by ext x; simp [h, one_div]]
    exact contDiff_id.contDiffAt.add (contDiffAt_inv ℝ one_ne_zero)
  have hU_cd1 : ContDiffAt ℝ 2 U (1 / 1) :=
    Complex.contDiff_exp.contDiffAt.comp (1 / 1)
      (contDiff_const.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp (1 / 1) hh_cd1))
  have hH_ev1 : H =ᶠ[𝓝 (1 / 1)] deriv h := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1)] with x hx
    exact (hh_deriv hx).deriv.symm
  have hcomp_zero : varCoeffCompactOp a b c H u 1 = 0 :=
    (varCoeffCompactOp_varCoeffRescale_eq_zero_iff a b c one_pos hh_cd1 hU_cd1 hH_ev1).mpr
      (hsol (1 / 1) (by norm_num))
  have hu_one : u = fun _ ↦ (1 : ℂ) := by
    ext s; simp only [u, varCoeffRescale_apply, U, h, ← Complex.exp_add]
    ring_nf; exact Complex.exp_zero
  have hdH1 : deriv (fun s ↦ H (1 / s)) 1 = -2 := by
    rw [show (fun s : ℝ ↦ H (1 / s)) = fun s : ℝ ↦ 1 - s ^ 2 by
      ext s; simp only [H, one_div, inv_pow, inv_inv]]
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2) 1 := by
      convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id' (1 : ℝ)).fun_pow 2)
        using 1; norm_num
    exact hd.deriv
  have hbad : a (1 / 1) * (1 : ℂ) ^ 2 * deriv (deriv u) 1 +
      (2 * a (1 / 1) * (1 : ℂ) - b (1 / 1) -
        2 * Complex.I * a (1 / 1) * (H (1 / 1) : ℂ)) * deriv u 1 +
      ((c (1 / 1) - a (1 / 1) * (H (1 / 1) : ℂ) ^ 2) / (1 : ℂ) ^ 2 +
        Complex.I * (H (1 / 1) : ℂ) * (b (1 / 1) / (1 : ℂ) ^ 2) +
        ((deriv (fun s ↦ H (1 / s)) 1 : ℝ) : ℂ) * a (1 / 1)) * u 1 =
      -2 - 2 * Complex.I := by
    rw [hdH1, hu_one]; simp only [deriv_const, a, b, c, H]; norm_num; ring
  refine ⟨hsol, hb_bigO, hc_bigO, hcomp_zero, hbad, fun h0 ↦ ?_⟩
  have hre := congrArg Complex.re h0; norm_num at hre

private lemma isBigO_div_sq_nhdsGT_of_isBigO_rpow_neg_two {f : ℝ → ℂ}
    (hf : f =O[atTop] fun x : ℝ ↦ x ^ (-2 : ℝ)) :
    ((fun ρ : ℝ ↦ f (1 / ρ) / (ρ : ℂ) ^ 2) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ)) ∧
      ((fun ρ : ℝ ↦ f (1 / ρ)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ)) := by
  have htend : Tendsto (fun ρ : ℝ ↦ 1 / ρ) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp (hf.comp_tendsto htend)
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
  refine ⟨isBigO_iff'.mpr ⟨C, hC_pos, ?_⟩, isBigO_iff'.mpr ⟨C, hC_pos, ?_⟩⟩
  · filter_upwards [hIoo, hC] with ρ hρ hρC
    have hrpow : (1 / ρ) ^ (-2 : ℝ) = ρ ^ 2 := by
      rw [one_div, Real.inv_rpow hρ.1.le, Real.rpow_neg hρ.1.le, inv_inv, Real.rpow_two]
    dsimp only [Function.comp_def] at hρC
    rw [hrpow, Real.norm_of_nonneg (sq_nonneg ρ)] at hρC
    rwa [norm_div, norm_pow, Complex.norm_of_nonneg hρ.1.le, norm_one, mul_one,
      div_le_iff₀ (sq_pos_of_pos hρ.1)]
  · filter_upwards [hIoo, hC] with ρ hρ hρC
    have hrpow : (1 / ρ) ^ (-2 : ℝ) = ρ ^ 2 := by
      rw [one_div, Real.inv_rpow hρ.1.le, Real.rpow_neg hρ.1.le, inv_inv, Real.rpow_two]
    dsimp only [Function.comp_def] at hρC
    rw [hrpow, Real.norm_of_nonneg (sq_nonneg ρ)] at hρC
    rw [norm_one, mul_one]
    exact hρC.trans (by nlinarith [show ρ ^ 2 ≤ 1 by nlinarith [hρ.1, hρ.2]])

private lemma isBigO_one_mul_complex {l : Filter ℝ} {f g : ℝ → ℂ}
    (hf : f =O[l] fun _ : ℝ ↦ (1 : ℝ)) (hg : g =O[l] fun _ : ℝ ↦ (1 : ℝ)) :
    (fun ρ ↦ f ρ * g ρ) =O[l] fun _ : ℝ ↦ (1 : ℝ) := by
  simpa only [mul_one] using hf.mul hg

private lemma isBigO_ofReal_one {l : Filter ℝ} {f : ℝ → ℝ}
    (hf : f =O[l] fun _ : ℝ ↦ (1 : ℝ)) :
    (fun ρ ↦ (f ρ : ℂ)) =O[l] fun _ : ℝ ↦ (1 : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := isBigO_iff'.mp hf
  exact isBigO_iff'.mpr ⟨c, hc_pos, hc.mono fun ρ hρ ↦ by simpa only [Complex.norm_real] using hρ⟩

/-- Under boundedness of $a$, $H$, and $H_\rho$ near spatial infinity together with the fall-off
conditions $b(x) = O(x^{-2})$ and $c(x) - a(x) H(x)^2 = O(x^{-2})$ as $x \to +\infty$, both the
first-order and zeroth-order coefficients of `varCoeffCompactOp` are $O(1)$ as $\rho \to 0^+$. -/
theorem isBigO_varCoeff_coeffs_of_falloff {a b c : ℝ → ℂ} {H : ℝ → ℝ}
    (ha : a =O[atTop] fun _ : ℝ ↦ (1 : ℝ))
    (hH : H =O[atTop] fun _ : ℝ ↦ (1 : ℝ))
    (hdH : (fun ρ : ℝ ↦ deriv (fun s ↦ H (1 / s)) ρ) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ))
    (hb : b =O[atTop] fun x : ℝ ↦ x ^ (-2 : ℝ))
    (hc : (fun x : ℝ ↦ c x - a x * (H x : ℂ) ^ 2) =O[atTop] fun x : ℝ ↦ x ^ (-2 : ℝ)) :
    ((fun ρ : ℝ ↦ 2 * a (1 / ρ) * (ρ : ℂ) - b (1 / ρ) -
        2 * Complex.I * a (1 / ρ) * (H (1 / ρ) : ℂ)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ)) ∧
      ((fun ρ : ℝ ↦ (c (1 / ρ) - a (1 / ρ) * (H (1 / ρ) : ℂ) ^ 2) / (ρ : ℂ) ^ 2 +
          Complex.I * (H (1 / ρ) : ℂ) * (b (1 / ρ) / (ρ : ℂ) ^ 2) -
          Complex.I * ((deriv (fun s ↦ H (1 / s)) ρ : ℝ) : ℂ) * a (1 / ρ)) =O[𝓝[>] 0]
        fun _ : ℝ ↦ (1 : ℝ)) := by
  have htend : Tendsto (fun ρ : ℝ ↦ 1 / ρ) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have ha0 : (fun ρ : ℝ ↦ a (1 / ρ)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) := ha.comp_tendsto htend
  have hH0 : (fun ρ : ℝ ↦ (H (1 / ρ) : ℂ)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) :=
    isBigO_ofReal_one (hH.comp_tendsto htend)
  have hdH0 : (fun ρ : ℝ ↦ ((deriv (fun s ↦ H (1 / s)) ρ : ℝ) : ℂ)) =O[𝓝[>] 0]
      fun _ : ℝ ↦ (1 : ℝ) := isBigO_ofReal_one hdH
  have hρ0 : (fun ρ : ℝ ↦ (ρ : ℂ)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    refine isBigO_iff'.mpr ⟨1, one_pos, ?_⟩
    filter_upwards [inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))] with ρ hρ
    rw [Complex.norm_of_nonneg hρ.1.le, norm_one, mul_one]; exact hρ.2.le
  obtain ⟨hb_div, hb0⟩ := isBigO_div_sq_nhdsGT_of_isBigO_rpow_neg_two hb
  obtain ⟨hc_div, _⟩ := isBigO_div_sq_nhdsGT_of_isBigO_rpow_neg_two hc
  refine ⟨?_, ?_⟩
  · have ht1 : (fun ρ : ℝ ↦ 2 * a (1 / ρ) * (ρ : ℂ)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) := by
      simpa only [mul_assoc] using (isBigO_one_mul_complex ha0 hρ0).const_mul_left (2 : ℂ)
    have ht3 : (fun ρ : ℝ ↦ 2 * Complex.I * a (1 / ρ) * (H (1 / ρ) : ℂ)) =O[𝓝[>] 0]
        fun _ : ℝ ↦ (1 : ℝ) := by
      simpa only [mul_assoc] using
        (isBigO_one_mul_complex ha0 hH0).const_mul_left (2 * Complex.I)
    exact (ht1.sub hb0).sub ht3
  · have hu2 : (fun ρ : ℝ ↦ Complex.I * (H (1 / ρ) : ℂ) * (b (1 / ρ) / (ρ : ℂ) ^ 2)) =O[𝓝[>] 0]
        fun _ : ℝ ↦ (1 : ℝ) := by
      simpa only [mul_assoc] using
        (isBigO_one_mul_complex hH0 hb_div).const_mul_left Complex.I
    have hu3 : (fun ρ : ℝ ↦ Complex.I * ((deriv (fun s ↦ H (1 / s)) ρ : ℝ) : ℂ) * a (1 / ρ))
        =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) := by
      simpa only [mul_assoc] using
        (isBigO_one_mul_complex hdH0 ha0).const_mul_left Complex.I
    exact (hc_div.add hu2).sub hu3

end Papers.arxiv_2111_14217
