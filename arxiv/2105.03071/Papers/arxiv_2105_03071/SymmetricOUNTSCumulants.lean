module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.Probability.Moments.Cumulant
public import Papers.arxiv_2105_03071.SymmetricOUNTSMoments

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Cumulants of Symmetric NTS and OU-SNTS Processes (`arXiv:2105.03071`, Section 3.2)

Formalization of Section 3.2 (`\label{sub:sec:ou:sncts:num}`, lines 729–786) of Piergiacomo
Sabino, *Normal Tempered Stable Processes and the Pricing of Energy Derivatives*
(`arXiv:2105.03071v1`, <https://arxiv.org/abs/2105.03071>):

1. **Modified Bessel Lévy density and Mellin moments**:
   definition of `sntsBesselConst`, `sntsBesselRate`, and `sntsLevyDensity`, integrability on `ℝ`
   (`integrable_pow_mul_sntsLevyDensity`), and exact evaluation of all even moments via the
   Heine–Basset / Gradshteyn–Ryzhik 6.561.16 Mellin transform (`integral_pow_mul_sntsLevyDensity`).
2. **Cumulants of symmetric NTS processes**: vanishing of all odd cumulants
   (`cumulant_ntsProcess_sym_odd`), exact identity between even cumulants and Lévy-density moments
   (`cumulant_ntsProcess_sym_even_eq_integral`, `cumulant_ntsProcess_sym_even`,
   `cumulant_ntsProcess_sym_even_simplified`), second and fourth cumulants
   (`cumulant_ntsProcess_sym_two`, `cumulant_ntsProcess_sym_four`), Normal Inverse Gaussian
   ($\alpha = 1/2$) specialization (`cumulant_ntsProcess_sym_even_half`), and discrepancy witnesses
   for the exponent on $A(\alpha, \nu, \sigma)$ (`cumulant_ntsProcess_sym_even_ne_paper_exponent`,
   `cumulant_ntsProcess_sym_even_ne_paper_exponent_benchmark`).
3. **Cumulants of OU-SNTS processes**:
   cumulant propagation from the driving SNTS law to `ouSNTSIntegral` and `ouSNTSProcess`
   (`cumulant_ouSNTSIntegral_eq`, `cumulant_ouSNTSProcess_one`, `cumulant_ouSNTSProcess_one_eq`,
   `cumulant_ouSNTSProcess_of_two_le`, `cumulant_ouSNTSProcess_two`,
   `cumulant_ouSNTSProcess_four`).

## Main declarations

* `Papers.arxiv_2105_03071.sntsBesselConst`,
  `Papers.arxiv_2105_03071.sntsBesselRate`,
  `Papers.arxiv_2105_03071.sntsLevyDensity`,
  `Papers.arxiv_2105_03071.integrable_pow_mul_sntsLevyDensity`,
  `Papers.arxiv_2105_03071.integral_pow_mul_sntsLevyDensity`.
* `Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_odd`,
  `Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_even_eq_integral`,
  `Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_even`,
  `Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_even_simplified`,
  `Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_even_ne_paper_exponent`,
  `Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_even_ne_paper_exponent_benchmark`,
  `Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_two`,
  `Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_four`,
  `Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_even_half`.
* `Papers.arxiv_2105_03071.cumulant_ouSNTSIntegral_eq`,
  `Papers.arxiv_2105_03071.cumulant_ouSNTSProcess_one`,
  `Papers.arxiv_2105_03071.cumulant_ouSNTSProcess_one_eq`,
  `Papers.arxiv_2105_03071.cumulant_ouSNTSProcess_of_two_le`,
  `Papers.arxiv_2105_03071.cumulant_ouSNTSProcess_two`,
  `Papers.arxiv_2105_03071.cumulant_ouSNTSProcess_four`.

## Source correspondence

* `Sabino_NCTS.tex` (Section 3.2 `\label{sub:sec:ou:sncts:num}`,
  lines 729–786):
  * `\label{eq:cumulants:ou1}`, `\label{eq:cumulants:ou2}` (lines 733–736):
    `cumulant_ouSNTSIntegral_eq`, `cumulant_ouSNTSProcess_one`, `cumulant_ouSNTSProcess_one_eq`,
    `cumulant_ouSNTSProcess_of_two_le`, `cumulant_ouSNTSProcess_two`,
    `cumulant_ouSNTSProcess_four`.
  * `\label{eq:cts:cumulants}` and lines 738–749: `sntsBesselConst`, `sntsBesselRate`,
    `sntsLevyDensity`, `integrable_pow_mul_sntsLevyDensity`, `integral_pow_mul_sntsLevyDensity`,
    `cumulant_ntsProcess_sym_odd`, `cumulant_ntsProcess_sym_even_eq_integral`,
    `cumulant_ntsProcess_sym_even`, `cumulant_ntsProcess_sym_even_simplified`,
    `cumulant_ntsProcess_sym_two`, `cumulant_ntsProcess_sym_four`,
    `cumulant_ntsProcess_sym_even_half`.

## Formalization Notes

* In `Sabino_NCTS.tex` (`\label{eq:cts:cumulants}`, line 742 of `arXiv:2105.03071v1`), the change
  of variables $y = A(\alpha, \nu, \sigma)\,|x|$ in Gradshteyn–Ryzhik 6.561.16 produces the
  exponent $-2n + \alpha - 1/2$ on $A(\alpha, \nu, \sigma)$, whereas line 742 prints
  $-2n - \alpha - 1/2$ (`integral_pow_mul_sntsLevyDensity`, `cumulant_ntsProcess_sym_even`,
  `cumulant_ntsProcess_sym_even_ne_paper_exponent`,
  `cumulant_ntsProcess_sym_even_ne_paper_exponent_benchmark`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Nat ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### 1. Bessel Lévy Density and Even Mellin Moments -/

section BesselLevyDensity

/-- Normalizing prefactor $C(\alpha, \nu, \sigma) =
\frac{2^{\alpha/2 + 5/4}}{\sqrt{2\pi}\,\Gamma(1 - \alpha)} \sigma^{\alpha - 1/2}
\left(\frac{1 - \alpha}{\nu}\right)^{5/4 - \alpha/2}$ of the symmetric NTS Lévy density
(`Sabino_NCTS.tex`, line 746). -/
def sntsBesselConst (α ν σ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (α / 2 + 5 / 4) / (Real.sqrt (2 * Real.pi) * Real.Gamma (1 - α))) *
    σ ^ (α - 1 / 2) * ((1 - α) / ν) ^ (5 / 4 - α / 2)

/-- Defining equation for `sntsBesselConst`. -/
theorem sntsBesselConst_def (α ν σ : ℝ) :
    sntsBesselConst α ν σ =
      ((2 : ℝ) ^ (α / 2 + 5 / 4) / (Real.sqrt (2 * Real.pi) * Real.Gamma (1 - α))) *
        σ ^ (α - 1 / 2) * ((1 - α) / ν) ^ (5 / 4 - α / 2) := by rfl

/-- Exponential decay rate $A(\alpha, \nu, \sigma) = \frac{\sqrt{2(1 - \alpha)/\nu}}{\sigma}$
of the symmetric NTS Lévy density (`Sabino_NCTS.tex`, line 747). -/
def sntsBesselRate (α ν σ : ℝ) : ℝ :=
  Real.sqrt (2 * ((1 - α) / ν)) / σ

/-- Defining equation for `sntsBesselRate`. -/
theorem sntsBesselRate_def (α ν σ : ℝ) :
    sntsBesselRate α ν σ = Real.sqrt (2 * ((1 - α) / ν)) / σ := by rfl

/-- Positivity of `sntsBesselConst α ν σ` on the parameter domain $0 < \alpha < 1$, $\nu > 0$,
$\sigma > 0$. -/
theorem sntsBesselConst_pos {α ν σ : ℝ} (hα1 : α < 1) (hν : 0 < ν) (hσ : 0 < σ) :
    0 < sntsBesselConst α ν σ := by
  rw [sntsBesselConst_def]
  have h1α : 0 < 1 - α := by linarith
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hβ : 0 < (1 - α) / ν := div_pos h1α hν
  positivity

/-- Positivity of `sntsBesselRate α ν σ` on the parameter domain $\alpha < 1$, $\nu > 0$,
$\sigma > 0$. -/
theorem sntsBesselRate_pos {α ν σ : ℝ} (hα1 : α < 1) (hν : 0 < ν) (hσ : 0 < σ) :
    0 < sntsBesselRate α ν σ := by
  rw [sntsBesselRate_def]
  have hβ : 0 < 2 * ((1 - α) / ν) := mul_pos two_pos (div_pos (by linarith) hν)
  exact div_pos (Real.sqrt_pos.mpr hβ) hσ

/-- Symmetric Normal Tempered Stable Lévy density
$\ell_{L_Y}(x) = C(\alpha, \nu, \sigma)\,|x|^{-\alpha - 1/2}\,
K_{\alpha + 1/2}(A(\alpha, \nu, \sigma)\,|x|)$ (`\label{eq:cts:cumulants}`, line 741). -/
def sntsLevyDensity (α ν σ x : ℝ) : ℝ :=
  sntsBesselConst α ν σ * |x| ^ (-α - 1 / 2) *
    Real.besselK (α + 1 / 2) (sntsBesselRate α ν σ * |x|)

/-- Defining equation for `sntsLevyDensity`. -/
theorem sntsLevyDensity_def (α ν σ x : ℝ) :
    sntsLevyDensity α ν σ x =
      sntsBesselConst α ν σ * |x| ^ (-α - 1 / 2) *
        Real.besselK (α + 1 / 2) (sntsBesselRate α ν σ * |x|) := by rfl

/-- Evenness of `sntsLevyDensity α ν σ`. -/
@[simp, grind =]
theorem sntsLevyDensity_neg (α ν σ x : ℝ) :
    sntsLevyDensity α ν σ (-x) = sntsLevyDensity α ν σ x := by
  simp only [sntsLevyDensity_def, abs_neg]

private lemma pow_two_mul_sntsLevyDensity_eq_on_Ioi (α ν σ : ℝ) {A : ℝ} (hA : 0 < A)
    (hA_eq : sntsBesselRate α ν σ = A) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ (2 * n) * sntsLevyDensity α ν σ x =
      sntsBesselConst α ν σ * A ^ (-(2 * n : ℝ) + α + 1 / 2) *
        ((A * x) ^ (((2 * n : ℝ) - α + 1 / 2) - 1) * Real.besselK (α + 1 / 2) (A * x)) := by
  rw [sntsLevyDensity_def, hA_eq, abs_of_pos hx]
  have hxpow : (x ^ (2 * n) : ℝ) * x ^ (-α - 1 / 2) = x ^ ((2 * n : ℝ) - α - 1 / 2) := by
    rw [← Real.rpow_natCast x (2 * n), ← Real.rpow_add hx, Nat.cast_mul, Nat.cast_ofNat]
    congr 1; ring
  have hApow : A ^ (-(2 * n : ℝ) + α + 1 / 2) * (A * x) ^ (((2 * n : ℝ) - α + 1 / 2) - 1) =
      x ^ ((2 * n : ℝ) - α - 1 / 2) := by
    rw [show ((2 * n : ℝ) - α + 1 / 2) - 1 = (2 * n : ℝ) - α - 1 / 2 by ring,
      Real.mul_rpow hA.le hx.le, ← mul_assoc, ← Real.rpow_add hA,
      show -(2 * n : ℝ) + α + 1 / 2 + ((2 * n : ℝ) - α - 1 / 2) = 0 by ring,
      Real.rpow_zero, one_mul]
  calc x ^ (2 * n) * (sntsBesselConst α ν σ * x ^ (-α - 1 / 2) *
          Real.besselK (α + 1 / 2) (A * x))
    _ = sntsBesselConst α ν σ * ((x ^ (2 * n) : ℝ) * x ^ (-α - 1 / 2)) *
          Real.besselK (α + 1 / 2) (A * x) := by ring
    _ = sntsBesselConst α ν σ * x ^ ((2 * n : ℝ) - α - 1 / 2) *
          Real.besselK (α + 1 / 2) (A * x) := by rw [hxpow]
    _ = sntsBesselConst α ν σ * A ^ (-(2 * n : ℝ) + α + 1 / 2) *
          ((A * x) ^ (((2 * n : ℝ) - α + 1 / 2) - 1) *
            Real.besselK (α + 1 / 2) (A * x)) := by rw [← hApow]; ring

/-- **Integrability of even power moments against `sntsLevyDensity`** on $\mathbb{R}$ for
$0 < \alpha < 1$, $\nu > 0$, $\sigma > 0$, and $n \ge 1$. -/
theorem integrable_pow_mul_sntsLevyDensity {α ν σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ x ^ (2 * n) * sntsLevyDensity α ν σ x) volume := by
  let A : ℝ := sntsBesselRate α ν σ
  have hA : 0 < A := sntsBesselRate_pos hα1 hν hσ
  let s : ℝ := (2 * n : ℝ) - α + 1 / 2
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hs_gt : |α + 1 / 2| < s := by
    rw [abs_of_pos (by linarith)]
    dsimp only [s]; linarith
  have hmellin : IntegrableOn (fun y : ℝ ↦ y ^ (s - 1) * Real.besselK (α + 1 / 2) y) (Ioi 0) :=
    Real.integrableOn_rpow_mul_besselK hs_gt
  have himg : (fun x : ℝ ↦ A * x) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mul_pos hA hx,
      fun hy ↦ ⟨A⁻¹ * y, mul_pos (inv_pos.mpr hA) hy, mul_inv_cancel_left₀ hA.ne' y⟩⟩
  have hscaled : IntegrableOn
      (fun x : ℝ ↦ (A * x) ^ (s - 1) * Real.besselK (α + 1 / 2) (A * x)) (Ioi 0) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ (((hasDerivAt_id' x).const_mul A).congr_deriv (mul_one A)).hasDerivWithinAt)
      (fun _ _ _ _ hxy ↦ mul_left_cancel₀ hA.ne' hxy)] at hmellin
    exact IntegrableOn.congr_fun (hmellin.const_mul A⁻¹) (fun x _ ↦ by
      rw [smul_eq_mul, abs_of_pos hA, inv_mul_cancel_left₀ hA.ne']) measurableSet_Ioi
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ (2 * n) * sntsLevyDensity α ν σ x) (Ioi 0) :=
    IntegrableOn.congr_fun
      (hscaled.const_mul (sntsBesselConst α ν σ * A ^ (-(2 * n : ℝ) + α + 1 / 2)))
      (fun x hx ↦ (pow_two_mul_sntsLevyDensity_eq_on_Ioi α ν σ hA rfl n hx).symm)
      measurableSet_Ioi
  have hIic : IntegrableOn (fun x : ℝ ↦ x ^ (2 * n) * sntsLevyDensity α ν σ x) (Iic 0) := by
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), m.integrableOn_map_iff]
    have hfun : ((fun x : ℝ ↦ x ^ (2 * n) * sntsLevyDensity α ν σ x) ∘ fun x : ℝ ↦ -x) =
        fun x : ℝ ↦ x ^ (2 * n) * sntsLevyDensity α ν σ x := by
      ext x; dsimp only [Function.comp_apply]
      rw [pow_mul, neg_sq, ← pow_mul, sntsLevyDensity_neg]
    rw [hfun, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hIic.union hIoi

/-- **Mellin integral of `sntsLevyDensity` (`\label{eq:cts:cumulants}`, repaired exponent)**:
for $0 < \alpha < 1$, $\nu > 0$, $\sigma > 0$, and $n \ge 1$,
$\int_{-\infty}^{+\infty} x^{2n} \ell_{L_Y}(x)\,dx =
C(\alpha, \nu, \sigma)\,2^{2n - \alpha - 1/2}\,A(\alpha, \nu, \sigma)^{-2n + \alpha - 1/2}\,
\Gamma\left(\frac{2n + 1}{2}\right)\,\Gamma(n - \alpha)$. -/
theorem integral_pow_mul_sntsLevyDensity {α ν σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x : ℝ, x ^ (2 * n) * sntsLevyDensity α ν σ x =
      sntsBesselConst α ν σ * (2 : ℝ) ^ ((2 * n : ℝ) - α - 1 / 2) *
        (sntsBesselRate α ν σ) ^ (-(2 * n : ℝ) + α - 1 / 2) *
        Real.Gamma (((2 * n : ℝ) + 1) / 2) * Real.Gamma ((n : ℝ) - α) := by
  let A : ℝ := sntsBesselRate α ν σ
  have hA : 0 < A := sntsBesselRate_pos hα1 hν hσ
  let s : ℝ := (2 * n : ℝ) - α + 1 / 2
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hs_gt : |α + 1 / 2| < s := by
    rw [abs_of_pos (by linarith)]
    dsimp only [s]; linarith
  have heven : (fun x : ℝ ↦ x ^ (2 * n) * sntsLevyDensity α ν σ x) =
      fun x : ℝ ↦ |x| ^ (2 * n) * sntsLevyDensity α ν σ |x| := by
    ext x
    rw [pow_mul, ← sq_abs, ← pow_mul]
    congr 1
    simp only [sntsLevyDensity_def, abs_abs]
  rw [heven, integral_comp_abs (f := fun x : ℝ ↦ x ^ (2 * n) * sntsLevyDensity α ν σ x)]
  have hcongr : EqOn (fun x : ℝ ↦ x ^ (2 * n) * sntsLevyDensity α ν σ x)
      (fun x : ℝ ↦ sntsBesselConst α ν σ * A ^ (-(2 * n : ℝ) + α + 1 / 2) *
        ((A * x) ^ (s - 1) * Real.besselK (α + 1 / 2) (A * x))) (Ioi 0) :=
    fun x hx ↦ pow_two_mul_sntsLevyDensity_eq_on_Ioi α ν σ hA rfl n hx
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hsub := integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ y ^ (s - 1) * Real.besselK (α + 1 / 2) y) 0 hA
  rw [mul_zero, smul_eq_mul] at hsub
  rw [hsub, Real.integral_rpow_mul_besselK hs_gt]
  have hA_comb : A ^ (-(2 * n : ℝ) + α + 1 / 2) * A⁻¹ = A ^ (-(2 * n : ℝ) + α - 1 / 2) := by
    rw [← Real.rpow_neg_one A, ← Real.rpow_add hA]
    congr 1; ring
  have h2_comb : (2 : ℝ) * (2 : ℝ) ^ (s - 2) = (2 : ℝ) ^ ((2 * n : ℝ) - α - 1 / 2) := by
    rw [show ((2 * n : ℝ) - α - 1 / 2) = 1 + (s - 2) by dsimp only [s]; ring,
      Real.rpow_add two_pos, Real.rpow_one]
  have hg1 : (s - (α + 1 / 2)) / 2 = (n : ℝ) - α := by dsimp only [s]; ring
  have hg2 : (s + (α + 1 / 2)) / 2 = ((2 * n : ℝ) + 1) / 2 := by dsimp only [s]; ring
  rw [hg1, hg2]
  calc 2 * (sntsBesselConst α ν σ * A ^ (-(2 * n : ℝ) + α + 1 / 2) *
          (A⁻¹ * ((2 : ℝ) ^ (s - 2) * Real.Gamma ((n : ℝ) - α) *
            Real.Gamma (((2 * n : ℝ) + 1) / 2))))
    _ = sntsBesselConst α ν σ * ((2 : ℝ) * (2 : ℝ) ^ (s - 2)) *
          (A ^ (-(2 * n : ℝ) + α + 1 / 2) * A⁻¹) *
          Real.Gamma (((2 * n : ℝ) + 1) / 2) * Real.Gamma ((n : ℝ) - α) := by ring
    _ = sntsBesselConst α ν σ * (2 : ℝ) ^ ((2 * n : ℝ) - α - 1 / 2) *
          A ^ (-(2 * n : ℝ) + α - 1 / 2) *
          Real.Gamma (((2 * n : ℝ) + 1) / 2) * Real.Gamma ((n : ℝ) - α) := by
        rw [h2_comb, hA_comb]

end BesselLevyDensity

/-! ### 2. Power-Series Extraction Helpers and Cumulants of Symmetric NTS Processes -/

section SNTSCumulants

private lemma iteratedDeriv_zero_of_eventually_hasSum {f : ℝ → ℝ} {c : ℕ → ℝ}
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), HasSum (fun k : ℕ ↦ c k * s ^ k) (f s)) (k : ℕ) :
    iteratedDeriv k f 0 = (k ! : ℝ) * c k := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hp : HasFPowerSeriesAt f p 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine h.mono fun s hs ↦ ?_
    rw [zero_add]
    exact hs.congr_fun fun m ↦ by
      rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  have hf : AnalyticAt ℝ f 0 := ⟨p, hp⟩
  have heq := hp.eq_formalMultilinearSeries hf.hasFPowerSeriesAt
  have hcoeff := congr_arg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q.coeff k) heq
  simp only [p, FormalMultilinearSeries.coeff_ofScalars] at hcoeff
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [eq_div_iff hk_ne] at hcoeff
  linarith

private lemma hasSum_one_sub_one_sub_rpow {α x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun m : ℕ ↦
        (if m = 0 then (0 : ℝ) else -((ascPochhammer ℝ m).eval (-α) / (m ! : ℝ))) * x ^ m)
      (1 - (1 - x) ^ α) := by
  have hc1 : ∀ n : ℕ, (1 : ℝ) + (n : ℝ) ≠ 0 := fun n ↦ by positivity
  have hzero : ordinaryHypergeometric (1 + α) 0 (1 : ℝ) x = 1 := by
    have hs0 := hasSum_ordinaryHypergeometric (1 + α) (0 : ℝ) (1 : ℝ)
      (by simpa [Real.norm_eq_abs] using hx)
    refine hs0.tsum_eq.symm.trans ?_
    rw [tsum_eq_single 0]
    · simp [ordinaryHypergeometricCoefficient]
    · intro m hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have hp0 : (ascPochhammer ℝ (j + 1)).eval (0 : ℝ) = 0 := by
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
      simp [ordinaryHypergeometricCoefficient, hp0]
  have heuler := Real.ordinaryHypergeometric_euler_transform (-α) 1 hc1 hx
  rw [show (1 : ℝ) - (-α) - 1 = α by ring, show (1 : ℝ) - (-α) = 1 + α by ring,
    sub_self, hzero, mul_one] at heuler
  have hsum := hasSum_ordinaryHypergeometric (-α) (1 : ℝ) (1 : ℝ)
    (by simpa [Real.norm_eq_abs] using hx)
  rw [heuler] at hsum
  have hcoeff_eq : ∀ m : ℕ,
      ordinaryHypergeometricCoefficient (-α) (1 : ℝ) (1 : ℝ) m =
        (ascPochhammer ℝ m).eval (-α) / (m ! : ℝ) := fun m ↦ by
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp [hm_ne]
  simp_rw [hcoeff_eq] at hsum
  have h1 : HasSum (fun m : ℕ ↦ if m = 0 then (1 : ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  refine (h1.sub hsum).congr_fun fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]

private noncomputable def sntsPowerCoeff (σ α ν : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then
    if k = 0 then 0
    else
      ((1 - α) / (α * ν)) *
        (-((ascPochhammer ℝ (k / 2)).eval (-α) / ((k / 2)! : ℝ))) *
        (ν * σ ^ 2 / (2 * (1 - α))) ^ (k / 2)
  else 0

private lemma sntsPowerCoeff_zero (σ α ν : ℝ) : sntsPowerCoeff σ α ν 0 = 0 := by
  simp [sntsPowerCoeff]

private lemma sntsPowerCoeff_odd (σ α ν : ℝ) (m : ℕ) :
    sntsPowerCoeff σ α ν (2 * m + 1) = 0 := by
  simp [sntsPowerCoeff]

private lemma sntsPowerCoeff_even (σ α ν : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    sntsPowerCoeff σ α ν (2 * n) =
      ((1 - α) / (α * ν)) *
        (-((ascPochhammer ℝ n).eval (-α) / (n ! : ℝ))) *
        (ν * σ ^ 2 / (2 * (1 - α))) ^ n := by
  have hmod : (2 * n) % 2 = 0 := by omega
  have hne : 2 * n ≠ 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [sntsPowerCoeff, hmod, hne, hdiv]

private lemma neg_ascPochhammer_neg_alpha_eq {α : ℝ} (hα1 : α < 1) (m : ℕ) :
    -((ascPochhammer ℝ (m + 1)).eval (-α)) =
      α * Real.Gamma (((m + 1 : ℕ) : ℝ) - α) / Real.Gamma (1 - α) := by
  have hp1 : (ascPochhammer ℝ (m + 1)).eval (-α) = (-α) * (ascPochhammer ℝ m).eval (1 - α) := by
    have hmap : (Polynomial.X + 1 : Polynomial ℝ) =
        (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℝ) := by simp
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hmap,
      ascPochhammer_eval_comp]
    simp [sub_eq_neg_add]
  have hgam := Real.Gamma_add_nat_div_Gamma_eq (n := m) (1 - α) fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hp1, ← hgam, show (1 - α) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) - α by push_cast; ring]
  ring

private lemma sntsPowerCoeff_mul_pow_nonneg (σ : ℝ) {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (s : ℝ) (k : ℕ) :
    0 ≤ sntsPowerCoeff σ α ν k * s ^ k := by
  by_cases hk2 : k % 2 = 0
  · by_cases hk0 : k = 0
    · subst hk0; simp [sntsPowerCoeff_zero]
    · have hm : 1 ≤ k / 2 := by omega
      obtain ⟨j, hj⟩ : ∃ j : ℕ, k / 2 = j + 1 := Nat.exists_eq_add_of_le' hm
      have hk_eq : k = 2 * (j + 1) := by omega
      have hj1 : 1 ≤ j + 1 := by omega
      rw [hk_eq, sntsPowerCoeff_even σ α ν hj1, ← neg_div,
        neg_ascPochhammer_neg_alpha_eq hα1 j, pow_mul s 2 (j + 1)]
      have h1α : 0 < 1 - α := by linarith
      have hΓ1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
      have hΓ2 : 0 < Real.Gamma (((j + 1 : ℕ) : ℝ) - α) :=
        Real.Gamma_pos_of_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
      positivity
  · simp [sntsPowerCoeff, hk2]

private lemma hasSum_sntsPowerCoeff {σ α ν s : ℝ} (hα1 : α < 1) (hν : 0 < ν)
    (hs : σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    HasSum (fun k : ℕ ↦ sntsPowerCoeff σ α ν k * s ^ k)
      (((1 - α) / (α * ν)) * (1 - (1 - ν * (σ ^ 2 * s ^ 2 / 2) / (1 - α)) ^ α)) := by
  have h1α : 0 < 1 - α := by linarith
  let q : ℝ := ν * σ ^ 2 / (2 * (1 - α))
  have hqs_eq : q * s ^ 2 = ν * (σ ^ 2 * s ^ 2 / 2) / (1 - α) := by
    dsimp only [q]; field_simp [h1α.ne']
  have hqs_nn : 0 ≤ q * s ^ 2 := by dsimp only [q]; positivity
  have hqs_lt : |q * s ^ 2| < 1 := by
    rw [abs_of_nonneg hqs_nn, hqs_eq, div_lt_one h1α]
    exact (lt_div_iff₀' hν).mp hs
  have hbase := (hasSum_one_sub_one_sub_rpow (α := α) hqs_lt).mul_left ((1 - α) / (α * ν))
  rw [hqs_eq] at hbase
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b hab ↦ by
    dsimp only at hab; omega
  rw [← hinj.hasSum_iff]
  · refine hbase.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [sntsPowerCoeff_zero]
    · rw [sntsPowerCoeff_even σ α ν (Nat.one_le_iff_ne_zero.mpr hm)]
      simp only [hm, ↓reduceIte]
      rw [← hqs_eq, mul_pow, ← pow_mul]
      dsimp only [q]; ring
  · intro k hk
    have hmod : k % 2 ≠ 0 := fun h0 ↦ hk ⟨k / 2, by dsimp only; omega⟩
    simp [sntsPowerCoeff, hmod]

private lemma eventually_hasSum_cgf_ntsProcess_sym {σ α ν t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (ht : 0 ≤ t) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      HasSum (fun k : ℕ ↦ (t * sntsPowerCoeff σ α ν k) * s ^ k)
        (cgf (ntsProcess 0 σ α ν t) (ntsLaw α ν) s) := by
  have hpos : (0 : ℝ) < (1 - α) / ν := div_pos (by linarith) hν
  have hopen : IsOpen {s : ℝ | σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν} :=
    isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : ℝ) ∈ {s : ℝ | σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν} := by
    change σ ^ 2 * 0 ^ 2 / 2 < (1 - α) / ν
    linarith
  filter_upwards [hopen.mem_nhds h0] with s hs
  have hs' : 0 * s + σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν := by rw [zero_mul, zero_add]; exact hs
  rw [cgf_ntsProcess hα0 hα1 hν ht hs', zero_mul, zero_add, mul_assoc]
  exact ((hasSum_sntsPowerCoeff hα1 hν hs).mul_left t).congr_fun fun k ↦ by ring

/-- **Odd cumulants of a symmetric NTS process vanish** (`Sabino_NCTS.tex`, line 738):
for $0 < \alpha < 1$, $\nu > 0$, $t \ge 0$, and every $m \in \mathbb{N}$,
$\kappa_{2m + 1}(Y(t)) = 0$. -/
theorem cumulant_ntsProcess_sym_odd (σ : ℝ) {α ν t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (ht : 0 ≤ t) (m : ℕ) :
    cumulant (ntsProcess 0 σ α ν t) (2 * m + 1) (ntsLaw α ν) = 0 := by
  rw [cumulant_def,
    iteratedDeriv_zero_of_eventually_hasSum (eventually_hasSum_cgf_ntsProcess_sym hα0 hα1 hν ht),
    sntsPowerCoeff_odd, mul_zero, mul_zero]

/-- The first cumulant (mean) of a symmetric NTS process vanishes for $t \ge 0$. -/
theorem cumulant_ntsProcess_sym_one (σ : ℝ) {α ν t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (ht : 0 ≤ t) :
    cumulant (ntsProcess 0 σ α ν t) 1 (ntsLaw α ν) = 0 :=
  cumulant_ntsProcess_sym_odd σ hα0 hα1 hν ht 0

private lemma factorial_mul_sntsPowerCoeff_even (σ : ℝ) {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n)! : ℝ) * sntsPowerCoeff σ α ν (2 * n) =
      ((2 : ℝ) ^ n / (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
        ((1 - α) / ν) ^ (1 - (n : ℝ)) * σ ^ (2 * n) *
        Real.Gamma (((2 * n : ℝ) + 1) / 2) * Real.Gamma ((n : ℝ) - α) := by
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < (1 - α) / ν := div_pos h1α hν
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_add_of_le' hn
  have hpoch := neg_ascPochhammer_neg_alpha_eq hα1 m
  have hhalf := Real.Gamma_nat_add_half_eq_factorial (m + 1)
  have hhalf_arg : (((m + 1 : ℕ) : ℝ) + 1 / 2) = ((((2 * (m + 1) : ℕ) : ℝ) + 1) / 2) := by
    push_cast; ring
  rw [hhalf_arg] at hhalf
  have hfac_ratio : ((2 * (m + 1))! : ℝ) / ((m + 1)! : ℝ) =
      (4 : ℝ) ^ (m + 1) * Real.Gamma ((((2 * (m + 1) : ℕ) : ℝ) + 1) / 2) / Real.sqrt Real.pi := by
    have hsqπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hfac_ne : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
    rw [hhalf]
    field_simp [hsqπ.ne', hfac_ne]
  have hm1_le : 1 ≤ m + 1 := by omega
  rw [sntsPowerCoeff_even σ α ν hm1_le]
  have hβ_pow : ((1 - α) / ν) * (ν / (1 - α)) ^ (m + 1) =
      ((1 - α) / ν) ^ (1 - ((m + 1 : ℕ) : ℝ)) := by
    have hinv : ν / (1 - α) = ((1 - α) / ν)⁻¹ := (inv_div _ _).symm
    rw [hinv, inv_pow, ← Real.rpow_natCast ((1 - α) / ν) (m + 1), ← Real.rpow_neg hβ.le,
      show (1 : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 + -((m + 1 : ℕ) : ℝ) by ring,
      Real.rpow_add hβ, Real.rpow_one]
  have h24 : (4 : ℝ) ^ (m + 1) / (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) := by
    rw [← div_pow, show (4 : ℝ) / 2 = 2 by norm_num]
  have hpow_split : (ν * σ ^ 2 / (2 * (1 - α))) ^ (m + 1) =
      (σ ^ (2 * (m + 1)) / (2 : ℝ) ^ (m + 1)) * (ν / (1 - α)) ^ (m + 1) := by
    rw [pow_mul σ 2 (m + 1), ← div_pow, ← mul_pow]
    congr 1; field_simp [h1α.ne']
  have hm1_fac : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
  calc ((2 * (m + 1))! : ℝ) * (((1 - α) / (α * ν)) *
          (-((ascPochhammer ℝ (m + 1)).eval (-α) / ((m + 1)! : ℝ))) *
          (ν * σ ^ 2 / (2 * (1 - α))) ^ (m + 1))
    _ = (((2 * (m + 1))! : ℝ) / ((m + 1)! : ℝ)) * (((1 - α) / (α * ν)) *
          (-((ascPochhammer ℝ (m + 1)).eval (-α))) *
          (ν * σ ^ 2 / (2 * (1 - α))) ^ (m + 1)) := by
        field_simp [hm1_fac]
    _ = ((4 : ℝ) ^ (m + 1) * Real.Gamma ((((2 * (m + 1) : ℕ) : ℝ) + 1) / 2) / Real.sqrt Real.pi) *
          (((1 - α) / (α * ν)) * (α * Real.Gamma (((m + 1 : ℕ) : ℝ) - α) / Real.Gamma (1 - α)) *
            ((σ ^ (2 * (m + 1)) / (2 : ℝ) ^ (m + 1)) * (ν / (1 - α)) ^ (m + 1))) := by
        rw [hfac_ratio, hpoch, hpow_split]
    _ = (((4 : ℝ) ^ (m + 1) / (2 : ℝ) ^ (m + 1)) / (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
          (((1 - α) / ν) * (ν / (1 - α)) ^ (m + 1)) * σ ^ (2 * (m + 1)) *
          Real.Gamma ((((2 * (m + 1) : ℕ) : ℝ) + 1) / 2) *
          Real.Gamma (((m + 1 : ℕ) : ℝ) - α) := by
        field_simp [hα0.ne', hν.ne', hΓ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    _ = ((2 : ℝ) ^ (m + 1) / (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
          ((1 - α) / ν) ^ (1 - ((m + 1 : ℕ) : ℝ)) * σ ^ (2 * (m + 1)) *
          Real.Gamma (((2 * ((m + 1 : ℕ) : ℝ) + 1) / 2)) *
          Real.Gamma (((m + 1 : ℕ) : ℝ) - α) := by
        rw [h24, hβ_pow]; push_cast; ring_nf

private lemma besselConst_mul_rate_rpow_eq {α ν σ : ℝ} (hα1 : α < 1) (hν : 0 < ν)
    (hσ : 0 < σ) (n : ℕ) :
    sntsBesselConst α ν σ * (2 : ℝ) ^ ((2 * n : ℝ) - α - 1 / 2) *
        (sntsBesselRate α ν σ) ^ (-(2 * n : ℝ) + α - 1 / 2) =
      ((2 : ℝ) ^ (2 * n) * ((1 - α) / ν) / (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
        (sntsBesselRate α ν σ) ^ (-(2 * n : ℝ)) := by
  let β : ℝ := (1 - α) / ν
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < β := div_pos h1α hν
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let A : ℝ := sntsBesselRate α ν σ
  have hA : 0 < A := sntsBesselRate_pos hα1 hν hσ
  have hA_split : A ^ (-(2 * n : ℝ) + α - 1 / 2) = A ^ (-(2 * n : ℝ)) * A ^ (α - 1 / 2) := by
    rw [← Real.rpow_add hA]; congr 1; ring
  have hA_val : A ^ (α - 1 / 2) =
      (2 : ℝ) ^ (α / 2 - 1 / 4) * β ^ (α / 2 - 1 / 4) * σ ^ (1 / 2 - α) := by
    dsimp only [A]
    rw [sntsBesselRate_def, div_eq_mul_inv,
      Real.mul_rpow (Real.sqrt_nonneg _) (inv_nonneg.mpr hσ.le),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 2 * β),
      Real.mul_rpow zero_le_two hβ.le, Real.inv_rpow hσ.le, ← Real.rpow_neg hσ.le]
    have he1 : (1 / 2 : ℝ) * (α - 1 / 2) = α / 2 - 1 / 4 := by ring
    have he2 : -(α - 1 / 2) = 1 / 2 - α := by ring
    rw [he1, he2]
  have hsqrt2π : Real.sqrt (2 * Real.pi) = (2 : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow]
  have hσ_one : σ ^ (α - 1 / 2) * σ ^ (1 / 2 - α) = 1 := by
    rw [← Real.rpow_add hσ, show (α - 1 / 2) + (1 / 2 - α) = 0 by ring, Real.rpow_zero]
  have hβ_one : β ^ (5 / 4 - α / 2) * β ^ (α / 2 - 1 / 4) = β := by
    rw [← Real.rpow_add hβ, show (5 / 4 - α / 2) + (α / 2 - 1 / 4) = 1 by ring, Real.rpow_one]
  have h2_eq : (2 : ℝ) ^ (α / 2 + 5 / 4) / (2 : ℝ) ^ (1 / 2 : ℝ) *
      (2 : ℝ) ^ ((2 * n : ℝ) - α - 1 / 2) * (2 : ℝ) ^ (α / 2 - 1 / 4) = (2 : ℝ) ^ (2 * n) := by
    rw [← Real.rpow_sub two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      ← Real.rpow_natCast (2 : ℝ) (2 * n), Nat.cast_mul, Nat.cast_ofNat]
    congr 1; ring
  rw [hA_split, hA_val, sntsBesselConst_def, hsqrt2π]
  dsimp only [β, A] at hβ_one ⊢
  calc ((2 : ℝ) ^ (α / 2 + 5 / 4) / ((2 : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi *
          Real.Gamma (1 - α))) * σ ^ (α - 1 / 2) * β ^ (5 / 4 - α / 2) *
          (2 : ℝ) ^ ((2 * n : ℝ) - α - 1 / 2) *
          (sntsBesselRate α ν σ ^ (-(2 * n : ℝ)) *
            ((2 : ℝ) ^ (α / 2 - 1 / 4) * β ^ (α / 2 - 1 / 4) * σ ^ (1 / 2 - α)))
    _ = (((2 : ℝ) ^ (α / 2 + 5 / 4) / (2 : ℝ) ^ (1 / 2 : ℝ) *
            (2 : ℝ) ^ ((2 * n : ℝ) - α - 1 / 2) * (2 : ℝ) ^ (α / 2 - 1 / 4)) *
          (β ^ (5 / 4 - α / 2) * β ^ (α / 2 - 1 / 4)) *
          (σ ^ (α - 1 / 2) * σ ^ (1 / 2 - α)) /
          (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
          sntsBesselRate α ν σ ^ (-(2 * n : ℝ)) := by
        field_simp [hΓ.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
          (Real.rpow_pos_of_pos two_pos (1 / 2 : ℝ)).ne']
    _ = ((2 : ℝ) ^ (2 * n) * β / (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
          sntsBesselRate α ν σ ^ (-(2 * n : ℝ)) := by
        rw [h2_eq, hβ_one, hσ_one, mul_one]

private lemma simplified_rate_eq_poly {α ν σ : ℝ} (hα1 : α < 1) (hν : 0 < ν) (hσ : 0 < σ)
    (n : ℕ) :
    ((2 : ℝ) ^ (2 * n) * ((1 - α) / ν) / (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
        (sntsBesselRate α ν σ) ^ (-(2 * n : ℝ)) =
      ((2 : ℝ) ^ n / (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
        ((1 - α) / ν) ^ (1 - (n : ℝ)) * σ ^ (2 * n) := by
  let β : ℝ := (1 - α) / ν
  have hβ : 0 < β := div_pos (by linarith) hν
  have hA : 0 < sntsBesselRate α ν σ := sntsBesselRate_pos hα1 hν hσ
  have hA_sq : (sntsBesselRate α ν σ) ^ 2 = 2 * β / σ ^ 2 := by
    rw [sntsBesselRate_def, div_pow, Real.sq_sqrt (by positivity)]
  have hA_pow : (sntsBesselRate α ν σ) ^ (-(2 * n : ℝ)) =
      (2 : ℝ) ^ (-(n : ℝ)) * β ^ (-(n : ℝ)) * σ ^ (2 * n) := by
    have h1 : (sntsBesselRate α ν σ) ^ (-(2 * n : ℝ)) =
        (((sntsBesselRate α ν σ) ^ 2) ^ n)⁻¹ := by
      rw [← pow_mul, ← Real.rpow_natCast _ (2 * n), Nat.cast_mul, Nat.cast_ofNat,
        Real.rpow_neg hA.le]
    rw [h1, hA_sq, div_pow, mul_pow, inv_div, div_eq_mul_inv, mul_inv,
      ← pow_mul σ 2 n, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_natCast β n, ← Real.rpow_neg hβ.le]
    ring
  have h2_comb : (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (-(n : ℝ)) = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * n), ← Real.rpow_add two_pos, Nat.cast_mul,
      Nat.cast_ofNat, show (2 : ℝ) * (n : ℝ) + -(n : ℝ) = (n : ℝ) by ring, Real.rpow_natCast]
  have hβ_comb : β * β ^ (-(n : ℝ)) = β ^ (1 - (n : ℝ)) := by
    rw [show (1 : ℝ) - (n : ℝ) = 1 + -(n : ℝ) by ring, Real.rpow_add hβ, Real.rpow_one]
  rw [hA_pow]
  dsimp only [β] at hβ_comb ⊢
  calc ((2 : ℝ) ^ (2 * n) * β / (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
          ((2 : ℝ) ^ (-(n : ℝ)) * β ^ (-(n : ℝ)) * σ ^ (2 * n))
    _ = (((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (-(n : ℝ))) /
          (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
          (β * β ^ (-(n : ℝ))) * σ ^ (2 * n) := by ring
    _ = ((2 : ℝ) ^ n / (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
          β ^ (1 - (n : ℝ)) * σ ^ (2 * n) := by rw [h2_comb, hβ_comb]

/-- **Closed-form even cumulants of a symmetric NTS process** (`\label{eq:cts:cumulants}`,
repaired exponent $-2n + \alpha - 1/2$ on $A(\alpha, \nu, \sigma)$): for $0 < \alpha < 1$,
$\nu > 0$, $\sigma > 0$, and $n \ge 1$,
$c_{L_Y, 2n} = C(\alpha, \nu, \sigma)\,2^{2n - \alpha - 1/2}\,
A(\alpha, \nu, \sigma)^{-2n + \alpha - 1/2}\,\Gamma\left(\frac{2n + 1}{2}\right)\,
\Gamma(n - \alpha)$. -/
theorem cumulant_ntsProcess_sym_even {α ν σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    cumulant (ntsProcess 0 σ α ν 1) (2 * n) (ntsLaw α ν) =
      sntsBesselConst α ν σ * (2 : ℝ) ^ ((2 * n : ℝ) - α - 1 / 2) *
        (sntsBesselRate α ν σ) ^ (-(2 * n : ℝ) + α - 1 / 2) *
        Real.Gamma (((2 * n : ℝ) + 1) / 2) * Real.Gamma ((n : ℝ) - α) := by
  rw [cumulant_def,
    iteratedDeriv_zero_of_eventually_hasSum
      (eventually_hasSum_cgf_ntsProcess_sym hα0 hα1 hν zero_le_one),
    one_mul, factorial_mul_sntsPowerCoeff_even σ hα0 hα1 hν hn,
    besselConst_mul_rate_rpow_eq hα1 hν hσ n,
    simplified_rate_eq_poly hα1 hν hσ n]

/-- **Lévy-density integral representation of symmetric NTS even cumulants**
(`\label{eq:cts:cumulants}`, lines 740–741): for $0 < \alpha < 1$, $\nu > 0$, $\sigma > 0$,
and $n \ge 1$, $c_{L_Y, 2n} = \int_{-\infty}^{+\infty} x^{2n} \ell_{L_Y}(x)\,dx$. -/
theorem cumulant_ntsProcess_sym_even_eq_integral {α ν σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    cumulant (ntsProcess 0 σ α ν 1) (2 * n) (ntsLaw α ν) =
      ∫ x : ℝ, x ^ (2 * n) * sntsLevyDensity α ν σ x := by
  rw [cumulant_ntsProcess_sym_even hα0 hα1 hν hσ hn,
    integral_pow_mul_sntsLevyDensity hα0 hα1 hν hσ hn]

/-- **Simplified closed-form even cumulants of symmetric NTS**: all fractional powers of $2$,
$\beta = (1 - \alpha)/\nu$, and $\sigma$ in `sntsBesselConst` cancel to give
$c_{L_Y, 2n} = \frac{2^{2n} \beta}{\sqrt{\pi}\,\Gamma(1 - \alpha)} A(\alpha, \nu, \sigma)^{-2n}
\Gamma(n + 1/2)\,\Gamma(n - \alpha)$. -/
theorem cumulant_ntsProcess_sym_even_simplified {α ν σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    cumulant (ntsProcess 0 σ α ν 1) (2 * n) (ntsLaw α ν) =
      ((2 : ℝ) ^ (2 * n) * ((1 - α) / ν) / (Real.sqrt Real.pi * Real.Gamma (1 - α))) *
        (sntsBesselRate α ν σ) ^ (-(2 * n : ℝ)) *
        Real.Gamma ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) - α) := by
  rw [cumulant_ntsProcess_sym_even hα0 hα1 hν hσ hn,
    besselConst_mul_rate_rpow_eq hα1 hν hσ n,
    show (((2 * n : ℝ) + 1) / 2) = (n : ℝ) + 1 / 2 by ring]

/-- **Discrepancy witness (`Sabino_NCTS.tex`, line 742)**: whenever $0 < \alpha < 1$, $\nu > 0$,
$\sigma > 0$, $n \ge 1$, and $A(\alpha, \nu, \sigma) \ne 1$, the printed formula in line 742 with
exponent $-2n - \alpha - 1/2$ on $A(\alpha, \nu, \sigma)$ differs strictly from the true even
cumulant $c_{L_Y, 2n}$. -/
theorem cumulant_ntsProcess_sym_even_ne_paper_exponent {α ν σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) (hA_ne : sntsBesselRate α ν σ ≠ 1) :
    cumulant (ntsProcess 0 σ α ν 1) (2 * n) (ntsLaw α ν) ≠
      sntsBesselConst α ν σ * (2 : ℝ) ^ ((2 * n : ℝ) - α - 1 / 2) *
        (sntsBesselRate α ν σ) ^ (-(2 * n : ℝ) - α - 1 / 2) *
        Real.Gamma (((2 * n : ℝ) + 1) / 2) * Real.Gamma ((n : ℝ) - α) := by
  rw [cumulant_ntsProcess_sym_even hα0 hα1 hν hσ hn]
  intro heq
  have hC : 0 < sntsBesselConst α ν σ := sntsBesselConst_pos hα1 hν hσ
  have h2 : 0 < (2 : ℝ) ^ ((2 * n : ℝ) - α - 1 / 2) := Real.rpow_pos_of_pos two_pos _
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hΓ1 : 0 < Real.Gamma (((2 * n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Real.Gamma ((n : ℝ) - α) := Real.Gamma_pos_of_pos (by linarith)
  have hA : 0 < sntsBesselRate α ν σ := sntsBesselRate_pos hα1 hν hσ
  have hpow_eq : (sntsBesselRate α ν σ) ^ (-(2 * n : ℝ) + α - 1 / 2) =
      (sntsBesselRate α ν σ) ^ (-(2 * n : ℝ) - α - 1 / 2) := by
    have hprod_pos : 0 < sntsBesselConst α ν σ * (2 : ℝ) ^ ((2 * n : ℝ) - α - 1 / 2) *
        Real.Gamma (((2 * n : ℝ) + 1) / 2) * Real.Gamma ((n : ℝ) - α) := by positivity
    exact mul_left_cancel₀ hprod_pos.ne' (by linear_combination heq)
  have hdiv_one : (sntsBesselRate α ν σ) ^ (2 * α) = 1 := by
    have hsub := Real.rpow_sub hA (-(2 * n : ℝ) + α - 1 / 2) (-(2 * n : ℝ) - α - 1 / 2)
    rw [show (-(2 * n : ℝ) + α - 1 / 2) - (-(2 * n : ℝ) - α - 1 / 2) = 2 * α by ring,
      hpow_eq, div_self (Real.rpow_pos_of_pos hA _).ne'] at hsub
    exact hsub
  rcases lt_or_gt_of_ne hA_ne with hlt | hgt
  · exact absurd hdiv_one (Real.rpow_lt_one hA.le hlt (by positivity)).ne
  · exact absurd hdiv_one (Real.one_lt_rpow hgt (by positivity)).ne'

/-- **Concrete benchmark witness (`Sabino_NCTS.tex`, Section 3.2 line 773)**: on Sabino's
benchmark parameter set $\alpha = 1/2$, $\nu = 5/2$, $\sigma = 3/10$, every even cumulant
($n \ge 1$) differs strictly from line 742's misprinted exponent formula. -/
theorem cumulant_ntsProcess_sym_even_ne_paper_exponent_benchmark {n : ℕ} (hn : 1 ≤ n) :
    cumulant (ntsProcess 0 (3 / 10) (1 / 2) (5 / 2) 1) (2 * n) (ntsLaw (1 / 2) (5 / 2)) ≠
      sntsBesselConst (1 / 2) (5 / 2) (3 / 10) *
        (2 : ℝ) ^ ((2 * n : ℝ) - (1 / 2 : ℝ) - 1 / 2) *
        (sntsBesselRate (1 / 2) (5 / 2) (3 / 10)) ^ (-(2 * n : ℝ) - (1 / 2 : ℝ) - 1 / 2) *
        Real.Gamma (((2 * n : ℝ) + 1) / 2) * Real.Gamma ((n : ℝ) - 1 / 2) := by
  refine cumulant_ntsProcess_sym_even_ne_paper_exponent
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn ?_
  rw [sntsBesselRate_def]
  intro hA1
  have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) hA1
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **Second cumulant (variance) of a unit-time symmetric NTS process**:
$c_{L_Y, 2} = \sigma^2$ for all $\sigma \in \mathbb{R}$, $0 < \alpha < 1$, $\nu > 0$. -/
theorem cumulant_ntsProcess_sym_two (σ : ℝ) {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) :
    cumulant (ntsProcess 0 σ α ν 1) 2 (ntsLaw α ν) = σ ^ 2 := by
  have h2 : (2 : ℕ) = 2 * 1 := rfl
  rw [h2, cumulant_def,
    iteratedDeriv_zero_of_eventually_hasSum
      (eventually_hasSum_cgf_ntsProcess_sym hα0 hα1 hν zero_le_one),
    one_mul, factorial_mul_sntsPowerCoeff_even σ hα0 hα1 hν le_rfl]
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h32 : (((2 * (1 : ℕ) : ℝ) + 1) / 2) = ((1 : ℕ) : ℝ) + 1 / 2 := by norm_num
  have h1α : ((1 : ℕ) : ℝ) - α = 1 - α := by norm_num
  have hexp0 : (1 : ℝ) - ((1 : ℕ) : ℝ) = 0 := by norm_num
  rw [h32, h1α, hexp0, Real.rpow_zero, Real.Gamma_nat_add_half_eq_factorial 1]
  have hsqπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  norm_num
  field_simp [hΓ.ne', hsqπ]
  ring

/-- **Fourth cumulant of a unit-time symmetric NTS process**:
$c_{L_Y, 4} = 3 \nu \sigma^4$ for all $\sigma \in \mathbb{R}$, $0 < \alpha < 1$, $\nu > 0$. -/
theorem cumulant_ntsProcess_sym_four (σ : ℝ) {α ν : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) :
    cumulant (ntsProcess 0 σ α ν 1) 4 (ntsLaw α ν) = 3 * ν * σ ^ 4 := by
  have h4 : (4 : ℕ) = 2 * 2 := rfl
  rw [h4, cumulant_def,
    iteratedDeriv_zero_of_eventually_hasSum
      (eventually_hasSum_cgf_ntsProcess_sym hα0 hα1 hν zero_le_one),
    one_mul, factorial_mul_sntsPowerCoeff_even σ hα0 hα1 hν (by decide : 1 ≤ 2)]
  have h1α : 0 < 1 - α := by linarith
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have h52 : (((2 * (2 : ℕ) : ℝ) + 1) / 2) = ((2 : ℕ) : ℝ) + 1 / 2 := by norm_num
  have h2α : ((2 : ℕ) : ℝ) - α = (1 - α) + 1 := by push_cast; ring
  have hexp1 : (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 := by norm_num
  rw [h52, h2α, Real.Gamma_add_one h1α.ne', hexp1, Real.rpow_neg_one, inv_div,
    Real.Gamma_nat_add_half_eq_factorial 2]
  have hsqπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  norm_num
  field_simp [h1α.ne', hΓ.ne', hsqπ]
  ring

/-- **Normal Inverse Gaussian ($\alpha = 1/2$) even cumulant specialization** (`Sabino_NCTS.tex`,
line 749; Cont & Tankov Table 4.5): for $\nu > 0$, $\sigma \in \mathbb{R}$, and $n \ge 1$,
$c_{\mathrm{NIG}, 2n} = \frac{(2n)!\,(2(n - 1))!}{n!\,(n - 1)!\,2^{2n - 1}}\,\nu^{n - 1}\,
\sigma^{2n}$. -/
theorem cumulant_ntsProcess_sym_even_half (σ : ℝ) {ν : ℝ} (hν : 0 < ν) {n : ℕ} (hn : 1 ≤ n) :
    cumulant (ntsProcess 0 σ (1 / 2) ν 1) (2 * n) (ntsLaw (1 / 2) ν) =
      (((2 * n)! * (2 * (n - 1))! : ℝ) /
        ((n ! : ℝ) * ((n - 1)! : ℝ) * (2 : ℝ) ^ (2 * n - 1))) *
        ν ^ (n - 1) * σ ^ (2 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_add_of_le' hn
  have hm1_le : 1 ≤ m + 1 := by omega
  rw [cumulant_def,
    iteratedDeriv_zero_of_eventually_hasSum
      (eventually_hasSum_cgf_ntsProcess_sym (by norm_num) (by norm_num) hν zero_le_one),
    one_mul, factorial_mul_sntsPowerCoeff_even σ (by norm_num) (by norm_num) hν hm1_le]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hg1 : ((2 * ((m + 1 : ℕ) : ℝ) + 1) / 2) = ((m + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
  have hg2 : ((m + 1 : ℕ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
  have hβ_pow : ((1 / 2 : ℝ) / ν) ^ (1 - ((m + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ m * ν ^ m := by
    have h1 : (1 : ℝ) - ((m + 1 : ℕ) : ℝ) = -(m : ℝ) := by push_cast; ring
    have h2 : (1 / 2 : ℝ) / ν = (2 * ν)⁻¹ := by ring
    rw [h1, h2, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.rpow_natCast, mul_pow]
  rw [h12, Real.Gamma_one_half_eq, hg1, hg2, hβ_pow,
    Real.Gamma_nat_add_half_eq_factorial (m + 1),
    Real.Gamma_nat_add_half_eq_factorial m]
  simp only [Nat.add_sub_cancel]
  have hsqπ_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hpow4_m1 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
    rw [← mul_pow]; norm_num
  have hpow4_m : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  have hpow2_2m1 : (2 : ℝ) ^ (2 * (m + 1) - 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m := by
    rw [← pow_add]; congr 1; omega
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hm1_fac : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
  have hm_fac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [hsqπ_sq, hpow4_m1, hpow4_m, hpow2_2m1]
  field_simp [hπ, hsqπ, hm1_fac, hm_fac]
  ring_nf
  rw [Real.sq_sqrt Real.pi_pos.le]

end SNTSCumulants

/-! ### 3. OU-SNTS Cumulants -/

section OUSNTSCumulants

private lemma integral_exp_neg_nat_mul {b t : ℝ} (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    ∫ r in (0 : ℝ)..t, Real.exp (-((k : ℝ) * b) * r) =
      (1 - Real.exp (-(k : ℝ) * b * t)) / ((k : ℝ) * b) := by
  have hkb : (k : ℝ) * b ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hb.ne'
  have hd : ∀ r ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ -(Real.exp (-((k : ℝ) * b) * u) / ((k : ℝ) * b)))
        (Real.exp (-((k : ℝ) * b) * r)) r := by
    intro r _
    have h1 : HasDerivAt (fun u : ℝ ↦ -((k : ℝ) * b) * u) (-((k : ℝ) * b)) r := by
      simpa using (hasDerivAt_id r).const_mul (-((k : ℝ) * b))
    convert (h1.exp.div_const ((k : ℝ) * b)).neg using 1
    field_simp [hkb]
  have hcont : Continuous (fun r : ℝ ↦ Real.exp (-((k : ℝ) * b) * r)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]
  ring_nf

private lemma eventually_hasSum_cgf_ouSNTSIntegral {b σ α ν t : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      HasSum
        (fun k : ℕ ↦
          (if k = 0 then (0 : ℝ)
            else sntsPowerCoeff σ α ν k *
              ((1 - Real.exp (-(k : ℝ) * b * t)) / ((k : ℝ) * b))) * s ^ k)
        (cgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) s) := by
  have h1α : 0 < 1 - α := by linarith
  have hpos : (0 : ℝ) < (1 - α) / ν := div_pos h1α hν
  have hopen : IsOpen {s : ℝ | σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν} :=
    isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : ℝ) ∈ {s : ℝ | σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν} := by
    change σ ^ 2 * 0 ^ 2 / 2 < (1 - α) / ν
    linarith
  filter_upwards [hopen.mem_nhds h0] with s hs
  rw [cgf_ouSNTSIntegral hb hα0 hα1 hν ht hs]
  let F : ℕ → ℝ → ℝ := fun k r ↦
    (sntsPowerCoeff σ α ν k * s ^ k) * Real.exp (-((k : ℝ) * b) * r)
  let B : ℕ → ℝ := fun k ↦ sntsPowerCoeff σ α ν k * s ^ k
  have hB_sum : Summable B := (hasSum_sntsPowerCoeff hα1 hν hs).summable
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (uIoc 0 t)) :=
    fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable
  have hF_bound : ∀ k : ℕ, ∀ᵐ r ∂volume, r ∈ uIoc 0 t → ‖F k r‖ ≤ B k := by
    intro k
    refine ae_of_all _ fun r hr ↦ ?_
    rw [uIoc_of_le ht] at hr
    have hnn := sntsPowerCoeff_mul_pow_nonneg σ hα0 hα1 hν s k
    dsimp only [F, B]
    rw [Real.norm_of_nonneg (mul_nonneg hnn (Real.exp_nonneg _))]
    have hexp1 : Real.exp (-((k : ℝ) * b) * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg k) hb.le)) hr.1.le)
    exact mul_le_of_le_one_right hnn hexp1
  have hF_lim : ∀ᵐ r ∂volume, r ∈ uIoc 0 t →
      HasSum (fun k : ℕ ↦ F k r)
        (((1 - α) / (α * ν)) *
          (1 - (1 - ν * (σ ^ 2 * s ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α)) := by
    refine ae_of_all _ fun r hr ↦ ?_
    rw [uIoc_of_le ht] at hr
    let sr : ℝ := s * Real.exp (-b * r)
    have hexp_sq : (Real.exp (-b * r)) ^ 2 = Real.exp (-(2 * b) * r) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hsr_sq : σ ^ 2 * sr ^ 2 / 2 = σ ^ 2 * s ^ 2 / 2 * Real.exp (-(2 * b) * r) := by
      dsimp only [sr]; rw [mul_pow, hexp_sq]; ring
    have hsr_lt : σ ^ 2 * sr ^ 2 / 2 < (1 - α) / ν := by
      rw [hsr_sq]
      have hexp1 : Real.exp (-(2 * b) * r) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by positivity)) hr.1.le)
      exact (mul_le_of_le_one_right (by positivity) hexp1).trans_lt hs
    rw [← hsr_sq]
    refine (hasSum_sntsPowerCoeff hα1 hν hsr_lt).congr_fun fun k ↦ ?_
    dsimp only [F, sr]
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hint_sum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ B k) hF_meas hF_bound (ae_of_all _ fun _ _ ↦ hB_sum)
    intervalIntegrable_const hF_lim
  refine hint_sum.congr_fun fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [F, sntsPowerCoeff_zero]
  · dsimp only [F]
    rw [intervalIntegral.integral_const_mul,
      integral_exp_neg_nat_mul hb (Nat.one_le_iff_ne_zero.mpr hk)]
    simp only [hk, ↓reduceIte]
    ring

/-- **Cumulants of `ouSNTSIntegral` (`Sabino_NCTS.tex`)**: for
$b > 0$, $0 < \alpha < 1$, $\nu > 0$, $t \ge 0$, $\sigma \in \mathbb{R}$, and every $k \ge 1$,
$\kappa_k(Z_Y(t)) = \frac{c_{L_Y, k}}{k b}\left(1 - e^{-k b t}\right)$. -/
theorem cumulant_ouSNTSIntegral_eq {b : ℝ} (hb : 0 < b) (σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    cumulant (ouSNTSIntegral b σ α ν t) k (ntsLaw α ν) =
      (cumulant (ntsProcess 0 σ α ν 1) k (ntsLaw α ν) / ((k : ℝ) * b)) *
        (1 - Real.exp (-(k : ℝ) * b * t)) := by
  have hk0 : k ≠ 0 := by omega
  rw [cumulant_def,
    iteratedDeriv_zero_of_eventually_hasSum
      (eventually_hasSum_cgf_ouSNTSIntegral hb hα0 hα1 hν ht),
    cumulant_def,
    iteratedDeriv_zero_of_eventually_hasSum
      (eventually_hasSum_cgf_ntsProcess_sym hα0 hα1 hν zero_le_one)]
  simp only [hk0, ↓reduceIte, one_mul]
  ring

/-- **First cumulant of `ouSNTSProcess` (`\label{eq:cumulants:ou1}`, line 733)**: for $b > 0$,
$0 < \alpha < 1$, $\nu > 0$, $t \ge 0$, and $n_0 \in \mathbb{R}$,
$c_{N, 1}(n_0, t) = n_0 e^{-b t} + \frac{c_{L_Y, 1}}{b}(1 - e^{-b t})$. -/
theorem cumulant_ouSNTSProcess_one {b : ℝ} (hb : 0 < b) (σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) (n₀ : ℝ) :
    cumulant (ouSNTSProcess b σ α ν (fun _ ↦ n₀) t) 1 (ntsLaw α ν) =
      n₀ * Real.exp (-b * t) +
        (cumulant (ntsProcess 0 σ α ν 1) 1 (ntsLaw α ν) / b) * (1 - Real.exp (-b * t)) := by
  have hfn : ouSNTSProcess b σ α ν (fun _ ↦ n₀) t =
      fun ω ↦ ouSNTSIntegral b σ α ν t ω + n₀ * Real.exp (-b * t) := by
    ext ω
    rw [ouSNTSProcess_def, ouProcess_def, ouSNTSIntegral_def, add_comm]
  have hint0 := zero_mem_interior_integrableExpSet_ouSNTSIntegral (σ := σ) hb hα0 hα1 hν ht
  rw [hfn, cumulant_add_const_one hint0 (n₀ * Real.exp (-b * t)),
    cumulant_ouSNTSIntegral_eq hb σ hα0 hα1 hν ht le_rfl]
  simp only [Nat.cast_one, one_mul, neg_one_mul]
  ring

/-- **Simplified first cumulant (mean) of `ouSNTSProcess`**: since $c_{L_Y, 1} = 0$,
$c_{N, 1}(n_0, t) = n_0 e^{-b t}$. -/
theorem cumulant_ouSNTSProcess_one_eq {b : ℝ} (hb : 0 < b) (σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) (n₀ : ℝ) :
    cumulant (ouSNTSProcess b σ α ν (fun _ ↦ n₀) t) 1 (ntsLaw α ν) =
      n₀ * Real.exp (-b * t) := by
  rw [cumulant_ouSNTSProcess_one hb σ hα0 hα1 hν ht n₀,
    cumulant_ntsProcess_sym_one σ hα0 hα1 hν zero_le_one]
  ring

/-- **Higher cumulants ($k \ge 2$) of `ouSNTSProcess` (`\label{eq:cumulants:ou2}`, lines
734–736)**: for $b > 0$, $0 < \alpha < 1$, $\nu > 0$, $t \ge 0$, $n_0 \in \mathbb{R}$, and
$k \ge 2$, $c_{N, k}(n_0, t) = \frac{c_{L_Y, k}}{k b}(1 - e^{-k b t})$. -/
theorem cumulant_ouSNTSProcess_of_two_le {b : ℝ} (hb : 0 < b) (σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) (n₀ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    cumulant (ouSNTSProcess b σ α ν (fun _ ↦ n₀) t) k (ntsLaw α ν) =
      (cumulant (ntsProcess 0 σ α ν 1) k (ntsLaw α ν) / ((k : ℝ) * b)) *
        (1 - Real.exp (-(k : ℝ) * b * t)) := by
  have hfn : ouSNTSProcess b σ α ν (fun _ ↦ n₀) t =
      fun ω ↦ ouSNTSIntegral b σ α ν t ω + n₀ * Real.exp (-b * t) := by
    ext ω
    rw [ouSNTSProcess_def, ouProcess_def, ouSNTSIntegral_def, add_comm]
  have hint0 := zero_mem_interior_integrableExpSet_ouSNTSIntegral (σ := σ) hb hα0 hα1 hν ht
  rw [hfn, cumulant_add_const_of_two_le hint0 (n₀ * Real.exp (-b * t)) hk,
    cumulant_ouSNTSIntegral_eq hb σ hα0 hα1 hν ht (by omega)]

/-- **Second cumulant (variance) of `ouSNTSProcess` (`Sabino_NCTS.tex`, Section 3.2 line 773)**:
$c_{N, 2}(n_0, t) = \frac{\sigma^2}{2 b}(1 - e^{-2 b t})$. -/
theorem cumulant_ouSNTSProcess_two {b : ℝ} (hb : 0 < b) (σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) (n₀ : ℝ) :
    cumulant (ouSNTSProcess b σ α ν (fun _ ↦ n₀) t) 2 (ntsLaw α ν) =
      (σ ^ 2 / (2 * b)) * (1 - Real.exp (-(2 * b * t))) := by
  rw [cumulant_ouSNTSProcess_of_two_le hb σ hα0 hα1 hν ht n₀ le_rfl,
    cumulant_ntsProcess_sym_two σ hα0 hα1 hν]
  push_cast; ring_nf

/-- **Fourth cumulant of `ouSNTSProcess` (`Sabino_NCTS.tex`, Section 3.2 line 773)**:
$c_{N, 4}(n_0, t) = \frac{3 \nu \sigma^4}{4 b}(1 - e^{-4 b t})$. -/
theorem cumulant_ouSNTSProcess_four {b : ℝ} (hb : 0 < b) (σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) (n₀ : ℝ) :
    cumulant (ouSNTSProcess b σ α ν (fun _ ↦ n₀) t) 4 (ntsLaw α ν) =
      (3 * ν * σ ^ 4 / (4 * b)) * (1 - Real.exp (-(4 * b * t))) := by
  rw [cumulant_ouSNTSProcess_of_two_le hb σ hα0 hα1 hν ht n₀ (by decide),
    cumulant_ntsProcess_sym_four σ hα0 hα1 hν]
  push_cast; ring_nf

end OUSNTSCumulants

end Papers.arxiv_2105_03071
