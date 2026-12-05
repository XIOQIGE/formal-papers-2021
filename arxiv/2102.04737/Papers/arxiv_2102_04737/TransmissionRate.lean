module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muah Kim, Onur Günlü, Rafael F. Schaefer,
   "Federated Learning with Local Differential Privacy: Trade-offs between Privacy, Utility, and
   Communication", arXiv:2102.04737 (v1), https://arxiv.org/abs/2102.04737. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.HeatFlow
public import Papers.arxiv_2102_04737.SystemModel

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Transmission Rate, Differential Entropy, Sharp Repair, and Counterexamples

This module formalizes Section 3.1 (equation (12)) and Appendix A (equations (43)–(48), lines
429–454) of Kim, Günlü, and Schaefer, *Federated Learning with Local Differential Privacy:
Trade-offs between Privacy, Utility, and Communication* (`arXiv:2102.04737v1`), under standard
Lean axioms:

1. **Covariance determinant bounds and differential entropies** (equations (45)–(48)): Hadamard's
   determinant inequality, the AM-GM product bound, the trace-constrained determinant bound,
   clipped-gradient and Gaussian noise differential entropies, and their algebraic sum
   `paperTransmissionRateBound`.
2. **Sharp repaired transmission rate bound and regime comparison**: `repairedTransmissionRateBound`
   for convolved densities, automatic second-moment and entropy-integrability bounds for densities
   supported in $\overline{B}(\mathbf{0}, C)$, the exact regime comparison against
   `paperTransmissionRateBound`, and isotropic Gaussian attainment.
3. **Convolution entropy lower bound and genuine clipped-gradient counterexamples** (refuting
   equations (12) and (43)): the Jensen–Fubini lower bound `shannonDiffEntropy_le_densityConv`,
   the deterministic zero counterexample `zero_clippedGradient_counterexample_eq12`,
   the bounded-support uniform cube density `clippedCubePDF` with
   `clippedCube_counterexample_eq12_and_eq43` and `clippedCube_counterexample_benchmark`, and the
   second-moment Gaussian attainment witness
   `paperTransmissionRateBound_lt_shannonDiffEntropy_of_two_pi_exp_mul_sq_le_dim` and
   `counterexample_eq12_and_eq43_benchmark`.

## Source correspondence

- `FL_LDP_ICASSP_latest_v11_LongerWebsiteversion.tex`:
  - Section 3.1 (`\label{sec:pagestyle}`, line 156): equation (12) (`\label{eq_tr_rate_bound}`).
  - Appendix A (`\label{app:Theorem1proof}`, lines 429–454): equations (43)–(48)
    (`\label{eq_sum_diff_entrp}`, `\label{eq_diff_ent}`, `\label{eq_product_g2}`,
    `\label{eq:bound on determinantK}`, `\label{ineq_grad_diff_ent}`, `\label{eq_gauss_diff_ent}`).

## Formalization Notes

In Appendix A, equation (43) (`\label{eq_sum_diff_entrp}`, line 431), the derivation of equation
(12) (`\label{eq_tr_rate_bound}`, line 156) asserts differential entropy subadditivity
$h(\bar{\mathbf{g}}_k^{(t)} + \mathbf{Z}_k) \le h(\bar{\mathbf{g}}_k^{(t)}) + h(\mathbf{Z}_k)$,
which fails for continuous random vectors. Bounding the second moment of
$\tilde{\mathbf{g}}_k^{(t)} = \bar{\mathbf{g}}_k^{(t)} + \mathbf{Z}_k$ yields the sharp repaired
bound `repairedTransmissionRateBound`, which is at most `paperTransmissionRateBound` iff
$1 + d\sigma_k^2 \le 2\pi e C^2 \sigma_k^2$. For $2\pi e C^2 < d$ (including $d = 10^4, C = 1,
\sigma_k \ge 1$), both the deterministic zero clipped gradient and `clippedCubePDF` supported in
$\overline{B}(\mathbf{0}, C)$ violate equations (43) and (12).
-/

public section

open MeasureTheory Real InnerProductSpace
open scoped BigOperators RealInnerProductSpace MatrixOrder Matrix

noncomputable section

namespace Papers.arxiv_2102_04737

/-! ### Covariance Determinant Bounds and Differential Entropies -/

section DeterminantAndEntropy

variable {d : ℕ}

/-- **Hadamard's determinant inequality for real positive-semidefinite matrices**: for any
positive-semidefinite matrix $\mathbf{K} \in \mathbb{R}^{d \times d}$,
$\det(\mathbf{K}) \le \prod_{i=1}^d K_{i,i}$. -/
theorem det_le_prod_diag_of_posSemidef {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef) :
    K.det ≤ ∏ i : Fin d, K i i := by
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt K
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (fun k : Fin d ↦ S k i)
  have hS_symm : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq
  have hS_sq : S * S = K := CFC.sqrt_mul_sqrt_self K hK.nonneg
  have hgram : Matrix.gram ℝ v = K := by
    ext i j; rw [Matrix.gram_apply, PiLp.inner_apply, ← hS_sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hki : S k i = S i k := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hS_symm i) k
    simp [v, hki, mul_comm]
  have hdiag (i : Fin d) : ‖v i‖ ^ 2 = K i i := by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.gram_apply, hgram]
  simpa only [RCLike.re_to_real, hgram, hdiag] using Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) v

/-- **Arithmetic-mean / geometric-mean product bound for non-negative second moments**: if $d > 0$,
$m_{2,i} \ge 0$ for all $i \in \{1, \dots, d\}$, and $\sum_{i=1}^d m_{2,i} \le C^2$, then
$\prod_{i=1}^d m_{2,i} \le (\frac{1}{d} \sum_{i=1}^d m_{2,i})^d \le (C^2 / d)^d$. -/
theorem prod_le_div_pow_of_sum_le {m₂ : Fin d → ℝ} {C : ℝ} (hd : 0 < d)
    (hm₂ : ∀ i : Fin d, 0 ≤ m₂ i) (hsum : ∑ i : Fin d, m₂ i ≤ C ^ 2) :
    ∏ i : Fin d, m₂ i ≤ ((∑ i : Fin d, m₂ i) / (d : ℝ)) ^ d ∧
      ((∑ i : Fin d, m₂ i) / (d : ℝ)) ^ d ≤ (C ^ 2 / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d ↦ (d : ℝ)⁻¹) m₂ (fun _ _ ↦ by positivity)
    (by simp [Finset.card_univ, hd_pos.ne']) (fun i _ ↦ hm₂ i)
  rw [Real.finsetProd_rpow _ _ (fun i _ ↦ hm₂ i), ← Finset.mul_sum, ← div_eq_inv_mul] at hamgm
  have hprod_nn : 0 ≤ ∏ i : Fin d, m₂ i := Finset.prod_nonneg fun i _ ↦ hm₂ i
  have h1 : ∏ i : Fin d, m₂ i ≤ ((∑ i : Fin d, m₂ i) / (d : ℝ)) ^ d := by
    rw [← Real.rpow_inv_natCast_pow hprod_nn hd.ne']
    exact pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hamgm d
  exact ⟨h1, pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ ↦ hm₂ i) hd_pos.le)
    (div_le_div_of_nonneg_right hsum hd_pos.le) d⟩

/-- **Covariance determinant bound under a trace constraint**: for a real positive-semidefinite
matrix $\mathbf{K} \in \mathbb{R}^{d \times d}$ with $d > 0$ and $\mathrm{tr}(\mathbf{K}) \le C^2$,
$\det(\mathbf{K}) \le (C^2 / d)^d$. -/
theorem det_le_div_pow_of_posSemidef_of_trace_le {K : Matrix (Fin d) (Fin d) ℝ} {C : ℝ}
    (hK : K.PosSemidef) (hd : 0 < d) (htr : K.trace ≤ C ^ 2) :
    K.det ≤ (C ^ 2 / (d : ℝ)) ^ d := by
  have h2 := prod_le_div_pow_of_sum_le hd (fun i ↦ hK.diag_nonneg) htr
  exact (det_le_prod_diag_of_posSemidef hK).trans (h2.1.trans h2.2)

/-- **Clipped gradient differential entropy upper bound**: for any probability density
$f : \mathbb{R}^d \to \mathbb{R}$ ($d > 0$) with finite second moment bounded by $C^2$ and
integrable $x \mapsto f(x) \log f(x)$, $h(f) \le \frac{d}{2} \log(2\pi e C^2 / d)$. -/
theorem shannonDiffEntropy_clipped_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hd : 0 < d) (hf : InformationTheory.HasFiniteSecondMoment f)
    (hm2 : InformationTheory.densitySecondMoment f ≤ C ^ 2)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    InformationTheory.shannonDiffEntropy f ≤
      ((d : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * C ^ 2 / (d : ℝ)) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hdim_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := hdim.symm ▸ hd
  have hgauss := InformationTheory.shannonDiffEntropy_le_gaussian_of_secondMoment hdim_pos hf hlog
  have hm2_pos : 0 < InformationTheory.densitySecondMoment f :=
    InformationTheory.densitySecondMoment_pos hdim_pos hf
  rw [hdim] at hgauss
  refine hgauss.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_div_assoc']
  exact Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 (by positivity)) (Nat.cast_nonneg d))

/-- **Gaussian noise differential entropy**: for $C > 0$ and $\sigma > 0$, the isotropic Gaussian
noise density $\mathcal{N}(\mathbf{0}, C^2 \sigma^2 \mathbf{I}_d)$ on $\mathbb{R}^d$ has Shannon
differential entropy $h(\mathbf{Z}_k) = \frac{d}{2} \log(2\pi e C^2 \sigma^2)$. -/
theorem shannonDiffEntropy_gaussianNoise {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ) :
    InformationTheory.shannonDiffEntropy
        (InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2) : EuclideanSpace ℝ (Fin d) → ℝ) =
      ((d : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * C ^ 2 * σ ^ 2) := by
  rw [InformationTheory.shannonDiffEntropy_isotropicGaussianPDF (by positivity),
    finrank_euclideanSpace_fin]
  congr 2; ring

/-- The paper's claimed transmission rate upper bound $d \log(2\pi e C^2 \sigma_k / \sqrt{d})$. -/
def paperTransmissionRateBound (d : ℕ) (C σ : ℝ) : ℝ :=
  (d : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * C ^ 2 * σ / Real.sqrt (d : ℝ))

/-- Unfolding lemma for `paperTransmissionRateBound`. -/
lemma paperTransmissionRateBound_def (d : ℕ) (C σ : ℝ) :
    paperTransmissionRateBound d C σ =
      (d : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * C ^ 2 * σ / Real.sqrt (d : ℝ)) := by rfl

/-- Evaluation formula for `paperTransmissionRateBound`. -/
@[simp, grind =]
lemma paperTransmissionRateBound_apply (d : ℕ) (C σ : ℝ) :
    paperTransmissionRateBound d C σ =
      (d : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * C ^ 2 * σ / Real.sqrt (d : ℝ)) := by rfl

/-- **Algebraic combination of the clipped-gradient entropy bound and Gaussian noise entropy**:
$\frac{d}{2} \log(2\pi e C^2 / d) + \frac{d}{2} \log(2\pi e C^2 \sigma^2) =
d \log(2\pi e C^2 \sigma / \sqrt{d})$ for $d > 0$, $C > 0$, $\sigma > 0$. -/
theorem clippedEntropyBound_add_gaussianNoiseEntropy_eq_paperTransmissionRateBound
    {C σ : ℝ} (hd : 0 < d) (hC : 0 < C) (hσ : 0 < σ) :
    ((d : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * C ^ 2 / (d : ℝ)) +
        ((d : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * C ^ 2 * σ ^ 2) =
      paperTransmissionRateBound d C σ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq : (2 * Real.pi * Real.exp 1 * C ^ 2 / (d : ℝ)) *
      (2 * Real.pi * Real.exp 1 * C ^ 2 * σ ^ 2) =
      (2 * Real.pi * Real.exp 1 * C ^ 2 * σ / Real.sqrt (d : ℝ)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hd_pos.le]; ring
  rw [paperTransmissionRateBound_def, ← mul_add,
    ← Real.log_mul (by positivity) (by positivity), hsq, Real.log_pow]; ring

/-- Sharp repaired transmission rate upper bound
$\frac{d}{2} \log(2\pi e C^2 (1 / d + \sigma_k^2))$ for $h(\bar{\mathbf{g}}_k^{(t)} +
\mathbf{Z}_k)$ under $\mathbb{E}[\|\bar{\mathbf{g}}_k^{(t)}\|^2] \le C^2$ and independent noise
$\mathbf{Z}_k \sim \mathcal{N}(\mathbf{0}, C^2 \sigma_k^2 \mathbf{I}_d)$. -/
def repairedTransmissionRateBound (d : ℕ) (C σ : ℝ) : ℝ :=
  ((d : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * C ^ 2 * (1 / (d : ℝ) + σ ^ 2))

/-- Unfolding lemma for `repairedTransmissionRateBound`. -/
lemma repairedTransmissionRateBound_def (d : ℕ) (C σ : ℝ) :
    repairedTransmissionRateBound d C σ =
      ((d : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * C ^ 2 * (1 / (d : ℝ) + σ ^ 2)) := by rfl

/-- Evaluation formula for `repairedTransmissionRateBound`. -/
@[simp, grind =]
lemma repairedTransmissionRateBound_apply (d : ℕ) (C σ : ℝ) :
    repairedTransmissionRateBound d C σ =
      ((d : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1 * C ^ 2 * (1 / (d : ℝ) + σ ^ 2)) := by rfl

/-- **Sharp repaired transmission rate upper bound**: for any probability density $f$ on
$\mathbb{R}^d$ ($d > 0$) with second moment at most $C^2$ ($C > 0$) and independent Gaussian noise
$g_{\mathbf{Z}} = \mathcal{N}(\mathbf{0}, C^2 \sigma^2 \mathbf{I}_d)$ ($\sigma > 0$),
$h(f \star g_{\mathbf{Z}}) \le \frac{d}{2} \log(2\pi e C^2 (1 / d + \sigma^2))$. -/
theorem shannonDiffEntropy_noisyGradient_le_repairedTransmissionRateBound
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C σ : ℝ} (hd : 0 < d) (hC : 0 < C) (hσ : 0 < σ)
    (hf : InformationTheory.HasFiniteSecondMoment f)
    (hm2 : InformationTheory.densitySecondMoment f ≤ C ^ 2)
    (hlog : Integrable (fun x ↦
      InformationTheory.densityConv f
        (InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2)) x *
      Real.log (InformationTheory.densityConv f
        (InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2)) x)) volume) :
    InformationTheory.shannonDiffEntropy
        (InformationTheory.densityConv f
          (InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2))) ≤
      repairedTransmissionRateBound d C σ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hdim_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := hdim.symm ▸ hd
  have hCσ : 0 < C ^ 2 * σ ^ 2 := by positivity
  have hgZ := InformationTheory.hasFiniteSecondMoment_isotropicGaussianPDF
    (E := EuclideanSpace ℝ (Fin d)) hCσ
  obtain ⟨hconv_fin, hconv_m2⟩ := InformationTheory.densitySecondMoment_densityConv hf hgZ
  rw [InformationTheory.densityFirstMoment_isotropicGaussianPDF, inner_zero_right, mul_zero,
    add_zero, InformationTheory.densitySecondMoment_isotropicGaussianPDF hCσ, hdim] at hconv_m2
  have hconv_m2_pos := InformationTheory.densitySecondMoment_pos hdim_pos hconv_fin
  have hconv_m2_le :
      InformationTheory.densitySecondMoment
          (InformationTheory.densityConv f
            (InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2))) / (d : ℝ) ≤
        C ^ 2 * (1 / (d : ℝ) + σ ^ 2) := by
    rw [hconv_m2, show (InformationTheory.densitySecondMoment f + (d : ℝ) * (C ^ 2 * σ ^ 2)) /
        (d : ℝ) = InformationTheory.densitySecondMoment f / (d : ℝ) + C ^ 2 * σ ^ 2 by
      field_simp [hd_pos.ne']]
    have h1 : InformationTheory.densitySecondMoment f / (d : ℝ) ≤ C ^ 2 * (1 / (d : ℝ)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hm2 hd_pos.le
    linarith
  have hgauss := InformationTheory.shannonDiffEntropy_le_gaussian_of_secondMoment
    hdim_pos hconv_fin hlog
  rw [hdim] at hgauss
  refine hgauss.trans ?_
  rw [repairedTransmissionRateBound_def, mul_assoc (2 * Real.pi * Real.exp 1)]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hconv_m2_le (by positivity)))
    (by positivity)

private lemma isotropicGaussianPDF_eq_peak_mul_exp {v : ℝ} (hv : 0 < v)
    (z : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.isotropicGaussianPDF v z =
      (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * v)) := by
  simp [InformationTheory.isotropicGaussianPDF_apply hv]

private lemma isotropicGaussianPDF_le_peak {v : ℝ} (hv : 0 < v)
    (z : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.isotropicGaussianPDF v z ≤ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) := by
  rw [isotropicGaussianPDF_eq_peak_mul_exp hv]
  have hc₀ : 0 ≤ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) := by positivity
  have hexp : Real.exp (-‖z‖ ^ 2 / (2 * v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  linarith [mul_le_mul_of_nonneg_left hexp hc₀]

/-- **Second-moment bound from closed-ball support**: any probability density $f$ on $\mathbb{R}^d$
supported in $\overline{B}(\mathbf{0}, C)$ ($C \ge 0$) has finite second moment at most $C^2$. -/
theorem hasFiniteSecondMoment_and_le_of_support_closedBall
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hf : InformationTheory.IsProbabilityDensity f) (hC : 0 ≤ C)
    (hsupp : ∀ x, f x ≠ 0 → ‖x‖ ≤ C) :
    InformationTheory.HasFiniteSecondMoment f ∧
      InformationTheory.densitySecondMoment f ≤ C ^ 2 := by
  have hdom : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 * f x ≤ C ^ 2 * f x := fun x ↦ by
    by_cases hx : f x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [norm_nonneg x]) (hsupp x hx)) (hf.nonneg x)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 * f x) volume := by
    refine (hf.integrable.const_mul (C ^ 2)).mono'
      ((continuous_norm.pow 2).aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf.nonneg x))]; exact hdom x
  refine ⟨InformationTheory.hasFiniteSecondMoment_iff.mpr ⟨hf, hint⟩, ?_⟩
  rw [InformationTheory.densitySecondMoment_def]
  calc
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 * f x
      ≤ ∫ x : EuclideanSpace ℝ (Fin d), C ^ 2 * f x :=
        integral_mono hint (hf.integrable.const_mul (C ^ 2)) hdom
    _ = C ^ 2 * ∫ x : EuclideanSpace ℝ (Fin d), f x := integral_const_mul _ _
    _ = C ^ 2 := by rw [hf.integral_eq_one, mul_one]

/-- **Automatic entropy integrability for Gaussian-smoothed ball-supported densities**: if $f$ is a
probability density supported in $\overline{B}(\mathbf{0}, C)$ ($C \ge 0$) and $g_v$ is the
isotropic Gaussian density of variance $v > 0$, then $(f \star g_v) \log(f \star g_v)$ is
Lebesgue integrable on $\mathbb{R}^d$. -/
theorem integrable_densityConv_mul_log_of_support_closedBall
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C v : ℝ}
    (hf : InformationTheory.IsProbabilityDensity f) (hC : 0 ≤ C)
    (hsupp : ∀ x, f x ≠ 0 → ‖x‖ ≤ C) (hv : 0 < v) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      InformationTheory.densityConv f (InformationTheory.isotropicGaussianPDF v) x *
        Real.log (InformationTheory.densityConv f (InformationTheory.isotropicGaussianPDF v) x))
      volume := by
  let gZ : EuclideanSpace ℝ (Fin d) → ℝ := InformationTheory.isotropicGaussianPDF v
  let c₀ : ℝ := (2 * Real.pi * v) ^ (-(d : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hconv_bounds : ∀ x : EuclideanSpace ℝ (Fin d),
      c₀ * Real.exp (-(‖x‖ ^ 2 + C ^ 2) / v) ≤ InformationTheory.densityConv f gZ x ∧
        InformationTheory.densityConv f gZ x ≤ c₀ := fun x ↦ by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ gZ (x - y)) :=
      (InformationTheory.contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)
    have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ f y * gZ (x - y)) volume := by
      refine (hf.integrable.mul_const c₀).mono'
        (hf.integrable.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg y)
        (InformationTheory.isotropicGaussianPDF_nonneg v _))]
      exact mul_le_mul_of_nonneg_left (isotropicGaussianPDF_le_peak hv (x - y)) (hf.nonneg y)
    constructor
    · have hlow_pt : ∀ y : EuclideanSpace ℝ (Fin d),
          f y * (c₀ * Real.exp (-(‖x‖ ^ 2 + C ^ 2) / v)) ≤ f y * gZ (x - y) := fun y ↦ by
        by_cases hy : f y = 0
        · simp [hy]
        · have htri : ‖x - y‖ ≤ ‖x‖ + C := (norm_sub_le x y).trans (add_le_add le_rfl (hsupp y hy))
          have hsq : ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + C ^ 2) := by
            have h1 : ‖x - y‖ ^ 2 ≤ (‖x‖ + C) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (x - y), norm_nonneg x]) htri
            nlinarith [sq_nonneg (‖x‖ - C)]
          have hexp : Real.exp (-(‖x‖ ^ 2 + C ^ 2) / v) ≤ Real.exp (-‖x - y‖ ^ 2 / (2 * v)) := by
            apply Real.exp_le_exp.mpr
            rw [div_le_div_iff₀ hv (by positivity : (0 : ℝ) < 2 * v)]; nlinarith
          rw [show gZ (x - y) = c₀ * Real.exp (-‖x - y‖ ^ 2 / (2 * v)) from
            isotropicGaussianPDF_eq_peak_mul_exp hv _]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hc₀_pos.le) (hf.nonneg y)
      rw [InformationTheory.densityConv_def]
      calc
        c₀ * Real.exp (-(‖x‖ ^ 2 + C ^ 2) / v)
          = (∫ y : EuclideanSpace ℝ (Fin d), f y) * (c₀ * Real.exp (-(‖x‖ ^ 2 + C ^ 2) / v)) := by
            rw [hf.integral_eq_one, one_mul]
        _ = ∫ y : EuclideanSpace ℝ (Fin d), f y * (c₀ * Real.exp (-(‖x‖ ^ 2 + C ^ 2) / v)) :=
            (integral_mul_const _ _).symm
        _ ≤ ∫ y : EuclideanSpace ℝ (Fin d), f y * gZ (x - y) :=
            integral_mono (hf.integrable.mul_const _) hint_y hlow_pt
    · rw [InformationTheory.densityConv_def]
      calc
        ∫ y : EuclideanSpace ℝ (Fin d), f y * gZ (x - y)
          ≤ ∫ y : EuclideanSpace ℝ (Fin d), f y * c₀ :=
            integral_mono hint_y (hf.integrable.mul_const c₀)
              (fun y ↦ mul_le_mul_of_nonneg_left (isotropicGaussianPDF_le_peak hv _) (hf.nonneg y))
        _ = (∫ y : EuclideanSpace ℝ (Fin d), f y) * c₀ := integral_mul_const _ _
        _ = c₀ := by rw [hf.integral_eq_one, one_mul]
  have hconv_m2 := InformationTheory.hasFiniteSecondMoment_densityConv
    (hasFiniteSecondMoment_and_le_of_support_closedBall hf hC hsupp).1
    (InformationTheory.hasFiniteSecondMoment_isotropicGaussianPDF hv)
  have hdom_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (|Real.log c₀| + C ^ 2 / v) * InformationTheory.densityConv f gZ x +
        (1 / v) * (‖x‖ ^ 2 * InformationTheory.densityConv f gZ x)) volume :=
    (hconv_m2.isProbabilityDensity.integrable.const_mul _).add
      (hconv_m2.integrable_norm_sq_mul.const_mul _)
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      InformationTheory.densityConv f gZ x *
        Real.log (InformationTheory.densityConv f gZ x)) volume :=
    hconv_m2.isProbabilityDensity.integrable.aestronglyMeasurable.mul
      (Real.measurable_log.comp_aemeasurable
        hconv_m2.isProbabilityDensity.integrable.aemeasurable).aestronglyMeasurable
  refine hdom_int.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  obtain ⟨hlow, hhigh⟩ := hconv_bounds x
  have hpos_low : 0 < c₀ * Real.exp (-(‖x‖ ^ 2 + C ^ 2) / v) := by positivity
  have hpos_conv : 0 < InformationTheory.densityConv f gZ x := hpos_low.trans_le hlow
  have hlog_hi : Real.log (InformationTheory.densityConv f gZ x) ≤ Real.log c₀ :=
    Real.log_le_log hpos_conv hhigh
  have hlog_lo : Real.log c₀ - (‖x‖ ^ 2 + C ^ 2) / v ≤
      Real.log (InformationTheory.densityConv f gZ x) := by
    have h1 := Real.log_le_log hpos_low hlow
    rwa [Real.log_mul hc₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div,
      ← sub_eq_add_neg] at h1
  have habs_log : |Real.log (InformationTheory.densityConv f gZ x)| ≤
      |Real.log c₀| + (‖x‖ ^ 2 + C ^ 2) / v := by
    rw [abs_le]
    have hq_nn : 0 ≤ (‖x‖ ^ 2 + C ^ 2) / v := by positivity
    exact ⟨by linarith [neg_abs_le (Real.log c₀)], by linarith [le_abs_self (Real.log c₀)]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos_conv]
  calc
    InformationTheory.densityConv f gZ x * |Real.log (InformationTheory.densityConv f gZ x)|
      ≤ InformationTheory.densityConv f gZ x * (|Real.log c₀| + (‖x‖ ^ 2 + C ^ 2) / v) :=
        mul_le_mul_of_nonneg_left habs_log hpos_conv.le
    _ = (|Real.log c₀| + C ^ 2 / v) * InformationTheory.densityConv f gZ x +
        (1 / v) * (‖x‖ ^ 2 * InformationTheory.densityConv f gZ x) := by ring

/-- **Sharp repaired transmission rate upper bound for ball-supported clipped gradients**: any
probability density $f$ on $\mathbb{R}^d$ ($d > 0$) supported in $\overline{B}(\mathbf{0}, C)$
($C > 0$) convolved with $\mathcal{N}(\mathbf{0}, C^2\sigma^2\mathbf{I}_d)$ ($\sigma > 0$)
satisfies $h(f \star g_{\mathbf{Z}}) \le \mathrm{repairedTransmissionRateBound}(d, C, \sigma)$
without any auxiliary integrability hypothesis. -/
theorem shannonDiffEntropy_noisyGradient_le_repairedTransmissionRateBound_of_support_ball
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C σ : ℝ} (hd : 0 < d) (hC : 0 < C) (hσ : 0 < σ)
    (hf : InformationTheory.IsProbabilityDensity f)
    (hsupp : ∀ x, f x ≠ 0 → ‖x‖ ≤ C) :
    InformationTheory.shannonDiffEntropy
        (InformationTheory.densityConv f
          (InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2))) ≤
      repairedTransmissionRateBound d C σ := by
  obtain ⟨hf_m2, hm2⟩ := hasFiniteSecondMoment_and_le_of_support_closedBall hf hC.le hsupp
  exact shannonDiffEntropy_noisyGradient_le_repairedTransmissionRateBound hd hC hσ hf_m2 hm2
    (integrable_densityConv_mul_log_of_support_closedBall hf hC.le hsupp (by positivity))

/-- **Exact comparison between the repaired transmission rate bound and the paper's formula**: for
$d > 0$, $C > 0$, and $\sigma > 0$,
$\mathrm{repairedTransmissionRateBound}(d, C, \sigma) \le
\mathrm{paperTransmissionRateBound}(d, C, \sigma) \iff 1 + d\sigma^2 \le 2\pi e C^2 \sigma^2$. -/
theorem repairedTransmissionRateBound_le_paperTransmissionRateBound_iff
    {C σ : ℝ} (hd : 0 < d) (hC : 0 < C) (hσ : 0 < σ) :
    repairedTransmissionRateBound d C σ ≤ paperTransmissionRateBound d C σ ↔
      1 + (d : ℝ) * σ ^ 2 ≤ 2 * Real.pi * Real.exp 1 * C ^ 2 * σ ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrew : paperTransmissionRateBound d C σ =
      ((d : ℝ) / 2) *
        Real.log ((2 * Real.pi * Real.exp 1 * C ^ 2 * σ / Real.sqrt (d : ℝ)) ^ 2) := by
    rw [paperTransmissionRateBound_def, Real.log_pow]; ring
  have hsq : (2 * Real.pi * Real.exp 1 * C ^ 2 * σ / Real.sqrt (d : ℝ)) ^ 2 =
      (2 * Real.pi * Real.exp 1 * C ^ 2 / (d : ℝ)) *
        (2 * Real.pi * Real.exp 1 * C ^ 2 * σ ^ 2) := by
    rw [div_pow, Real.sq_sqrt hd_pos.le]; ring
  have h1 : 2 * Real.pi * Real.exp 1 * C ^ 2 * (1 / (d : ℝ) + σ ^ 2) =
      (2 * Real.pi * Real.exp 1 * C ^ 2 / (d : ℝ)) * (1 + (d : ℝ) * σ ^ 2) := by
    field_simp [hd_pos.ne']
  rw [repairedTransmissionRateBound_def, hrew, hsq, h1,
    mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < (d : ℝ) / 2),
    Real.log_le_log_iff (by positivity) (by positivity),
    mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * Real.pi * Real.exp 1 * C ^ 2 / (d : ℝ))]

/-- **Repaired validity regime for the paper's transmission rate formula**: when $d > 0$, $C > 0$,
$\sigma > 0$, and $1 + d\sigma^2 \le 2\pi e C^2 \sigma^2$, the paper's formula
$d \log(2\pi e C^2 \sigma / \sqrt{d})$ bounds the differential entropy of the noisy gradient. -/
theorem shannonDiffEntropy_noisyGradient_le_paperTransmissionRateBound_of_regime
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C σ : ℝ} (hd : 0 < d) (hC : 0 < C) (hσ : 0 < σ)
    (hregime : 1 + (d : ℝ) * σ ^ 2 ≤ 2 * Real.pi * Real.exp 1 * C ^ 2 * σ ^ 2)
    (hf : InformationTheory.HasFiniteSecondMoment f)
    (hm2 : InformationTheory.densitySecondMoment f ≤ C ^ 2)
    (hlog : Integrable (fun x ↦
      InformationTheory.densityConv f
        (InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2)) x *
      Real.log (InformationTheory.densityConv f
        (InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2)) x)) volume) :
    InformationTheory.shannonDiffEntropy
        (InformationTheory.densityConv f
          (InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2))) ≤
      paperTransmissionRateBound d C σ :=
  (shannonDiffEntropy_noisyGradient_le_repairedTransmissionRateBound hd hC hσ hf hm2 hlog).trans
    ((repairedTransmissionRateBound_le_paperTransmissionRateBound_iff hd hC hσ).mpr hregime)

/-- **Convolution of isotropic Gaussian densities**: for $\sigma_1 > 0$ and $\sigma_2 > 0$,
$\mathrm{densityConv}(\mathcal{N}(\mathbf{0}, \sigma_1 \mathbf{I}_d),
\mathcal{N}(\mathbf{0}, \sigma_2 \mathbf{I}_d)) =
\mathcal{N}(\mathbf{0}, (\sigma_1 + \sigma_2) \mathbf{I}_d)$. -/
theorem densityConv_isotropicGaussianPDF {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    InformationTheory.densityConv
        (InformationTheory.isotropicGaussianPDF σ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
        (InformationTheory.isotropicGaussianPDF σ₂) =
      InformationTheory.isotropicGaussianPDF (σ₁ + σ₂) := by
  funext x
  have h1 : (InformationTheory.isotropicGaussianPDF σ₁ : EuclideanSpace ℝ (Fin d) → ℝ) =
      TauCeti.heatKernel (σ₁ / 2) := funext (InformationTheory.isotropicGaussianPDF_of_pos hσ₁)
  have h2 : (InformationTheory.isotropicGaussianPDF σ₂ : EuclideanSpace ℝ (Fin d) → ℝ) =
      TauCeti.heatKernel (σ₂ / 2) := funext (InformationTheory.isotropicGaussianPDF_of_pos hσ₂)
  have hconv := congrFun (TauCeti.heatKernel_convolution_heatKernel
    (E := EuclideanSpace ℝ (Fin d)) (half_pos hσ₁) (half_pos hσ₂)) x
  rw [MeasureTheory.convolution_def] at hconv
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hconv
  rw [InformationTheory.densityConv_def, h1, h2, hconv,
    InformationTheory.isotropicGaussianPDF_of_pos (add_pos hσ₁ hσ₂), add_div]

/-- **Attainment of `repairedTransmissionRateBound` by an isotropic Gaussian witness**: for $d > 0$,
$C > 0$, and $\sigma > 0$, $f = \mathcal{N}(\mathbf{0}, (C^2 / d) \mathbf{I}_d)$ attains second
moment $C^2$, satisfies
$h(f) + h(g_{\mathbf{Z}}) = \mathrm{paperTransmissionRateBound}(d, C, \sigma)$, and achieves
$h(f \star g_{\mathbf{Z}}) = \mathrm{repairedTransmissionRateBound}(d, C, \sigma)$. -/
theorem shannonDiffEntropy_densityConv_isotropicGaussianPDF
    {C σ : ℝ} (hd : 0 < d) (hC : 0 < C) (hσ : 0 < σ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := InformationTheory.isotropicGaussianPDF (C ^ 2 / (d : ℝ))
    let gZ : EuclideanSpace ℝ (Fin d) → ℝ := InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2)
    InformationTheory.HasFiniteSecondMoment f ∧ InformationTheory.densitySecondMoment f = C ^ 2 ∧
      InformationTheory.shannonDiffEntropy f + InformationTheory.shannonDiffEntropy gZ =
        paperTransmissionRateBound d C σ ∧
      InformationTheory.shannonDiffEntropy (InformationTheory.densityConv f gZ) =
        repairedTransmissionRateBound d C σ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hσ₁ : 0 < C ^ 2 / (d : ℝ) := by positivity
  have hσ₂ : 0 < C ^ 2 * σ ^ 2 := by positivity
  refine ⟨InformationTheory.hasFiniteSecondMoment_isotropicGaussianPDF hσ₁, ?_, ?_, ?_⟩
  · rw [InformationTheory.densitySecondMoment_isotropicGaussianPDF hσ₁, hdim,
      mul_div_cancel₀ _ hd_pos.ne']
  · rw [InformationTheory.shannonDiffEntropy_isotropicGaussianPDF hσ₁, hdim,
      shannonDiffEntropy_gaussianNoise hC hσ, mul_div_assoc',
      clippedEntropyBound_add_gaussianNoiseEntropy_eq_paperTransmissionRateBound hd hC hσ]
  · rw [densityConv_isotropicGaussianPDF hσ₁ hσ₂,
      InformationTheory.shannonDiffEntropy_isotropicGaussianPDF (add_pos hσ₁ hσ₂), hdim,
      repairedTransmissionRateBound_def]; congr 2; ring

end DeterminantAndEntropy

/-! ### Convolution Differential Entropy Lower Bound -/

section ConvolutionLowerBound

variable {d : ℕ}

/-- **Convolution differential entropy lower bound**: convolving an isotropic Gaussian density
$g_v = \mathcal{N}(\mathbf{0}, v\mathbf{I}_d)$ ($v > 0$) with any probability density $f$ on
$\mathbb{R}^d$ cannot decrease differential entropy: $h(g_v) \le h(f \star g_v)$. -/
theorem shannonDiffEntropy_le_densityConv
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hf : InformationTheory.IsProbabilityDensity f) (hv : 0 < v)
    (hlog : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      InformationTheory.densityConv f (InformationTheory.isotropicGaussianPDF v) x *
        Real.log (InformationTheory.densityConv f (InformationTheory.isotropicGaussianPDF v) x))
      volume) :
    InformationTheory.shannonDiffEntropy
        (InformationTheory.isotropicGaussianPDF v : EuclideanSpace ℝ (Fin d) → ℝ) ≤
      InformationTheory.shannonDiffEntropy
        (InformationTheory.densityConv f (InformationTheory.isotropicGaussianPDF v)) := by
  let gZ : EuclideanSpace ℝ (Fin d) → ℝ := InformationTheory.isotropicGaussianPDF v
  let φ : ℝ → ℝ := fun u ↦ u * Real.log u
  let c₀ : ℝ := (2 * Real.pi * v) ^ (-(d : ℝ) / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hgZ_cont : Continuous gZ :=
    (InformationTheory.contDiff_isotropicGaussianPDF v (k := 0)).continuous
  have hφ_cont : Continuous φ := Real.continuous_mul_log
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ_cont.continuousOn (s := Set.Icc 0 c₀))
  have hφg_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ φ (gZ z)) volume := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ φ (gZ z)) =
        fun z ↦ Real.log c₀ * gZ z - (1 / (2 * v)) * (‖z‖ ^ 2 * gZ z) := by
      funext z
      have hlogz : Real.log (gZ z) = Real.log c₀ - ‖z‖ ^ 2 / (2 * v) := by
        rw [show gZ z = c₀ * Real.exp (-‖z‖ ^ 2 / (2 * v)) from
            isotropicGaussianPDF_eq_peak_mul_exp hv z,
          Real.log_mul hc₀_pos.ne' (Real.exp_pos _).ne',
          Real.log_exp, neg_div, ← sub_eq_add_neg]
      simp only [φ, hlogz]; ring
    rw [hfun]
    exact ((InformationTheory.integrable_isotropicGaussianPDF v).const_mul _).sub
      ((InformationTheory.integrable_norm_sq_mul_isotropicGaussianPDF v).const_mul _)
  let μf : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity (fun y ↦ ENNReal.ofReal (f y))
  have : IsProbabilityMeasure μf := hf.isProbabilityMeasure_withDensity
  have hdens_meas : AEMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (f y)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.integrable.aemeasurable
  have hdens_lt : ∀ᵐ y ∂volume, ENNReal.ofReal (f y) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      φ (InformationTheory.densityConv f gZ x) ≤
        ∫ y : EuclideanSpace ℝ (Fin d), f y * φ (gZ (x - y)) := fun x ↦ by
    have hgx_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ gZ (x - y)) :=
      hgZ_cont.comp (continuous_const.sub continuous_id)
    have hgx_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ gZ (x - y)) μf :=
      Integrable.of_bound hgx_cont.aestronglyMeasurable c₀
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (InformationTheory.isotropicGaussianPDF_nonneg v _)]
          exact isotropicGaussianPDF_le_peak hv (x - y))
    have hφgx_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (gZ (x - y))) μf :=
      Integrable.of_bound (hφ_cont.comp hgx_cont).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun y ↦
          hM (gZ (x - y)) ⟨InformationTheory.isotropicGaussianPDF_nonneg v _,
            isotropicGaussianPDF_le_peak hv (x - y)⟩)
    have hjensen := Real.convexOn_mul_log.map_integral_le hφ_cont.continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun y ↦
        Set.mem_Ici.mpr (InformationTheory.isotropicGaussianPDF_nonneg v (x - y)))
      hgx_int hφgx_int
    have hconv_eq : ∫ y : EuclideanSpace ℝ (Fin d), gZ (x - y) ∂μf =
        InformationTheory.densityConv f gZ x := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hdens_meas hdens_lt,
        InformationTheory.densityConv_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [ENNReal.toReal_ofReal (hf.nonneg y)]
    have hφ_eq : ∫ y : EuclideanSpace ℝ (Fin d), φ (gZ (x - y)) ∂μf =
        ∫ y : EuclideanSpace ℝ (Fin d), f y * φ (gZ (x - y)) := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hdens_meas hdens_lt]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [ENNReal.toReal_ofReal (hf.nonneg y)]
    change φ (∫ y : EuclideanSpace ℝ (Fin d), gZ (x - y) ∂μf) ≤
      ∫ y : EuclideanSpace ℝ (Fin d), φ (gZ (x - y)) ∂μf at hjensen
    rwa [hconv_eq, hφ_eq] at hjensen
  have hprod : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.2 * φ (gZ (p.1 - p.2)))
      (volume.prod volume) := by
    rw [integrable_prod_iff']
    · refine ⟨Filter.Eventually.of_forall fun y ↦ (hφg_int.comp_sub_right y).const_mul (f y), ?_⟩
      have hnorm_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦
          ∫ x : EuclideanSpace ℝ (Fin d), ‖f y * φ (gZ (x - y))‖) =
          fun y ↦ f y * ∫ x : EuclideanSpace ℝ (Fin d), ‖φ (gZ x)‖ := by
        funext y
        simp_rw [norm_mul, Real.norm_of_nonneg (hf.nonneg y), integral_const_mul,
          integral_sub_right_eq_self (fun z ↦ ‖φ (gZ z)‖) y]
      rw [hnorm_eq]; exact hf.integrable.mul_const _
    · exact hf.integrable.aestronglyMeasurable.comp_snd.mul
        (hφ_cont.comp (hgZ_cont.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
  have hrhs_eq :
      ∫ x : EuclideanSpace ℝ (Fin d), ∫ y : EuclideanSpace ℝ (Fin d), f y * φ (gZ (x - y)) =
        ∫ x : EuclideanSpace ℝ (Fin d), φ (gZ x) := by
    rw [integral_integral_swap hprod]
    have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
        ∫ x : EuclideanSpace ℝ (Fin d), f y * φ (gZ (x - y)) =
          f y * ∫ x : EuclideanSpace ℝ (Fin d), φ (gZ x) := fun y ↦ by
      rw [integral_const_mul, integral_sub_right_eq_self (fun z ↦ φ (gZ z)) y]
    simp_rw [hinner, integral_mul_const, hf.integral_eq_one, one_mul]
  rw [InformationTheory.shannonDiffEntropy_def, InformationTheory.shannonDiffEntropy_def]
  exact neg_le_neg (by rw [← hrhs_eq]; exact integral_mono hlog hprod.integral_prod_left hpt)

end ConvolutionLowerBound

/-! ### Genuine Clipped-Gradient Counterexamples and Benchmark Witnesses -/

section Counterexamples

variable {d : ℕ}

/-- **Deterministic zero clipped-gradient counterexample**: whenever $0 < C$, $0 < \sigma$, and
$2\pi e C^2 < d$, the deterministic clipped gradient $\bar{\mathbf{g}} = \mathbf{0}$ satisfies
$\mathrm{clipGradient}(C, \mathbf{0}) = \mathbf{0}$ and $\|\mathbf{0}\| \le C$, yet the noisy
gradient $\mathbf{Z} \sim \mathcal{N}(\mathbf{0}, C^2\sigma^2\mathbf{I}_d)$ has differential
entropy strictly exceeding `paperTransmissionRateBound d C σ`. -/
theorem zero_clippedGradient_counterexample_eq12 {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (hdim_gt : 2 * Real.pi * Real.exp 1 * C ^ 2 < (d : ℝ)) :
    clipGradient C (0 : EuclideanSpace ℝ (Fin d)) = 0 ∧
      ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ C ∧
      paperTransmissionRateBound d C σ <
        InformationTheory.shannonDiffEntropy
          (InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2) :
            EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    (by positivity : 0 < 2 * Real.pi * Real.exp 1 * C ^ 2).trans hdim_gt
  have hd : 0 < d := Nat.cast_pos.mp hd_pos
  refine ⟨clipGradient_zero C, by simpa using hC.le, ?_⟩
  rw [← clippedEntropyBound_add_gaussianNoiseEntropy_eq_paperTransmissionRateBound hd hC hσ,
    shannonDiffEntropy_gaussianNoise hC hσ]
  have hlog_neg : Real.log (2 * Real.pi * Real.exp 1 * C ^ 2 / (d : ℝ)) < 0 :=
    Real.log_neg (by positivity) ((div_lt_one hd_pos).mpr hdim_gt)
  linarith [mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < (d : ℝ) / 2) hlog_neg]

/-- Uniform probability density on the inscribed hypercube $[-C/\sqrt{d}, C/\sqrt{d}]^d \subseteq
\overline{B}(\mathbf{0}, C)$ in $\mathbb{R}^d$. -/
def clippedCubePDF (d : ℕ) (C : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Set.indicator {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |y i| ≤ C / Real.sqrt (d : ℝ)}
    (fun _ ↦ (Real.sqrt (d : ℝ) / (2 * C)) ^ d) x

/-- Unfolding lemma for `clippedCubePDF`. -/
lemma clippedCubePDF_def (d : ℕ) (C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    clippedCubePDF d C x =
      Set.indicator {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |y i| ≤ C / Real.sqrt (d : ℝ)}
        (fun _ ↦ (Real.sqrt (d : ℝ) / (2 * C)) ^ d) x := by rfl

/-- Evaluation formula for `clippedCubePDF`. -/
@[simp, grind =]
lemma clippedCubePDF_apply (d : ℕ) (C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    clippedCubePDF d C x =
      Set.indicator {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |y i| ≤ C / Real.sqrt (d : ℝ)}
        (fun _ ↦ (Real.sqrt (d : ℝ) / (2 * C)) ^ d) x := by rfl

private lemma measurableSet_and_volume_clippedCube {C : ℝ} (hd : 0 < d) (hC : 0 < C) :
    let S : Set (EuclideanSpace ℝ (Fin d)) :=
      {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |y i| ≤ C / Real.sqrt (d : ℝ)}
    MeasurableSet S ∧
      volume S = ENNReal.ofReal ((2 * (C / Real.sqrt (d : ℝ))) ^ d) ∧
      (2 * (C / Real.sqrt (d : ℝ))) ^ d * (Real.sqrt (d : ℝ) / (2 * C)) ^ d = 1 := by
  intro S
  let r : ℝ := C / Real.sqrt (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let B : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-r) r)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hS_eq : S = e ⁻¹' B := by ext y; simp [S, B, e, r, abs_le, Pi.le_def, forall_and]
  have hpres := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin d)
  refine ⟨by rw [hS_eq]; exact e.measurable hB_meas, ?_, ?_⟩
  · rw [hS_eq, hpres.measure_preimage hB_meas.nullMeasurableSet, MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
  · rw [← mul_pow]
    have hsqrt_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have h1 : 2 * (C / Real.sqrt (d : ℝ)) * (Real.sqrt (d : ℝ) / (2 * C)) = 1 := by
      field_simp [hC.ne', hsqrt_ne]
    rw [h1, one_pow]

/-- **Closed-ball support of `clippedCubePDF`**: every point in the support of `clippedCubePDF d C`
($d > 0, C > 0$) has Euclidean norm at most $C$. -/
theorem clippedCubePDF_support_le {C : ℝ} (hd : 0 < d) (hC : 0 < C)
    (x : EuclideanSpace ℝ (Fin d)) (hx : clippedCubePDF d C x ≠ 0) :
    ‖x‖ ≤ C := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [clippedCubePDF_def] at hx
  have hmem : ∀ i : Fin d, |x i| ≤ C / Real.sqrt (d : ℝ) := Set.mem_of_indicator_ne_zero hx
  have hsq : ‖x‖ ^ 2 ≤ C ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, (C / Real.sqrt (d : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (x i), hmem i]) (hmem i)
      _ = (d : ℝ) * (C ^ 2 / (d : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
            Real.sq_sqrt hd_pos.le]
      _ = C ^ 2 := mul_div_cancel₀ _ hd_pos.ne'
  nlinarith [norm_nonneg x]

/-- **`clippedCubePDF d C` is a probability density** on $\mathbb{R}^d$ for $d > 0$ and $C > 0$. -/
theorem isProbabilityDensity_clippedCubePDF {C : ℝ} (hd : 0 < d) (hC : 0 < C) :
    InformationTheory.IsProbabilityDensity (clippedCubePDF d C) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |y i| ≤ C / Real.sqrt (d : ℝ)}
  let c : ℝ := (Real.sqrt (d : ℝ) / (2 * C)) ^ d
  obtain ⟨hS_meas, hS_vol, hprod_one⟩ := measurableSet_and_volume_clippedCube (d := d) hd hC
  have hS_lt : volume S < ⊤ := by rw [hS_vol]; exact ENNReal.ofReal_lt_top
  rw [InformationTheory.isProbabilityDensity_iff]
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [clippedCubePDF_def]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  · rw [show clippedCubePDF d C = Set.indicator S (fun _ ↦ c) from funext (clippedCubePDF_def d C),
      integrable_indicator_iff hS_meas]
    exact integrableOn_const (hs := hS_lt.ne)
  · rw [show clippedCubePDF d C = Set.indicator S (fun _ ↦ c) from funext (clippedCubePDF_def d C),
      integral_indicator_const c hS_meas, smul_eq_mul, Measure.real_def, hS_vol,
      ENNReal.toReal_ofReal (by positivity)]
    exact hprod_one

/-- **Exact differential entropy of `clippedCubePDF d C`**: for $d > 0$ and $C > 0$,
$h(\mathrm{clippedCubePDF}(d, C)) = d \log(2C / \sqrt{d})$. -/
theorem shannonDiffEntropy_clippedCubePDF {C : ℝ} (hd : 0 < d) (hC : 0 < C) :
    InformationTheory.shannonDiffEntropy (clippedCubePDF d C) =
      (d : ℝ) * Real.log (2 * C / Real.sqrt (d : ℝ)) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |y i| ≤ C / Real.sqrt (d : ℝ)}
  let c : ℝ := (Real.sqrt (d : ℝ) / (2 * C)) ^ d
  obtain ⟨hS_meas, hS_vol, hprod_one⟩ := measurableSet_and_volume_clippedCube (d := d) hd hC
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
      clippedCubePDF d C x * Real.log (clippedCubePDF d C x)) =
      Set.indicator S (fun _ ↦ c * Real.log c) := by
    funext x; by_cases hx : x ∈ S <;> simp [S, c, hx]
  rw [InformationTheory.shannonDiffEntropy_def, hfun, integral_indicator_const _ hS_meas,
    smul_eq_mul, Measure.real_def, hS_vol, ENNReal.toReal_ofReal (by positivity),
    ← mul_assoc, hprod_one, one_mul]
  simp only [c, Real.log_pow]
  rw [show Real.log (Real.sqrt (d : ℝ) / (2 * C)) = -Real.log (2 * C / Real.sqrt (d : ℝ)) by
    rw [← Real.log_inv, inv_div]]
  ring

/-- **Genuine bounded-support clipped-gradient counterexample**: for any $C > 0$, $\sigma > 0$, and
$d \in \mathbb{N}$ with $2\pi e C^2 < d$, $f = \mathrm{clippedCubePDF}(d, C)$ is a probability
density supported in $\overline{B}(\mathbf{0}, C)$ (so gradient clipping is the identity on its
support) whose convolution with $g_{\mathbf{Z}} = \mathcal{N}(\mathbf{0}, C^2\sigma^2\mathbf{I}_d)$
strictly violates both $h(f \star g_{\mathbf{Z}}) \le h(f) + h(g_{\mathbf{Z}})$ and
`paperTransmissionRateBound d C σ`. -/
theorem clippedCube_counterexample_eq12_and_eq43 {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (hdim_gt : 2 * Real.pi * Real.exp 1 * C ^ 2 < (d : ℝ)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := clippedCubePDF d C
    let gZ : EuclideanSpace ℝ (Fin d) → ℝ := InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2)
    InformationTheory.IsProbabilityDensity f ∧
      (∀ x, f x ≠ 0 → ‖x‖ ≤ C ∧ clipGradient C x = x) ∧
      InformationTheory.shannonDiffEntropy f + InformationTheory.shannonDiffEntropy gZ <
        InformationTheory.shannonDiffEntropy (InformationTheory.densityConv f gZ) ∧
      paperTransmissionRateBound d C σ <
        InformationTheory.shannonDiffEntropy (InformationTheory.densityConv f gZ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    (by positivity : 0 < 2 * Real.pi * Real.exp 1 * C ^ 2).trans hdim_gt
  have hd : 0 < d := Nat.cast_pos.mp hd_pos
  have hf_pdf := isProbabilityDensity_clippedCubePDF hd hC
  have hsupp := clippedCubePDF_support_le hd hC
  have hlog := integrable_densityConv_mul_log_of_support_closedBall hf_pdf hC.le hsupp
    (by positivity : 0 < C ^ 2 * σ ^ 2)
  have hconv_ge := shannonDiffEntropy_le_densityConv hf_pdf (by positivity : 0 < C ^ 2 * σ ^ 2) hlog
  have hzero := (zero_clippedGradient_counterexample_eq12 hC hσ hdim_gt).2.2
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hexp : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have h4_lt_d : (2 * C) ^ 2 < (d : ℝ) := by
    have hmul : 4 * C ^ 2 < 2 * Real.pi * Real.exp 1 * C ^ 2 :=
      mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos hC)
    linarith
  have h2C_lt_sqrt : 2 * C < Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h4_lt_d
  have hhf_neg : InformationTheory.shannonDiffEntropy (clippedCubePDF d C) < 0 := by
    rw [shannonDiffEntropy_clippedCubePDF hd hC]
    exact mul_neg_of_pos_of_neg hd_pos
      (Real.log_neg (by positivity) ((div_lt_one (Real.sqrt_pos.mpr hd_pos)).mpr h2C_lt_sqrt))
  refine ⟨hf_pdf, fun x hx ↦ ⟨hsupp x hx, clipGradient_of_norm_le hC (hsupp x hx)⟩,
    by linarith, hzero.trans_le hconv_ge⟩

private lemma two_pi_exp_lt_10000 :
    2 * Real.pi * Real.exp 1 * (1 : ℝ) ^ 2 < ((10000 : ℕ) : ℝ) := by
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have h2 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by ring, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  push_cast; nlinarith [Real.pi_pos, Real.exp_pos 1]

/-- **Concrete bounded-support clipped-gradient counterexample at the benchmark parameters
($d = 10^4, C = 1, \sigma \ge 1$)**: `clippedCubePDF 10000 1` is supported in
$\overline{B}(\mathbf{0}, 1)$ and its convolution with $\mathcal{N}(\mathbf{0},
\sigma^2 \mathbf{I}_{10000})$ strictly violates both entropy subadditivity and
`paperTransmissionRateBound 10000 1 σ`. -/
theorem clippedCube_counterexample_benchmark {σ : ℝ} (hσ : 1 ≤ σ) :
    let f : EuclideanSpace ℝ (Fin 10000) → ℝ := clippedCubePDF 10000 1
    let gZ : EuclideanSpace ℝ (Fin 10000) → ℝ :=
      InformationTheory.isotropicGaussianPDF ((1 : ℝ) ^ 2 * σ ^ 2)
    InformationTheory.IsProbabilityDensity f ∧
      (∀ x, f x ≠ 0 → ‖x‖ ≤ 1 ∧ clipGradient 1 x = x) ∧
      InformationTheory.shannonDiffEntropy f + InformationTheory.shannonDiffEntropy gZ <
        InformationTheory.shannonDiffEntropy (InformationTheory.densityConv f gZ) ∧
      paperTransmissionRateBound 10000 1 σ <
        InformationTheory.shannonDiffEntropy (InformationTheory.densityConv f gZ) :=
  clippedCube_counterexample_eq12_and_eq43 (d := 10000) zero_lt_one (zero_lt_one.trans_le hσ)
    two_pi_exp_lt_10000

/-- **Second-moment Gaussian sharpness witness whenever $2\pi e C^2 \le d$**: for $C > 0$,
$\sigma > 0$, and $2\pi e C^2 \le d$, $f = \mathcal{N}(\mathbf{0}, (C^2 / d) \mathbf{I}_d)$ and
$g_{\mathbf{Z}} = \mathcal{N}(\mathbf{0}, C^2 \sigma^2 \mathbf{I}_d)$ satisfy
$\mathbb{E}_f[\|\mathbf{X}\|^2] = C^2$,
$h(f) + h(g_{\mathbf{Z}}) = \mathrm{paperTransmissionRateBound}(d, C, \sigma)$, and
$\mathrm{paperTransmissionRateBound}(d, C, \sigma) < h(f \star g_{\mathbf{Z}})$. -/
theorem paperTransmissionRateBound_lt_shannonDiffEntropy_of_two_pi_exp_mul_sq_le_dim
    {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (hdim_ge : 2 * Real.pi * Real.exp 1 * C ^ 2 ≤ (d : ℝ)) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := InformationTheory.isotropicGaussianPDF (C ^ 2 / (d : ℝ))
    let gZ : EuclideanSpace ℝ (Fin d) → ℝ := InformationTheory.isotropicGaussianPDF (C ^ 2 * σ ^ 2)
    InformationTheory.HasFiniteSecondMoment f ∧ InformationTheory.densitySecondMoment f ≤ C ^ 2 ∧
      InformationTheory.shannonDiffEntropy f + InformationTheory.shannonDiffEntropy gZ =
        paperTransmissionRateBound d C σ ∧
      paperTransmissionRateBound d C σ <
        InformationTheory.shannonDiffEntropy (InformationTheory.densityConv f gZ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    (by positivity : 0 < 2 * Real.pi * Real.exp 1 * C ^ 2).trans_le hdim_ge
  have hd : 0 < d := Nat.cast_pos.mp hd_pos
  obtain ⟨hfin, hm2, hsum, hconv⟩ := shannonDiffEntropy_densityConv_isotropicGaussianPDF hd hC hσ
  refine ⟨hfin, hm2.le, hsum, ?_⟩
  rw [hconv]
  have hnot : ¬ (repairedTransmissionRateBound d C σ ≤ paperTransmissionRateBound d C σ) := by
    rw [repairedTransmissionRateBound_le_paperTransmissionRateBound_iff hd hC hσ]
    linarith [mul_le_mul_of_nonneg_right hdim_ge (sq_nonneg σ)]
  exact lt_of_not_ge hnot

/-- **Concrete second-moment Gaussian witness at the benchmark parameters ($d = 10^4$, $C = 1$,
$\sigma \ge 1$)**: $f = \mathcal{N}(\mathbf{0}, 10^{-4} \mathbf{I}_{10000})$ has second moment
$C^2 = 1$ and its convolution with $\mathcal{N}(\mathbf{0}, \sigma^2 \mathbf{I}_{10000})$ strictly
exceeds both $h(f) + h(g_{\mathbf{Z}})$ and `paperTransmissionRateBound 10000 1 σ`. -/
theorem counterexample_eq12_and_eq43_benchmark {σ : ℝ} (hσ : 1 ≤ σ) :
    let f : EuclideanSpace ℝ (Fin 10000) → ℝ :=
      InformationTheory.isotropicGaussianPDF ((1 : ℝ) ^ 2 / (10000 : ℝ))
    let gZ : EuclideanSpace ℝ (Fin 10000) → ℝ :=
      InformationTheory.isotropicGaussianPDF ((1 : ℝ) ^ 2 * σ ^ 2)
    InformationTheory.HasFiniteSecondMoment f ∧
      InformationTheory.densitySecondMoment f ≤ (1 : ℝ) ^ 2 ∧
      InformationTheory.shannonDiffEntropy f + InformationTheory.shannonDiffEntropy gZ =
        paperTransmissionRateBound 10000 1 σ ∧
      paperTransmissionRateBound 10000 1 σ <
        InformationTheory.shannonDiffEntropy (InformationTheory.densityConv f gZ) :=
  paperTransmissionRateBound_lt_shannonDiffEntropy_of_two_pi_exp_mul_sq_le_dim
    (d := 10000) zero_lt_one (zero_lt_one.trans_le hσ) two_pi_exp_lt_10000.le

end Counterexamples

end Papers.arxiv_2102_04737
