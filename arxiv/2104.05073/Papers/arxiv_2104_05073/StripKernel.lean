module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.BrownianMotion.MovingBoundary.Fortet
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Papers.arxiv_2104_05073.ClusterFunctions
public import Papers.arxiv_2104_05073.StripGeometry
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.Variance

/-!
# Brownian Bridge Correlation Matrix, Rapidity Kernel, and Joint Passage Probability

This module formalizes the Brownian bridge correlation matrix, rapidity spectral kernel and
functional, exact Gaussian evaluation, joint passage probability density (with heat-kernel ratio,
Brownian bridge covariance, normalization, and marginalization identities), and strip cluster and
residual functions from Alessio Squarcini, *"Multipoint correlation functions at phase separation.
Exact results from field theory"*, `arXiv:2104.05073v1`, under standard Lean axioms.

## Main declarations

* **Bridge correlation matrix**: `bridgeCorrCoeff`, `bridgeCorrCoeff_symm`,
  `bridgeCorrCoeff_self`, `bridgeCorrCoeff_pos`, `bridgeCorrCoeff_of_le`,
  `bridgeCorrCoeff_lt_one`, `bridgeCorrCoeff_markov`, `tendsto_bridgeCorrCoeff_atTop`,
  `bridgeCorrMatrix`, `bridgeCorrMatrix_isSymm`, `bridgeCorrMatrix_submatrix`, `kappaDiagMatrix`,
  `bridgeCorrMatrix_mul_conj`, `bridgeCorrMatrix_inv`, `bridgeCorrMatrix_eq`,
  `bridgeCorrMatrix_posDef`, `bridgeCorrMatrix_det`.
* **Strip configuration accessors**: `StripConfig.tau`, `StripConfig.tau_top`,
  `StripConfig.tau_strictAnti`, `StripConfig.tau_bot`, `StripConfig.abs_tau_lt_one`,
  `StripConfig.eta`, `StripConfig.chi`, `StripConfig.corrMatrix`, `StripConfig.corrMatrix_posDef`,
  `StripConfig.corrMatrix_posSemidef`, `StripConfig.corrMatrix_updateX`,
  `StripConfig.corrMatrix_removePoint`.
* **Spectral kernel & Gaussian evaluation**: `spectralKernel`, `spectralFunctional`, `etaAug`,
  `quadFormB`, `quadFormB_eq_mulVec`, `quadFormB_eq_chi_mulVec`, `normFactorN`,
  `spectralFunctional_one`.
* **Passage probability, Brownian bridge & heat-kernel ratio**: `passageProb`,
  `passageProb_eq_normFactor_exp`, `spectralFunctional_one_eq_passageProb`, `passageProb_pos`,
  `passageProb_nonneg`, `passageProb_one`, `passageProb_two`, `passageProb_eq_heatKernel_ratio`,
  `covariance_brownianBridge_eq_bridgeCorr`, `integral_passageProb_eq_one`,
  `integral_passageProb_updateX`.
* **Strip cluster and residual functions**: `stripClusterFun`, `stripResidualFun`,
  `stripClusterFun_zero`, `stripClusterFun_one_eq_erf`,
  `stripClusterFun_eq_add_stripResidualFun`, `stripClusterFun_eq_integral_passageProb`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  Sec. 2.1 (`(06012021_1029)`–`(29012021_0917)`), Sec. 2.2 (`(17012021_1200)`,
  `thm_cluster_functions`), Sec. 2.5 (`tendsto_bridgeCorrCoeff_atTop`), and Appendix A
  (`(29012021_1924)`–`(30012021_0950)`).

## Formalization Notes

* In Appendix A of `arXiv:2104.05073v1` (`multipoint.tex`, lines 2471, 2477–2478, 2485), the
  displayed formulas for `N_n` and `P_n` print `κ_j` in the numerator instead of `1 / κ_j`, and
  `(30012021_0947)` writes `R` instead of `R⁻¹` in the Gaussian exponent. The definitions
  `passageProb` and `spectralFunctional_one_eq_passageProb` use the corrected `1 / κ_j` and `R⁻¹`,
  consistent with `(06012021_1046)` and unit normalization `integral_passageProb_eq_one`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2104_05073

/-! ### 1. Brownian Bridge Correlation Matrix -/

section BridgeCorrelation

/-- Pairwise Brownian bridge correlation coefficient for rescaled heights `τ₁, τ₂`. -/
def bridgeCorrCoeff (τ₁ τ₂ : ℝ) : ℝ :=
  (1 - max τ₁ τ₂) * (1 + min τ₁ τ₂) / (kappaFactor τ₁ * kappaFactor τ₂)

/-- Definitional unfolding of `bridgeCorrCoeff`. -/
theorem bridgeCorrCoeff_def (τ₁ τ₂ : ℝ) :
    bridgeCorrCoeff τ₁ τ₂ =
      (1 - max τ₁ τ₂) * (1 + min τ₁ τ₂) / (kappaFactor τ₁ * kappaFactor τ₂) :=
  rfl

/-- Symmetry of the bridge correlation coefficient. -/
theorem bridgeCorrCoeff_symm (τ₁ τ₂ : ℝ) :
    bridgeCorrCoeff τ₁ τ₂ = bridgeCorrCoeff τ₂ τ₁ := by
  simp only [bridgeCorrCoeff_def, max_comm, min_comm, mul_comm]

/-- Self-correlation `bridgeCorrCoeff τ τ = 1` for `|τ| < 1`. -/
theorem bridgeCorrCoeff_self {τ : ℝ} (hτ : |τ| < 1) :
    bridgeCorrCoeff τ τ = 1 := by
  have hsq : kappaFactor τ * kappaFactor τ = 1 - τ ^ 2 := by rw [← sq, kappaFactor_sq hτ.le]
  rw [bridgeCorrCoeff_def, max_self, min_self, hsq, div_eq_one_iff_eq]
  · ring
  · rw [← hsq]; exact mul_ne_zero (kappaFactor_pos hτ).ne' (kappaFactor_pos hτ).ne'

/-- Strict positivity of `bridgeCorrCoeff τ₁ τ₂` for `|τ₁| < 1` and `|τ₂| < 1`. -/
theorem bridgeCorrCoeff_pos {τ₁ τ₂ : ℝ} (h₁ : |τ₁| < 1) (h₂ : |τ₂| < 1) :
    0 < bridgeCorrCoeff τ₁ τ₂ := by
  have h1 := abs_lt.mp h₁; have h2 := abs_lt.mp h₂
  rw [bridgeCorrCoeff_def]
  exact div_pos (mul_pos (by linarith [max_lt h1.2 h2.2]) (by linarith [lt_min h1.1 h2.1]))
    (mul_pos (kappaFactor_pos h₁) (kappaFactor_pos h₂))

/-- Square-root formula for `bridgeCorrCoeff τ₁ τ₂` when `τ₂ ≤ τ₁`. -/
theorem bridgeCorrCoeff_of_le {τ₁ τ₂ : ℝ} (h₁ : |τ₁| < 1) (h₂ : |τ₂| < 1) (hle : τ₂ ≤ τ₁) :
    bridgeCorrCoeff τ₁ τ₂ = √((1 - τ₁) / (1 + τ₁) * ((1 + τ₂) / (1 - τ₂))) := by
  have h1 := abs_lt.mp h₁; have h2 := abs_lt.mp h₂
  have hnn : 0 ≤ (1 - τ₁) / (1 + τ₁) * ((1 + τ₂) / (1 - τ₂)) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  symm
  rw [Real.sqrt_eq_iff_eq_sq hnn (bridgeCorrCoeff_pos h₁ h₂).le, bridgeCorrCoeff_def,
    max_eq_left hle, min_eq_right hle, div_pow, mul_pow, mul_pow,
    kappaFactor_sq h₁.le, kappaFactor_sq h₂.le]
  field_simp [show 1 + τ₁ ≠ 0 by linarith, show 1 - τ₂ ≠ 0 by linarith,
    show 1 - τ₁ ^ 2 ≠ 0 by nlinarith, show 1 - τ₂ ^ 2 ≠ 0 by nlinarith]
  ring

/-- Strict inequality `bridgeCorrCoeff τ₁ τ₂ < 1` whenever `τ₂ < τ₁` in `(-1, 1)`. -/
theorem bridgeCorrCoeff_lt_one {τ₁ τ₂ : ℝ} (h₁ : |τ₁| < 1) (h₂ : |τ₂| < 1) (hlt : τ₂ < τ₁) :
    bridgeCorrCoeff τ₁ τ₂ < 1 := by
  have h1 := abs_lt.mp h₁; have h2 := abs_lt.mp h₂
  rw [bridgeCorrCoeff_of_le h₁ h₂ hlt.le, Real.sqrt_lt' one_pos, one_pow,
    div_mul_div_comm, div_lt_one (mul_pos (by linarith) (by linarith))]
  nlinarith

/-- Markov factorization property `ρ(τ₁, τ₃) = ρ(τ₁, τ₂) * ρ(τ₂, τ₃)` for `τ₃ ≤ τ₂ ≤ τ₁`. -/
theorem bridgeCorrCoeff_markov {τ₁ τ₂ τ₃ : ℝ} (h₁ : |τ₁| < 1) (h₂ : |τ₂| < 1) (h₃ : |τ₃| < 1)
    (h12 : τ₂ ≤ τ₁) (h23 : τ₃ ≤ τ₂) :
    bridgeCorrCoeff τ₁ τ₃ = bridgeCorrCoeff τ₁ τ₂ * bridgeCorrCoeff τ₂ τ₃ := by
  have h13 : τ₃ ≤ τ₁ := h23.trans h12
  rw [bridgeCorrCoeff_def, bridgeCorrCoeff_def, bridgeCorrCoeff_def,
    max_eq_left h13, min_eq_right h13, max_eq_left h12, min_eq_right h12,
    max_eq_left h23, min_eq_right h23]
  field_simp [(kappaFactor_pos h₁).ne', (kappaFactor_pos h₂).ne', (kappaFactor_pos h₃).ne']
  rw [kappaFactor_sq h₂.le]; ring

/-- In the large-width limit `R → ∞` at fixed heights `y₁, y₂`, the bridge correlation
coefficient converges to `1`. -/
theorem tendsto_bridgeCorrCoeff_atTop (y₁ y₂ : ℝ) :
    Tendsto (fun R => bridgeCorrCoeff (rescaledY R y₁) (rescaledY R y₂)) atTop (𝓝 1) := by
  have hy : ∀ y : ℝ, Tendsto (fun R => rescaledY R y) atTop (𝓝 0) := fun y => by
    simpa only [rescaledY_def, id_eq] using (tendsto_const_nhds (x := 2 * y)).div_atTop tendsto_id
  have hk : ∀ y : ℝ, Tendsto (fun R => kappaFactor (rescaledY R y)) atTop (𝓝 1) := fun y => by
    simpa [kappaFactor_def] using (tendsto_const_nhds (x := (1 : ℝ)).sub ((hy y).pow 2)).sqrt
  have hnum := (tendsto_const_nhds (x := (1 : ℝ)).sub ((hy y₁).max (hy y₂))).mul
    (tendsto_const_nhds (x := (1 : ℝ)).add ((hy y₁).min (hy y₂)))
  have hdiv := hnum.div ((hk y₁).mul (hk y₂)) (by norm_num)
  simp only [max_self, min_self, sub_zero, add_zero, mul_one, div_one] at hdiv
  exact hdiv

/-- The `n × n` Brownian bridge correlation matrix with `(i, j)` entry
`bridgeCorrCoeff (τ i) (τ j)`. -/
def bridgeCorrMatrix {n : ℕ} (τ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => bridgeCorrCoeff (τ i) (τ j)

/-- Definitional unfolding of `bridgeCorrMatrix`. -/
theorem bridgeCorrMatrix_def {n : ℕ} (τ : Fin n → ℝ) :
    bridgeCorrMatrix τ = Matrix.of fun i j => bridgeCorrCoeff (τ i) (τ j) :=
  rfl

/-- Symmetry of the Brownian bridge correlation matrix. -/
theorem bridgeCorrMatrix_isSymm {n : ℕ} (τ : Fin n → ℝ) :
    (bridgeCorrMatrix τ).IsSymm := by
  ext i j; exact bridgeCorrCoeff_symm (τ j) (τ i)

/-- Principal submatrix compatibility of `bridgeCorrMatrix`. -/
theorem bridgeCorrMatrix_submatrix {n m : ℕ} (τ : Fin n → ℝ) (f : Fin m → Fin n) :
    (bridgeCorrMatrix τ).submatrix f f = bridgeCorrMatrix (τ ∘ f) :=
  rfl

/-- Diagonal matrix `diag(κ(τ 0), ..., κ(τ (n - 1)))` implementing the basis change
between `η` and `χ` coordinates. -/
def kappaDiagMatrix {n : ℕ} (τ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => kappaFactor (τ i)

/-- Definitional unfolding of `kappaDiagMatrix`. -/
theorem kappaDiagMatrix_def {n : ℕ} (τ : Fin n → ℝ) :
    kappaDiagMatrix τ = Matrix.diagonal fun i => kappaFactor (τ i) :=
  rfl

private def invKappaDiagMatrix {n : ℕ} (τ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => (kappaFactor (τ i))⁻¹

private lemma invKappaDiagMatrix_mul_kappaDiagMatrix {n : ℕ} (τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    invKappaDiagMatrix τ * kappaDiagMatrix τ = 1 := by
  rw [invKappaDiagMatrix, kappaDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · exact inv_mul_cancel₀
      (kappaFactor_pos (abs_lt_one_of_tau_ordered hτ_top hτ_anti hτ_bot i)).ne'
  · rfl

/-- Right-inverse identity `bridgeCorrMatrix τ * (U * B * U) = 1`. -/
theorem bridgeCorrMatrix_mul_conj {n : ℕ} (τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    bridgeCorrMatrix τ * (kappaDiagMatrix τ * precisionMatrixB τ * kappaDiagMatrix τ) = 1 := by
  have hR : bridgeCorrMatrix τ =
      invKappaDiagMatrix τ * invPrecisionMatrixB τ * invKappaDiagMatrix τ := by
    ext i j
    simp only [bridgeCorrMatrix_def, bridgeCorrCoeff_def, invKappaDiagMatrix,
      invPrecisionMatrixB_def, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    ring
  have hUK := invKappaDiagMatrix_mul_kappaDiagMatrix τ hτ_top hτ_anti hτ_bot
  have hinvB := inv_mul_precisionMatrixB τ hτ_top hτ_anti hτ_bot
  rw [hR]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (invKappaDiagMatrix τ) (kappaDiagMatrix τ), hUK, Matrix.one_mul,
    ← Matrix.mul_assoc (invPrecisionMatrixB τ) (precisionMatrixB τ), hinvB, Matrix.one_mul, hUK]

/-- Inverse of the Brownian bridge correlation matrix: `(R)⁻¹ = U * B * U`. -/
theorem bridgeCorrMatrix_inv {n : ℕ} (τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    (bridgeCorrMatrix τ)⁻¹ = kappaDiagMatrix τ * precisionMatrixB τ * kappaDiagMatrix τ :=
  Matrix.inv_eq_right_inv (bridgeCorrMatrix_mul_conj τ hτ_top hτ_anti hτ_bot)

/-- Identification of the Brownian bridge correlation matrix as `(U * B * U)⁻¹`. -/
theorem bridgeCorrMatrix_eq {n : ℕ} (τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    bridgeCorrMatrix τ = (kappaDiagMatrix τ * precisionMatrixB τ * kappaDiagMatrix τ)⁻¹ :=
  (Matrix.inv_eq_left_inv (bridgeCorrMatrix_mul_conj τ hτ_top hτ_anti hτ_bot)).symm

/-- Positive definiteness of the Brownian bridge correlation matrix for ordered `τ`. -/
theorem bridgeCorrMatrix_posDef {n : ℕ} (τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    (bridgeCorrMatrix τ).PosDef := by
  have hB : (precisionMatrixB τ).PosDef := precisionMatrixB_posDef τ hτ_top hτ_anti hτ_bot
  have hmul := bridgeCorrMatrix_mul_conj τ hτ_top hτ_anti hτ_bot
  have hU_T : (kappaDiagMatrix τ)ᵀ = kappaDiagMatrix τ := by
    rw [kappaDiagMatrix_def, Matrix.diagonal_transpose]
  have hmul' : (kappaDiagMatrix τ * precisionMatrixB τ * kappaDiagMatrix τ) *
      bridgeCorrMatrix τ = 1 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_one,
      (bridgeCorrMatrix_isSymm τ).eq, Matrix.transpose_mul, Matrix.transpose_mul,
      hU_T, (precisionMatrixB_isSymm τ).eq]
    simpa only [Matrix.mul_assoc] using hmul
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (bridgeCorrMatrix_isSymm τ) fun x hx => ?_
  set w : Fin n → ℝ := (bridgeCorrMatrix τ).mulVec x
  have hx_eq : x = (kappaDiagMatrix τ * precisionMatrixB τ * kappaDiagMatrix τ).mulVec w := by
    simp only [w, Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec]
  set u : Fin n → ℝ := (kappaDiagMatrix τ).mulVec w
  have hu_ne : u ≠ 0 := fun hu0 => hx <| by
    rw [hx_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (kappaDiagMatrix τ).mulVec ((precisionMatrixB τ).mulVec u) = 0
    rw [hu0, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hdot : x ⬝ᵥ w = u ⬝ᵥ (precisionMatrixB τ).mulVec u := by
    rw [hx_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hU_T]
  simpa only [star_trivial, hdot] using hB.dotProduct_mulVec_pos hu_ne

/-- Exact determinant of the Brownian bridge correlation matrix. -/
theorem bridgeCorrMatrix_det {n : ℕ} (τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    (bridgeCorrMatrix τ).det =
      (2 : ℝ) ^ ((n : ℤ) - 1) * (∏ j : Fin n, (kappaFactor (τ j) ^ 2)⁻¹) *
        ∏ j : Fin (n + 1), deltaTau τ j := by
  have hmul := congrArg Matrix.det (bridgeCorrMatrix_mul_conj τ hτ_top hτ_anti hτ_bot)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_one, kappaDiagMatrix_def,
    Matrix.det_diagonal, precisionMatrixB_det τ hτ_top hτ_anti hτ_bot] at hmul
  have hk_ne : (∏ j : Fin n, kappaFactor (τ j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ =>
      (kappaFactor_pos (abs_lt_one_of_tau_ordered hτ_top hτ_anti hτ_bot j)).ne'
  have hd_ne : (∏ j : Fin (n + 1), deltaTau τ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (deltaTau_pos hτ_top hτ_anti hτ_bot j).ne'
  have h2_ne : (2 : ℝ) ^ ((n : ℤ) - 1) ≠ 0 := zpow_ne_zero _ two_ne_zero
  have hpow : (2 : ℝ) ^ (-(n : ℤ) + 1) = ((2 : ℝ) ^ ((n : ℤ) - 1))⁻¹ := by
    rw [← zpow_neg]; congr 1; ring
  have hsq : (∏ j : Fin n, kappaFactor (τ j)) * (∏ j : Fin n, kappaFactor (τ j)) =
      ∏ j : Fin n, kappaFactor (τ j) ^ 2 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => (sq _).symm
  rw [hpow, Finset.prod_inv_distrib (fun j => deltaTau τ j)] at hmul
  rw [Finset.prod_inv_distrib (fun j => kappaFactor (τ j) ^ 2), ← hsq]
  field_simp [h2_ne, hk_ne, hd_ne] at hmul ⊢
  linarith

end BridgeCorrelation

/-! ### 2. Strip Configuration Accessors -/

section StripConfigAccessors

/-- Rescaled vertical coordinates `τ j = 2 * y j / R` of a strip configuration `c`. -/
def StripConfig.tau {n : ℕ} (c : StripConfig n) (j : Fin n) : ℝ :=
  rescaledY c.R (c.y j)

/-- Definitional unfolding of `StripConfig.tau`. -/
theorem StripConfig.tau_def {n : ℕ} (c : StripConfig n) (j : Fin n) :
    c.tau j = rescaledY c.R (c.y j) :=
  rfl

/-- Upper boundary inequality `c.tau 0 < 1` when `0 < n`. -/
theorem StripConfig.tau_top {n : ℕ} (c : StripConfig n) (hn : 0 < n) :
    c.tau ⟨0, hn⟩ < 1 := by
  rw [StripConfig.tau_def, rescaledY_def, div_lt_one c.hR]
  linarith [c.hy_top hn]

/-- Strict decrease of the rescaled vertical coordinates `c.tau`. -/
theorem StripConfig.tau_strictAnti {n : ℕ} (c : StripConfig n) :
    StrictAnti c.tau := fun _ _ hij =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (c.hy_strictAnti hij) two_pos) c.hR

/-- Lower boundary inequality `-1 < c.tau (n - 1)` when `0 < n`. -/
theorem StripConfig.tau_bot {n : ℕ} (c : StripConfig n) (hn : 0 < n) :
    -1 < c.tau ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [StripConfig.tau_def, rescaledY_def, lt_div_iff₀ c.hR]
  linarith [c.hy_bot hn]

/-- Every rescaled vertical coordinate satisfies `|c.tau j| < 1`. -/
theorem StripConfig.abs_tau_lt_one {n : ℕ} (c : StripConfig n) (j : Fin n) :
    |c.tau j| < 1 :=
  abs_rescaledY_lt_one c.hR (c.abs_y_lt j)

/-- Rescaled horizontal coordinates `η j = x j / corrScale c.R c.m`. -/
def StripConfig.eta {n : ℕ} (c : StripConfig n) (j : Fin n) : ℝ :=
  rescaledX c.R c.m (c.x j)

/-- Definitional unfolding of `StripConfig.eta`. -/
theorem StripConfig.eta_def {n : ℕ} (c : StripConfig n) (j : Fin n) :
    c.eta j = rescaledX c.R c.m (c.x j) :=
  rfl

/-- Normalized horizontal scaling variables `χ j = η j / κ(τ j)`. -/
def StripConfig.chi {n : ℕ} (c : StripConfig n) (j : Fin n) : ℝ :=
  chiVar c.R c.m (c.x j) (c.y j)

/-- Definitional unfolding of `StripConfig.chi`. -/
theorem StripConfig.chi_def {n : ℕ} (c : StripConfig n) (j : Fin n) :
    c.chi j = chiVar c.R c.m (c.x j) (c.y j) :=
  rfl

/-- Brownian bridge correlation matrix associated with a strip configuration `c`. -/
def StripConfig.corrMatrix {n : ℕ} (c : StripConfig n) : Matrix (Fin n) (Fin n) ℝ :=
  bridgeCorrMatrix c.tau

/-- Definitional unfolding of `StripConfig.corrMatrix`. -/
theorem StripConfig.corrMatrix_def {n : ℕ} (c : StripConfig n) :
    c.corrMatrix = bridgeCorrMatrix c.tau :=
  rfl

/-- Positive definiteness of `c.corrMatrix`. -/
theorem StripConfig.corrMatrix_posDef {n : ℕ} (c : StripConfig n) :
    c.corrMatrix.PosDef :=
  bridgeCorrMatrix_posDef c.tau c.tau_top c.tau_strictAnti c.tau_bot

/-- Positive semidefiniteness of `c.corrMatrix`. -/
theorem StripConfig.corrMatrix_posSemidef {n : ℕ} (c : StripConfig n) :
    c.corrMatrix.PosSemidef :=
  c.corrMatrix_posDef.posSemidef

/-- Updating a horizontal coordinate does not change the correlation matrix. -/
@[simp]
theorem StripConfig.corrMatrix_updateX {n : ℕ} (c : StripConfig n) (j : Fin n) (t : ℝ) :
    (c.updateX j t).corrMatrix = c.corrMatrix :=
  rfl

/-- Removing the `j`-th point restricts the correlation matrix to the principal submatrix
indexed by `removeIdx j`. -/
theorem StripConfig.corrMatrix_removePoint {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    (c.removePoint j).corrMatrix = c.corrMatrix.submatrix (removeIdx j) (removeIdx j) :=
  rfl

end StripConfigAccessors

/-! ### 3. Spectral Kernel, Quadratic Form, and Gaussian Evaluation -/

section SpectralKernel

/-- Rapidity spectral kernel `Y_n(θ)` coupling rescaled coordinates `(η, τ)` to rapidities `θ`. -/
def spectralKernel {n : ℕ} (η τ : Fin n → ℝ) (θ : Fin (n + 1) → ℝ) : ℂ :=
  (∏ j : Fin (n + 1), Complex.exp (-(deltaTau τ j * (θ j) ^ 2 / 2 : ℝ))) *
    ∏ j : Fin n, Complex.exp (Complex.I * ((θ j.castSucc - θ j.succ) * η j : ℝ))

/-- Definitional unfolding of `spectralKernel`. -/
theorem spectralKernel_def {n : ℕ} (η τ : Fin n → ℝ) (θ : Fin (n + 1) → ℝ) :
    spectralKernel η τ θ =
      (∏ j : Fin (n + 1), Complex.exp (-(deltaTau τ j * (θ j) ^ 2 / 2 : ℝ))) *
        ∏ j : Fin n, Complex.exp (Complex.I * ((θ j.castSucc - θ j.succ) * η j : ℝ)) :=
  rfl

/-- Rapidity spectral functional `Lbag Ψ Rbag` integrating `Ψ * spectralKernel η τ`
against `(2 * π) ^ (-(n + 1))` with prefactor `2 * √π`. -/
def spectralFunctional {n : ℕ} (η τ : Fin n → ℝ) (Ψ : (Fin (n + 1) → ℝ) → ℂ) : ℂ :=
  ((2 * √Real.pi : ℝ) : ℂ) *
    ∫ θ : Fin (n + 1) → ℝ,
      ((2 * Real.pi : ℝ) ^ (-(n + 1 : ℤ)) : ℂ) * Ψ θ * spectralKernel η τ θ

/-- Definitional unfolding of `spectralFunctional`. -/
theorem spectralFunctional_def {n : ℕ} (η τ : Fin n → ℝ) (Ψ : (Fin (n + 1) → ℝ) → ℂ) :
    spectralFunctional η τ Ψ =
      ((2 * √Real.pi : ℝ) : ℂ) *
        ∫ θ : Fin (n + 1) → ℝ,
          ((2 * Real.pi : ℝ) ^ (-(n + 1 : ℤ)) : ℂ) * Ψ θ * spectralKernel η τ θ :=
  rfl

/-- Augmented horizontal coordinate sequence `(0, η 0, ..., η (n - 1), 0)` on `Fin (n + 2)`. -/
def etaAug {n : ℕ} (η : Fin n → ℝ) (k : Fin (n + 2)) : ℝ :=
  if hk0 : k.val = 0 then 0
  else if hkn : k.val = n + 1 then 0
  else η ⟨k.val - 1, by omega⟩

/-- Definitional unfolding of `etaAug`. -/
theorem etaAug_def {n : ℕ} (η : Fin n → ℝ) (k : Fin (n + 2)) :
    etaAug η k =
      if hk0 : k.val = 0 then 0
      else if hkn : k.val = n + 1 then 0
      else η ⟨k.val - 1, by omega⟩ :=
  rfl

/-- Initial boundary value `etaAug η 0 = 0`. -/
@[simp, grind =]
theorem etaAug_zero {n : ℕ} (η : Fin n → ℝ) : etaAug η 0 = 0 := by
  simp [etaAug_def]

/-- Interior value `etaAug η j.castSucc.succ = η j`. -/
@[simp, grind =]
theorem etaAug_castSucc_succ {n : ℕ} (η : Fin n → ℝ) (j : Fin n) :
    etaAug η j.castSucc.succ = η j := by
  simp [etaAug_def, j.isLt.ne]

/-- Interior value `etaAug η j.succ.castSucc = η j`. -/
theorem etaAug_succ_castSucc {n : ℕ} (η : Fin n → ℝ) (j : Fin n) :
    etaAug η j.succ.castSucc = η j :=
  etaAug_castSucc_succ η j

/-- Terminal boundary value `etaAug η (Fin.last (n + 1)) = 0`. -/
@[simp, grind =]
theorem etaAug_last {n : ℕ} (η : Fin n → ℝ) : etaAug η (Fin.last (n + 1)) = 0 := by
  simp [etaAug_def]

/-- Gaussian quadratic form `B_n(η, τ) = (1 / 2) * ∑ j, (η_j - η_{j+1})^2 / (τ_j - τ_{j+1})`. -/
def quadFormB {n : ℕ} (η τ : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ j : Fin (n + 1), (etaAug η j.castSucc - etaAug η j.succ) ^ 2 / deltaTau τ j

/-- Definitional unfolding of `quadFormB`. -/
theorem quadFormB_def {n : ℕ} (η τ : Fin n → ℝ) :
    quadFormB η τ =
      (1 / 2) * ∑ j : Fin (n + 1), (etaAug η j.castSucc - etaAug η j.succ) ^ 2 / deltaTau τ j :=
  rfl

private lemma sum_precisionMatrixB_mul_etaAug {n : ℕ} (η τ : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, precisionMatrixB τ i j * etaAug η j.succ.castSucc =
      (etaAug η i.succ.castSucc - etaAug η i.castSucc.castSucc) / (2 * deltaTau τ i.castSucc) -
        (etaAug η i.succ.succ - etaAug η i.succ.castSucc) / (2 * deltaTau τ i.succ) := by
  have hsplit : ∀ j : Fin n,
      precisionMatrixB τ i j * etaAug η j.succ.castSucc =
        (if j = i then
          ((2 * deltaTau τ i.castSucc)⁻¹ + (2 * deltaTau τ i.succ)⁻¹) * etaAug η i.succ.castSucc
        else 0) +
        (if j.val + 1 = i.val then -(2 * deltaTau τ i.castSucc)⁻¹ * etaAug η i.castSucc.castSucc
        else 0) +
        (if i.val + 1 = j.val then -(2 * deltaTau τ i.succ)⁻¹ * etaAug η i.succ.succ else 0) := by
    intro j
    rw [precisionMatrixB_def, Matrix.of_apply]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      by_cases hp : j.val + 1 = i.val
      · have hn : ¬(i.val + 1 = j.val) := by omega
        have hm : max i j = i := max_eq_left (Fin.mk_le_mk.mpr (by omega))
        have hf : j.succ.castSucc = i.castSucc.castSucc := Fin.ext (by simp; omega)
        simp [hij, hji, hp, hn, hm, hf]
      · by_cases hn : i.val + 1 = j.val
        · have hm : max i j = j := max_eq_right (Fin.mk_le_mk.mpr (by omega))
          have hmc : (max i j).castSucc = i.succ := Fin.ext (by simp [hm]; omega)
          have hf : j.succ.castSucc = i.succ.succ := Fin.ext (by simp; omega)
          simp [hij, hji, hp, hn, hmc, hf]
        · simp [hij, hji, hp, hn]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s2 : (∑ j : Fin n, if j.val + 1 = i.val then
      -(2 * deltaTau τ i.castSucc)⁻¹ * etaAug η i.castSucc.castSucc else 0) =
      -(2 * deltaTau τ i.castSucc)⁻¹ * etaAug η i.castSucc.castSucc := by
    by_cases hi0 : i.val = 0
    · simp [show ∀ j : Fin n, ¬(j.val + 1 = i.val) from fun j => by omega,
        show i.castSucc.castSucc = 0 from Fin.ext (by simp [hi0])]
    · let j₀ : Fin n := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · simp [j₀, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext (by simp [j₀]; omega)) hj
      · exact fun h => absurd (Finset.mem_univ j₀) h
  have s3 : (∑ j : Fin n, if i.val + 1 = j.val then
      -(2 * deltaTau τ i.succ)⁻¹ * etaAug η i.succ.succ else 0) =
      -(2 * deltaTau τ i.succ)⁻¹ * etaAug η i.succ.succ := by
    by_cases hin : i.val + 1 = n
    · simp [show ∀ j : Fin n, ¬(i.val + 1 = j.val) from fun j => by omega,
        show i.succ.succ = Fin.last (n + 1) from Fin.ext (by simp [hin])]
    · let j₁ : Fin n := ⟨i.val + 1, by omega⟩
      rw [Finset.sum_eq_single j₁]
      · simp [j₁]
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun h => absurd (Fin.ext (by simp [j₁]; omega)) hj
      · exact fun h => absurd (Finset.mem_univ j₁) h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, s2, s3]
  ring

/-- Matrix quadratic-form representation `quadFormB η τ = η ⬝ᵥ (precisionMatrixB τ).mulVec η`. -/
theorem quadFormB_eq_mulVec {n : ℕ} (η τ : Fin n → ℝ) :
    quadFormB η τ = η ⬝ᵥ (precisionMatrixB τ).mulVec η := by
  have hdot : η ⬝ᵥ (precisionMatrixB τ).mulVec η =
      ∑ i : Fin n, etaAug η i.succ.castSucc *
        ∑ j : Fin n, precisionMatrixB τ i j * etaAug η j.succ.castSucc := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [etaAug_succ_castSucc, Matrix.mulVec]
    exact congrArg (η i * ·) (Finset.sum_congr rfl fun j _ => by rw [etaAug_succ_castSucc])
  rw [hdot]
  simp_rw [sum_precisionMatrixB_mul_etaAug, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin n, etaAug η i.succ.castSucc *
      ((etaAug η i.succ.castSucc - etaAug η i.castSucc.castSucc) /
        (2 * deltaTau τ i.castSucc))) =
      ∑ m : Fin (n + 1), etaAug η m.succ *
        ((etaAug η m.succ - etaAug η m.castSucc) / (2 * deltaTau τ m)) := by
    rw [Fin.sum_univ_castSucc (f := fun m : Fin (n + 1) =>
      etaAug η m.succ * ((etaAug η m.succ - etaAug η m.castSucc) / (2 * deltaTau τ m)))]
    simp [show (Fin.last n).succ = Fin.last (n + 1) from rfl]
  have h2 : (∑ i : Fin n, etaAug η i.succ.castSucc *
      ((etaAug η i.succ.succ - etaAug η i.succ.castSucc) / (2 * deltaTau τ i.succ))) =
      ∑ m : Fin (n + 1), etaAug η m.castSucc *
        ((etaAug η m.succ - etaAug η m.castSucc) / (2 * deltaTau τ m)) := by
    rw [Fin.sum_univ_succ (f := fun m : Fin (n + 1) =>
      etaAug η m.castSucc * ((etaAug η m.succ - etaAug η m.castSucc) / (2 * deltaTau τ m)))]
    simp [show (0 : Fin (n + 1)).castSucc = 0 from rfl]
  rw [h1, h2, ← Finset.sum_sub_distrib, quadFormB_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Quadratic form expressed in normalized coordinates `χ j = η j / κ(τ j)` and
`(bridgeCorrMatrix τ)⁻¹`. -/
theorem quadFormB_eq_chi_mulVec {n : ℕ} (η τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    quadFormB η τ =
      (fun j => η j / kappaFactor (τ j)) ⬝ᵥ
        (bridgeCorrMatrix τ)⁻¹.mulVec (fun j => η j / kappaFactor (τ j)) := by
  let χ : Fin n → ℝ := fun j => η j / kappaFactor (τ j)
  have hUχ : (kappaDiagMatrix τ).mulVec χ = η := by
    ext j; simp only [kappaDiagMatrix_def, Matrix.mulVec_diagonal, χ]
    exact mul_div_cancel₀ (η j)
      (kappaFactor_pos (abs_lt_one_of_tau_ordered hτ_top hτ_anti hτ_bot j)).ne'
  have hU_T : (kappaDiagMatrix τ)ᵀ = kappaDiagMatrix τ := by
    rw [kappaDiagMatrix_def, Matrix.diagonal_transpose]
  rw [quadFormB_eq_mulVec, bridgeCorrMatrix_inv τ hτ_top hτ_anti hτ_bot]
  change η ⬝ᵥ (precisionMatrixB τ).mulVec η =
    χ ⬝ᵥ (kappaDiagMatrix τ * precisionMatrixB τ * kappaDiagMatrix τ).mulVec χ
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUχ]
  symm; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hU_T, hUχ]

/-- Normalization factor `N_n(τ)` appearing in the Gaussian evaluation of `spectralFunctional`. -/
def normFactorN {n : ℕ} (τ : Fin n → ℝ) : ℝ :=
  2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) *
    ∏ j : Fin (n + 1), (deltaTau τ j) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `normFactorN`. -/
theorem normFactorN_def {n : ℕ} (τ : Fin n → ℝ) :
    normFactorN τ =
      2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) *
        ∏ j : Fin (n + 1), (deltaTau τ j) ^ (-(1 / 2 : ℝ)) :=
  rfl

private lemma spectralKernel_eq_prod {n : ℕ} (η τ : Fin n → ℝ) (θ : Fin (n + 1) → ℝ) :
    spectralKernel η τ θ =
      ∏ k : Fin (n + 1),
        Complex.exp (Complex.I * ((etaAug η k.succ - etaAug η k.castSucc : ℝ) : ℂ) *
            (θ k : ℂ)) *
          Complex.exp (-((deltaTau τ k / 2 : ℝ) : ℂ) * (θ k : ℂ) ^ 2) := by
  have hsum : (∑ j : Fin n, (θ j.castSucc - θ j.succ) * η j) =
      ∑ k : Fin (n + 1), (etaAug η k.succ - etaAug η k.castSucc) * θ k := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin n, θ j.castSucc * η j) = ∑ k : Fin (n + 1), etaAug η k.succ * θ k := by
      rw [Fin.sum_univ_castSucc (f := fun k : Fin (n + 1) => etaAug η k.succ * θ k),
        show (Fin.last n).succ = Fin.last (n + 1) from rfl, etaAug_last, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [etaAug_castSucc_succ, mul_comm]
    have h2 : (∑ j : Fin n, θ j.succ * η j) = ∑ k : Fin (n + 1), etaAug η k.castSucc * θ k := by
      rw [Fin.sum_univ_succ (f := fun k : Fin (n + 1) => etaAug η k.castSucc * θ k),
        show (0 : Fin (n + 1)).castSucc = 0 from rfl, etaAug_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun j _ => by rw [etaAug_succ_castSucc, mul_comm]
    rw [h1, h2]
  have hexp_phase :
      (∏ j : Fin n, Complex.exp (Complex.I * ((θ j.castSucc - θ j.succ) * η j : ℝ))) =
      ∏ k : Fin (n + 1),
        Complex.exp (Complex.I * ((etaAug η k.succ - etaAug η k.castSucc : ℝ) : ℂ) *
          (θ k : ℂ)) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum]
    congr 1
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [spectralKernel_def, hexp_phase, mul_comm, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => by congr 2; push_cast; ring

/-- Exact `(n + 1)`-fold Gaussian evaluation `Lbag 1 Rbag = N_n * exp (-B_n)`. -/
theorem spectralFunctional_one {n : ℕ} (η τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    spectralFunctional η τ (fun _ => 1) =
      ((normFactorN τ * Real.exp (-quadFormB η τ) : ℝ) : ℂ) := by
  rw [spectralFunctional_def]
  simp_rw [mul_one, integral_const_mul, spectralKernel_eq_prod]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (E := fun _ : Fin (n + 1) => ℝ)
    (f := fun k x =>
      Complex.exp (Complex.I * ((etaAug η k.succ - etaAug η k.castSucc : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (-((deltaTau τ k / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2))]
  have h1d : ∀ k : Fin (n + 1),
      (∫ x : ℝ,
          Complex.exp (Complex.I * ((etaAug η k.succ - etaAug η k.castSucc : ℝ) : ℂ) * (x : ℂ)) *
            Complex.exp (-((deltaTau τ k / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)) =
        (((2 * Real.pi) ^ (1 / 2 : ℝ) * (deltaTau τ k) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((etaAug η k.castSucc - etaAug η k.succ) ^ 2 /
              (2 * deltaTau τ k))) : ℝ) : ℂ) := fun k => by
    have hd_pos : 0 < deltaTau τ k := deltaTau_pos hτ_top hτ_anti hτ_bot k
    rw [fourierIntegral_gaussian (by simpa using half_pos hd_pos),
      show (Real.pi : ℂ) / ((deltaTau τ k / 2 : ℝ) : ℂ) = ((2 * Real.pi / deltaTau τ k : ℝ) : ℂ)
        by push_cast; field_simp [hd_pos.ne'],
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity),
      show Complex.exp (-((etaAug η k.succ - etaAug η k.castSucc : ℝ) : ℂ) ^ 2 /
            (4 * ((deltaTau τ k / 2 : ℝ) : ℂ))) =
          ((Real.exp (-((etaAug η k.castSucc - etaAug η k.succ) ^ 2 /
            (2 * deltaTau τ k))) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [hd_pos.ne']; ring,
      ← Complex.ofReal_mul]
    congr 1
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hd_pos.le),
      Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
  simp_rw [h1d]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2pi_pow : (2 * Real.pi) ^ (-(n + 1 : ℤ)) * ((2 * Real.pi) ^ (1 / 2 : ℝ)) ^ (n + 1) =
      (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) := by
    rw [← Real.rpow_intCast _ (-(n + 1 : ℤ)), ← Real.rpow_natCast _ (n + 1),
      ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    congr 1; push_cast; ring
  have hexp_prod : (∏ k : Fin (n + 1),
      Real.exp (-((etaAug η k.castSucc - etaAug η k.succ) ^ 2 / (2 * deltaTau τ k)))) =
      Real.exp (-quadFormB η τ) := by
    rw [← Real.exp_sum, quadFormB_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ => by ring)
  rw [hexp_prod, normFactorN_def]
  linear_combination
    2 * √Real.pi * (∏ x : Fin (n + 1), deltaTau τ x ^ (-(1 / 2 : ℝ))) *
      Real.exp (-quadFormB η τ) * h2pi_pow

end SpectralKernel

/-! ### 4. Joint Passage Probability, Brownian Bridge, and Heat-Kernel Ratio -/

section PassageProbability

/-- Joint Brownian-bridge passage probability density `P_n` for a strip configuration `c`. -/
def passageProb {n : ℕ} (c : StripConfig n) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) / 2) / ((corrScale c.R c.m) ^ n * ∏ j : Fin n, kappaFactor (c.tau j)) *
    TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix
      (WithLp.toLp 2 fun j => √2 * c.chi j)

/-- Definitional unfolding of `passageProb`. -/
theorem passageProb_def {n : ℕ} (c : StripConfig n) :
    passageProb c =
      (2 : ℝ) ^ ((n : ℝ) / 2) / ((corrScale c.R c.m) ^ n * ∏ j : Fin n, kappaFactor (c.tau j)) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix
          (WithLp.toLp 2 fun j => √2 * c.chi j) :=
  rfl

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    ⟪WithLp.toLp 2 v, A.toEuclideanLin (WithLp.toLp 2 v)⟫ = v ⬝ᵥ A.mulVec v := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm (A.mulVec v i) (v i)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Explicit Gaussian form `P_n = λ ^ (-n) * N_n * exp (-B_n)`. -/
theorem passageProb_eq_normFactor_exp {n : ℕ} (c : StripConfig n) :
    passageProb c =
      (corrScale c.R c.m) ^ (-(n : ℤ)) * normFactorN c.tau *
        Real.exp (-quadFormB c.eta c.tau) := by
  have hlam_pos : 0 < corrScale c.R c.m := corrScale_pos c.hR c.hm
  have hk_pos : ∀ j : Fin n, 0 < kappaFactor (c.tau j) := fun j =>
    kappaFactor_pos (c.abs_tau_lt_one j)
  have hd_pos : ∀ j : Fin (n + 1), 0 < deltaTau c.tau j := fun j =>
    deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot j
  let K : ℝ := ∏ j : Fin n, kappaFactor (c.tau j)
  let D : ℝ := ∏ j : Fin (n + 1), (deltaTau c.tau j) ^ (-(1 / 2 : ℝ))
  have hexp : ⟪WithLp.toLp 2 (fun j => √2 * c.chi j) - 0,
      c.corrMatrix⁻¹.toEuclideanLin (WithLp.toLp 2 (fun j => √2 * c.chi j) - 0)⟫ / 2 =
      quadFormB c.eta c.tau := by
    rw [sub_zero, inner_toEuclideanLin_eq_dotProduct]
    have hchi : (fun j : Fin n => c.eta j / kappaFactor (c.tau j)) = c.chi := by ext j; rfl
    rw [quadFormB_eq_chi_mulVec c.eta c.tau c.tau_top c.tau_strictAnti c.tau_bot, hchi]
    change (√2 • c.chi) ⬝ᵥ c.corrMatrix⁻¹.mulVec (√2 • c.chi) / 2 =
      c.chi ⬝ᵥ c.corrMatrix⁻¹.mulVec c.chi
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt two_pos.le, mul_div_cancel_left₀ _ two_ne_zero]
  have hdet_rpow : c.corrMatrix.det ^ (-(1 : ℝ) / 2) =
      (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) * K * D := by
    rw [StripConfig.corrMatrix_def,
      bridgeCorrMatrix_det c.tau c.tau_top c.tau_strictAnti c.tau_bot]
    have h1 : 0 ≤ (2 : ℝ) ^ ((n : ℤ) - 1) := by positivity
    have h2 : 0 ≤ ∏ j : Fin n, (kappaFactor (c.tau j) ^ 2)⁻¹ :=
      Finset.prod_nonneg fun j _ => inv_nonneg.mpr (sq_nonneg _)
    have h3 : 0 ≤ ∏ j : Fin (n + 1), deltaTau c.tau j :=
      Finset.prod_nonneg fun j _ => (hd_pos j).le
    rw [Real.mul_rpow (mul_nonneg h1 h2) h3, Real.mul_rpow h1 h2,
      finset_prod_rpow _ _ _ fun j _ => inv_nonneg.mpr (sq_nonneg _),
      finset_prod_rpow _ _ _ fun j _ => (hd_pos j).le]
    have hp1 : ((2 : ℝ) ^ ((n : ℤ) - 1)) ^ (-(1 : ℝ) / 2) = (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) := by
      rw [← Real.rpow_intCast (2 : ℝ) ((n : ℤ) - 1), ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; ring
    have hp2 : (∏ j : Fin n, ((kappaFactor (c.tau j) ^ 2)⁻¹) ^ (-(1 : ℝ) / 2)) = K :=
      Finset.prod_congr rfl fun j _ => by
        rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_neg (sq_nonneg _), neg_div, neg_neg,
          ← Real.rpow_natCast (kappaFactor (c.tau j)) 2, ← Real.rpow_mul (hk_pos j).le]
        norm_num
    have hp3 : (∏ j : Fin (n + 1), (deltaTau c.tau j) ^ (-(1 : ℝ) / 2)) = D :=
      Finset.prod_congr rfl fun _ _ => by congr 1; ring
    rw [hp1, hp2, hp3]
  have hconst : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) *
      (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) =
      2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) := by
    have h2l : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-((n : ℝ) - 1) / 2) = (2 : ℝ) ^ (1 / 2 : ℝ) :=
      by rw [← Real.rpow_add two_pos]; congr 1; ring
    have h2pi_r : (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ))) := by
      rw [show -(n + 1 : ℝ) / 2 = -(n : ℝ) / 2 + -(1 / 2 : ℝ) by ring,
        Real.rpow_add (by positivity),
        Real.mul_rpow (z := -(1 / 2 : ℝ)) two_pos.le Real.pi_pos.le]
    have h2r : (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
            (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add two_pos]; norm_num
    have hpir : Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add Real.pi_pos]; norm_num
    rw [h2pi_r, Real.sqrt_eq_rpow]
    linear_combination
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * (h2l - h2r) -
      (2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(n : ℝ) / 2) * hpir
  rw [passageProb_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, neg_div 2 ⟪_, _⟫, hexp, hdet_rpow, normFactorN_def,
    zpow_neg, zpow_natCast]
  have hK_c : K⁻¹ * K = 1 :=
    inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ => (hk_pos j).ne')
  change (2 : ℝ) ^ ((n : ℝ) / 2) / (corrScale c.R c.m ^ n * K) *
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ((2 : ℝ) ^ (-((n : ℝ) - 1) / 2) * K * D) *
        Real.exp (-quadFormB c.eta c.tau)) =
    (corrScale c.R c.m ^ n)⁻¹ * (2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) * D) *
      Real.exp (-quadFormB c.eta c.tau)
  rw [div_eq_mul_inv, mul_inv]
  linear_combination (corrScale c.R c.m ^ n)⁻¹ * D * Real.exp (-quadFormB c.eta c.tau) *
    (K⁻¹ * K * hconst + 2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) * hK_c)

/-- Fundamental bridge between the spectral functional and the joint passage probability:
`Lbag 1 Rbag = λ ^ n * P_n`. -/
theorem spectralFunctional_one_eq_passageProb {n : ℕ} (c : StripConfig n) :
    spectralFunctional c.eta c.tau (fun _ => 1) =
      (((corrScale c.R c.m) ^ n * passageProb c : ℝ) : ℂ) := by
  rw [spectralFunctional_one c.eta c.tau c.tau_top c.tau_strictAnti c.tau_bot,
    passageProb_eq_normFactor_exp c]
  congr 1
  have hlam_ne : corrScale c.R c.m ^ n ≠ 0 := pow_ne_zero n (corrScale_pos c.hR c.hm).ne'
  rw [zpow_neg, zpow_natCast, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]

/-- Strict positivity of the joint passage probability density. -/
theorem passageProb_pos {n : ℕ} (c : StripConfig n) : 0 < passageProb c := by
  rw [passageProb_def]
  have hlam : 0 < corrScale c.R c.m ^ n := pow_pos (corrScale_pos c.hR c.hm) n
  have hk : 0 < ∏ j : Fin n, kappaFactor (c.tau j) :=
    Finset.prod_pos fun j _ => kappaFactor_pos (c.abs_tau_lt_one j)
  exact mul_pos (div_pos (by positivity) (mul_pos hlam hk))
    (TauCeti.Probability.multivariateGaussianPDFReal_pos c.corrMatrix_posDef.det_pos 0 _)

/-- Nonnegativity of the joint passage probability density. -/
theorem passageProb_nonneg {n : ℕ} (c : StripConfig n) : 0 ≤ passageProb c :=
  (passageProb_pos c).le

/-- Explicit one-point passage probability density
`P_1(x, y) = 1 / (√π * κ * λ) * exp (-χ ^ 2)`. -/
theorem passageProb_one (c : StripConfig 1) :
    passageProb c =
      1 / (√Real.pi * kappaFactor (c.tau 0) * corrScale c.R c.m) *
        Real.exp (-(c.chi 0) ^ 2) := by
  have hR1 : c.corrMatrix = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [StripConfig.corrMatrix_def, bridgeCorrMatrix_def,
      bridgeCorrCoeff_self (c.abs_tau_lt_one 0)]
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  rw [passageProb_def, hR1, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, Matrix.det_one, h1inv, sub_zero, inner_toEuclideanLin_eq_dotProduct,
    Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Fin.prod_univ_one, pow_one,
    Real.one_rpow, mul_one]
  have hsq : -(√2 * c.chi 0 * (√2 * c.chi 0)) / 2 = -(c.chi 0) ^ 2 := by
    rw [show √2 * c.chi 0 * (√2 * c.chi 0) = (√2 * √2) * c.chi 0 ^ 2 by ring,
      Real.mul_self_sqrt two_pos.le]; ring
  rw [hsq, ← mul_assoc]
  congr 1
  have h2pi : (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (√2 * √Real.pi)⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow two_pos.le Real.pi_pos.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rw [Nat.cast_one, ← Real.sqrt_eq_rpow, h2pi]
  field_simp [(corrScale_pos c.hR c.hm).ne', (kappaFactor_pos (c.abs_tau_lt_one 0)).ne',
    Real.sqrt_ne_zero'.mpr two_pos, Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- Explicit two-point passage probability density `P_2(x₁, y₁; x₂, y₂)`. -/
theorem passageProb_two (c : StripConfig 2) :
    passageProb c =
      1 / (Real.pi * corrScale c.R c.m ^ 2 *
          √(2 * (1 - c.tau 0) * (c.tau 0 - c.tau 1) * (1 + c.tau 1))) *
        Real.exp (-(1 / 2 : ℝ) *
          (c.eta 0 ^ 2 / (1 - c.tau 0) + (c.eta 0 - c.eta 1) ^ 2 / (c.tau 0 - c.tau 1) +
            c.eta 1 ^ 2 / (1 + c.tau 1))) := by
  have hd0 : deltaTau c.tau 0 = 1 - c.tau 0 := by simp [deltaTau_def, tauAug_def]
  have hd1 : deltaTau c.tau 1 = c.tau 0 - c.tau 1 := by simp [deltaTau_def, tauAug_def]
  have hd2 : deltaTau c.tau 2 = 1 + c.tau 1 := by simp [deltaTau_def, tauAug_def]; ring
  have hd0_p : 0 < 1 - c.tau 0 := hd0 ▸ deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot 0
  have hd1_p : 0 < c.tau 0 - c.tau 1 := hd1 ▸ deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot 1
  have hd2_p : 0 < 1 + c.tau 1 := hd2 ▸ deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot 2
  have hB : quadFormB c.eta c.tau =
      (1 / 2 : ℝ) * (c.eta 0 ^ 2 / (1 - c.tau 0) +
        (c.eta 0 - c.eta 1) ^ 2 / (c.tau 0 - c.tau 1) + c.eta 1 ^ 2 / (1 + c.tau 1)) := by
    rw [quadFormB_def, Fin.sum_univ_three, hd0, hd1, hd2]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, etaAug_def,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ, Fin.val_castSucc, ↓reduceDIte]
    norm_num
  rw [passageProb_eq_normFactor_exp c, hB, normFactorN_def, Fin.prod_univ_three, hd0, hd1, hd2,
    ← neg_mul]
  congr 1
  have h2pi3 : (2 * Real.pi) ^ (-((2 : ℕ) + 1 : ℝ) / 2) = (2 * Real.pi * √2 * √Real.pi)⁻¹ := by
    rw [show -((2 : ℕ) + 1 : ℝ) / 2 = -((1 : ℝ) + (1 / 2 : ℝ)) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul two_pos.le]; ring
  have hsq : √(2 * (1 - c.tau 0) * (c.tau 0 - c.tau 1) * (1 + c.tau 1)) =
      √2 * √(1 - c.tau 0) * √(c.tau 0 - c.tau 1) * √(1 + c.tau 1) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
  rw [h2pi3, hsq, Real.rpow_neg hd0_p.le, Real.rpow_neg hd1_p.le, Real.rpow_neg hd2_p.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, zpow_neg, zpow_natCast]
  field_simp [(corrScale_pos c.hR c.hm).ne', Real.pi_pos.ne',
    Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr two_pos,
    Real.sqrt_ne_zero'.mpr hd0_p, Real.sqrt_ne_zero'.mpr hd1_p, Real.sqrt_ne_zero'.mpr hd2_p]

/-- Heat-kernel transition ratio representation of the joint passage probability density. -/
theorem passageProb_eq_heatKernel_ratio {n : ℕ} (c : StripConfig n) {D T : ℝ}
    (hD : 0 < D) (hT : 0 < T) (hDT : D * T = corrScale c.R c.m ^ 2) :
    let tAug : Fin (n + 2) → ℝ := fun k => T * (1 + tauAug c.tau k) / 2
    let xAug : Fin (n + 2) → ℝ := fun k => corrScale c.R c.m * etaAug c.eta k
    passageProb c =
      (∏ j : Fin (n + 1),
        ProbabilityTheory.brownianHeatKernel (2 * D * (tAug j.castSucc - tAug j.succ))
          (xAug j.castSucc - xAug j.succ)) /
      ProbabilityTheory.brownianHeatKernel (2 * D * T) 0 := by
  intro tAug xAug
  have hlam_pos : 0 < corrScale c.R c.m := corrScale_pos c.hR c.hm
  have hdt : ∀ j : Fin (n + 1),
      2 * D * (tAug j.castSucc - tAug j.succ) = corrScale c.R c.m ^ 2 * deltaTau c.tau j :=
    fun j => by
      rw [deltaTau_def]; dsimp only [tAug]
      linear_combination (tauAug c.tau j.castSucc - tauAug c.tau j.succ) * hDT
  have hden : ProbabilityTheory.brownianHeatKernel (2 * D * T) 0 =
      (2 * corrScale c.R c.m * √Real.pi)⁻¹ := by
    rw [ProbabilityTheory.brownianHeatKernel_eq_of_pos (by positivity),
      show 2 * Real.pi * (2 * D * T) = (2 * corrScale c.R c.m) ^ 2 * Real.pi by
        rw [mul_assoc 2 D T, hDT]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    simp
  have hnum : ∀ j : Fin (n + 1),
      ProbabilityTheory.brownianHeatKernel (2 * D * (tAug j.castSucc - tAug j.succ))
        (xAug j.castSucc - xAug j.succ) =
      (corrScale c.R c.m)⁻¹ * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        (deltaTau c.tau j) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((etaAug c.eta j.castSucc - etaAug c.eta j.succ) ^ 2 /
          (2 * deltaTau c.tau j))) := fun j => by
    have hd_pos : 0 < deltaTau c.tau j := deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot j
    have hdx : xAug j.castSucc - xAug j.succ =
        corrScale c.R c.m * (etaAug c.eta j.castSucc - etaAug c.eta j.succ) := by
      dsimp only [xAug]; ring
    rw [hdt j, hdx, ProbabilityTheory.brownianHeatKernel_eq_of_pos (by positivity)]
    congr 1
    · rw [show 2 * Real.pi * (corrScale c.R c.m ^ 2 * deltaTau c.tau j) =
            corrScale c.R c.m ^ 2 * (2 * Real.pi * deltaTau c.tau j) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam_pos.le, Real.sqrt_mul (by positivity),
        mul_inv, mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_neg (by positivity), ← Real.rpow_neg hd_pos.le, mul_assoc]
    · congr 1; field_simp [hlam_pos.ne', hd_pos.ne']
  simp_rw [hnum, hden, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have h2pi_prod : ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) ^ (n + 1) =
      (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast _ (n + 1), ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hexp_prod : (∏ j : Fin (n + 1),
      Real.exp (-((etaAug c.eta j.castSucc - etaAug c.eta j.succ) ^ 2 /
        (2 * deltaTau c.tau j)))) = Real.exp (-quadFormB c.eta c.tau) := by
    rw [← Real.exp_sum, quadFormB_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ => by ring)
  rw [h2pi_prod, hexp_prod, passageProb_eq_normFactor_exp c, normFactorN_def,
    div_inv_eq_mul, inv_pow, zpow_neg, zpow_natCast, pow_succ]
  field_simp [hlam_pos.ne']

/-- Normalized covariance of a Brownian bridge on `[0, T]` at times
`sᵢ = T * (1 + τᵢ) / 2` equals `bridgeCorrCoeff τ₁ τ₂`. -/
theorem covariance_brownianBridge_eq_bridgeCorr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {T : ℝ≥0} (hT : 0 < T) {τ₁ τ₂ : ℝ} (h₁ : |τ₁| < 1) (h₂ : |τ₂| < 1) :
    let s₁ : ℝ≥0 := ⟨(T : ℝ) * (1 + τ₁) / 2, by nlinarith [T.coe_nonneg, (abs_lt.mp h₁).1]⟩
    let s₂ : ℝ≥0 := ⟨(T : ℝ) * (1 + τ₂) / 2, by nlinarith [T.coe_nonneg, (abs_lt.mp h₂).1]⟩
    cov[brownianBridge T W s₁, brownianBridge T W s₂; P] /
        √(Var[brownianBridge T W s₁; P] * Var[brownianBridge T W s₂; P]) =
      bridgeCorrCoeff τ₁ τ₂ := by
  intro s₁ s₂
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hle_T : ∀ {τ : ℝ} (h : |τ| < 1),
      (⟨(T : ℝ) * (1 + τ) / 2, by nlinarith [T.coe_nonneg, (abs_lt.mp h).1]⟩ : ℝ≥0) ≤ T :=
    fun h => by change (T : ℝ) * (1 + _) / 2 ≤ (T : ℝ); nlinarith [(abs_lt.mp h).2]
  have hvar : ∀ {τ : ℝ} (h : |τ| < 1),
      Var[brownianBridge T W
        ⟨(T : ℝ) * (1 + τ) / 2, by nlinarith [T.coe_nonneg, (abs_lt.mp h).1]⟩; P] =
        (T : ℝ) / 4 * kappaFactor τ ^ 2 := fun {τ} h => by
    let s : ℝ≥0 := ⟨(T : ℝ) * (1 + τ) / 2, by nlinarith [T.coe_nonneg, (abs_lt.mp h).1]⟩
    have hm := (memLp_brownianBridge hW T s (by simp : (2 : ℝ≥0∞) ≠ ∞)).aestronglyMeasurable
    rw [← ProbabilityTheory.covariance_self hm.aemeasurable,
      ProbabilityTheory.covariance_brownianBridge_of_le hW hT (hle_T h) (hle_T h),
      min_self, kappaFactor_sq h.le]
    change (T : ℝ) * (1 + τ) / 2 - ((T : ℝ) * (1 + τ) / 2) * ((T : ℝ) * (1 + τ) / 2) / (T : ℝ) = _
    field_simp [hT_pos.ne']; ring
  have hcov : cov[brownianBridge T W s₁, brownianBridge T W s₂; P] =
      (T : ℝ) / 4 * ((1 - max τ₁ τ₂) * (1 + min τ₁ τ₂)) := by
    rw [ProbabilityTheory.covariance_brownianBridge_of_le hW hT (hle_T h₁) (hle_T h₂)]
    change min ((T : ℝ) * (1 + τ₁) / 2) ((T : ℝ) * (1 + τ₂) / 2) -
        ((T : ℝ) * (1 + τ₁) / 2) * ((T : ℝ) * (1 + τ₂) / 2) / (T : ℝ) = _
    rcases le_total τ₁ τ₂ with hle | hle
    · rw [min_eq_left (by nlinarith : (T : ℝ) * (1 + τ₁) / 2 ≤ (T : ℝ) * (1 + τ₂) / 2),
        max_eq_right hle, min_eq_left hle]; field_simp [hT_pos.ne']; ring
    · rw [min_eq_right (by nlinarith : (T : ℝ) * (1 + τ₂) / 2 ≤ (T : ℝ) * (1 + τ₁) / 2),
        max_eq_left hle, min_eq_right hle]; field_simp [hT_pos.ne']; ring
  have hden : √(Var[brownianBridge T W s₁; P] * Var[brownianBridge T W s₂; P]) =
      (T : ℝ) / 4 * (kappaFactor τ₁ * kappaFactor τ₂) := by
    rw [hvar h₁, hvar h₂,
      show (T : ℝ) / 4 * kappaFactor τ₁ ^ 2 * ((T : ℝ) / 4 * kappaFactor τ₂ ^ 2) =
          ((T : ℝ) / 4 * (kappaFactor τ₁ * kappaFactor τ₂)) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg (by positivity)
        (mul_nonneg (kappaFactor_pos h₁).le (kappaFactor_pos h₂).le))]
  rw [hcov, hden, bridgeCorrCoeff_def, mul_div_mul_left _ _ (by positivity)]

private lemma integral_passageProb_mul {n : ℕ} (c : StripConfig n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ u : Fin n → ℝ,
        passageProb { c with x := u } *
          f (WithLp.toLp 2 fun j => √2 / (corrScale c.R c.m * kappaFactor (c.tau j)) * u j)) =
      ∫ w : EuclideanSpace ℝ (Fin n),
        f w ∂(ProbabilityTheory.multivariateGaussian 0 c.corrMatrix) := by
  let a : Fin n → ℝ := fun j => √2 / (corrScale c.R c.m * kappaFactor (c.tau j))
  have ha_pos : ∀ j, 0 < a j := fun j =>
    div_pos (Real.sqrt_pos.mpr two_pos)
      (mul_pos (corrScale_pos c.hR c.hm) (kappaFactor_pos (c.abs_tau_lt_one j)))
  have hprod_pos : 0 < ∏ j : Fin n, a j := Finset.prod_pos fun j _ => ha_pos j
  have hprod_a : (∏ j : Fin n, a j) =
      (2 : ℝ) ^ ((n : ℝ) / 2) /
        ((corrScale c.R c.m) ^ n * ∏ j : Fin n, kappaFactor (c.tau j)) := by
    simp only [a, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' (Matrix.diagonal a)
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toFun := fun u j => a j * u j
      invFun := fun v j => (a j)⁻¹ * v j
      left_inv := fun u => by ext j; simp [(ha_pos j).ne']
      right_inv := fun v => by ext j; simp [(ha_pos j).ne']
      measurable_toFun := measurable_pi_iff.mpr fun j =>
        measurable_const.mul (measurable_pi_apply j)
      measurable_invFun := measurable_pi_iff.mpr fun j =>
        measurable_const.mul (measurable_pi_apply j) }
  have hLe : (L : (Fin n → ℝ) → (Fin n → ℝ)) = e := by
    ext u j; simp [L, e, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hdetL : LinearMap.det L = ∏ j : Fin n, a j := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have hmap : Measure.map e (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal (∏ j : Fin n, a j)⁻¹ • (volume : Measure (Fin n → ℝ)) := by
    rw [← hLe, Real.map_linearMap_volume_pi_eq_smul_volume_pi (hdetL ▸ hprod_pos.ne'),
      hdetL, abs_of_pos (inv_pos.mpr hprod_pos)]
  let g : (Fin n → ℝ) → ℝ := fun v =>
    TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix (WithLp.toLp 2 v) *
      f (WithLp.toLp 2 v)
  have hfn : ∀ u : Fin n → ℝ,
      passageProb { c with x := u } * f (WithLp.toLp 2 fun j => a j * u j) =
        (∏ j : Fin n, a j) * g (e u) := fun u => by
    have hchi : (fun j : Fin n => √2 * ({ c with x := u } : StripConfig n).chi j) = e u := by
      ext j; change √2 * (u j / corrScale c.R c.m / kappaFactor (c.tau j)) = a j * u j
      simp only [a]; ring
    change (2 : ℝ) ^ ((n : ℝ) / 2) /
        ((corrScale c.R c.m) ^ n * ∏ j : Fin n, kappaFactor (c.tau j)) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix
          (WithLp.toLp 2 fun j => √2 * ({ c with x := u } : StripConfig n).chi j) *
        f (WithLp.toLp 2 (e u)) = _
    rw [← hprod_a, hchi, mul_assoc]
  change (∫ u : Fin n → ℝ, passageProb { c with x := u } *
      f (WithLp.toLp 2 fun j => a j * u j)) = _
  simp_rw [hfn]
  rw [integral_const_mul, ← MeasureTheory.integral_map_equiv e g, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hprod_pos.le), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hprod_pos.ne', one_mul]
  have hmp := (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin n) =>
      TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix w * f w)
  change (∫ v : Fin n → ℝ,
      TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix (WithLp.toLp 2 v) *
        f (WithLp.toLp 2 v)) = _
  rw [hmp, TauCeti.Probability.multivariateGaussian_eq_withDensity c.corrMatrix_posDef 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 c.corrMatrix)
      (ae_of_all _ fun w => TauCeti.Probability.multivariateGaussianPDF_lt_top 0 c.corrMatrix w)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul]

/-- Unit normalization of the `n`-point joint passage probability density. -/
theorem integral_passageProb_eq_one {n : ℕ} (c : StripConfig n) :
    ∫ x : Fin n → ℝ, passageProb { c with x := x } = 1 := by
  have h := integral_passageProb_mul c (fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one] at h
  exact h

private def finAug {n : ℕ} (a b : ℝ) (f : Fin n → ℝ) (k : Fin (n + 2)) : ℝ :=
  if hk0 : k.val = 0 then a
  else if hkn : k.val = n + 1 then b
  else f ⟨k.val - 1, by omega⟩

private lemma finAug_removePoint {n : ℕ} (a b : ℝ) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (m : Fin (n + 2)) :
    finAug a b (f ∘ j.succAbove) m = finAug a b f (j.succ.castSucc.succAbove m) := by
  by_cases hm0 : m.val = 0
  · have hm : m = 0 := Fin.ext hm0; subst hm
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ j.val))]
    simp [finAug]
  · by_cases hmn : m.val = n + 1
    · have hm : m = Fin.last (n + 1) := Fin.ext hmn; subst hm
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by simp; omega))]
      simp [finAug]
    · let k : Fin n := ⟨m.val - 1, by omega⟩
      have hm : m = k.castSucc.succ := Fin.ext (by simp [k]; omega)
      rw [hm]
      by_cases hkj : k.castSucc < j
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hkj))]
        simp [finAug, k.isLt.ne, show k.val ≠ n + 1 by omega,
          Fin.succAbove_of_castSucc_lt _ _ hkj]; rfl
      · have hle : j ≤ k.castSucc := not_lt.mp hkj
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (Nat.succ_le_succ hle))]
        simp [finAug, k.isLt.ne, Fin.succAbove_of_le_castSucc _ _ hle]; rfl

private lemma tauAug_removePoint {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1))
    (m : Fin (n + 2)) :
    tauAug (c.removePoint j).tau m = tauAug c.tau (j.succ.castSucc.succAbove m) :=
  finAug_removePoint 1 (-1) c.tau j m

private lemma etaAug_removePoint {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1))
    (m : Fin (n + 2)) :
    etaAug (c.removePoint j).eta m = etaAug c.eta (j.succ.castSucc.succAbove m) :=
  finAug_removePoint 0 0 c.eta j m

private lemma etaAug_updateX {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) (t : ℝ)
    (k : Fin (n + 3)) :
    etaAug (c.updateX j t).eta k =
      if k = j.succ.castSucc then rescaledX c.R c.m t else etaAug c.eta k := by
  by_cases hk : k = j.succ.castSucc
  · subst hk; simp [StripConfig.eta_def]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hk]
    by_cases hk0 : k.val = 0
    · rw [show k = 0 from Fin.ext hk0, etaAug_zero, etaAug_zero]
    · by_cases hkn : k.val = n + 2
      · rw [show k = Fin.last (n + 2) from Fin.ext hkn, etaAug_last, etaAug_last]
      · let i : Fin (n + 1) := ⟨k.val - 1, by omega⟩
        have hk' : k = i.succ.castSucc := Fin.ext (by simp [i]; omega)
        have hij : i ≠ j := fun h => hk (by rw [hk', h])
        rw [hk', etaAug_succ_castSucc, etaAug_succ_castSucc, StripConfig.eta_def,
          StripConfig.eta_def, StripConfig.updateX_R, StripConfig.updateX_m,
          StripConfig.updateX_x, Function.update_of_ne hij]

private lemma deltaTau_removePoint_self {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    deltaTau (c.removePoint j).tau j = deltaTau c.tau j.castSucc + deltaTau c.tau j.succ := by
  rw [deltaTau_def, deltaTau_def, deltaTau_def, tauAug_removePoint, tauAug_removePoint,
    Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp)),
    Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by simp)),
    show j.castSucc.succ = j.succ.castSucc from rfl]
  ring

private lemma deltaTau_removePoint_of_ne {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1))
    {k : Fin (n + 1)} (hk : k ≠ j) :
    deltaTau (c.removePoint j).tau k = deltaTau c.tau (j.succ.succAbove k) := by
  rw [deltaTau_def, deltaTau_def, tauAug_removePoint, tauAug_removePoint]
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega)),
      Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega)),
      Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega))]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by simp; omega)),
      Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by simp; omega)),
      Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by simp; omega))]; rfl

private lemma etaAug_diff_removePoint_of_ne {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1))
    (t : ℝ) {k : Fin (n + 1)} (hk : k ≠ j) :
    etaAug (c.updateX j t).eta (j.succ.succAbove k).castSucc -
        etaAug (c.updateX j t).eta (j.succ.succAbove k).succ =
      etaAug (c.removePoint j).eta k.castSucc - etaAug (c.removePoint j).eta k.succ := by
  rw [etaAug_updateX, etaAug_updateX, etaAug_removePoint, etaAug_removePoint]
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega)),
      Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega)),
      Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega))]
    have h1 : k.castSucc.castSucc ≠ j.castSucc.succ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [h1, hk]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by simp; omega)),
      Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by simp; omega)),
      Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by simp; omega))]
    have h2 : k.succ ≠ j.castSucc := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [hk, h2]

/-- Single-variable marginalization of the joint passage probability density:
integrating `passageProb (c.updateX j t)` over `t ∈ ℝ` yields `passageProb (c.removePoint j)`. -/
theorem integral_passageProb_updateX {n : ℕ} (c : StripConfig (n + 1)) (j : Fin (n + 1)) :
    ∫ t : ℝ, passageProb (c.updateX j t) = passageProb (c.removePoint j) := by
  let c' : StripConfig n := c.removePoint j
  let lam : ℝ := corrScale c.R c.m
  let d₁ : ℝ := deltaTau c.tau j.castSucc
  let d₂ : ℝ := deltaTau c.tau j.succ
  let a : ℝ := etaAug c.eta j.castSucc.castSucc
  let b : ℝ := etaAug c.eta j.succ.succ
  have hlam_pos : 0 < lam := corrScale_pos c.hR c.hm
  have hd₁_pos : 0 < d₁ := deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot j.castSucc
  have hd₂_pos : 0 < d₂ := deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot j.succ
  have hd₁₂_pos : 0 < d₁ + d₂ := add_pos hd₁_pos hd₂_pos
  have hj_above : j.succ.succAbove j = j.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp))
  have ha_eq : etaAug c'.eta j.castSucc = a := by
    rw [etaAug_removePoint, Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp))]
  have hb_eq : etaAug c'.eta j.succ = b := by
    rw [etaAug_removePoint, Fin.succAbove_of_le_castSucc _ _ (Fin.mk_le_mk.mpr (by simp))]
  let α : ℝ := (d₁ + d₂) / (2 * d₁ * d₂ * lam ^ 2)
  let t₀ : ℝ := lam * (d₂ * a + d₁ * b) / (d₁ + d₂)
  have hquad_split : ∀ t : ℝ,
      quadFormB (c.updateX j t).eta c.tau = quadFormB c'.eta c'.tau + α * (t - t₀) ^ 2 := by
    intro t
    let S : ℝ := ∑ k ∈ Finset.univ.erase j,
      (etaAug c'.eta k.castSucc - etaAug c'.eta k.succ) ^ 2 / deltaTau c'.tau k
    have hsum_upd : (∑ m : Fin (n + 2),
        (etaAug (c.updateX j t).eta m.castSucc - etaAug (c.updateX j t).eta m.succ) ^ 2 /
          deltaTau c.tau m) = (a - t / lam) ^ 2 / d₁ + (t / lam - b) ^ 2 / d₂ + S := by
      rw [Fin.sum_univ_succAbove _ j.succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        hj_above]
      have hne1 : j.castSucc.castSucc ≠ j.succ.castSucc := fun h => by
        have := congrArg Fin.val h; simp at this
      have hne2 : j.succ.succ ≠ j.succ.castSucc := fun h => by
        have := congrArg Fin.val h; simp at this
      have heq1 : j.castSucc.succ = j.succ.castSucc := rfl
      have hrest : (∑ k ∈ Finset.univ.erase j,
          (etaAug (c.updateX j t).eta (j.succ.succAbove k).castSucc -
            etaAug (c.updateX j t).eta (j.succ.succAbove k).succ) ^ 2 /
            deltaTau c.tau (j.succ.succAbove k)) = S :=
        Finset.sum_congr rfl fun k hk => by
          rw [etaAug_diff_removePoint_of_ne c j t (Finset.ne_of_mem_erase hk),
            deltaTau_removePoint_of_ne c j (Finset.ne_of_mem_erase hk)]
      rw [hrest, etaAug_updateX, etaAug_updateX, etaAug_updateX, etaAug_updateX]
      simp only [hne1, hne2, heq1, ↓reduceIte, rescaledX_def]
      change (t / lam - b) ^ 2 / d₂ + ((a - t / lam) ^ 2 / d₁ + S) = _
      ring
    have hsum_rem : (∑ k : Fin (n + 1),
        (etaAug c'.eta k.castSucc - etaAug c'.eta k.succ) ^ 2 / deltaTau c'.tau k) =
        (a - b) ^ 2 / (d₁ + d₂) + S := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ha_eq, hb_eq,
        deltaTau_removePoint_self c j]
    have hsq : (1 / 2 : ℝ) * ((a - t / lam) ^ 2 / d₁ + (t / lam - b) ^ 2 / d₂) =
        (1 / 2 : ℝ) * ((a - b) ^ 2 / (d₁ + d₂)) + α * (t - t₀) ^ 2 := by
      simp only [α, t₀]
      field_simp [hlam_pos.ne', hd₁_pos.ne', hd₂_pos.ne', hd₁₂_pos.ne']; ring
    rw [quadFormB_def, quadFormB_def, hsum_upd, hsum_rem]; linarith
  have hnorm_rel : lam ^ (-(n + 1 : ℤ)) * normFactorN c.tau * √(Real.pi / α) =
      lam ^ (-(n : ℤ)) * normFactorN c'.tau := by
    let P : ℝ := ∏ k ∈ Finset.univ.erase j, deltaTau c'.tau k ^ (-(1 / 2 : ℝ))
    have hprod_split : (∏ m : Fin (n + 2), deltaTau c.tau m ^ (-(1 / 2 : ℝ))) =
        d₁ ^ (-(1 / 2 : ℝ)) * d₂ ^ (-(1 / 2 : ℝ)) * P := by
      rw [Fin.prod_univ_succAbove _ j.succ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        hj_above]
      have hrest : (∏ k ∈ Finset.univ.erase j,
          deltaTau c.tau (j.succ.succAbove k) ^ (-(1 / 2 : ℝ))) = P :=
        Finset.prod_congr rfl fun k hk => by
          rw [deltaTau_removePoint_of_ne c j (Finset.ne_of_mem_erase hk)]
      rw [hrest]; change d₂ ^ (-(1 / 2 : ℝ)) * (d₁ ^ (-(1 / 2 : ℝ)) * P) = _; ring
    have hprod_rem : (∏ k : Fin (n + 1), deltaTau c'.tau k ^ (-(1 / 2 : ℝ))) =
        (d₁ + d₂) ^ (-(1 / 2 : ℝ)) * P := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), deltaTau_removePoint_self c j]
    have hsqrt_α : √(Real.pi / α) =
        lam * (2 * Real.pi) ^ (1 / 2 : ℝ) * d₁ ^ (1 / 2 : ℝ) * d₂ ^ (1 / 2 : ℝ) *
          (d₁ + d₂) ^ (-(1 / 2 : ℝ)) := by
      have harg : Real.pi / α = lam ^ 2 * (2 * Real.pi * d₁ * d₂ * (d₁ + d₂)⁻¹) := by
        simp only [α]; field_simp [hd₁₂_pos.ne', hd₁_pos.ne', hd₂_pos.ne', hlam_pos.ne']
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam_pos.le,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.inv_rpow hd₁₂_pos.le,
        ← Real.rpow_neg hd₁₂_pos.le]
      ring
    have h2pi : (2 * Real.pi) ^ (-((n + 1 : ℕ) + 1 : ℝ) / 2) * (2 * Real.pi) ^ (1 / 2 : ℝ) =
        (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
    have hlam : lam ^ (-(n + 1 : ℤ)) * lam = lam ^ (-(n : ℤ)) := by
      rw [show -(n + 1 : ℤ) = -(n : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hlam_pos.ne',
        zpow_neg_one, mul_assoc, inv_mul_cancel₀ hlam_pos.ne', mul_one]
    have hd₁_c : d₁ ^ (-(1 / 2 : ℝ)) * d₁ ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hd₁_pos]; norm_num
    have hd₂_c : d₂ ^ (-(1 / 2 : ℝ)) * d₂ ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hd₂_pos]; norm_num
    rw [normFactorN_def, normFactorN_def, hprod_split, hprod_rem, hsqrt_α]
    linear_combination
      2 * √Real.pi * (2 * Real.pi) ^ (-(n + 1 : ℝ) / 2) * (d₁ + d₂) ^ (-(1 / 2 : ℝ)) * P * hlam +
      lam ^ (-(n + 1 : ℤ)) * lam * 2 * √Real.pi * (d₁ + d₂) ^ (-(1 / 2 : ℝ)) * P * h2pi +
      lam ^ (-(n + 1 : ℤ)) * lam * 2 * √Real.pi * (2 * Real.pi) ^ (-((n + 1 : ℕ) + 1 : ℝ) / 2) *
        (2 * Real.pi) ^ (1 / 2 : ℝ) * (d₁ + d₂) ^ (-(1 / 2 : ℝ)) * P *
          (d₂ ^ (-(1 / 2 : ℝ)) * d₂ ^ (1 / 2 : ℝ) * hd₁_c + hd₂_c)
  have hint : ∀ t : ℝ, passageProb (c.updateX j t) =
      (lam ^ (-(n + 1 : ℤ)) * normFactorN c.tau * Real.exp (-quadFormB c'.eta c'.tau)) *
        Real.exp (-α * (t - t₀) ^ 2) := fun t => by
    rw [passageProb_eq_normFactor_exp (c.updateX j t)]
    change lam ^ (-(n + 1 : ℤ)) * normFactorN c.tau *
        Real.exp (-quadFormB (c.updateX j t).eta c.tau) = _
    rw [hquad_split t, neg_add (quadFormB c'.eta c'.tau), Real.exp_add, ← mul_assoc, ← neg_mul]
  simp_rw [hint]
  rw [integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun t : ℝ => Real.exp (-α * t ^ 2)) t₀,
    integral_gaussian, passageProb_eq_normFactor_exp c']
  change (lam ^ (-(n + 1 : ℤ)) * normFactorN c.tau * Real.exp (-quadFormB c'.eta c'.tau)) *
      √(Real.pi / α) = lam ^ (-(n : ℤ)) * normFactorN c'.tau * Real.exp (-quadFormB c'.eta c'.tau)
  rw [mul_right_comm _ (Real.exp (-quadFormB c'.eta c'.tau)), hnorm_rel]

end PassageProbability

/-! ### 5. Strip Cluster and Residual Functions -/

section StripClusterFunctions

/-- The `n`-body strip cluster function `𝒢_n` evaluated at the configuration `c`. -/
def stripClusterFun {n : ℕ} (c : StripConfig n) : ℝ :=
  clusterPoly n c.corrMatrix fun j => √2 * c.chi j

/-- Definitional unfolding of `stripClusterFun`. -/
theorem stripClusterFun_def {n : ℕ} (c : StripConfig n) :
    stripClusterFun c = clusterPoly n c.corrMatrix fun j => √2 * c.chi j :=
  rfl

/-- The `n`-body strip residual function `ℛ_n` evaluated at the configuration `c`. -/
def stripResidualFun {n : ℕ} (c : StripConfig n) : ℝ :=
  residualPoly n c.corrMatrix fun j => √2 * c.chi j

/-- Definitional unfolding of `stripResidualFun`. -/
theorem stripResidualFun_def {n : ℕ} (c : StripConfig n) :
    stripResidualFun c = residualPoly n c.corrMatrix fun j => √2 * c.chi j :=
  rfl

/-- Evaluation of the `0`-point strip cluster function: `stripClusterFun c = 1`. -/
theorem stripClusterFun_zero (c : StripConfig 0) :
    stripClusterFun c = 1 := by
  rw [stripClusterFun_def, clusterPoly_zero]

/-- Evaluation of the `1`-point strip cluster function: `stripClusterFun c = erf (c.chi 0)`. -/
theorem stripClusterFun_one_eq_erf (c : StripConfig 1) :
    stripClusterFun c = TauCeti.Real.erf (c.chi 0) := by
  have h00 : c.corrMatrix 0 0 = 1 := by
    rw [StripConfig.corrMatrix_def, bridgeCorrMatrix_def, Matrix.of_apply]
    exact bridgeCorrCoeff_self (c.abs_tau_lt_one 0)
  rw [stripClusterFun_def, clusterPoly_one, gaussianCDF_finOne c.corrMatrix h00,
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]
  ring

/-- Decomposition of `stripClusterFun` into `2 ^ n * gaussianCDF` plus `stripResidualFun`. -/
theorem stripClusterFun_eq_add_stripResidualFun {n : ℕ} (c : StripConfig n) :
    stripClusterFun c =
      (2 : ℝ) ^ n * gaussianCDF c.corrMatrix (fun j => √2 * c.chi j) + stripResidualFun c :=
  clusterPoly_eq_add_residualPoly n c.corrMatrix fun j => √2 * c.chi j

/-- Passage-probability sign-product expectation representation of `stripClusterFun`. -/
theorem stripClusterFun_eq_integral_passageProb {n : ℕ} (c : StripConfig n) :
    stripClusterFun c =
      ∫ u : Fin n → ℝ,
        passageProb { c with x := u } * ∏ j : Fin n, if u j ≤ c.x j then (1 : ℝ) else -1 := by
  rw [stripClusterFun_def, clusterPoly_eq_integral_sign c.corrMatrix_posSemidef,
    ← integral_passageProb_mul c
      (fun w : EuclideanSpace ℝ (Fin n) =>
        ∏ j : Fin n, if w j ≤ √2 * c.chi j then (1 : ℝ) else -1)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hscale_pos : 0 < √2 / (corrScale c.R c.m * kappaFactor (c.tau j)) :=
    div_pos (Real.sqrt_pos.mpr two_pos)
      (mul_pos (corrScale_pos c.hR c.hm) (kappaFactor_pos (c.abs_tau_lt_one j)))
  have hiff :
      √2 / (corrScale c.R c.m * kappaFactor (c.tau j)) * u j ≤ √2 * c.chi j ↔ u j ≤ c.x j := by
    have hrhs : √2 * c.chi j = √2 / (corrScale c.R c.m * kappaFactor (c.tau j)) * c.x j := by
      rw [StripConfig.chi_def, chiVar_def, rescaledX_def, StripConfig.tau_def]; ring
    rw [hrhs, mul_le_mul_iff_right₀ hscale_pos]
  simp only [hiff]

end StripClusterFunctions

end Papers.arxiv_2104_05073
