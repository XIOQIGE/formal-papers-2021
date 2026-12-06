module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Lanconelli, Ramiro Scorolli, "A
   small time approximation for the solution to the Zakai Equation", arXiv:2105.12416,
   https://arxiv.org/abs/2105.12416, DOI: https://doi.org/10.1007/s11118-021-09950-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticIntegration.WienerIntegral.ExponentialStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Differential Operators, Regularity Assumptions, and Constants for the Zakai Approximation

Formalizes the diffusion matrix `a_{ij}`, uniform ellipticity, `C³` regularity and probability
density hypotheses (`Assumption1`), the `L^∞(ℝ^d)` norm (`linfNorm`), Lipschitz and growth
constants (`IsObservationLipschitzConst`, `IsAdjointGrowthConst`), the operators `ℒ_x`,
`mathtt{L}_x⋆`, and `ℒ_x⋆`, the classical degenerate Kolmogorov Cauchy problem
(`IsKolmogorovCauchySolution`) and gauge transformation (`kolmogorovGaugeTransform`), and both the
repaired small-time constant (`approxConstant`) and literal display (`paperApproxConstant`) from
Lanconelli and Scorolli (`arXiv:2105.12416`).

## Main declarations

* `Papers.arxiv_2105_12416.diffusionMatrix`, `Papers.arxiv_2105_12416.IsUniformlyElliptic`,
  `Papers.arxiv_2105_12416.coordPartial`, `Papers.arxiv_2105_12416.Assumption1`,
  `Papers.arxiv_2105_12416.linfNorm`, `Papers.arxiv_2105_12416.ae_abs_le_linfNorm`,
  `Papers.arxiv_2105_12416.abs_le_linfNorm_of_continuous`.
* `Papers.arxiv_2105_12416.adjointDrift`, `Papers.arxiv_2105_12416.adjointPotential`,
  `Papers.arxiv_2105_12416.IsObservationLipschitzConst`,
  `Papers.arxiv_2105_12416.IsAdjointGrowthConst`,
  `Papers.arxiv_2105_12416.exists_lipschitz_const`,
  `Papers.arxiv_2105_12416.exists_growth_const`.
* `Papers.arxiv_2105_12416.signalGenerator`, `Papers.arxiv_2105_12416.principalAdjoint`,
  `Papers.arxiv_2105_12416.formalAdjoint`,
  `Papers.arxiv_2105_12416.IsKolmogorovCauchySolution`,
  `Papers.arxiv_2105_12416.kolmogorovGaugeTransform`,
  `Papers.arxiv_2105_12416.kolmogorovGaugeTransform_pde_iff`.
* `Papers.arxiv_2105_12416.gaussianLpMomentConst`, `Papers.arxiv_2105_12416.approxConstant`,
  `Papers.arxiv_2105_12416.paperApproxConstant`,
  `Papers.arxiv_2105_12416.approxConstant_eq_sqrt_mul_paperApproxConstant`,
  `Papers.arxiv_2105_12416.exists_assumption1_witness`,
  `Papers.arxiv_2105_12416.not_formalAdjoint_with_zero_potential_2d`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.12416v1`):
Eq. (1.4), Assumption 1.1 (`main.tex:131-145`: `diffusionMatrix`,
`IsUniformlyElliptic`, `Assumption1`); Remark 1.2, Eq. (1.5), Eq. (1.6)
(`main.tex:147-157`: `IsObservationLipschitzConst`, `IsAdjointGrowthConst`,
`exists_lipschitz_const`, `exists_growth_const`); Eq. (1.7)
(`main.tex:174-179`), Remark 1.4 (`main.tex:214-220`), Eq. (2.1) (`main.tex:255-260`:
`IsKolmogorovCauchySolution`, `kolmogorovGaugeTransform`, `kolmogorovGaugeTransform_pde_iff`);
Eq. (1.9) (`main.tex:185-188`), Section 2 (`main.tex:231-253`: `linfNorm`,
`gaussianLpMomentConst`, `approxConstant`, `paperApproxConstant`, `signalGenerator`,
`adjointDrift`, `adjointPotential`, `principalAdjoint`, `formalAdjoint`).

## Formalization notes

* `main.tex:244` writes `c(x)` with unbound `k` as
  `∑_i (1/2 ∑_{j,k} ∂²_{x_j x_k} a_{ij}(x) - ∂_{x_k} b_i(x))`; integration by parts for `ℒ_x⋆`
  gives `c(x) = 1/2 ∑_{i,j} ∂²_{x_i x_j} a_{ij}(x) - ∑_i ∂_{x_i} b_i(x)` (`adjointPotential`,
  `not_formalAdjoint_with_zero_potential_2d`).
* `main.tex:384` invokes Mao (2008), Ch. 2, Theorem 4.3 with growth constant `M`, keeping `M` in
  `exp(2(√M + M/2)T)` while omitting `M` before `2 L² (1 + |x|²)(1 + T)` and `√M` in
  Eq. (1.9) (`main.tex:186`); `approxConstant` includes `√M` and `paperApproxConstant`
  retains the literal display (`approxConstant_eq_sqrt_mul_paperApproxConstant`).
* `main.tex:133` writes codomain `\mathbb{R}^d` instead of `\mathbb{R}` for `b_i` and `a_{ij}`.
-/

public section

namespace Papers.arxiv_2105_12416

open MeasureTheory Set Real
open scoped Matrix ENNReal

section BasicDefs

variable {d : ℕ}

/-- Instantaneous diffusion covariance matrix `a(x) = σ(x) σ(x)ᵀ` on `ℝ^d`. -/
def diffusionMatrix (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ := σ x * (σ x)ᵀ
lemma diffusionMatrix_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    diffusionMatrix σ = fun x ↦ σ x * (σ x)ᵀ := by rfl

@[simp, grind =] lemma diffusionMatrix_apply
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    diffusionMatrix σ x i j = ∑ k : Fin d, σ x i k * σ x j k := by
  simp [diffusionMatrix, Matrix.mul_apply, Matrix.transpose_apply]

/-- Symmetry of the instantaneous diffusion matrix `a(x)`. -/
theorem diffusionMatrix_transpose (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (diffusionMatrix σ x)ᵀ = diffusionMatrix σ x := by
  simp [diffusionMatrix, Matrix.transpose_mul]

/-- Uniform ellipticity of `a(x)` with constants `0 < μ₁ < μ₂` on `ℝ^d`. -/
def IsUniformlyElliptic (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (μ₁ μ₂ : ℝ) : Prop :=
  0 < μ₁ ∧ μ₁ < μ₂ ∧ ∀ (x z : EuclideanSpace ℝ (Fin d)),
    μ₁ * ∑ i : Fin d, z.ofLp i ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, a x i j * z.ofLp i * z.ofLp j ∧
    ∑ i : Fin d, ∑ j : Fin d, a x i j * z.ofLp i * z.ofLp j ≤ μ₂ * ∑ i : Fin d, z.ofLp i ^ 2
@[simp, grind =] lemma isUniformlyElliptic_iff
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (μ₁ μ₂ : ℝ) :
    IsUniformlyElliptic a μ₁ μ₂ ↔ 0 < μ₁ ∧ μ₁ < μ₂ ∧ ∀ (x z : EuclideanSpace ℝ (Fin d)),
      μ₁ * ∑ i : Fin d, z.ofLp i ^ 2 ≤ ∑ i : Fin d, ∑ j : Fin d, a x i j * z.ofLp i * z.ofLp j ∧
      ∑ i : Fin d, ∑ j : Fin d, a x i j * z.ofLp i * z.ofLp j ≤
        μ₂ * ∑ i : Fin d, z.ofLp i ^ 2 := by rfl

/-- Coordinate partial derivative `∂_{x_i} φ(x)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordPartial (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := fderiv ℝ φ x (EuclideanSpace.single i 1)
lemma coordPartial_def (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordPartial i φ = fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) := by rfl
@[simp, grind =] lemma coordPartial_apply (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := by rfl

/-- Coordinate partial derivative of a constant function vanishes identically. -/
@[simp] lemma coordPartial_const (i : Fin d) (c : ℝ) :
    coordPartial i (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = fun _ ↦ 0 := by
  ext x; simp [coordPartial]
private lemma contDiff_coordPartial {n : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (n + 1) φ) (i : Fin d) : ContDiff ℝ n (coordPartial i φ) :=
  (hφ.fderiv_right (le_refl _)).clm_apply contDiff_const
private lemma coordPartial_mul_const {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (c : ℝ) (i : Fin d) :
    coordPartial i (fun z ↦ φ z * c) x = coordPartial i φ x * c := by
  rw [coordPartial_apply, coordPartial_apply, fderiv_mul_const hφ,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
private lemma euclidean_eq_sum_single (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ k : Fin d, v.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
  ext k; simp [EuclideanSpace.single, Pi.single_apply]
private lemma norm_le_of_coord_le {v : EuclideanSpace ℝ (Fin d)} (C : ℝ)
    (hC : ∀ i : Fin d, |v.ofLp i| ≤ C) : ‖v‖ ≤ (d : ℝ) * C :=
  calc ‖v‖ = ‖∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ)‖ :=
        congrArg norm (euclidean_eq_sum_single v)
    _ ≤ ∑ i : Fin d, ‖v.ofLp i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, C := Finset.sum_le_sum fun i _ ↦ by
        simpa [norm_smul, EuclideanSpace.single, PiLp.norm_single] using hC i
    _ = (d : ℝ) * C := by simp

private lemma abs_sub_le_of_coordPartial_bdd {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Differentiable ℝ φ) {C : ℝ} (hC_nn : 0 ≤ C)
    (hC : ∀ x (k : Fin d), |coordPartial k φ x| ≤ C) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    |φ x₁ - φ x₂| ≤ ((d : ℝ) * C) * ‖x₁ - x₂‖ := by
  have hop : ∀ x, ‖fderiv ℝ φ x‖ ≤ (d : ℝ) * C := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hmap : fderiv ℝ φ x v = ∑ k : Fin d, v.ofLp k * coordPartial k φ x := by
      conv_lhs => rw [euclidean_eq_sum_single v]
      simp [map_sum, map_smul, coordPartial_apply]
    rw [hmap, Real.norm_eq_abs]
    calc |∑ k : Fin d, v.ofLp k * coordPartial k φ x|
      _ ≤ ∑ k : Fin d, |v.ofLp k * coordPartial k φ x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, ‖v‖ * C := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (PiLp.norm_apply_le v k) (hC x k) (abs_nonneg _) (norm_nonneg v)
      _ = ((d : ℝ) * C) * ‖v‖ := by simp; ring
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hφ x) (fun x _ ↦ hop x) convex_univ (mem_univ x₂) (mem_univ x₁)

/-- Standing regularity, uniform ellipticity, initial probability density, and observation
Lipschitz hypotheses for the signal-observation filtering model on `ℝ^d`. -/
structure Assumption1 (d : ℕ) (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u₀ h : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Uniform ellipticity constants `0 < μ₁ < μ₂` for `a = σ σᵀ`. -/
  elliptic : ∃ μ₁ μ₂ : ℝ, IsUniformlyElliptic (diffusionMatrix σ) μ₁ μ₂
  /-- `C³` smoothness of each drift coordinate `b_i`. -/
  b_contDiff : ∀ i : Fin d, ContDiff ℝ 3 (fun x ↦ (b x).ofLp i)
  /-- `C³` smoothness of each diffusion entry `a_{ij}`. -/
  a_contDiff : ∀ i j : Fin d, ContDiff ℝ 3 (fun x ↦ diffusionMatrix σ x i j)
  /-- Uniform boundedness of `b_i`, `a_{ij}`, and all partial derivatives up to third order. -/
  coeff_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : EuclideanSpace ℝ (Fin d),
    (∀ i : Fin d, |(b x).ofLp i| ≤ B ∧
      (∀ k : Fin d, |coordPartial k (fun y ↦ (b y).ofLp i) x| ≤ B) ∧
      (∀ k l : Fin d, |coordPartial k (coordPartial l (fun y ↦ (b y).ofLp i)) x| ≤ B) ∧
      (∀ k l m : Fin d,
        |coordPartial k (coordPartial l (coordPartial m (fun y ↦ (b y).ofLp i))) x| ≤ B)) ∧
    (∀ i j : Fin d, |diffusionMatrix σ x i j| ≤ B ∧
      (∀ k : Fin d, |coordPartial k (fun y ↦ diffusionMatrix σ y i j) x| ≤ B) ∧
      (∀ k l : Fin d, |coordPartial k (coordPartial l (fun y ↦ diffusionMatrix σ y i j)) x| ≤ B) ∧
      (∀ k l m : Fin d, |coordPartial k
        (coordPartial l (coordPartial m (fun y ↦ diffusionMatrix σ y i j))) x| ≤ B))
  /-- Global Lipschitz continuity of the dispersion matrix entries `σ_{ik}`. -/
  σ_lipschitz : ∃ L_σ : ℝ, 0 ≤ L_σ ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), ∀ i k : Fin d,
    |σ x₁ i k - σ x₂ i k| ≤ L_σ * ‖x₁ - x₂‖
  /-- Borel measurability of the initial probability density `u₀`. -/
  u₀_meas : Measurable u₀
  /-- Nonnegativity of the initial probability density `u₀`. -/
  u₀_nonneg : ∀ x, 0 ≤ u₀ x
  /-- Uniform boundedness of the initial probability density `u₀`. -/
  u₀_bdd : ∃ U₀ : ℝ, 0 ≤ U₀ ∧ ∀ x, |u₀ x| ≤ U₀
  /-- Lebesgue integrability and unit total mass of the initial probability density `u₀`. -/
  u₀_integral_one : Integrable u₀ volume ∧ ∫ x, u₀ x = 1
  /-- Uniform boundedness of the observation function `h`. -/
  h_bdd : ∃ H₀ : ℝ, 0 ≤ H₀ ∧ ∀ x, |h x| ≤ H₀
  /-- Global Lipschitz continuity of the observation function `h`. -/
  h_lipschitz : ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
    |h x₁ - h x₂| ≤ L₀ * ‖x₁ - x₂‖

/-- Canonical `L^∞(ℝ^d)` norm with respect to Lebesgue measure on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def linfNorm (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := (eLpNorm φ ⊤ volume).toReal
lemma linfNorm_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    linfNorm φ = (eLpNorm φ ⊤ volume).toReal := by rfl

/-- Nonnegativity of `linfNorm φ`. -/
theorem linfNorm_nonneg (φ : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ linfNorm φ :=
  ENNReal.toReal_nonneg

/-- Any a.e. strongly measurable uniformly bounded function on `ℝ^d` is bounded a.e. by
`linfNorm φ`. -/
theorem ae_abs_le_linfNorm {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : AEStronglyMeasurable φ volume) (hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), |φ x| ≤ linfNorm φ := by
  obtain ⟨C, hC⟩ := hφ_bdd
  have hlt : eLpNormEssSup φ volume < ⊤ :=
    eLpNormEssSup_lt_top_of_ae_bound (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  rw [linfNorm_def, eLpNorm_exponent_top hφ_meas]
  filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := volume)] with x hx
  have htr := ENNReal.toReal_mono hlt.ne hx
  rwa [toReal_eNorm, Real.norm_eq_abs] at htr

/-- Every continuous bounded function on `ℝ^d` is bounded everywhere by `linfNorm φ`. -/
theorem abs_le_linfNorm_of_continuous {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : Continuous φ) (hφ_bdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) : |φ x| ≤ linfNorm φ := by
  by_contra! hgt
  let U : Set (EuclideanSpace ℝ (Fin d)) := {y | linfNorm φ < |φ y|}
  have hU_pos : 0 < volume U :=
    (isOpen_Ioi.preimage (continuous_abs.comp hφ_cont)).measure_pos volume ⟨x, hgt⟩
  have hae := ae_abs_le_linfNorm hφ_cont.aestronglyMeasurable hφ_bdd
  rw [ae_iff] at hae
  exact hU_pos.ne' (by convert hae using 2; ext y; simp [U])

end BasicDefs

section ExplicitCoeffsAndOperators

variable {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)

/-- Formal adjoint drift vector field `b⋆_i(x) = ∑_j ∂_{x_j} a_{ij}(x) - b_i(x)`. -/
noncomputable def adjointDrift (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (∑ j : Fin d, coordPartial j (fun y ↦ diffusionMatrix σ y i j) x) - (b x).ofLp i
@[simp, grind =] lemma adjointDrift_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (adjointDrift b σ x).ofLp i =
      (∑ j : Fin d, coordPartial j (fun y ↦ diffusionMatrix σ y i j) x) - (b x).ofLp i := by rfl

/-- Zeroth-order formal adjoint potential
`c(x) = (1/2) ∑_{i,j} ∂²_{x_i x_j} a_{ij}(x) - ∑_i ∂_{x_i} b_i(x)`. -/
noncomputable def adjointPotential (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
    coordPartial i (coordPartial j (fun y ↦ diffusionMatrix σ y i j)) x) -
    ∑ i : Fin d, coordPartial i (fun y ↦ (b y).ofLp i) x
lemma adjointPotential_def : adjointPotential b σ = fun x ↦
    (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      coordPartial i (coordPartial j (fun y ↦ diffusionMatrix σ y i j)) x) -
      ∑ i : Fin d, coordPartial i (fun y ↦ (b y).ofLp i) x := by rfl
@[simp, grind =] lemma adjointPotential_apply (x : EuclideanSpace ℝ (Fin d)) :
    adjointPotential b σ x = (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      coordPartial i (coordPartial j (fun y ↦ diffusionMatrix σ y i j)) x) -
      ∑ i : Fin d, coordPartial i (fun y ↦ (b y).ofLp i) x := by rfl

/-- Infinitesimal generator `ℒ_x φ(x)` of the `d`-dimensional signal diffusion. -/
noncomputable def signalGenerator (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
    diffusionMatrix σ x i j * coordPartial i (coordPartial j φ) x) +
    ∑ i : Fin d, (b x).ofLp i * coordPartial i φ x
@[simp, grind =] lemma signalGenerator_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : signalGenerator b σ φ x =
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        diffusionMatrix σ x i j * coordPartial i (coordPartial j φ) x) +
        ∑ i : Fin d, (b x).ofLp i * coordPartial i φ x := by rfl

/-- Principal second-order differential part `mathtt{L}_x⋆ φ(x)` of the formal adjoint. -/
noncomputable def principalAdjoint (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
    diffusionMatrix σ x i j * coordPartial i (coordPartial j φ) x) +
    ∑ i : Fin d, (adjointDrift b σ x).ofLp i * coordPartial i φ x
@[simp, grind =] lemma principalAdjoint_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : principalAdjoint b σ φ x =
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        diffusionMatrix σ x i j * coordPartial i (coordPartial j φ) x) +
        ∑ i : Fin d, (adjointDrift b σ x).ofLp i * coordPartial i φ x := by rfl

/-- Full formal adjoint operator `ℒ_x⋆ φ(x) = mathtt{L}_x⋆ φ(x) + c(x) φ(x)`. -/
noncomputable def formalAdjoint (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  principalAdjoint b σ φ x + adjointPotential b σ x * φ x
@[simp, grind =] lemma formalAdjoint_eq_principalAdjoint_add (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    formalAdjoint b σ φ x = principalAdjoint b σ φ x + adjointPotential b σ x * φ x := by rfl

private lemma formalAdjoint_mul_const {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    formalAdjoint b σ (fun z ↦ φ z * c) x = formalAdjoint b σ φ x * c := by
  have hd1 : ∀ j : Fin d, coordPartial j (fun z ↦ φ z * c) = fun z ↦ coordPartial j φ z * c :=
    fun j ↦ funext fun z ↦ coordPartial_mul_const ((hφ.differentiable (by norm_num)) z) c j
  have hd2 : ∀ i j : Fin d, coordPartial i (fun z ↦ coordPartial j φ z * c) x =
      coordPartial i (coordPartial j φ) x * c := fun i j ↦
    coordPartial_mul_const (((contDiff_coordPartial (n := 1) hφ j).differentiable
      (by norm_num)) x) c i
  simp only [formalAdjoint_eq_principalAdjoint_add, principalAdjoint_apply, hd1, hd2,
    ← mul_assoc, ← Finset.sum_mul]; ring

/-- Strict positivity and quadratic-growth bounds for `M > 0` controlling `a`, `b⋆`, and `σ`. -/
def IsAdjointGrowthConst (M : ℝ) : Prop :=
  0 < M ∧ ∀ x : EuclideanSpace ℝ (Fin d),
    (∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j ^ 2) ≤ M * (1 + ‖x‖ ^ 2) ∧
    ‖adjointDrift b σ x‖ ≤ M * (1 + ‖x‖ ^ 2) ∧
    ‖adjointDrift b σ x‖ ^ 2 ≤ M * (1 + ‖x‖ ^ 2) ∧
    (∑ i : Fin d, ∑ k : Fin d, σ x i k ^ 2) ≤ M * (1 + ‖x‖ ^ 2)
@[simp, grind =] lemma isAdjointGrowthConst_iff (M : ℝ) :
    IsAdjointGrowthConst b σ M ↔ 0 < M ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j ^ 2) ≤ M * (1 + ‖x‖ ^ 2) ∧
      ‖adjointDrift b σ x‖ ≤ M * (1 + ‖x‖ ^ 2) ∧
      ‖adjointDrift b σ x‖ ^ 2 ≤ M * (1 + ‖x‖ ^ 2) ∧
      (∑ i : Fin d, ∑ k : Fin d, σ x i k ^ 2) ≤ M * (1 + ‖x‖ ^ 2) := by rfl

/-- Classical parabolic Cauchy solution predicate for `∂_t v = ℒ_x⋆ v - h(x) ∂_y v` on
`(0, T] × ℝ^d × ℝ` with initial datum `v(0, x, y) = u₀(x) exp(-y² / (2T))`. -/
structure IsKolmogorovCauchySolution (u₀ h : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop where
  /-- Joint continuity of `v` on `[0, T] × ℝ^d × ℝ`. -/
  continuousOn_v : ContinuousOn (fun p ↦ v p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ)
  /-- `C²` smoothness in `(x, y)` for every `t ∈ (0, T]`. -/
  contDiff_space : ∀ t ∈ Ioc 0 T,
    ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ v t q.1 q.2)
  /-- Time differentiability in `t ∈ (0, T]` for every `(x, y)`. -/
  differentiableAt_time : ∀ t ∈ Ioc 0 T, ∀ x y, DifferentiableAt ℝ (fun s ↦ v s x y) t
  /-- Joint continuity of `∂_t v` on `(0, T] × ℝ^d × ℝ`. -/
  continuousOn_deriv_time :
    ContinuousOn (fun p ↦ deriv (fun s ↦ v s p.2.1 p.2.2) p.1) (Ioc 0 T ×ˢ univ ×ˢ univ)
  /-- Joint continuity of `∂_y v` on `(0, T] × ℝ^d × ℝ`. -/
  continuousOn_deriv_obs :
    ContinuousOn (fun p ↦ deriv (fun r ↦ v p.1 p.2.1 r) p.2.2) (Ioc 0 T ×ˢ univ ×ˢ univ)
  /-- Joint continuity of `∂²_y v` on `(0, T] × ℝ^d × ℝ`. -/
  continuousOn_deriv2_obs :
    ContinuousOn (fun p ↦ deriv (deriv (fun r ↦ v p.1 p.2.1 r)) p.2.2) (Ioc 0 T ×ˢ univ ×ˢ univ)
  /-- Joint continuity of `∂_{x_i} v` on `(0, T] × ℝ^d × ℝ`. -/
  continuousOn_coordPartial : ∀ i : Fin d,
    ContinuousOn (fun p ↦ coordPartial i (fun z ↦ v p.1 z p.2.2) p.2.1) (Ioc 0 T ×ˢ univ ×ˢ univ)
  /-- Joint continuity of `∂²_{x_i x_j} v` on `(0, T] × ℝ^d × ℝ`. -/
  continuousOn_coordPartial2 : ∀ i j : Fin d, ContinuousOn
    (fun p ↦ coordPartial i (coordPartial j (fun z ↦ v p.1 z p.2.2)) p.2.1)
    (Ioc 0 T ×ˢ univ ×ˢ univ)
  /-- Joint continuity of mixed partial `∂_{x_i} ∂_y v` on `(0, T] × ℝ^d × ℝ`. -/
  continuousOn_mixed_partial : ∀ i : Fin d, ContinuousOn
    (fun p ↦ coordPartial i (fun z ↦ deriv (fun r ↦ v p.1 z r) p.2.2) p.2.1)
    (Ioc 0 T ×ˢ univ ×ˢ univ)
  /-- Uniform quadratic growth bound in `(x, y)` over `[0, T]`. -/
  quad_growth : ∃ C_v : ℝ, 0 ≤ C_v ∧ ∀ t ∈ Icc 0 T, ∀ x y, |v t x y| ≤ C_v * (1 + ‖x‖ ^ 2 + y ^ 2)
  /-- Pointwise degenerate Kolmogorov PDE on `(0, T] × ℝ^d × ℝ`. -/
  pde : ∀ t ∈ Ioc 0 T, ∀ x y, deriv (fun s ↦ v s x y) t =
    formalAdjoint b σ (fun z ↦ v t z y) x - h x * deriv (fun r ↦ v t x r) y
  /-- Gaussian-modulated initial condition at `t = 0`. -/
  init : ∀ x y, v 0 x y = u₀ x * Real.exp (-y ^ 2 / (2 * T))

end ExplicitCoeffsAndOperators

section RegularityAndGauge

variable {d : ℕ} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Strict positivity and global Lipschitz property for `L > 0` controlling `h`. -/
def IsObservationLipschitzConst (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), |h x₁ - h x₂| ≤ L * ‖x₁ - x₂‖
@[simp, grind =] lemma isObservationLipschitzConst_iff
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    IsObservationLipschitzConst h L ↔
      0 < L ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), |h x₁ - h x₂| ≤ L * ‖x₁ - x₂‖ := by rfl

/-- Under `Assumption1`, the observation function `h` is continuous on `ℝ^d`. -/
theorem Assumption1.continuous_h (hA : Assumption1 d b σ u₀ h) : Continuous h := by
  obtain ⟨L₀, hL₀_nn, hL₀⟩ := hA.h_lipschitz
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨ε / (L₀ + 1), div_pos hε (by positivity), fun y hy ↦ (hL₀ y x).trans_lt ?_⟩
  calc L₀ * ‖y - x‖ ≤ (L₀ + 1) * dist y x := by rw [dist_eq_norm]; nlinarith [norm_nonneg (y - x)]
    _ < (L₀ + 1) * (ε / (L₀ + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Under `Assumption1`, `|h x| ≤ linfNorm h` holds at every point `x ∈ ℝ^d`. -/
theorem Assumption1.abs_h_le_linfNorm (hA : Assumption1 d b σ u₀ h)
    (x : EuclideanSpace ℝ (Fin d)) : |h x| ≤ linfNorm h :=
  let ⟨H₀, _, hH₀⟩ := hA.h_bdd; abs_le_linfNorm_of_continuous hA.continuous_h ⟨H₀, hH₀⟩ x

/-- Under `Assumption1`, `adjointDrift b σ` is uniformly bounded on `ℝ^d`. -/
theorem Assumption1.adjointDrift_bdd (hA : Assumption1 d b σ u₀ h) :
    ∃ B_b : ℝ, 0 ≤ B_b ∧ ∀ x, ‖adjointDrift b σ x‖ ≤ B_b := by
  obtain ⟨B, hB_nn, hB⟩ := hA.coeff_bdd
  refine ⟨(d : ℝ) * (((d : ℝ) + 1) * B), by positivity,
    fun x ↦ norm_le_of_coord_le (((d : ℝ) + 1) * B) fun i ↦ ?_⟩
  rw [adjointDrift_apply]
  refine (abs_sub _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl).trans ?_)
  exact (add_le_add (Finset.sum_le_sum fun j _ ↦ ((hB x).2 i j).2.1 j) ((hB x).1 i).1).trans_eq
    (by simp; ring)

/-- Under `Assumption1`, `adjointDrift b σ` is globally Lipschitz on `ℝ^d`. -/
theorem Assumption1.adjointDrift_lipschitz (hA : Assumption1 d b σ u₀ h) :
    ∃ L_b : ℝ, 0 ≤ L_b ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
      ‖adjointDrift b σ x₁ - adjointDrift b σ x₂‖ ≤ L_b * ‖x₁ - x₂‖ := by
  obtain ⟨B, hB_nn, hB⟩ := hA.coeff_bdd
  let C : ℝ := ((d : ℝ) + 1) * B
  refine ⟨(d : ℝ) ^ 2 * C, by positivity, fun x₁ x₂ ↦
    (norm_le_of_coord_le (((d : ℝ) * C) * ‖x₁ - x₂‖) fun i ↦ ?_).trans_eq (by ring)⟩
  rw [PiLp.sub_apply]
  have hda : ∀ j : Fin d, Differentiable ℝ
      (coordPartial j (fun y ↦ diffusionMatrix σ y i j)) := fun j ↦
    (contDiff_coordPartial (n := 2) (hA.a_contDiff i j) j).differentiable (by norm_num)
  have hdb : Differentiable ℝ (fun y ↦ (b y).ofLp i) :=
    (hA.b_contDiff i).differentiable (by norm_num)
  have hfun : (fun y ↦ (adjointDrift b σ y).ofLp i) =
      (fun y ↦ ∑ j : Fin d, coordPartial j (fun z ↦ diffusionMatrix σ z i j) y) -
        (fun y ↦ (b y).ofLp i) := funext fun y ↦ adjointDrift_apply b σ y i
  have hdiff : Differentiable ℝ (fun y ↦ (adjointDrift b σ y).ofLp i) := by
    rw [hfun]; exact (Differentiable.fun_sum fun j _ ↦ hda j).sub hdb
  refine abs_sub_le_of_coordPartial_bdd hdiff (by positivity) (fun x k ↦ ?_) x₁ x₂
  have hsum_d := DifferentiableAt.fun_sum (u := Finset.univ) fun j _ ↦ hda j x
  rw [coordPartial_apply, hfun, fderiv_sub hsum_d (hdb x), FunLike.coe_sub, Pi.sub_apply,
    fderiv_fun_sum fun j _ ↦ hda j x, FunLike.coe_sum, Finset.sum_apply]
  refine (abs_sub _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl).trans ?_)
  exact (add_le_add (Finset.sum_le_sum fun j _ ↦ ((hB x).2 i j).2.2.1 k j)
    (((hB x).1 i).2.1 k)).trans_eq (by simp [C]; ring)

/-- Under `Assumption1`, `adjointPotential b σ` is continuous on `ℝ^d`. -/
theorem Assumption1.continuous_adjointPotential (hA : Assumption1 d b σ u₀ h) :
    Continuous (adjointPotential b σ) := by
  have ha : ∀ i j : Fin d,
      Continuous (coordPartial i (coordPartial j (fun y ↦ diffusionMatrix σ y i j))) := fun i j ↦
    (contDiff_coordPartial (n := 1)
      (contDiff_coordPartial (n := 2) (hA.a_contDiff i j) j) i).continuous
  have hb : ∀ i : Fin d, Continuous (coordPartial i (fun y ↦ (b y).ofLp i)) := fun i ↦
    (contDiff_coordPartial (n := 2) (hA.b_contDiff i) i).continuous
  rw [adjointPotential_def]; fun_prop

/-- Under `Assumption1`, `adjointPotential b σ` is uniformly bounded on `ℝ^d`. -/
theorem Assumption1.adjointPotential_bdd (hA : Assumption1 d b σ u₀ h) :
    ∃ B_c : ℝ, 0 ≤ B_c ∧ ∀ x, |adjointPotential b σ x| ≤ B_c := by
  obtain ⟨B, hB_nn, hB⟩ := hA.coeff_bdd
  refine ⟨(1 / 2 : ℝ) * (d : ℝ) ^ 2 * B + (d : ℝ) * B, by positivity, fun x ↦ ?_⟩
  rw [adjointPotential_apply]
  have h1 : |(1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      coordPartial i (coordPartial j (fun y ↦ diffusionMatrix σ y i j)) x| ≤
      (1 / 2 : ℝ) * (d : ℝ) ^ 2 * B := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum_le : |∑ i : Fin d, ∑ j : Fin d,
        coordPartial i (coordPartial j (fun y ↦ diffusionMatrix σ y i j)) x| ≤ (d : ℝ) ^ 2 * B :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ((hB x).2 i j).2.2.1 i j))).trans_eq (by simp [sq]; ring)
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  have h2 : |∑ i : Fin d, coordPartial i (fun y ↦ (b y).ofLp i) x| ≤ (d : ℝ) * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ ((hB x).1 i).2.1 i).trans_eq (by simp))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Under `Assumption1`, `|adjointPotential b σ x| ≤ linfNorm (adjointPotential b σ)` on `ℝ^d`. -/
theorem Assumption1.abs_adjointPotential_le_linfNorm (hA : Assumption1 d b σ u₀ h)
    (x : EuclideanSpace ℝ (Fin d)) :
    |adjointPotential b σ x| ≤ linfNorm (adjointPotential b σ) :=
  let ⟨B_c, _, hB_c⟩ := hA.adjointPotential_bdd
  abs_le_linfNorm_of_continuous hA.continuous_adjointPotential ⟨B_c, hB_c⟩ x

/-- Existence of a strictly positive Lipschitz constant `L > 0` for `h` under `Assumption1`. -/
theorem exists_lipschitz_const (hA : Assumption1 d b σ u₀ h) :
    ∃ L : ℝ, IsObservationLipschitzConst h L :=
  let ⟨L₀, _, hL₀⟩ := hA.h_lipschitz
  ⟨L₀ + 1, by linarith, fun x₁ x₂ ↦ (hL₀ x₁ x₂).trans (by nlinarith [norm_nonneg (x₁ - x₂)])⟩

/-- Existence of a strictly positive growth constant `M > 0` satisfying `IsAdjointGrowthConst`
under `Assumption1`. -/
theorem exists_growth_const (hA : Assumption1 d b σ u₀ h) :
    ∃ M : ℝ, IsAdjointGrowthConst b σ M := by
  obtain ⟨B, hB_nn, hB⟩ := hA.coeff_bdd
  obtain ⟨B_b, hBb_nn, hBb⟩ := hA.adjointDrift_bdd
  let M : ℝ := (d : ℝ) ^ 2 * B ^ 2 + B_b + B_b ^ 2 + (d : ℝ) * B + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun x ↦ ?_⟩
  have ha_sq : (∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j ^ 2) ≤ (d : ℝ) ^ 2 * B ^ 2 :=
    calc (∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j ^ 2)
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
          fun j _ ↦ by
            nlinarith [((hB x).2 i j).1, abs_nonneg (diffusionMatrix σ x i j),
              sq_abs (diffusionMatrix σ x i j)]
      _ = (d : ℝ) ^ 2 * B ^ 2 := by simp [sq]; ring
  have hb_sq : ‖adjointDrift b σ x‖ ^ 2 ≤ B_b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hBb x) 2
  have hsigma_sq : (∑ i : Fin d, ∑ k : Fin d, σ x i k ^ 2) ≤ (d : ℝ) * B :=
    calc (∑ i : Fin d, ∑ k : Fin d, σ x i k ^ 2)
      _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ ↦ by
          have ha_ii := ((hB x).2 i i).1; rw [diffusionMatrix_apply] at ha_ii
          simpa only [sq] using (le_abs_self _).trans ha_ii
      _ = (d : ℝ) * B := by simp
  have h0a : 0 ≤ (d : ℝ) ^ 2 * B ^ 2 := by positivity
  have h0b : 0 ≤ B_b ^ 2 := by positivity
  have h0c : 0 ≤ (d : ℝ) * B := by positivity
  have hM_mul : M * 1 ≤ M * (1 + ‖x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x]) hM_pos.le
  exact ⟨ha_sq.trans ((by linarith : (d : ℝ) ^ 2 * B ^ 2 ≤ M * 1).trans hM_mul),
    (hBb x).trans ((by linarith : B_b ≤ M * 1).trans hM_mul),
    hb_sq.trans ((by linarith : B_b ^ 2 ≤ M * 1).trans hM_mul),
    hsigma_sq.trans ((by linarith : (d : ℝ) * B ≤ M * 1).trans hM_mul)⟩

/-- If `0 < T` and `v` solves the Kolmogorov Cauchy problem, then `u₀` is continuous on `ℝ^d`. -/
theorem IsKolmogorovCauchySolution.continuous_init {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : IsKolmogorovCauchySolution b σ u₀ h T v) (hT : 0 < T) : Continuous u₀ := by
  have heq : u₀ = fun x ↦ v 0 x 0 := funext fun x ↦ by
    have h0 := hv.init x 0; simp at h0; exact h0.symm
  rw [heq]
  exact hv.continuousOn_v.comp_continuous
    (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ((0 : ℝ), x, (0 : ℝ))) (by fun_prop) fun x ↦
    ⟨⟨le_rfl, hT.le⟩, mem_univ x, mem_univ 0⟩

/-- Under `Assumption1`, existence of a classical Kolmogorov Cauchy solution on `[0, T]` (`0 < T`)
implies `|u₀ x| ≤ linfNorm u₀` for every `x ∈ ℝ^d`. -/
theorem IsKolmogorovCauchySolution.abs_u₀_le_linfNorm {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hv : IsKolmogorovCauchySolution b σ u₀ h T v)
    (hA : Assumption1 d b σ u₀ h) (hT : 0 < T) (x : EuclideanSpace ℝ (Fin d)) :
    |u₀ x| ≤ linfNorm u₀ :=
  let ⟨U₀, _, hU₀⟩ := hA.u₀_bdd; abs_le_linfNorm_of_continuous (hv.continuous_init hT) ⟨U₀, hU₀⟩ x

/-- Gaussian gauge transformation `v(t, x, y) = uTilde(t, x, y) exp(-y² / (2T))`. -/
noncomputable def kolmogorovGaugeTransform (T : ℝ)
    (uTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  uTilde t x y * Real.exp (-y ^ 2 / (2 * T))
@[simp, grind =] lemma kolmogorovGaugeTransform_apply (T : ℝ)
    (uTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    kolmogorovGaugeTransform T uTilde t x y = uTilde t x y * Real.exp (-y ^ 2 / (2 * T)) := by rfl

/-- Pointwise equivalence under `v = kolmogorovGaugeTransform T uTilde` (`T ≠ 0`): `v` satisfies
`∂_t v = ℒ_x⋆ v - h(x) ∂_y v` at `(t, x, y)` iff `uTilde` satisfies
`∂_t uTilde = ℒ_x⋆ uTilde + (h(x) / T) uTilde · y - h(x) ∂_y uTilde`. -/
theorem kolmogorovGaugeTransform_pde_iff {T : ℝ} (hT : T ≠ 0)
    {uTilde : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ uTilde s x y) t)
    (hx : ContDiff ℝ 2 (fun z ↦ uTilde t z y))
    (hy : DifferentiableAt ℝ (fun r ↦ uTilde t x r) y) :
    (deriv (fun s ↦ kolmogorovGaugeTransform T uTilde s x y) t =
        formalAdjoint b σ (fun z ↦ kolmogorovGaugeTransform T uTilde t z y) x -
          h x * deriv (fun r ↦ kolmogorovGaugeTransform T uTilde t x r) y) ↔
      deriv (fun s ↦ uTilde s x y) t = formalAdjoint b σ (fun z ↦ uTilde t z y) x +
        (h x / T) * uTilde t x y * y - h x * deriv (fun r ↦ uTilde t x r) y := by
  let E : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / (2 * T))
  have hE_pos : 0 < E y := Real.exp_pos _
  have hdt : deriv (fun s ↦ kolmogorovGaugeTransform T uTilde s x y) t =
      deriv (fun s ↦ uTilde s x y) t * E y := (ht.hasDerivAt.mul_const (E y)).deriv
  have hdx : formalAdjoint b σ (fun z ↦ kolmogorovGaugeTransform T uTilde t z y) x =
      formalAdjoint b σ (fun z ↦ uTilde t z y) x * E y := formalAdjoint_mul_const b σ hx (E y) x
  have hE_deriv : HasDerivAt E (E y * (-y / T)) y := by
    have hquad : HasDerivAt (fun r : ℝ ↦ -r ^ 2 / (2 * T)) (-y / T) y := by
      have hp : HasDerivAt (fun r : ℝ ↦ -(r ^ 2 / (2 * T)))
          (-((2 : ℝ) * y ^ (2 - 1) / (2 * T))) y := ((hasDerivAt_pow 2 y).div_const (2 * T)).neg
      convert hp using 2; · ring
      · field_simp [hT]; simp
    simpa only [E] using hquad.exp
  have hdy : deriv (fun r ↦ kolmogorovGaugeTransform T uTilde t x r) y =
      deriv (fun r ↦ uTilde t x r) y * E y + uTilde t x y * (E y * (-y / T)) :=
    (hy.hasDerivAt.mul hE_deriv).deriv
  rw [hdt, hdx, hdy, show formalAdjoint b σ (fun z ↦ uTilde t z y) x * E y -
      h x * (deriv (fun r ↦ uTilde t x r) y * E y + uTilde t x y * (E y * (-y / T))) =
      (formalAdjoint b σ (fun z ↦ uTilde t z y) x +
        (h x / T) * uTilde t x y * y - h x * deriv (fun r ↦ uTilde t x r) y) * E y by ring,
    mul_left_inj' hE_pos.ne']

end RegularityAndGauge

section ConstantsAndWitnesses

variable {d : ℕ}

/-- Standard Gaussian `L^{q₂}` moment constant `κ(q₂) = √2 (Γ((q₂ + 1)/2) / √π)^{1/q₂}`. -/
noncomputable def gaussianLpMomentConst (q₂ : ℝ) : ℝ := ProbabilityTheory.stdGaussianLpConst q₂
lemma gaussianLpMomentConst_def (q₂ : ℝ) :
    gaussianLpMomentConst q₂ = ProbabilityTheory.stdGaussianLpConst q₂ := by rfl

/-- Closed-form Gamma representation `κ(q₂) = √2 (Γ((q₂ + 1)/2) / √π)^{1/q₂}` for `q₂ > 0`. -/
theorem gaussianLpMomentConst_eq_sqrt_two_mul_gamma {q₂ : ℝ} (hq₂ : 0 < q₂) :
    gaussianLpMomentConst q₂ = √2 * (Real.Gamma ((q₂ + 1) / 2) / √Real.pi) ^ (1 / q₂) :=
  ProbabilityTheory.stdGaussianLpConst_eq_sqrt_two_mul_gamma hq₂

/-- Sharp repaired small-time constant `𝒞` incorporating `M` in `√(2 M (1 + K²)(1 + T))`. -/
noncomputable def approxConstant (u₀Sup cSup hSup M L K T q₁ q₂ : ℝ) : ℝ :=
  (2 / √3) * u₀Sup * Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2 + √M + M / 2)) *
    (gaussianLpMomentConst q₂ + √T * hSup) * L * √(2 * M * (1 + K ^ 2) * (1 + T))
lemma approxConstant_def (u₀Sup cSup hSup M L K T q₁ q₂ : ℝ) :
    approxConstant u₀Sup cSup hSup M L K T q₁ q₂ =
      (2 / √3) * u₀Sup * Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2 + √M + M / 2)) *
        (gaussianLpMomentConst q₂ + √T * hSup) * L * √(2 * M * (1 + K ^ 2) * (1 + T)) := by rfl

/-- Literal small-time constant expression without `M` under the outer radical. -/
noncomputable def paperApproxConstant (u₀Sup cSup hSup M L K T q₁ q₂ : ℝ) : ℝ :=
  (2 / √3) * u₀Sup * Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2 + √M + M / 2)) *
    (gaussianLpMomentConst q₂ + √T * hSup) * L * √(2 * (1 + K ^ 2) * (1 + T))
lemma paperApproxConstant_def (u₀Sup cSup hSup M L K T q₁ q₂ : ℝ) :
    paperApproxConstant u₀Sup cSup hSup M L K T q₁ q₂ =
      (2 / √3) * u₀Sup * Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2 + √M + M / 2)) *
        (gaussianLpMomentConst q₂ + √T * hSup) * L * √(2 * (1 + K ^ 2) * (1 + T)) := by rfl

/-- Exact scaling relation `approxConstant = √M * paperApproxConstant` for `0 ≤ M`. -/
theorem approxConstant_eq_sqrt_mul_paperApproxConstant
    {u₀Sup cSup hSup M L K T q₁ q₂ : ℝ} (hM : 0 ≤ M) :
    approxConstant u₀Sup cSup hSup M L K T q₁ q₂ =
      √M * paperApproxConstant u₀Sup cSup hSup M L K T q₁ q₂ := by
  rw [approxConstant_def, paperApproxConstant_def,
    show 2 * M * (1 + K ^ 2) * (1 + T) = M * (2 * (1 + K ^ 2) * (1 + T)) by ring,
    Real.sqrt_mul hM]; ring

/-- Nonnegativity of `approxConstant` under `0 ≤ u₀Sup, hSup, L`. -/
theorem approxConstant_nonneg {u₀Sup cSup hSup M L K T q₁ q₂ : ℝ}
    (hu₀ : 0 ≤ u₀Sup) (hh : 0 ≤ hSup) (hL : 0 ≤ L) :
    0 ≤ approxConstant u₀Sup cSup hSup M L K T q₁ q₂ := by
  rw [approxConstant_def, gaussianLpMomentConst_def]
  have hκ := ProbabilityTheory.stdGaussianLpConst_nonneg q₂; positivity

/-- Monotonicity of `approxConstant` in the spatial radius `K` when `‖x‖ ≤ K` and
`0 ≤ u₀Sup, hSup, M, L, T`. -/
theorem approxConstant_le_of_norm_le {u₀Sup cSup hSup M L T q₁ q₂ : ℝ}
    (hu₀ : 0 ≤ u₀Sup) (hh : 0 ≤ hSup) (hM : 0 ≤ M) (hL : 0 ≤ L) (hT : 0 ≤ T)
    {x : EuclideanSpace ℝ (Fin d)} {K : ℝ} (hx : ‖x‖ ≤ K) :
    approxConstant u₀Sup cSup hSup M L ‖x‖ T q₁ q₂ ≤
      approxConstant u₀Sup cSup hSup M L K T q₁ q₂ := by
  rw [approxConstant_def, approxConstant_def, gaussianLpMomentConst_def]
  have hκ := ProbabilityTheory.stdGaussianLpConst_nonneg q₂
  have hpref : 0 ≤ (2 / √3) * u₀Sup *
      Real.exp (T * (cSup + (q₁ - 1) / 2 * hSup ^ 2 + √M + M / 2)) *
      (ProbabilityTheory.stdGaussianLpConst q₂ + √T * hSup) * L := by positivity
  have hsq : ‖x‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by gcongr)) hpref

/-- Non-degenerate intended-domain witness for `Assumption1` in every dimension `d ≥ 1` using
`b ≡ 0`, `σ ≡ I_d`, the multivariate standard Gaussian probability density
`u₀(x) = (2π)^{-d/2} exp(-‖x‖² / 2)`, and `h(x) = sin(x₀)`. -/
theorem exists_assumption1_witness {d : ℕ} (hd : 0 < d) :
    ∃ (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (u₀ h : EuclideanSpace ℝ (Fin d) → ℝ),
      Assumption1 d b σ u₀ h ∧ (∀ x, 0 < u₀ x) ∧ ∫ x, u₀ x = 1 ∧ h ≠ 0 := by
  let i₀ : Fin d := ⟨0, hd⟩
  let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  let σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ 1
  let c_norm : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ c_norm * Real.exp (-‖x‖ ^ 2 / 2)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.sin (x.ofLp i₀)
  have hc_pos : 0 < c_norm := Real.rpow_pos_of_pos (by positivity) _
  have hu₀_pos : ∀ x, 0 < u₀ x := fun x ↦ mul_pos hc_pos (Real.exp_pos _)
  have ha_const : ∀ x, diffusionMatrix σ x = 1 := fun x ↦ by simp [diffusionMatrix, σ]
  have haij : ∀ i j, (fun y ↦ diffusionMatrix σ y i j) =
      fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) i j := fun i j ↦ funext fun y ↦ by rw [ha_const y]
  have hu₀_int : Integrable u₀ volume ∧ ∫ x, u₀ x = 1 := by
    let g₁ : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)
    let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hexp_pt : ∀ x : EuclideanSpace ℝ (Fin d),
        Real.exp (-‖x‖ ^ 2 / 2) = ∏ i : Fin d, g₁ (e x i) := fun x ↦ by
      simp only [e, MeasurableEquiv.coe_toLp_symm, g₁, ← Real.exp_sum]
      congr 1; rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
      rw [neg_div, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hexp_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖ ^ 2 / 2))
        volume := by
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖ ^ 2 / 2)) =
        (fun y : Fin d → ℝ ↦ ∏ i : Fin d, g₁ (y i)) ∘ e from funext hexp_pt]
      exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr
        (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by norm_num))
    refine ⟨hexp_int.const_mul c_norm, ?_⟩
    change ∫ x, c_norm * Real.exp (-‖x‖ ^ 2 / 2) = 1
    simp_rw [integral_const_mul, hexp_pt]
    rw [hmp.integral_comp' (fun y : Fin d → ℝ ↦ ∏ i, g₁ (y i)),
      MeasureTheory.integral_fintype_prod_volume_eq_pow g₁, Fintype.card_fin]
    have hg₁_val : ∫ t : ℝ, g₁ t = (2 * Real.pi) ^ (1 / 2 : ℝ) := by
      change ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) = _
      rw [integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
        Real.sqrt_eq_rpow]
    rw [hg₁_val, ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) d,
      ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity),
      show -(d : ℝ) / 2 + 1 / 2 * (d : ℝ) = 0 by ring, Real.rpow_zero]
  refine ⟨b, σ, u₀, h, ⟨⟨1 / 2, 2, by norm_num, by norm_num, fun x z ↦ ?_⟩,
    fun _ ↦ contDiff_const, fun i j ↦ by rw [haij i j]; exact contDiff_const,
    ⟨1, zero_le_one, fun x ↦ ?_⟩, ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [σ]⟩,
    by fun_prop, fun x ↦ (hu₀_pos x).le, ⟨c_norm, hc_pos.le, fun x ↦ ?_⟩, hu₀_int,
    ⟨1, zero_le_one, fun x ↦ Real.abs_sin_le_one _⟩, ⟨1, zero_le_one, fun x₁ x₂ ↦ ?_⟩⟩,
    hu₀_pos, hu₀_int.2, fun hh0 ↦ ?_⟩
  · rw [show (∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * z.ofLp i * z.ofLp j) =
        ∑ i : Fin d, z.ofLp i ^ 2 by
      rw [ha_const x]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply, sq]]
    have hsq_nn : 0 ≤ ∑ i : Fin d, z.ofLp i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  · refine ⟨fun i ↦ by simp [b], fun i j ↦ ⟨?_, by rw [haij i j]; simp⟩⟩
    rw [ha_const x]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · rw [abs_of_pos (hu₀_pos x)]
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])) hc_pos.le).trans_eq (mul_one _)
  · calc |h x₁ - h x₂| ≤ |x₁.ofLp i₀ - x₂.ofLp i₀| := Real.abs_sin_sub_sin_le _ _
      _ ≤ 1 * ‖x₁ - x₂‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x₁ - x₂) i₀
  · have hval : h (EuclideanSpace.single i₀ (Real.pi / 2)) = 0 := congrFun hh0 _
    simp [h, Real.sin_pi_div_two] at hval

/-- Formal-adjoint benchmark in `d = 2`: for `a(x) = I₂` and linear drift `b(x) = (x₀, 0)`,
`adjointPotential b σ x = -1` and `formalAdjoint b σ (fun _ ↦ 1) x = -1 ≠ 0`, matching
integration by parts `∫ (ℒ_x f) · 1 = ∫ f · (-1)`. -/
theorem not_formalAdjoint_with_zero_potential_2d :
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x.ofLp 0, 0]
    let σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    ∀ x : EuclideanSpace ℝ (Fin 2),
      adjointPotential b σ x = -1 ∧ formalAdjoint b σ (fun _ ↦ 1) x ≠ 0 := by
  intro b σ x
  have ha : ∀ i j : Fin 2, (fun y ↦ diffusionMatrix σ y i j) =
      fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun _ _ ↦ funext fun _ ↦ by
    simp [diffusionMatrix, σ]
  have hb0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (b y).ofLp 0) =
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by ext y; simp [b]
  have hb1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (b y).ofLp 1) = fun _ ↦ 0 := by ext y; simp [b]
  have hd0 : coordPartial 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (b y).ofLp 0) x = 1 := by
    rw [coordPartial_apply, hb0, ContinuousLinearMap.fderiv]; simp
  have hc : adjointPotential b σ x = -1 := by
    rw [adjointPotential_apply, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [ha i j]; simp, Fin.sum_univ_two, hd0]; simp [hb1]
  exact ⟨hc, by rw [formalAdjoint_eq_principalAdjoint_add, hc]; simp [principalAdjoint_apply]⟩

end ConstantsAndWitnesses

end Papers.arxiv_2105_12416
