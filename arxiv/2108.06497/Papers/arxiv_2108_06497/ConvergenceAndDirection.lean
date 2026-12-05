module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, A. K. Das, R. Jana, "Bounded
   Homotopy Path Approach to Find the Solution of Linear Complementarity Problems",
   arXiv:2108.06497 (v2), https://arxiv.org/abs/2108.06497. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06497.HomotopySystem
public import Papers.arxiv_2108_06497.RegularityAndBoundedness
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Convergence Criteria, Predictor-Corrector Algorithm, and Initial Direction

This module formalizes the limiting-point LCP characterizations, the predictor-corrector arc-length
homotopy algorithm, and the initial predictor-direction determinant theorem of Dutta, Das, and Jana
(`arXiv:2108.06497` v2, Section 3, `homotopy.tex:439-652`):

1. **Complementarity residuals (`Remark 3.2`, ``)**: `deltaW` ($\Delta\bar{w}$),
   `deltaX` ($\Delta\bar{x}$), and the four limiting identities (`remark_me_identities`).
2. **Sufficient and necessary LCP conditions (`homotopy.tex:445-467`; `Theorem 3.8`,
   ``, `homotopy.tex:474-479`)**: `isLCPSol_iff_delta_or_sum_pos` and
   `isLCPSol_of_isUnit_W_add_XA_transpose`.
3. **Arc-length ODE & predictor-corrector step (`Remark 3.3` ``, Subsection
   `Algorithm`)**: `extPointProdEuclideanNorm`, `isUnitSpeedHomotopyCurve`,
   `isUnitSpeedHomotopyCurve_iff`, `deriv_kktHomotopy_eq_zero_of_isUnitSpeed`,
   `deriv_kktHomotopy_eq_zero_of_isUnitSpeed_interior`,
   `isUnitSpeedHomotopyCurve_of_smoothCurve`, `exists_isUnitSpeedHomotopyCurve`,
   `exists_isUnitSpeedHomotopyCurve_witness`, `moorePenroseRight`,
   `mul_moorePenroseRight_of_isUnit`, `AlgorithmParams`, `defaultAlgorithmParams`, `stepLength`,
   `predictorPoint`, `correctorStep`, and `feasibilityStepCheck`.
4. **Initial predictor direction (`Theorem 3.10` `` and following remark)**:
   `unnormPredictorDir`, `mulVec_inv_mulVec_sub_eq_zero_of_isUnit`,
   `fromBlocks_mulVec_unnormPredictorDir_eq_zero`, `fromBlocks_mulVec_unnormPredictorDir_inl`,
   `augmentedJacobian_mulVec_unnormPredictorDir`, `jacobianY`, `jacobianLam`, `jacobianYAtOne`,
   `jacobianLamAtOne`, `det_jacobianYAtOne`, `det_jacobianYAtOne_pos`, `isUnit_jacobianYAtOne`,
   `augmentedJacobian`, `det_augmentedJacobian_of_isUnit`, `theorem_direction_det_neg`,
   `det_augmentedJacobian_neg_iff`, and `det_augmentedJacobian_pos_iff`.

## Main declarations

- `Papers.arxiv_2108_06497.deltaW`, `Papers.arxiv_2108_06497.deltaX`,
  `Papers.arxiv_2108_06497.remark_me_identities`.
- `Papers.arxiv_2108_06497.isLCPSol_iff_delta_or_sum_pos`,
  `Papers.arxiv_2108_06497.isLCPSol_of_isUnit_W_add_XA_transpose`.
- `Papers.arxiv_2108_06497.extPointProdEuclideanNorm`,
  `Papers.arxiv_2108_06497.isUnitSpeedHomotopyCurve`,
  `Papers.arxiv_2108_06497.isUnitSpeedHomotopyCurve_iff`,
  `Papers.arxiv_2108_06497.deriv_kktHomotopy_eq_zero_of_isUnitSpeed`,
  `Papers.arxiv_2108_06497.deriv_kktHomotopy_eq_zero_of_isUnitSpeed_interior`,
  `Papers.arxiv_2108_06497.isUnitSpeedHomotopyCurve_of_smoothCurve`,
  `Papers.arxiv_2108_06497.exists_isUnitSpeedHomotopyCurve`,
  `Papers.arxiv_2108_06497.exists_isUnitSpeedHomotopyCurve_witness`.
- `Papers.arxiv_2108_06497.moorePenroseRight`,
  `Papers.arxiv_2108_06497.mul_moorePenroseRight_of_isUnit`,
  `Papers.arxiv_2108_06497.AlgorithmParams`,
  `Papers.arxiv_2108_06497.defaultAlgorithmParams`,
  `Papers.arxiv_2108_06497.stepLength`, `Papers.arxiv_2108_06497.predictorPoint`,
  `Papers.arxiv_2108_06497.correctorStep`, `Papers.arxiv_2108_06497.feasibilityStepCheck`.
- `Papers.arxiv_2108_06497.unnormPredictorDir`,
  `Papers.arxiv_2108_06497.mulVec_inv_mulVec_sub_eq_zero_of_isUnit`,
  `Papers.arxiv_2108_06497.fromBlocks_mulVec_unnormPredictorDir_eq_zero`,
  `Papers.arxiv_2108_06497.fromBlocks_mulVec_unnormPredictorDir_inl`,
  `Papers.arxiv_2108_06497.augmentedJacobian_mulVec_unnormPredictorDir`.
- `Papers.arxiv_2108_06497.jacobianY`, `Papers.arxiv_2108_06497.jacobianLam`,
  `Papers.arxiv_2108_06497.jacobianYAtOne`, `Papers.arxiv_2108_06497.jacobianLamAtOne`,
  `Papers.arxiv_2108_06497.det_jacobianYAtOne`,
  `Papers.arxiv_2108_06497.det_jacobianYAtOne_pos`,
  `Papers.arxiv_2108_06497.isUnit_jacobianYAtOne`,
  `Papers.arxiv_2108_06497.augmentedJacobian`,
  `Papers.arxiv_2108_06497.det_augmentedJacobian_of_isUnit`,
  `Papers.arxiv_2108_06497.theorem_direction_det_neg`,
  `Papers.arxiv_2108_06497.det_augmentedJacobian_neg_iff`,
  `Papers.arxiv_2108_06497.det_augmentedJacobian_pos_iff`.

## Source correspondence

Read against `homotopy.tex` (v2):

- Remark 3.2 (``, `homotopy.tex:439-442`): `deltaW`, `deltaX`, `remark_me_identities`.
- Theorem (`homotopy.tex:445-467`): `isLCPSol_iff_delta_or_sum_pos`.
- Theorem 3.8 (``, `homotopy.tex:474-479`): `isLCPSol_of_isUnit_W_add_XA_transpose`.
- Remark 3.3 (``, `homotopy.tex:539-558`): `extPointProdEuclideanNorm`,
  `isUnitSpeedHomotopyCurve`, `isUnitSpeedHomotopyCurve_iff`,
  `deriv_kktHomotopy_eq_zero_of_isUnitSpeed`,
  `deriv_kktHomotopy_eq_zero_of_isUnitSpeed_interior`,
  `isUnitSpeedHomotopyCurve_of_smoothCurve`, `exists_isUnitSpeedHomotopyCurve`,
  `exists_isUnitSpeedHomotopyCurve_witness`, `feasibilityStepCheck`.
- Subsection Algorithm (`homotopy.tex:561-580`): `AlgorithmParams`, `defaultAlgorithmParams`,
  `stepLength`, `unnormPredictorDir`, `mulVec_inv_mulVec_sub_eq_zero_of_isUnit`,
  `fromBlocks_mulVec_unnormPredictorDir_eq_zero`,
  `fromBlocks_mulVec_unnormPredictorDir_inl`,
  `augmentedJacobian_mulVec_unnormPredictorDir`, `predictorPoint`, `correctorStep`,
  `moorePenroseRight`, `mul_moorePenroseRight_of_isUnit`.
- Theorem 3.10 (``, `homotopy.tex:581-644`): `jacobianY`, `jacobianLam`,
  `jacobianYAtOne`, `jacobianLamAtOne`, `det_jacobianYAtOne`, `det_jacobianYAtOne_pos`,
  `isUnit_jacobianYAtOne`, `augmentedJacobian`, `theorem_direction_det_neg`.
- Sign remark (`homotopy.tex:646-652`): `det_augmentedJacobian_of_isUnit`,
  `det_augmentedJacobian_neg_iff`, `det_augmentedJacobian_pos_iff`.
-/

public section

open Filter Matrix Set
open scoped BigOperators Topology

namespace Papers.arxiv_2108_06497

noncomputable section

private theorem limitingSystem_elim {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y : ExtPoint n} (hlim : limitingSystem A q y) :
    ((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2 = 0) ∧
      (∀ i, y.2.1 i * y.1 i = 0) ∧
      (∀ i, y.2.2 i * (A *ᵥ y.1 + q) i = 0) := by
  have h0 : kktHomotopy A q y y 0 = 0 := (kktHomotopy_zero_eq_zero_iff A q y y).mpr hlim
  refine ⟨?_, ?_, ?_⟩
  · ext i
    have hi := congrFun (congrArg Prod.fst h0) i
    simpa [kktHomotopy_fst_apply] using hi
  · intro i
    have hi := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.1) h0) i
    simpa [kktHomotopy_snd_fst_apply] using hi
  · intro i
    have hi := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.2) h0) i
    simpa [kktHomotopy_snd_snd_apply] using hi

/-! ### Complementarity residual decompositions and convergence theorems -/

section LimitingConvergence

/-- Dual residual `Δw̄ = (A x̄ + q) - z̄₁` in Remark 3.2 (``, `homotopy.tex:441`). -/
def deltaW {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (y : ExtPoint n) :
    Fin n → ℝ :=
  (A *ᵥ y.1 + q) - y.2.1

/-- Primal residual `Δx̄ = x̄ - z̄₂` in Remark 3.2 (``, `homotopy.tex:441`). -/
def deltaX {n : ℕ} (y : ExtPoint n) : Fin n → ℝ :=
  y.1 - y.2.2

@[simp]
theorem deltaW_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) (y : ExtPoint n)
    (i : Fin n) : deltaW A q y i = (A *ᵥ y.1 + q) i - y.2.1 i := by
  simp [deltaW]

@[simp]
theorem deltaX_apply {n : ℕ} (y : ExtPoint n) (i : Fin n) : deltaX y i = y.1 i - y.2.2 i := by
  simp [deltaX]

/-- Remark 3.2 (``, `homotopy.tex:439-442`): at any solution `y = (x̄, z̄₁, z̄₂)` of the
limiting system (`\lambda = 0`), `Δw̄ = (A x̄ + q) - z̄₁` and `Δx̄ = x̄ - z̄₂` satisfy:
(a) `Δw̄ + Aᵀ Δx̄ = 0`,
(b) `w̄ᵢ x̄ᵢ = Δw̄ᵢ x̄ᵢ`,
(c) `w̄ᵢ x̄ᵢ = Δx̄ᵢ w̄ᵢ`, and
(d) `x̄ᵢ Δw̄ᵢ = w̄ᵢ Δx̄ᵢ` for every `i`. -/
theorem remark_me_identities {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y : ExtPoint n} (hlim : limitingSystem A q y) :
    (deltaW A q y + Aᵀ *ᵥ deltaX y = 0) ∧
      (∀ i, (A *ᵥ y.1 + q) i * y.1 i = deltaW A q y i * y.1 i) ∧
      (∀ i, (A *ᵥ y.1 + q) i * y.1 i = deltaX y i * (A *ᵥ y.1 + q) i) ∧
      (∀ i, y.1 i * deltaW A q y i = (A *ᵥ y.1 + q) i * deltaX y i) := by
  obtain ⟨heq, hz₁, hz₂⟩ := limitingSystem_elim hlim
  have ha : deltaW A q y + Aᵀ *ᵥ deltaX y = 0 := by
    have hdx_eq : deltaX y = y.1 - y.2.2 := by ext j; simp
    ext i
    have hi := congrFun heq i
    rw [hdx_eq]
    simp only [Pi.add_apply, deltaW_apply, mulVec_sub, Pi.sub_apply, add_mulVec, Pi.zero_apply]
      at hi ⊢
    linarith
  have hb : ∀ i, (A *ᵥ y.1 + q) i * y.1 i = deltaW A q y i * y.1 i := by
    intro i
    simp only [deltaW_apply]
    linear_combination hz₁ i
  have hc : ∀ i, (A *ᵥ y.1 + q) i * y.1 i = deltaX y i * (A *ᵥ y.1 + q) i := by
    intro i
    simp only [deltaX_apply]
    linear_combination hz₂ i
  refine ⟨ha, hb, hc, fun i ↦ ?_⟩
  calc
    y.1 i * deltaW A q y i = deltaW A q y i * y.1 i := mul_comm _ _
    _ = (A *ᵥ y.1 + q) i * y.1 i := (hb i).symm
    _ = deltaX y i * (A *ᵥ y.1 + q) i := hc i
    _ = (A *ᵥ y.1 + q) i * deltaX y i := mul_comm _ _

/-- Theorem (`homotopy.tex:445-467`): for `y = (x̄, z̄₁, z̄₂) ∈ ℱ̄₁` satisfying the limiting
system at `λ = 0`, `x̄` solves `LCP(q, A)` if and only if for every coordinate `i`, either
`Δx̄ᵢ Δw̄ᵢ = 0` or `z̄₁ᵢ + z̄₂ᵢ > 0`. -/
theorem isLCPSol_iff_delta_or_sum_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y : ExtPoint n} (hy : y ∈ clExtendedFeasibleSet A q) (hlim : limitingSystem A q y) :
    IsLCPSol A q y.1 ↔ ∀ i : Fin n, deltaX y i * deltaW A q y i = 0 ∨ 0 < y.2.1 i + y.2.2 i := by
  obtain ⟨hcl, hz₁0, hz₂0⟩ := mem_clExtendedFeasibleSet.mp hy
  obtain ⟨hx0, hw0⟩ := mem_clFeasibleSet.mp hcl
  obtain ⟨_, hz₁, hz₂⟩ := limitingSystem_elim hlim
  obtain ⟨_, hb, hc, _⟩ := remark_me_identities hlim
  constructor
  · intro hsol i
    have hcomp : y.1 i * (A *ᵥ y.1 + q) i = 0 := (isLCPSol_iff.mp hsol).2.2 i
    rcases (hx0 i).eq_or_lt with hxi | hxi_pos
    · rcases (hw0 i).eq_or_lt with hwi | hwi_pos
      · -- Case 3: `w̄ᵢ = 0` and `x̄ᵢ = 0`
        have hdx : deltaX y i = -y.2.2 i := by simp [← hxi]
        have hdw : deltaW A q y i = -y.2.1 i := by simp [← hwi]
        rcases (hz₁0 i).eq_or_lt with hz₁i | hz₁i_pos
        · left
          rw [hdw, ← hz₁i]
          simp
        · rcases (hz₂0 i).eq_or_lt with hz₂i | hz₂i_pos
          · left
            rw [hdx, ← hz₂i]
            simp
          · right
            linarith
      · -- Case 1: `w̄ᵢ > 0` and `x̄ᵢ = 0`
        have hprod : deltaX y i * (A *ᵥ y.1 + q) i = 0 := by
          rw [← hc i, ← hxi, mul_zero]
        have hdx : deltaX y i = 0 := (mul_eq_zero.mp hprod).resolve_right hwi_pos.ne'
        left
        rw [hdx]
        simp
    · -- Case 2: `x̄ᵢ > 0`, hence `w̄ᵢ = 0`
      have hwi : (A *ᵥ y.1 + q) i = 0 := (mul_eq_zero.mp hcomp).resolve_left hxi_pos.ne'
      have hprod : deltaW A q y i * y.1 i = 0 := by
        rw [← hb i, hwi, zero_mul]
      have hdw : deltaW A q y i = 0 := (mul_eq_zero.mp hprod).resolve_right hxi_pos.ne'
      left
      rw [hdw]
      simp
  · intro hall
    refine isLCPSol_iff.mpr ⟨hx0, hw0, fun i ↦ ?_⟩
    rcases hall i with hdel | hsum
    · rcases mul_eq_zero.mp hdel with hdx | hdw
      · have hprod : (A *ᵥ y.1 + q) i * y.1 i = 0 := by rw [hc i, hdx, zero_mul]
        simpa [mul_comm] using hprod
      · have hprod : (A *ᵥ y.1 + q) i * y.1 i = 0 := by rw [hb i, hdw, zero_mul]
        simpa [mul_comm] using hprod
    · -- Three cases when `z̄₁ᵢ + z̄₂ᵢ > 0` (`homotopy.tex:460-464`)
      rcases (hz₁0 i).eq_or_lt with hz₁i | hz₁i_pos
      · -- Case 2: `z̄₁ᵢ = 0`, `z̄₂ᵢ > 0`
        have hz₂i_pos : 0 < y.2.2 i := by linarith
        have hwi : (A *ᵥ y.1 + q) i = 0 :=
          (mul_eq_zero.mp (hz₂ i)).resolve_left hz₂i_pos.ne'
        simp [hwi]
      · -- Cases 1 and 3: `z̄₁ᵢ > 0` (`z̄₂ᵢ = 0` or `z̄₂ᵢ > 0`)
        have hxi : y.1 i = 0 := (mul_eq_zero.mp (hz₁ i)).resolve_left hz₁i_pos.ne'
        simp [hxi]

/-- Theorem 3.8 (``, `homotopy.tex:474-479`): if `y = (x̄, z̄₁, z̄₂) ∈ ℱ̄₁` satisfies
the limiting system at `λ = 0` and `W̄ + X̄ Aᵀ` is nonsingular (where `W̄ = diag(A x̄ + q)` and
`X̄ = diag(x̄)`), then `x̄` solves `LCP(q, A)`. -/
theorem isLCPSol_of_isUnit_W_add_XA_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {y : ExtPoint n} (hy : y ∈ clExtendedFeasibleSet A q)
    (hlim : limitingSystem A q y)
    (hunit : IsUnit (Matrix.diagonal (A *ᵥ y.1 + q) + Matrix.diagonal y.1 * Aᵀ)) :
    IsLCPSol A q y.1 := by
  obtain ⟨hcl, _, _⟩ := mem_clExtendedFeasibleSet.mp hy
  obtain ⟨hx0, hw0⟩ := mem_clFeasibleSet.mp hcl
  obtain ⟨ha, _, hc, hd⟩ := remark_me_identities hlim
  set M := Matrix.diagonal (A *ᵥ y.1 + q) + Matrix.diagonal y.1 * Aᵀ
  have hMdx : M *ᵥ deltaX y = 0 := by
    ext i
    have hai := congrFun ha i
    simp only [M, add_mulVec, Pi.add_apply, mulVec_diagonal, ← mulVec_mulVec, Pi.zero_apply]
      at hai ⊢
    calc
      (A *ᵥ y.1 + q) i * deltaX y i + y.1 i * (Aᵀ *ᵥ deltaX y) i
        = y.1 i * deltaW A q y i + y.1 i * (Aᵀ *ᵥ deltaX y) i := by rw [hd i]
      _ = y.1 i * (deltaW A q y i + (Aᵀ *ᵥ deltaX y) i) := by ring
      _ = y.1 i * 0 := by rw [hai]
      _ = 0 := mul_zero _
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hdx : deltaX y = 0 := by
    calc
      deltaX y = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ deltaX y := (one_mulVec _).symm
      _ = (M⁻¹ * M) *ᵥ deltaX y := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹ *ᵥ (M *ᵥ deltaX y) := (mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ 0 := by rw [hMdx]
      _ = 0 := mulVec_zero _
  refine isLCPSol_iff.mpr ⟨hx0, hw0, fun i ↦ ?_⟩
  have hprod : (A *ᵥ y.1 + q) i * y.1 i = 0 := by
    rw [hc i, hdx, Pi.zero_apply, zero_mul]
  simpa [mul_comm] using hprod

end LimitingConvergence

/-! ### Arc-length parameterization and predictor-corrector algorithm -/

section PredictorCorrector

/-- Exact Euclidean `L²` norm on `ExtPoint n × ℝ`, matching `exists_smoothCurve_kktHomotopy`. -/
def extPointProdEuclideanNorm {n : ℕ} (v : ExtPoint n × ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin n, (v.1.1 i) ^ 2) + (∑ i : Fin n, (v.1.2.1 i) ^ 2) +
    (∑ i : Fin n, (v.1.2.2 i) ^ 2) + v.2 ^ 2)

theorem extPointProdEuclideanNorm_nonneg {n : ℕ} (v : ExtPoint n × ℝ) :
    0 ≤ extPointProdEuclideanNorm v :=
  Real.sqrt_nonneg _

theorem sq_extPointProdEuclideanNorm {n : ℕ} (v : ExtPoint n × ℝ) :
    extPointProdEuclideanNorm v ^ 2 =
      (∑ i : Fin n, (v.1.1 i) ^ 2) + (∑ i : Fin n, (v.1.2.1 i) ^ 2) +
        (∑ i : Fin n, (v.1.2.2 i) ^ 2) + v.2 ^ 2 := by
  rw [extPointProdEuclideanNorm, Real.sq_sqrt (by positivity)]

/-- Unit-speed arc-length parameterization of the homotopy path `\Gamma_y^{(0)}` (`Remark 3.3`,
``, `homotopy.tex:539-558`): `(y(s), λ(s))` starts at `(y⁽⁰⁾, 1)` with `dλ/ds(0) < 0`,
satisfies `H_{y^{(0)}}(y(s), λ(s)) = 0`, is differentiable at every `s ∈ I`, and has unit
Euclidean speed `extPointProdEuclideanNorm (dy/ds, dλ/ds) = 1` on `I`. -/
def isUnitSpeedHomotopyCurve {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ : ExtPoint n) (I : Set ℝ) (y : ℝ → ExtPoint n) (lam : ℝ → ℝ) : Prop :=
  0 ∈ I ∧
    y 0 = y₀ ∧
    lam 0 = 1 ∧
    (∀ s ∈ I, kktHomotopy A q y₀ (y s) (lam s) = 0) ∧
    (∀ s ∈ I, DifferentiableAt ℝ (fun t ↦ (y t, lam t)) s) ∧
    (∀ s ∈ I, extPointProdEuclideanNorm (deriv (fun t ↦ (y t, lam t)) s) = 1) ∧
    deriv lam 0 < 0

theorem isUnitSpeedHomotopyCurve_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} {I : Set ℝ} {y : ℝ → ExtPoint n} {lam : ℝ → ℝ} :
    isUnitSpeedHomotopyCurve A q y₀ I y lam ↔
      0 ∈ I ∧
        y 0 = y₀ ∧
        lam 0 = 1 ∧
        (∀ s ∈ I, kktHomotopy A q y₀ (y s) (lam s) = 0) ∧
        (∀ s ∈ I, DifferentiableAt ℝ (fun t ↦ (y t, lam t)) s) ∧
        (∀ s ∈ I, extPointProdEuclideanNorm (deriv (fun t ↦ (y t, lam t)) s) = 1) ∧
        deriv lam 0 < 0 :=
  Iff.rfl

/-- Differentiating `H_{y^{(0)}}(y(s), λ(s)) = 0` along a unit-speed homotopy curve yields the
tangent ODE `H'_{y^{(0)}}(y(s), λ(s))(dy/ds, dλ/ds) = 0` at every point `s ∈ I` where `I` has
unique derivatives (`homotopy.tex:545-553`). -/
theorem deriv_kktHomotopy_eq_zero_of_isUnitSpeed {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {y₀ : ExtPoint n} {I : Set ℝ} {y : ℝ → ExtPoint n} {lam : ℝ → ℝ}
    (hcurve : isUnitSpeedHomotopyCurve A q y₀ I y lam) {s : ℝ} (hs : s ∈ I)
    (huniq : UniqueDiffWithinAt ℝ I s) :
    fderiv ℝ (fun p : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p.1 p.2) (y s, lam s)
      (deriv (fun t ↦ (y t, lam t)) s) = 0 := by
  obtain ⟨_, _, _, hzero, hdiff, _, _⟩ := hcurve
  let H₀ : ExtPoint n × ℝ → ExtPoint n := fun p ↦ kktHomotopy A q y₀ p.1 p.2
  have hH₀_eq : H₀ = kktHomotopyAt A q y₀ := (funext (kktHomotopyAt_apply A q y₀)).symm
  have hH₀_smooth : ContDiff ℝ ⊤ H₀ := hH₀_eq ▸ contDiff_kktHomotopyAt A q y₀
  have hf : DifferentiableAt ℝ H₀ (y s, lam s) :=
    (hH₀_smooth.differentiable (by simp)).differentiableAt
  have hg : DifferentiableAt ℝ (fun t ↦ (y t, lam t)) s := hdiff s hs
  have hcomp : HasDerivWithinAt (H₀ ∘ fun t ↦ (y t, lam t))
      (fderiv ℝ H₀ (y s, lam s) (deriv (fun t ↦ (y t, lam t)) s)) I s :=
    (hf.hasFDerivAt.comp_hasDerivAt s hg.hasDerivAt).hasDerivWithinAt
  have hconst : HasDerivWithinAt (H₀ ∘ fun t ↦ (y t, lam t)) 0 I s :=
    (hasDerivWithinAt_const s I (0 : ExtPoint n)).congr
      (fun t ht ↦ hzero t ht) (hzero s hs)
  rw [← hcomp.derivWithin huniq, hconst.derivWithin huniq]

/-- Specialization of `deriv_kktHomotopy_eq_zero_of_isUnitSpeed` to interior points
`s ∈ interior I`. -/
theorem deriv_kktHomotopy_eq_zero_of_isUnitSpeed_interior {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {y₀ : ExtPoint n} {I : Set ℝ} {y : ℝ → ExtPoint n} {lam : ℝ → ℝ}
    (hcurve : isUnitSpeedHomotopyCurve A q y₀ I y lam) {s : ℝ} (hs : s ∈ interior I) :
    fderiv ℝ (fun p : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p.1 p.2) (y s, lam s)
      (deriv (fun t ↦ (y t, lam t)) s) = 0 :=
  deriv_kktHomotopy_eq_zero_of_isUnitSpeed hcurve (interior_subset hs)
    ((isOpen_interior.uniqueDiffWithinAt hs).mono interior_subset)

/-- Any maximal smooth trajectory `(sMax, γ)` produced by Theorem 3.1
(`exists_smoothCurve_kktHomotopy`) yields an `isUnitSpeedHomotopyCurve` on `[0, sMax)` whose
domain satisfies `UniqueDiffWithinAt` everywhere (including at `s = 0`). -/
theorem isUnitSpeedHomotopyCurve_of_smoothCurve {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} {y₀ : ExtPoint n} {sMax : WithTop ℝ} {γ : ℝ → ExtPoint n × ℝ}
    (hγ :
      0 < sMax ∧
      γ 0 = (y₀, 1) ∧
      (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
        γ s ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ) ∧
        kktHomotopy A q y₀ (γ s).1 (γ s).2 = 0 ∧
        DifferentiableAt ℝ γ s ∧
        Real.sqrt ((∑ i : Fin n, ((deriv γ s).1.1 i) ^ 2) +
          (∑ i : Fin n, ((deriv γ s).1.2.1 i) ^ 2) +
          (∑ i : Fin n, ((deriv γ s).1.2.2 i) ^ 2) +
          (deriv γ s).2 ^ 2) = 1) ∧
      (deriv γ 0).2 < 0 ∧
      Set.InjOn γ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax} ∧
      (∀ b : ℝ, sMax = (b : WithTop ℝ) →
        0 < b ∧ ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ), ¬ MapClusterPt p (𝓝[<] b) γ)) :
    isUnitSpeedHomotopyCurve A q y₀ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax}
      (fun s ↦ (γ s).1) (fun s ↦ (γ s).2) ∧
    ∀ s ∈ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax},
      UniqueDiffWithinAt ℝ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax} s := by
  obtain ⟨hsMax, hγ0, hγ_props, hderiv0, _, _⟩ := hγ
  refine ⟨⟨⟨le_rfl, hsMax⟩, congrArg Prod.fst hγ0, congrArg Prod.snd hγ0, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    exact (hγ_props s hs.1 hs.2).2.1
  · intro s hs
    exact (hγ_props s hs.1 hs.2).2.2.1
  · intro s hs
    exact (hγ_props s hs.1 hs.2).2.2.2
  · have h0_has : HasDerivAt (fun t ↦ (γ t).2) (deriv γ 0).2 0 :=
      (ContinuousLinearMap.snd ℝ (ExtPoint n) ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hγ_props 0 le_rfl hsMax).2.2.1.hasDerivAt
    rwa [h0_has.deriv]
  · cases sMax with
    | top =>
      have hI : {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < ⊤} = Ici (0 : ℝ) := by
        ext s; simp [WithTop.coe_lt_top]
      rw [hI]
      intro s hs
      exact uniqueDiffOn_Ici 0 s hs
    | coe b =>
      have hI : {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < (b : WithTop ℝ)} = Ico (0 : ℝ) b := by
        ext s; simp
      rw [hI]
      intro s hs
      exact uniqueDiffOn_Ico 0 b s hs

/-- Existence of a unit-speed homotopy curve solving the tangent ODE on the entire interval `I`
(including `s = 0`) for any regular starting point `y₀ ∈ ℱ₁` (`Theorem 3.1` and
`Remark 3.3`). -/
theorem exists_isUnitSpeedHomotopyCurve {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q)
    (hreg : ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
      kktHomotopy A q y₀ p.1 p.2 = 0 →
        Function.Surjective
          (fderiv ℝ (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p)) :
    ∃ (I : Set ℝ) (y : ℝ → ExtPoint n) (lam : ℝ → ℝ),
      isUnitSpeedHomotopyCurve A q y₀ I y lam ∧
      ∀ s ∈ I,
        fderiv ℝ (kktHomotopyAt A q y₀) (y s, lam s) (deriv (fun t ↦ (y t, lam t)) s) = 0 := by
  obtain ⟨sMax, γ, hγ⟩ := exists_smoothCurve_kktHomotopy hy₀ hreg
  obtain ⟨hcurve, huniq⟩ := isUnitSpeedHomotopyCurve_of_smoothCurve hγ
  refine ⟨{s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax}, fun s ↦ (γ s).1, fun s ↦ (γ s).2,
    hcurve, fun s hs ↦ ?_⟩
  have hfn : kktHomotopyAt A q y₀ = fun p : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p.1 p.2 :=
    funext (kktHomotopyAt_apply A q y₀)
  rw [hfn]
  exact deriv_kktHomotopy_eq_zero_of_isUnitSpeed hcurve hs (huniq s hs)

/-- Non-vacuity witness for `isUnitSpeedHomotopyCurve` and `exists_isUnitSpeedHomotopyCurve` on
`A = !![(1 : ℝ)]`, `q = ![(0 : ℝ)]`, obtained via `dense_isRegularValue_kktHomotopy`. -/
theorem exists_isUnitSpeedHomotopyCurve_witness :
    ∃ (y₀ : ExtPoint 1) (I : Set ℝ) (y : ℝ → ExtPoint 1) (lam : ℝ → ℝ),
      y₀ ∈ extendedFeasibleSet !![(1 : ℝ)] ![(0 : ℝ)] ∧
      isUnitSpeedHomotopyCurve !![(1 : ℝ)] ![(0 : ℝ)] y₀ I y lam ∧
      ∀ s ∈ I,
        fderiv ℝ (kktHomotopyAt !![(1 : ℝ)] ![(0 : ℝ)] y₀) (y s, lam s)
          (deriv (fun t ↦ (y t, lam t)) s) = 0 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let q : Fin 1 → ℝ := ![0]
  let yInit : ExtPoint 1 := (![1], ![1], ![1])
  have hyInit : yInit ∈ extendedFeasibleSet A q := by
    rw [mem_extendedFeasibleSet, mem_feasibleSet]
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Fin.eq_zero i]; simp [yInit]
    · rw [Fin.eq_zero i]; simp [A, q, yInit]
    · rw [Fin.eq_zero i]; simp [yInit]
    · rw [Fin.eq_zero i]; simp [yInit]
  have hclo : yInit ∈ closure {y₀ ∈ extendedFeasibleSet A q |
      ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
        kktHomotopy A q y₀ p.1 p.2 = 0 →
          Function.Surjective
            (fderiv ℝ (fun p' : ExtPoint 1 × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p)} :=
    dense_isRegularValue_kktHomotopy A q hyInit
  have hne : ({y₀ ∈ extendedFeasibleSet A q |
      ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
        kktHomotopy A q y₀ p.1 p.2 = 0 →
          Function.Surjective
            (fderiv ℝ (fun p' : ExtPoint 1 × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p)}).Nonempty :=
    closure_nonempty_iff.mp ⟨yInit, hclo⟩
  obtain ⟨y₀, hy₀, hreg⟩ := hne
  obtain ⟨I, y, lam, hcurve, hode⟩ := exists_isUnitSpeedHomotopyCurve hy₀ hreg
  exact ⟨y₀, I, y, lam, hy₀, hcurve, hode⟩

/-- Right Moore–Penrose pseudoinverse `J⁺ = Jᵀ (J Jᵀ)⁻¹` used in Step 2 of Subsection `Algorithm`
(`homotopy.tex:572, 580`). -/
def moorePenroseRight {m k : ℕ} (J : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin k) (Fin m) ℝ :=
  Jᵀ * (J * Jᵀ)⁻¹

/-- When `J Jᵀ` is nonsingular, `J J⁺ = I` (`homotopy.tex:580`). -/
theorem mul_moorePenroseRight_of_isUnit {m k : ℕ} {J : Matrix (Fin m) (Fin k) ℝ}
    (hJ : IsUnit (J * Jᵀ)) : J * moorePenroseRight J = 1 := by
  dsimp [moorePenroseRight]
  rw [← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ)]

/-- Parameters for Subsection `Algorithm` (`homotopy.tex:562-578`): geometric step-shrinkage
ratio `l₀ ∈ (0, 1)`, minimum step threshold `a₀ > 0`, and tolerances `0 < ε₁ < ε₃ < ε₂`. -/
structure AlgorithmParams where
  /-- Geometric step-shrinkage ratio `l₀ ∈ (0, 1)`. -/
  l₀ : ℝ
  /-- Minimum progress threshold `a₀ > 0` in Step 2. -/
  a₀ : ℝ
  /-- Inner stopping tolerance `ε₁ > 0` in Step 5. -/
  eps₁ : ℝ
  /-- Outer termination tolerance `ε₂ > 0` in Step 4. -/
  eps₂ : ℝ
  /-- Step-length lower bound `ε₃ > 0` in Step 3. -/
  eps₃ : ℝ
  /-- Positivity `0 < l₀`. -/
  hl₀_pos : 0 < l₀
  /-- Upper bound `l₀ < 1`. -/
  hl₀_lt_one : l₀ < 1
  /-- Positivity `0 < a₀`. -/
  ha₀_pos : 0 < a₀
  /-- Positivity `0 < ε₁`. -/
  heps₁_pos : 0 < eps₁
  /-- Ordering `ε₁ < ε₃`. -/
  heps₁_lt_eps₃ : eps₁ < eps₃
  /-- Ordering `ε₃ < ε₂`. -/
  heps₃_lt_eps₂ : eps₃ < eps₂

/-- Canonical instantiation of `AlgorithmParams` with `l₀ = 1/2`, `a₀ = 10⁻³`, `ε₁ = 10⁻⁶`,
`ε₃ = 10⁻⁴`, and `ε₂ = 10⁻²`. -/
def defaultAlgorithmParams : AlgorithmParams where
  l₀ := 1 / 2
  a₀ := 1 / 1000
  eps₁ := 1 / 1000000
  eps₂ := 1 / 100
  eps₃ := 1 / 10000
  hl₀_pos := by norm_num
  hl₀_lt_one := by norm_num
  ha₀_pos := by norm_num
  heps₁_pos := by norm_num
  heps₁_lt_eps₃ := by norm_num
  heps₃_lt_eps₂ := by norm_num

/-- Geometric step length `a = l₀^l` in Step 2 of Subsection `Algorithm` (`homotopy.tex:572`). -/
def stepLength (l₀ : ℝ) (l : ℕ) : ℝ := l₀ ^ l

/-- Euler predictor point `(ỹ⁽ⁱ⁾, λ̃ᵢ) = (y⁽ⁱ⁾, λᵢ) + a • τ⁽ⁱ⁾` in Step 2 of Subsection
`Algorithm` (`homotopy.tex:572`). -/
def predictorPoint {n : ℕ} (p tau : ExtPoint n × ℝ) (a : ℝ) : ExtPoint n × ℝ :=
  p + a • tau

@[simp]
theorem predictorPoint_fst {n : ℕ} (p tau : ExtPoint n × ℝ) (a : ℝ) :
    (predictorPoint p tau a).1 = p.1 + a • tau.1 := by
  simp [predictorPoint]

@[simp]
theorem predictorPoint_snd {n : ℕ} (p tau : ExtPoint n × ℝ) (a : ℝ) :
    (predictorPoint p tau a).2 = p.2 + a * tau.2 := by
  simp [predictorPoint]

/-- Newton corrector point `(y⁽ⁱ⁺¹⁾, λᵢ₊₁) = (ỹ⁽ⁱ⁾, λ̃ᵢ) - (ŷ⁽ⁱ⁾, λ̂ᵢ)` in Step 3 of Subsection
`Algorithm` (`homotopy.tex:574`). -/
def correctorStep {n : ℕ} (tildeP hatP : ExtPoint n × ℝ) : ExtPoint n × ℝ :=
  tildeP - hatP

@[simp]
theorem correctorStep_fst {n : ℕ} (tildeP hatP : ExtPoint n × ℝ) :
    (correctorStep tildeP hatP).1 = tildeP.1 - hatP.1 := by
  simp [correctorStep]

@[simp]
theorem correctorStep_snd {n : ℕ} (tildeP hatP : ExtPoint n × ℝ) :
    (correctorStep tildeP hatP).2 = tildeP.2 - hatP.2 := by
  simp [correctorStep]

/-- Step-length feasibility check in Remark 3.3 (``, `homotopy.tex:556`):
`0 < λ̃ᵢ - λ̂ᵢ < 1` and `ỹ⁽ⁱ⁾ - ŷ⁽ⁱ⁾ ∈ ℱ̄₁`. -/
def feasibilityStepCheck {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (tildeY hatY : ExtPoint n) (tildeLam hatLam : ℝ) : Prop :=
  0 < tildeLam - hatLam ∧ tildeLam - hatLam < 1 ∧ (tildeY - hatY) ∈ clExtendedFeasibleSet A q

theorem feasibilityStepCheck_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (tildeY hatY : ExtPoint n) (tildeLam hatLam : ℝ) :
    feasibilityStepCheck A q tildeY hatY tildeLam hatLam ↔
      0 < tildeLam - hatLam ∧ tildeLam - hatLam < 1 ∧
        (tildeY - hatY) ∈ clExtendedFeasibleSet A q := by
  simp [feasibilityStepCheck]

end PredictorCorrector

/-! ### Jacobian determinant and positive initial predictor direction -/

section PredictorDirection

private def triFinEquiv (n : ℕ) : (Fin n ⊕ Fin n) ⊕ Fin n ≃ Fin (3 * n) :=
  ((finSumFinEquiv.sumCongr (Equiv.refl (Fin n))).trans finSumFinEquiv).trans
    (finCongr (by omega))

private def jacobianYBlocks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y : ExtPoint n) (lam : ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ Fin n) ((Fin n ⊕ Fin n) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks
      ((1 - lam) • (A + Aᵀ) + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
      (-((1 - lam) • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (Matrix.diagonal y.2.1)
      (Matrix.diagonal y.1))
    (Matrix.of (Sum.elim (-((1 - lam) • Aᵀ)) (0 : Matrix (Fin n) (Fin n) ℝ)))
    (Matrix.of fun i ↦
      Sum.elim ((Matrix.diagonal y.2.2 * A) i) ((0 : Matrix (Fin n) (Fin n) ℝ) i))
    (Matrix.diagonal (A *ᵥ y.1 + q))

private def jacobianLamBlocks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ y : ExtPoint n) : (Fin n ⊕ Fin n) ⊕ Fin n → ℝ :=
  Sum.elim
    (Sum.elim
      ((y.1 - y₀.1) - ((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2))
      (-(Matrix.diagonal y₀.2.1 *ᵥ y₀.1)))
    (-(Matrix.diagonal y₀.2.2 *ᵥ (A *ᵥ y₀.1 + q)))

/-- The `3n × 3n` Jacobian block `R₁ = ∂H/∂y(y, y⁽⁰⁾, λ)` (`homotopy.tex:597-601, 647-651`):
`[[(1 - λ)(A + Aᵀ) + λI, -(1 - λ)I, -(1 - λ)Aᵀ], [Z₁, X, 0], [Z₂ A, 0, W]]`. -/
def jacobianY {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y : ExtPoint n) (lam : ℝ) : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ :=
  Matrix.reindex (triFinEquiv n) (triFinEquiv n) (jacobianYBlocks A q y lam)

/-- The `3n`-vector `R₂ = ∂H/∂λ(y, y⁽⁰⁾, λ)` (`homotopy.tex:597-601`). -/
def jacobianLam {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ y : ExtPoint n) : Fin (3 * n) → ℝ :=
  jacobianLamBlocks A q y₀ y ∘ (triFinEquiv n).symm

/-- The `3n × 3n` Jacobian block `R₁⁽⁰⁾ = ∂H/∂y(y⁽⁰⁾, 1)` at the initial point
(`homotopy.tex:614-617`). -/
def jacobianYAtOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ : ExtPoint n) : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ :=
  jacobianY A q y₀ 1

/-- The `3n`-vector `R₂⁽⁰⁾ = ∂H/∂λ(y⁽⁰⁾, 1)` at the initial point (`homotopy.tex:618-622`). -/
def jacobianLamAtOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ : ExtPoint n) : Fin (3 * n) → ℝ :=
  jacobianLam A q y₀ y₀

/-- Determinant formula at `(y⁽⁰⁾, 1)` (`homotopy.tex:614-617, 639`):
`det(R₁⁽⁰⁾) = ∏ i, x⁽⁰⁾ᵢ (A x⁽⁰⁾ + q)ᵢ`. -/
theorem det_jacobianYAtOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (y₀ : ExtPoint n) :
    Matrix.det (jacobianYAtOne A q y₀) = ∏ i : Fin n, y₀.1 i * (A *ᵥ y₀.1 + q) i := by
  have hzero : Matrix.of (Sum.elim (0 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin n) ℝ)) =
      (0 : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ) := by
    ext (i | i) j <;> rfl
  have hblocks : jacobianYBlocks A q y₀ 1 =
      Matrix.fromBlocks
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0
          (Matrix.diagonal y₀.2.1) (Matrix.diagonal y₀.1))
        (0 : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ)
        (Matrix.of fun i ↦
          Sum.elim ((Matrix.diagonal y₀.2.2 * A) i) ((0 : Matrix (Fin n) (Fin n) ℝ) i))
        (Matrix.diagonal (A *ᵥ y₀.1 + q)) := by
    simp [jacobianYBlocks, hzero]
  rw [jacobianYAtOne, jacobianY, Matrix.det_reindex_self, hblocks,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_mul_distrib]

/-- For `y₀ ∈ ℱ₁`, `det(R₁⁽⁰⁾) > 0` (`homotopy.tex:639`). -/
theorem det_jacobianYAtOne_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) :
    0 < Matrix.det (jacobianYAtOne A q y₀) := by
  obtain ⟨hfeas, _, _⟩ := mem_extendedFeasibleSet.mp hy₀
  obtain ⟨hx₀, hAx₀⟩ := mem_feasibleSet.mp hfeas
  rw [det_jacobianYAtOne]
  exact Finset.prod_pos fun i _ ↦ mul_pos (hx₀ i) (hAx₀ i)

/-- For `y₀ ∈ ℱ₁`, the initial Jacobian block `R₁⁽⁰⁾` is nonsingular (`IsUnit`). -/
theorem isUnit_jacobianYAtOne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) :
    IsUnit (jacobianYAtOne A q y₀) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (det_jacobianYAtOne_pos hy₀).ne'.isUnit

/-- Unnormalized predictor tangent direction `τ⁽⁰⁾ = (R₁⁻¹ R₂, -1)` in Step 1 of Subsection
`Algorithm` (`homotopy.tex:564-570`). -/
def unnormPredictorDir {n : ℕ} (R₁ : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ)
    (R₂ : Fin (3 * n) → ℝ) : Fin (3 * n) ⊕ Unit → ℝ :=
  Sum.elim (R₁⁻¹ *ᵥ R₂) (fun _ ↦ -1)

@[simp]
theorem unnormPredictorDir_inl {n : ℕ} (R₁ : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ)
    (R₂ : Fin (3 * n) → ℝ) (i : Fin (3 * n)) :
    unnormPredictorDir R₁ R₂ (Sum.inl i) = (R₁⁻¹ *ᵥ R₂) i := by
  simp [unnormPredictorDir]

@[simp]
theorem unnormPredictorDir_inr {n : ℕ} (R₁ : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ)
    (R₂ : Fin (3 * n) → ℝ) (u : Unit) :
    unnormPredictorDir R₁ R₂ (Sum.inr u) = -1 := by
  simp [unnormPredictorDir]

/-- When `R₁` is nonsingular, `R₁ *ᵥ (R₁⁻¹ *ᵥ R₂) - R₂ = 0`. -/
theorem mulVec_inv_mulVec_sub_eq_zero_of_isUnit {n : ℕ}
    {R₁ : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ} (hR₁ : IsUnit R₁) (R₂ : Fin (3 * n) → ℝ) :
    R₁ *ᵥ (R₁⁻¹ *ᵥ R₂) - R₂ = 0 := by
  have hdet : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hR₁
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R₁ hdet, one_mulVec, sub_self]

/-- Componentwise kernel identity for any block extension of `[R₁, R₂]` acting on
`unnormPredictorDir R₁ R₂` whenever `IsUnit R₁`. -/
theorem fromBlocks_mulVec_unnormPredictorDir_inl {n : ℕ} {o : Type*}
    {R₁ : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ} (hR₁ : IsUnit R₁) (R₂ : Fin (3 * n) → ℝ)
    (C : Matrix o (Fin (3 * n)) ℝ) (D : Matrix o Unit ℝ) (i : Fin (3 * n)) :
    (Matrix.fromBlocks R₁ (Matrix.replicateCol Unit R₂) C D *ᵥ
      unnormPredictorDir R₁ R₂) (Sum.inl i) = 0 := by
  rw [Matrix.fromBlocks_mulVec]
  have hinl : (unnormPredictorDir R₁ R₂ ∘ Sum.inl) = R₁⁻¹ *ᵥ R₂ := by
    ext j; simp
  have hinr : Matrix.replicateCol Unit R₂ *ᵥ (unnormPredictorDir R₁ R₂ ∘ Sum.inr) = -R₂ := by
    ext j
    simp [mulVec, dotProduct, Matrix.replicateCol_apply]
  have htop :
      R₁ *ᵥ (unnormPredictorDir R₁ R₂ ∘ Sum.inl) +
        Matrix.replicateCol Unit R₂ *ᵥ (unnormPredictorDir R₁ R₂ ∘ Sum.inr) = 0 := by
    rw [hinl, hinr, ← sub_eq_add_neg]
    exact mulVec_inv_mulVec_sub_eq_zero_of_isUnit hR₁ R₂
  simp [htop]

/-- Kernel equation `[R₁, R₂] *ᵥ (R₁⁻¹ *ᵥ R₂, -1) = 0` for the unnormalized predictor direction in
Step 1 of Subsection `Algorithm` (`homotopy.tex:564-570`) whenever `IsUnit R₁`. -/
theorem fromBlocks_mulVec_unnormPredictorDir_eq_zero {n : ℕ}
    {R₁ : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ} (hR₁ : IsUnit R₁) (R₂ : Fin (3 * n) → ℝ) :
    Matrix.fromBlocks R₁ (Matrix.replicateCol Unit R₂)
        (0 : Matrix Empty (Fin (3 * n)) ℝ) (0 : Matrix Empty Unit ℝ) *ᵥ
      unnormPredictorDir R₁ R₂ = 0 := by
  ext (i | e)
  · exact fromBlocks_mulVec_unnormPredictorDir_inl hR₁ R₂
      (0 : Matrix Empty (Fin (3 * n)) ℝ) (0 : Matrix Empty Unit ℝ) i
  · exact e.elim

/-- Augmented `(3n + 1) × (3n + 1)` Jacobian matrix
`[[R₁, R₂], [(R₁⁻¹ R₂)ᵀ, -1]]` appearing in Theorem 3.10 (``) and the following
sign remark (`homotopy.tex:581-652`). -/
def augmentedJacobian {n : ℕ} (R₁ : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ)
    (R₂ : Fin (3 * n) → ℝ) : Matrix (Fin (3 * n) ⊕ Unit) (Fin (3 * n) ⊕ Unit) ℝ :=
  Matrix.fromBlocks R₁ (Matrix.replicateCol Unit R₂)
    (Matrix.replicateRow Unit (R₁⁻¹ *ᵥ R₂)) (-1)

/-- Action of `augmentedJacobian R₁ R₂` on `unnormPredictorDir R₁ R₂`: the first `3n` components
vanish and the final component equals `1 + ∑ k, (R₁⁻¹ *ᵥ R₂) k ^ 2 > 0`. -/
theorem augmentedJacobian_mulVec_unnormPredictorDir {n : ℕ}
    {R₁ : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ} (hR₁ : IsUnit R₁) (R₂ : Fin (3 * n) → ℝ) :
    augmentedJacobian R₁ R₂ *ᵥ unnormPredictorDir R₁ R₂ =
      Sum.elim (0 : Fin (3 * n) → ℝ)
        (fun _ ↦ 1 + ∑ k : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) k ^ 2) := by
  ext (i | u)
  · simpa [augmentedJacobian] using
      fromBlocks_mulVec_unnormPredictorDir_inl hR₁ R₂
        (Matrix.replicateRow Unit (R₁⁻¹ *ᵥ R₂)) (-1) i
  · rw [augmentedJacobian, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inr, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply,
      Function.comp_apply, unnormPredictorDir_inr, neg_neg]
    have hdot :
        (Matrix.replicateRow Unit (R₁⁻¹ *ᵥ R₂) *ᵥ
          (unnormPredictorDir R₁ R₂ ∘ Sum.inl)) u =
          ∑ k : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) k ^ 2 := by
      simp [mulVec, dotProduct, Matrix.replicateRow_apply, sq]
    rw [hdot, add_comm]

/-- Schur-complement determinant identity for `augmentedJacobian` (`homotopy.tex:624-644`,
`homotopy.tex:646-652`): whenever `R₁` is nonsingular,
`det([[R₁, R₂], [(R₁⁻¹ R₂)ᵀ, -1]]) = -det(R₁) * (1 + ∑ k, (R₁⁻¹ R₂)ₖ²)`. -/
theorem det_augmentedJacobian_of_isUnit {n : ℕ} {R₁ : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ}
    (hR₁ : IsUnit R₁) (R₂ : Fin (3 * n) → ℝ) :
    Matrix.det (augmentedJacobian R₁ R₂) =
      -Matrix.det R₁ * (1 + ∑ k : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) k ^ 2) := by
  let _ : Invertible R₁ := Classical.choice hR₁.nonempty_invertible
  rw [augmentedJacobian, Matrix.det_fromBlocks₁₁,
    Matrix.det_unique ((-1 : Matrix Unit Unit ℝ) -
      Matrix.replicateRow Unit (R₁⁻¹ *ᵥ R₂) * ⅟R₁ * Matrix.replicateCol Unit R₂)]
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq, Matrix.mul_apply,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply, Matrix.invOf_eq_nonsing_inv]
  have hsum :
      (∑ x : Fin (3 * n), (∑ x_1 : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) x_1 * R₁⁻¹ x_1 x) * R₂ x) =
        ∑ k : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) k ^ 2 := by
    calc
      (∑ x : Fin (3 * n), (∑ x_1 : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) x_1 * R₁⁻¹ x_1 x) * R₂ x)
        = ∑ x : Fin (3 * n), ∑ x_1 : Fin (3 * n),
            (R₁⁻¹ *ᵥ R₂) x_1 * (R₁⁻¹ x_1 x * R₂ x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
      _ = ∑ x_1 : Fin (3 * n), ∑ x : Fin (3 * n),
            (R₁⁻¹ *ᵥ R₂) x_1 * (R₁⁻¹ x_1 x * R₂ x) := Finset.sum_comm
      _ = ∑ x_1 : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) x_1 * ∑ x : Fin (3 * n), R₁⁻¹ x_1 x * R₂ x := by
          refine Finset.sum_congr rfl fun x_1 _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) k ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hmul : (∑ x : Fin (3 * n), R₁⁻¹ k x * R₂ x) = (R₁⁻¹ *ᵥ R₂) k := by
            simp [mulVec, dotProduct]
          rw [hmul, sq]
  rw [hsum]
  ring

/-- Theorem 3.10 (``, `homotopy.tex:581-644`): at any initial point
`y⁽⁰⁾ ∈ ℱ₁`, the augmented Jacobian matrix at `(y⁽⁰⁾, 1)` with unnormalized positive predictor
direction `τ⁽⁰⁾ = ((R₁⁽⁰⁾)⁻¹ R₂⁽⁰⁾, -1)` has strictly negative determinant. -/
theorem theorem_direction_det_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) :
    Matrix.det (augmentedJacobian (jacobianYAtOne A q y₀) (jacobianLamAtOne A q y₀)) < 0 := by
  rw [det_augmentedJacobian_of_isUnit (isUnit_jacobianYAtOne hy₀)]
  have hdet_pos : 0 < Matrix.det (jacobianYAtOne A q y₀) := det_jacobianYAtOne_pos hy₀
  have hsq_pos :
      0 < 1 + ∑ k : Fin (3 * n),
        ((jacobianYAtOne A q y₀)⁻¹ *ᵥ jacobianLamAtOne A q y₀) k ^ 2 := by
    have hnonneg :
        0 ≤ ∑ k : Fin (3 * n),
          ((jacobianYAtOne A q y₀)⁻¹ *ᵥ jacobianLamAtOne A q y₀) k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith
  nlinarith

/-- Sign remark (`homotopy.tex:646-652`): at any point `(y, λ)` where `R₁` is nonsingular, the
augmented Jacobian determinant is negative if and only if `det(R₁) > 0`. -/
theorem det_augmentedJacobian_neg_iff {n : ℕ} {R₁ : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ}
    (hR₁ : IsUnit R₁) (R₂ : Fin (3 * n) → ℝ) :
    Matrix.det (augmentedJacobian R₁ R₂) < 0 ↔ 0 < Matrix.det R₁ := by
  rw [det_augmentedJacobian_of_isUnit hR₁]
  have hsq_pos : 0 < 1 + ∑ k : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) k ^ 2 := by
    have hnonneg : 0 ≤ ∑ k : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith
  constructor
  · intro hneg
    nlinarith
  · intro hpos
    nlinarith

/-- Sign remark (`homotopy.tex:646-652`): at any point `(y, λ)` where `R₁` is nonsingular, the
augmented Jacobian determinant is positive if and only if `det(R₁) < 0`. -/
theorem det_augmentedJacobian_pos_iff {n : ℕ} {R₁ : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ}
    (hR₁ : IsUnit R₁) (R₂ : Fin (3 * n) → ℝ) :
    0 < Matrix.det (augmentedJacobian R₁ R₂) ↔ Matrix.det R₁ < 0 := by
  rw [det_augmentedJacobian_of_isUnit hR₁]
  have hsq_pos : 0 < 1 + ∑ k : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) k ^ 2 := by
    have hnonneg : 0 ≤ ∑ k : Fin (3 * n), (R₁⁻¹ *ᵥ R₂) k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith
  constructor
  · intro hpos
    nlinarith
  · intro hneg
    nlinarith

end PredictorDirection

end

end Papers.arxiv_2108_06497
