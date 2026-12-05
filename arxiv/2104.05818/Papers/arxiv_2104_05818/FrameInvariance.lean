module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sansit Patnaik, Sai Sidhardh, Fabio
   Semperlotti, "Displacement-Driven Approach to Nonlocal Elasticity", arXiv:2104.05818,
   https://arxiv.org/abs/2104.05818, DOI: https://doi.org/10.1016/j.euromechsol.2021.104434.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05818.EnergyAndLocality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Frame-Invariance, Contraction Bounds, and Closed-Form Kernel Multipliers

Rigid-body and superimposed frame-invariance (objectivity) of the displacement-driven nonlocal
deformation gradient and strain/energy functionals, normalized probability-weight contraction and
Jensen inequalities, and closed-form integrals and canonical multipliers for exponential and
singular power-law kernels. Boundary horizon truncation limits (`l_- → 0⁺`, `l_+ → 0⁺`), local
recovery limits (`l_f → 0⁺`, `l₀ → 0⁺`), and multiplier symmetry characterization are developed
in `Papers.arxiv_2104_05818.BoundaryLimits`.

## Main declarations

- Rigid-body objectivity & infinitesimal rigid motions: `rigidMotion`,
  `coordDeriv_rigidMotion`, `nonlocalPartDeriv_rigidMotion`,
  `frameInvMultiplier_sum_integral_eq_one`, `nonlocalPartDeriv_rigidMotion_eq`,
  `nonlocalGradMat_rigidMotion`, `transpose_mul_nonlocalGradMat_rigidMotion`,
  `rightCauchyGreen_nonlocalGradMat_rigidMotion`, `greenStVenant_nonlocalGradMat_rigidMotion`,
  `rightCauchyGreen_nonlocalGradMat_rigidMotion_of_specialOrthogonal`,
  `greenStVenant_nonlocalGradMat_rigidMotion_of_specialOrthogonal`,
  `nonlocalGradMat_rigidMotion_comp`, `rightCauchyGreen_nonlocalGradMat_rigidMotion_comp`,
  `greenStVenant_nonlocalGradMat_rigidMotion_comp`, `nonlocalStrain_rigidMotion`,
  `nonlocalStrain_eq_zero_of_skewSymm`, `nonlocalStress_eq_zero_of_skewSymm`,
  `nonlocalEnergyDensity_eq_zero_of_skewSymm`.
- Contraction & Jensen bounds: `abs_nonlocalPartDeriv_le_of_abs_coordDeriv_le`,
  `sq_nonlocalPartDeriv_le_weighted_integral`.
- Kernel integrals & multipliers: `integral_expNonlocalKernel_left`,
  `integral_expNonlocalKernel_right`, `frameInvMultiplierMinus_expNonlocalKernel`,
  `frameInvMultiplierPlus_expNonlocalKernel`, `intervalIntegrable_powerLawNonlocalKernel_left`,
  `intervalIntegrable_powerLawNonlocalKernel_right`, `powerLawNonlocalKernel_strictAnti_dist`,
  `integral_powerLawNonlocalKernel_left`, `integral_powerLawNonlocalKernel_right`,
  `frameInvMultiplierMinus_powerLawNonlocalKernel`,
  `frameInvMultiplierPlus_powerLawNonlocalKernel`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: FI}`:
  - `\label{sq5}`,
    `\label{eq: contants_expression}` (`Main.tex:205–238`): rigid-body and superimposed objectivity,
    affine/infinitesimal rigid displacements, and contraction / Jensen bounds.
  - `\label{eq: constants_exp_kernel}`, `\label{eq: constants_pl_kernel}` (`Main.tex:240–262`):
    closed-form integrals and canonical multipliers for exponential and power-law kernels.
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity

open Filter Matrix MeasureTheory
open scoped Topology Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Rigid-Body Motions, Superimposed Objectivity, and Contraction Bounds -/

section RigidMotionDefs

variable {d : ℕ}

/-- Rigid-body or affine motion `χ(X) = c + Q X` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rigidMotion (c : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := c + Matrix.toEuclideanLin Q X
theorem rigidMotion_def (c : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : EuclideanSpace ℝ (Fin d)) : rigidMotion c Q X = c + Matrix.toEuclideanLin Q X := by rfl
@[simp, grind =] theorem rigidMotion_apply (c : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (X : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    rigidMotion c Q X i = c i + ∑ k : Fin d, Q i k * X k := by
  rw [rigidMotion_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  change (c + Matrix.toEuclideanCLM (𝕜 := ℝ) Q X).ofLp i = _
  rw [WithLp.ofLp_add, Pi.add_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

/-- Classical `j`-th coordinate partial derivative of `(rigidMotion c Q · i)` equals `Q i j`. -/
theorem coordDeriv_rigidMotion (c : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (X : EuclideanSpace ℝ (Fin d)) :
    coordDeriv j (fun Y ↦ rigidMotion c Q Y i) X = Q i j := by
  have hk : ∀ k : Fin d, HasDerivAt (fun s : ℝ ↦ Q i k * updateCoord X j s k)
      (if k = j then Q i j else 0) (X j) := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp only [updateCoord_apply_same, ↓reduceIte]
      simpa only [mul_one] using (hasDerivAt_id' (X k)).const_mul (Q i k)
    · simp only [updateCoord_apply_ne X _ hkj, hkj, ↓reduceIte]; exact hasDerivAt_const _ _
  have hs := (HasDerivAt.sum (u := Finset.univ) fun k _ ↦ hk k).const_add (c i)
  simp only [Finset.sum_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
  have hfn : (fun s : ℝ ↦ rigidMotion c Q (updateCoord X j s) i) =
      fun s : ℝ ↦ c i + ∑ k : Fin d, Q i k * updateCoord X j s k :=
    funext fun s ↦ rigidMotion_apply c Q (updateCoord X j s) i
  exact coordDeriv_of_hasDerivAt (φ := fun Y ↦ rigidMotion c Q Y i) (hfn ▸ hs)

/-- Nonlocal `j`-th partial derivative of `(rigidMotion c Q · i)`, factoring out `Q i j`. -/
theorem nonlocalPartDeriv_rigidMotion (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lMinus lPlus cMinus cPlus : EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) (X : EuclideanSpace ℝ (Fin d)) :
    nonlocalPartDeriv K lMinus lPlus cMinus cPlus j (fun Y ↦ rigidMotion c Q Y i) X =
      (cMinus X * (∫ s in (X j - lMinus X)..(X j), K X (updateCoord X j s)) +
        cPlus X * (∫ s in (X j)..(X j + lPlus X), K X (updateCoord X j s))) * Q i j := by
  rw [nonlocalPartDeriv_def]
  simp only [coordDeriv_rigidMotion, intervalIntegral.integral_mul_const]; ring

/-- Under `frameInvMultiplierMinus` and `frameInvMultiplierPlus`, the weighted sum of left and
right kernel integrals equals `1` whenever both one-sided kernel integrals are nonzero. -/
theorem frameInvMultiplier_sum_integral_eq_one
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lMinus lPlus : EuclideanSpace ℝ (Fin d) → ℝ} {j : Fin d} {x : EuclideanSpace ℝ (Fin d)}
    (hMinus : (∫ s in (x j - lMinus x)..(x j), K x (updateCoord x j s)) ≠ 0)
    (hPlus : (∫ s in (x j)..(x j + lPlus x), K x (updateCoord x j s)) ≠ 0) :
    frameInvMultiplierMinus K lMinus j x *
        (∫ s in (x j - lMinus x)..(x j), K x (updateCoord x j s)) +
      frameInvMultiplierPlus K lPlus j x *
        (∫ s in (x j)..(x j + lPlus x), K x (updateCoord x j s)) = 1 := by
  rw [frameInvMultiplierMinus_mul_integral hMinus, frameInvMultiplierPlus_mul_integral hPlus]
  norm_num

/-- With canonical multipliers, `nonlocalPartDeriv` of `(rigidMotion c Q · i)` equals `Q i j`. -/
theorem nonlocalPartDeriv_rigidMotion_eq
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lMinus lPlus : EuclideanSpace ℝ (Fin d) → ℝ} (c : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) {X : EuclideanSpace ℝ (Fin d)}
    (hMinus : (∫ s in (X j - lMinus X)..(X j), K X (updateCoord X j s)) ≠ 0)
    (hPlus : (∫ s in (X j)..(X j + lPlus X), K X (updateCoord X j s)) ≠ 0) :
    nonlocalPartDeriv K lMinus lPlus (frameInvMultiplierMinus K lMinus j)
      (frameInvMultiplierPlus K lPlus j) j (fun Y ↦ rigidMotion c Q Y i) X = Q i j := by
  rw [nonlocalPartDeriv_rigidMotion, frameInvMultiplier_sum_integral_eq_one hMinus hPlus, one_mul]

end RigidMotionDefs

section CanonicalObjectivity

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lMinus lPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {X : EuclideanSpace ℝ (Fin d)}

/-- With canonical frame-invariance multipliers, `nonlocalGradMat` of `rigidMotion c Q` is `Q`. -/
theorem nonlocalGradMat_rigidMotion (c : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hMinus : ∀ j, (∫ s in (X j - lMinus j X)..(X j), K X (updateCoord X j s)) ≠ 0)
    (hPlus : ∀ j, (∫ s in (X j)..(X j + lPlus j X), K X (updateCoord X j s)) ≠ 0) :
    nonlocalGradMat K lMinus lPlus (fun j ↦ frameInvMultiplierMinus K (lMinus j) j)
      (fun j ↦ frameInvMultiplierPlus K (lPlus j) j) (rigidMotion c Q) X = Q := by
  ext i j; rw [nonlocalGradMat_apply]
  exact nonlocalPartDeriv_rigidMotion_eq c Q i j (hMinus j) (hPlus j)

/-- For `Q ∈ Matrix.orthogonalGroup (Fin d) ℝ`, the nonlocal deformation gradient `F` of
`rigidMotion c Q` satisfies `Fᵀ * F = 1`. -/
theorem transpose_mul_nonlocalGradMat_rigidMotion (c : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hMinus : ∀ j, (∫ s in (X j - lMinus j X)..(X j), K X (updateCoord X j s)) ≠ 0)
    (hPlus : ∀ j, (∫ s in (X j)..(X j + lPlus j X), K X (updateCoord X j s)) ≠ 0) :
    (nonlocalGradMat K lMinus lPlus (fun j ↦ frameInvMultiplierMinus K (lMinus j) j)
        (fun j ↦ frameInvMultiplierPlus K (lPlus j) j) (rigidMotion c Q) X)ᵀ *
      nonlocalGradMat K lMinus lPlus (fun j ↦ frameInvMultiplierMinus K (lMinus j) j)
        (fun j ↦ frameInvMultiplierPlus K (lPlus j) j) (rigidMotion c Q) X = 1 := by
  rw [nonlocalGradMat_rigidMotion c Q hMinus hPlus, ← Matrix.rightCauchyGreen_def]
  exact Matrix.rightCauchyGreen_eq_one_iff_mem_orthogonalGroup.mpr hQ

/-- For `Q ∈ Matrix.orthogonalGroup (Fin d) ℝ`, `Matrix.rightCauchyGreen` of `nonlocalGradMat` of
`rigidMotion c Q` equals `1`. -/
theorem rightCauchyGreen_nonlocalGradMat_rigidMotion (c : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hMinus : ∀ j, (∫ s in (X j - lMinus j X)..(X j), K X (updateCoord X j s)) ≠ 0)
    (hPlus : ∀ j, (∫ s in (X j)..(X j + lPlus j X), K X (updateCoord X j s)) ≠ 0) :
    Matrix.rightCauchyGreen (nonlocalGradMat K lMinus lPlus
      (fun j ↦ frameInvMultiplierMinus K (lMinus j) j)
      (fun j ↦ frameInvMultiplierPlus K (lPlus j) j) (rigidMotion c Q) X) = 1 := by
  rw [nonlocalGradMat_rigidMotion c Q hMinus hPlus]
  exact Matrix.rightCauchyGreen_eq_one_iff_mem_orthogonalGroup.mpr hQ

/-- For `Q ∈ Matrix.orthogonalGroup (Fin d) ℝ`, `Matrix.greenStVenant` of `nonlocalGradMat` of
`rigidMotion c Q` vanishes identically. -/
theorem greenStVenant_nonlocalGradMat_rigidMotion (c : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hMinus : ∀ j, (∫ s in (X j - lMinus j X)..(X j), K X (updateCoord X j s)) ≠ 0)
    (hPlus : ∀ j, (∫ s in (X j)..(X j + lPlus j X), K X (updateCoord X j s)) ≠ 0) :
    Matrix.greenStVenant (nonlocalGradMat K lMinus lPlus
      (fun j ↦ frameInvMultiplierMinus K (lMinus j) j)
      (fun j ↦ frameInvMultiplierPlus K (lPlus j) j) (rigidMotion c Q) X) = 0 := by
  rw [nonlocalGradMat_rigidMotion c Q hMinus hPlus]
  exact Matrix.greenStVenant_eq_zero_iff_mem_orthogonalGroup.mpr hQ

/-- Proper-rotation corollary (`Q ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ`) for
`Matrix.rightCauchyGreen` of `nonlocalGradMat` of `rigidMotion c Q`. -/
theorem rightCauchyGreen_nonlocalGradMat_rigidMotion_of_specialOrthogonal
    (c : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (hMinus : ∀ j, (∫ s in (X j - lMinus j X)..(X j), K X (updateCoord X j s)) ≠ 0)
    (hPlus : ∀ j, (∫ s in (X j)..(X j + lPlus j X), K X (updateCoord X j s)) ≠ 0) :
    Matrix.rightCauchyGreen (nonlocalGradMat K lMinus lPlus
      (fun j ↦ frameInvMultiplierMinus K (lMinus j) j)
      (fun j ↦ frameInvMultiplierPlus K (lPlus j) j) (rigidMotion c Q) X) = 1 :=
  rightCauchyGreen_nonlocalGradMat_rigidMotion c hQ.1 hMinus hPlus

/-- Proper-rotation corollary (`Q ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ`) for
`Matrix.greenStVenant` of `nonlocalGradMat` of `rigidMotion c Q`. -/
theorem greenStVenant_nonlocalGradMat_rigidMotion_of_specialOrthogonal
    (c : EuclideanSpace ℝ (Fin d)) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (hMinus : ∀ j, (∫ s in (X j - lMinus j X)..(X j), K X (updateCoord X j s)) ≠ 0)
    (hPlus : ∀ j, (∫ s in (X j)..(X j + lPlus j X), K X (updateCoord X j s)) ≠ 0) :
    Matrix.greenStVenant (nonlocalGradMat K lMinus lPlus
      (fun j ↦ frameInvMultiplierMinus K (lMinus j) j)
      (fun j ↦ frameInvMultiplierPlus K (lPlus j) j) (rigidMotion c Q) X) = 0 :=
  greenStVenant_nonlocalGradMat_rigidMotion c hQ.1 hMinus hPlus

/-- Under canonical multipliers with nonzero kernel integrals, `nonlocalStrain` of
`rigidMotion c A` equals `Matrix.infinitesimalStrain A`. -/
theorem nonlocalStrain_rigidMotion (c : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (hMinus : ∀ j, (∫ s in (X j - lMinus j X)..(X j), K X (updateCoord X j s)) ≠ 0)
    (hPlus : ∀ j, (∫ s in (X j)..(X j + lPlus j X), K X (updateCoord X j s)) ≠ 0) :
    nonlocalStrain K lMinus lPlus (fun j ↦ frameInvMultiplierMinus K (lMinus j) j)
      (fun j ↦ frameInvMultiplierPlus K (lPlus j) j) (rigidMotion c A) X =
        Matrix.infinitesimalStrain A := by
  rw [nonlocalStrain_def, nonlocalGradMat_rigidMotion c A hMinus hPlus]

/-- Skew-symmetric `rigidMotion c A` (`Aᵀ = -A`) produces zero `nonlocalStrain`. -/
theorem nonlocalStrain_eq_zero_of_skewSymm (c : EuclideanSpace ℝ (Fin d))
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A)
    (hMinus : ∀ j, (∫ s in (X j - lMinus j X)..(X j), K X (updateCoord X j s)) ≠ 0)
    (hPlus : ∀ j, (∫ s in (X j)..(X j + lPlus j X), K X (updateCoord X j s)) ≠ 0) :
    nonlocalStrain K lMinus lPlus (fun j ↦ frameInvMultiplierMinus K (lMinus j) j)
      (fun j ↦ frameInvMultiplierPlus K (lPlus j) j) (rigidMotion c A) X = 0 := by
  rw [nonlocalStrain_rigidMotion c A hMinus hPlus,
    Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg hA]

/-- Skew-symmetric `rigidMotion c A` (`Aᵀ = -A`) produces zero `nonlocalStress`. -/
theorem nonlocalStress_eq_zero_of_skewSymm (C : FourthOrderTensor (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A)
    (hMinus : ∀ j, (∫ s in (X j - lMinus j X)..(X j), K X (updateCoord X j s)) ≠ 0)
    (hPlus : ∀ j, (∫ s in (X j)..(X j + lPlus j X), K X (updateCoord X j s)) ≠ 0) :
    nonlocalStress C K lMinus lPlus (fun j ↦ frameInvMultiplierMinus K (lMinus j) j)
      (fun j ↦ frameInvMultiplierPlus K (lPlus j) j) (rigidMotion c A) X = 0 := by
  rw [nonlocalStress_def, nonlocalStrain_eq_zero_of_skewSymm c hA hMinus hPlus,
    applyMatrix_zero_right]

/-- Skew-symmetric `rigidMotion c A` (`Aᵀ = -A`) produces zero `nonlocalEnergyDensity`. -/
theorem nonlocalEnergyDensity_eq_zero_of_skewSymm (C : FourthOrderTensor (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A)
    (hMinus : ∀ j, (∫ s in (X j - lMinus j X)..(X j), K X (updateCoord X j s)) ≠ 0)
    (hPlus : ∀ j, (∫ s in (X j)..(X j + lPlus j X), K X (updateCoord X j s)) ≠ 0) :
    nonlocalEnergyDensity C K lMinus lPlus (fun j ↦ frameInvMultiplierMinus K (lMinus j) j)
      (fun j ↦ frameInvMultiplierPlus K (lPlus j) j) (rigidMotion c A) X = 0 := by
  rw [nonlocalEnergyDensity_def, nonlocalStrain_eq_zero_of_skewSymm c hA hMinus hPlus,
    hookeStoredEnergy_def, applyMatrix_zero_right, inner_zero_left, mul_zero]

end CanonicalObjectivity

section SuperimposedObjectivity

variable {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)

private lemma coordDeriv_rigidMotion_comp (c : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d)} (hχ : DifferentiableAt ℝ χ X) (i j : Fin d) :
    coordDeriv j (fun Y ↦ rigidMotion c Q (χ Y) i) X =
      ∑ k : Fin d, Q i k * coordDeriv j (fun Y ↦ χ Y k) X := by
  have hk : ∀ k : Fin d, HasDerivAt (fun s : ℝ ↦ χ (updateCoord X j s) k)
      (coordDeriv j (fun Y ↦ χ Y k) X) (X j) := fun k ↦ by
    have hf := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp (updateCoord X j (X j))
      ((updateCoord_self X j).symm ▸ hχ.hasFDerivAt)
    have hd := hasDerivAt_comp_updateCoord hf
    exact (coordDeriv_of_hasDerivAt (φ := fun Y ↦ χ Y k) hd).symm ▸ hd
  have hs := (HasDerivAt.sum (u := Finset.univ) fun k _ ↦ (hk k).const_mul (Q i k)).const_add (c i)
  simp only [Finset.sum_apply] at hs
  have hcongr : (fun s : ℝ ↦ rigidMotion c Q (χ (updateCoord X j s)) i) =
      fun s : ℝ ↦ c i + ∑ k : Fin d, Q i k * χ (updateCoord X j s) k :=
    funext fun s ↦ rigidMotion_apply c Q (χ (updateCoord X j s)) i
  exact coordDeriv_of_hasDerivAt (φ := fun Y ↦ rigidMotion c Q (χ Y) i) (hcongr ▸ hs)

/-- Full superimposed rigid-body objectivity of `nonlocalGradMat`: for any differentiable
deformation `χ` with interval-integrable coordinate derivatives against `K`, superimposing
`rigidMotion c Q` multiplies `nonlocalGradMat` on the left by `Q`. -/
theorem nonlocalGradMat_rigidMotion_comp (c : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hχ : Differentiable ℝ χ) {X : EuclideanSpace ℝ (Fin d)}
    (hIntMinus : ∀ k j, IntervalIntegrable
      (fun s ↦ K X (updateCoord X j s) * coordDeriv j (fun Y ↦ χ Y k) (updateCoord X j s))
      volume (X j - lMinus j X) (X j))
    (hIntPlus : ∀ k j, IntervalIntegrable
      (fun s ↦ K X (updateCoord X j s) * coordDeriv j (fun Y ↦ χ Y k) (updateCoord X j s))
      volume (X j) (X j + lPlus j X)) :
    nonlocalGradMat K lMinus lPlus cMinus cPlus (fun Y ↦ rigidMotion c Q (χ Y)) X =
      Q * nonlocalGradMat K lMinus lPlus cMinus cPlus χ X := by
  ext i j
  have hfun : (fun s : ℝ ↦ K X (updateCoord X j s) *
        coordDeriv j (fun Y ↦ rigidMotion c Q (χ Y) i) (updateCoord X j s)) =
      fun s : ℝ ↦ ∑ k : Fin d, Q i k *
        (K X (updateCoord X j s) * coordDeriv j (fun Y ↦ χ Y k) (updateCoord X j s)) :=
    funext fun s ↦ by
      rw [coordDeriv_rigidMotion_comp c Q (hχ (updateCoord X j s)) i j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [nonlocalGradMat_apply, nonlocalPartDeriv_def, Matrix.mul_apply, hfun,
    intervalIntegral.integral_finsetSum fun k _ ↦ (hIntMinus k j).const_mul (Q i k),
    intervalIntegral.integral_finsetSum fun k _ ↦ (hIntPlus k j).const_mul (Q i k)]
  simp only [intervalIntegral.integral_const_mul, Finset.mul_sum, nonlocalGradMat_apply,
    nonlocalPartDeriv_def, mul_add]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact frame-indifference of `Matrix.rightCauchyGreen` of `nonlocalGradMat` under any
superimposed orthogonal rigid motion `rigidMotion c Q` (`Q ∈ Matrix.orthogonalGroup (Fin d) ℝ`). -/
theorem rightCauchyGreen_nonlocalGradMat_rigidMotion_comp (c : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hχ : Differentiable ℝ χ)
    {X : EuclideanSpace ℝ (Fin d)}
    (hIntMinus : ∀ k j, IntervalIntegrable
      (fun s ↦ K X (updateCoord X j s) * coordDeriv j (fun Y ↦ χ Y k) (updateCoord X j s))
      volume (X j - lMinus j X) (X j))
    (hIntPlus : ∀ k j, IntervalIntegrable
      (fun s ↦ K X (updateCoord X j s) * coordDeriv j (fun Y ↦ χ Y k) (updateCoord X j s))
      volume (X j) (X j + lPlus j X)) :
    Matrix.rightCauchyGreen
        (nonlocalGradMat K lMinus lPlus cMinus cPlus (fun Y ↦ rigidMotion c Q (χ Y)) X) =
      Matrix.rightCauchyGreen (nonlocalGradMat K lMinus lPlus cMinus cPlus χ X) := by
  rw [nonlocalGradMat_rigidMotion_comp K lMinus lPlus cMinus cPlus c Q hχ hIntMinus hIntPlus]
  exact Matrix.rightCauchyGreen_mul_of_mem_orthogonalGroup hQ _

/-- Exact frame-indifference of `Matrix.greenStVenant` of `nonlocalGradMat` under any superimposed
orthogonal rigid motion `rigidMotion c Q` (`Q ∈ Matrix.orthogonalGroup (Fin d) ℝ`). -/
theorem greenStVenant_nonlocalGradMat_rigidMotion_comp (c : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hχ : Differentiable ℝ χ)
    {X : EuclideanSpace ℝ (Fin d)}
    (hIntMinus : ∀ k j, IntervalIntegrable
      (fun s ↦ K X (updateCoord X j s) * coordDeriv j (fun Y ↦ χ Y k) (updateCoord X j s))
      volume (X j - lMinus j X) (X j))
    (hIntPlus : ∀ k j, IntervalIntegrable
      (fun s ↦ K X (updateCoord X j s) * coordDeriv j (fun Y ↦ χ Y k) (updateCoord X j s))
      volume (X j) (X j + lPlus j X)) :
    Matrix.greenStVenant
        (nonlocalGradMat K lMinus lPlus cMinus cPlus (fun Y ↦ rigidMotion c Q (χ Y)) X) =
      Matrix.greenStVenant (nonlocalGradMat K lMinus lPlus cMinus cPlus χ X) := by
  rw [nonlocalGradMat_rigidMotion_comp K lMinus lPlus cMinus cPlus c Q hχ hIntMinus hIntPlus]
  exact Matrix.greenStVenant_mul_of_mem_orthogonalGroup hQ _

end SuperimposedObjectivity

section ContractionAndJensen

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lMinus lPlus : EuclideanSpace ℝ (Fin d) → ℝ} {j : Fin d}
  {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}

private lemma intervalIntegrable_of_integral_ne_zero {f : ℝ → ℝ} {a b : ℝ}
    (h : (∫ s in a..b, f s) ≠ 0) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]; by_contra hni; apply h
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, MeasureTheory.integral_undef hni,
    smul_zero]

private lemma abs_weighted_intervalIntegral_le {w g : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hw : ∀ s ∈ Set.Icc a b, 0 ≤ w s)
    (hwPos : 0 < ∫ s in a..b, w s) (hg : ∀ s ∈ Set.Icc a b, |g s| ≤ M) :
    |∫ s in a..b, w s * g s| ≤ (∫ s in a..b, w s) * M := by
  have hwInt := intervalIntegrable_of_integral_ne_zero hwPos.ne'
  by_cases hInt : IntervalIntegrable (fun s ↦ w s * g s) volume a b
  · exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
      ((intervalIntegral.integral_mono_on hab hInt.abs (hwInt.mul_const M) fun s hs ↦ by
        rw [abs_mul, abs_of_nonneg (hw s hs)]
        exact mul_le_mul_of_nonneg_left (hg s hs) (hw s hs)).trans_eq
        (intervalIntegral.integral_mul_const M w))
  · rw [intervalIntegrable_iff] at hInt
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, MeasureTheory.integral_undef hInt,
      smul_zero, abs_zero]
    exact mul_nonneg hwPos.le hM

/-- Supremum contraction inequality for `nonlocalPartDeriv`: when `K` is nonnegative on both
horizon segments with strictly positive left and right integrals, `|coordDeriv j φ| ≤ M` across
`[x j - lMinus x, x j + lPlus x]` implies `|nonlocalPartDeriv ... j φ x| ≤ M`. -/
theorem abs_nonlocalPartDeriv_le_of_abs_coordDeriv_le {M : ℝ}
    (hlMinus : 0 ≤ lMinus x) (hlPlus : 0 ≤ lPlus x)
    (hKMinus : ∀ s ∈ Set.Icc (x j - lMinus x) (x j), 0 ≤ K x (updateCoord x j s))
    (hKPlus : ∀ s ∈ Set.Icc (x j) (x j + lPlus x), 0 ≤ K x (updateCoord x j s))
    (hPosMinus : 0 < ∫ s in (x j - lMinus x)..(x j), K x (updateCoord x j s))
    (hPosPlus : 0 < ∫ s in (x j)..(x j + lPlus x), K x (updateCoord x j s))
    (hBound : ∀ s ∈ Set.Icc (x j - lMinus x) (x j + lPlus x),
      |coordDeriv j φ (updateCoord x j s)| ≤ M) :
    |nonlocalPartDeriv K lMinus lPlus
        (frameInvMultiplierMinus K lMinus j) (frameInvMultiplierPlus K lPlus j) j φ x| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hBound (x j) ⟨by linarith, by linarith⟩)
  have hcM : 0 < frameInvMultiplierMinus K lMinus j x := by
    rw [frameInvMultiplierMinus_def]; positivity
  have hcP : 0 < frameInvMultiplierPlus K lPlus j x := by
    rw [frameInvMultiplierPlus_def]; positivity
  have hL := abs_weighted_intervalIntegral_le (by linarith : x j - lMinus x ≤ x j) hM hKMinus
    hPosMinus fun s hs ↦ hBound s ⟨hs.1, hs.2.trans (by linarith)⟩
  have hR := abs_weighted_intervalIntegral_le (by linarith : x j ≤ x j + lPlus x) hM hKPlus
    hPosPlus fun s hs ↦ hBound s ⟨(by linarith : x j - lMinus x ≤ x j).trans hs.1, hs.2⟩
  rw [nonlocalPartDeriv_def]
  have htri := abs_add_le
    (frameInvMultiplierMinus K lMinus j x * ∫ s in (x j - lMinus x)..(x j),
      K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s))
    (frameInvMultiplierPlus K lPlus j x * ∫ s in (x j)..(x j + lPlus x),
      K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s))
  rw [abs_mul, abs_of_pos hcM, abs_mul, abs_of_pos hcP] at htri
  have hle := htri.trans (add_le_add (mul_le_mul_of_nonneg_left hL hcM.le)
    (mul_le_mul_of_nonneg_left hR hcP.le))
  rwa [← mul_assoc, frameInvMultiplierMinus_mul_integral hPosMinus.ne', ← mul_assoc,
    frameInvMultiplierPlus_mul_integral hPosPlus.ne',
    show (1 / 2 : ℝ) * M + 1 / 2 * M = M by ring] at hle

private lemma weighted_sq_nonneg {w g : ℝ → ℝ} {a b μ : ℝ} (hab : a ≤ b)
    (hw : ∀ s ∈ Set.Icc a b, 0 ≤ w s) (hwPos : 0 < ∫ s in a..b, w s)
    (hInt : IntervalIntegrable (fun s ↦ w s * g s) volume a b)
    (hIntSq : IntervalIntegrable (fun s ↦ w s * g s ^ 2) volume a b) :
    0 ≤ (∫ s in a..b, w s * g s ^ 2) - 2 * μ * (∫ s in a..b, w s * g s) +
      μ ^ 2 * ∫ s in a..b, w s := by
  have hwInt := intervalIntegrable_of_integral_ne_zero hwPos.ne'
  have hnn := intervalIntegral.integral_nonneg (μ := volume) hab fun s hs ↦
    mul_nonneg (hw s hs) (sq_nonneg (g s - μ))
  have hexp : (fun s ↦ w s * (g s - μ) ^ 2) =
      fun s ↦ (w s * g s ^ 2 - (2 * μ) * (w s * g s)) + μ ^ 2 * w s := funext fun _ ↦ by ring
  rwa [hexp, intervalIntegral.integral_add (hIntSq.sub (hInt.const_mul _)) (hwInt.const_mul _),
    intervalIntegral.integral_sub hIntSq (hInt.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hnn

/-- Weighted Cauchy–Schwarz / Jensen inequality for `nonlocalPartDeriv` under the normalized
probability weights induced by `frameInvMultiplierMinus` and `frameInvMultiplierPlus`. -/
theorem sq_nonlocalPartDeriv_le_weighted_integral
    (hlMinus : 0 ≤ lMinus x) (hlPlus : 0 ≤ lPlus x)
    (hKMinus : ∀ s ∈ Set.Icc (x j - lMinus x) (x j), 0 ≤ K x (updateCoord x j s))
    (hKPlus : ∀ s ∈ Set.Icc (x j) (x j + lPlus x), 0 ≤ K x (updateCoord x j s))
    (hPosMinus : 0 < ∫ s in (x j - lMinus x)..(x j), K x (updateCoord x j s))
    (hPosPlus : 0 < ∫ s in (x j)..(x j + lPlus x), K x (updateCoord x j s))
    (hIntMinus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s))
      volume (x j - lMinus x) (x j))
    (hIntPlus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s))
      volume (x j) (x j + lPlus x))
    (hIntSqMinus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * (coordDeriv j φ (updateCoord x j s)) ^ 2)
      volume (x j - lMinus x) (x j))
    (hIntSqPlus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * (coordDeriv j φ (updateCoord x j s)) ^ 2)
      volume (x j) (x j + lPlus x)) :
    (nonlocalPartDeriv K lMinus lPlus
        (frameInvMultiplierMinus K lMinus j) (frameInvMultiplierPlus K lPlus j) j φ x) ^ 2 ≤
      frameInvMultiplierMinus K lMinus j x *
          (∫ s in (x j - lMinus x)..(x j),
            K x (updateCoord x j s) * (coordDeriv j φ (updateCoord x j s)) ^ 2) +
        frameInvMultiplierPlus K lPlus j x *
          (∫ s in (x j)..(x j + lPlus x),
            K x (updateCoord x j s) * (coordDeriv j φ (updateCoord x j s)) ^ 2) := by
  set cM := frameInvMultiplierMinus K lMinus j x
  set cP := frameInvMultiplierPlus K lPlus j x
  set μ := nonlocalPartDeriv K lMinus lPlus
    (frameInvMultiplierMinus K lMinus j) (frameInvMultiplierPlus K lPlus j) j φ x
  have hcM : 0 ≤ cM := by rw [show cM = _ from frameInvMultiplierMinus_def _ _ _ _]; positivity
  have hcP : 0 ≤ cP := by rw [show cP = _ from frameInvMultiplierPlus_def _ _ _ _]; positivity
  have hL := weighted_sq_nonneg (μ := μ) (by linarith) hKMinus hPosMinus hIntMinus hIntSqMinus
  have hR := weighted_sq_nonneg (μ := μ) (by linarith) hKPlus hPosPlus hIntPlus hIntSqPlus
  set ISqM := ∫ s in (x j - lMinus x)..(x j),
    K x (updateCoord x j s) * (coordDeriv j φ (updateCoord x j s)) ^ 2
  set ISqP := ∫ s in (x j)..(x j + lPlus x),
    K x (updateCoord x j s) * (coordDeriv j φ (updateCoord x j s)) ^ 2
  set IM := ∫ s in (x j - lMinus x)..(x j),
    K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)
  set IP := ∫ s in (x j)..(x j + lPlus x),
    K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)
  set IKM := ∫ s in (x j - lMinus x)..(x j), K x (updateCoord x j s)
  set IKP := ∫ s in (x j)..(x j + lPlus x), K x (updateCoord x j s)
  have hcomb := add_nonneg (mul_nonneg hcM hL) (mul_nonneg hcP hR)
  have halg : cM * (ISqM - 2 * μ * IM + μ ^ 2 * IKM) + cP * (ISqP - 2 * μ * IP + μ ^ 2 * IKP) =
      (cM * ISqM + cP * ISqP) - 2 * μ * (cM * IM + cP * IP) + μ ^ 2 * (cM * IKM + cP * IKP) := by
    ring
  have hμ_eq : cM * IM + cP * IP = μ := (nonlocalPartDeriv_def K lMinus lPlus _ _ j φ x).symm
  have hsum1 : cM * IKM + cP * IKP = 1 :=
    frameInvMultiplier_sum_integral_eq_one hPosMinus.ne' hPosPlus.ne'
  rw [halg, hμ_eq, hsum1, mul_one] at hcomb; linarith

end ContractionAndJensen

/-! ### Closed-Form Integrals and Multipliers for Exponential and Power-Law Kernels -/

section ClosedFormMultipliers

variable {d : ℕ}

private lemma intervalIntegrable_expNonlocalKernel (l₀ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ expNonlocalKernel l₀ x (updateCoord x j s)) volume a b := by
  have hcont : Continuous (fun s : ℝ ↦ expNonlocalKernel l₀ x (updateCoord x j s)) := by
    simp only [expNonlocalKernel_updateCoord_right]
    exact Real.continuous_exp.comp (((continuous_const.sub continuous_id).abs.neg).div_const l₀)
  exact hcont.intervalIntegrable a b

private lemma integral_exp_abs_zero_to_L {l₀ L : ℝ} (hl₀ : 0 < l₀) (hL : 0 ≤ L) :
    (∫ u in (0 : ℝ)..L, Real.exp (-|u| / l₀)) = l₀ * (1 - Real.exp (-L / l₀)) := by
  let F : ℝ → ℝ := fun u ↦ -l₀ * Real.exp (-u / l₀)
  have hderiv : ∀ u ∈ Set.uIcc 0 L, HasDerivAt F (Real.exp (-u / l₀)) u := fun u _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -t / l₀) (-l₀⁻¹) u :=
      (((hasDerivAt_id' u).neg).div_const l₀).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp (-u / l₀)).comp u hd).const_mul (-l₀)).congr_deriv
      (by field_simp [hl₀.ne'])
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-u / l₀)) :=
    Real.continuous_exp.comp (continuous_neg.div_const l₀)
  have hcongr : (∫ u in (0 : ℝ)..L, Real.exp (-|u| / l₀)) =
      ∫ u in (0 : ℝ)..L, Real.exp (-u / l₀) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hL] at hu; rw [abs_of_nonneg hu.1]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, neg_zero, zero_div, Real.exp_zero, mul_one]; ring

/-- Exact left-horizon integral of `expNonlocalKernel l₀` (`0 < l₀`, `0 ≤ L`). -/
theorem integral_expNonlocalKernel_left {l₀ L : ℝ} (hl₀ : 0 < l₀) (hL : 0 ≤ L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∫ s in (x j - L)..(x j), expNonlocalKernel l₀ x (updateCoord x j s)) =
      l₀ * (1 - Real.exp (-L / l₀)) := by
  simp only [expNonlocalKernel_updateCoord_right]
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ Real.exp (-|u| / l₀)) (x j),
    sub_self, sub_sub_cancel, integral_exp_abs_zero_to_L hl₀ hL]

/-- Exact right-horizon integral of `expNonlocalKernel l₀` (`0 < l₀`, `0 ≤ L`). -/
theorem integral_expNonlocalKernel_right {l₀ L : ℝ} (hl₀ : 0 < l₀) (hL : 0 ≤ L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∫ s in (x j)..(x j + L), expNonlocalKernel l₀ x (updateCoord x j s)) =
      l₀ * (1 - Real.exp (-L / l₀)) := by
  simp only [expNonlocalKernel_updateCoord_right, abs_sub_comm (x j)]
  rw [intervalIntegral.integral_comp_sub_right (fun u ↦ Real.exp (-|u| / l₀)) (x j),
    sub_self, add_sub_cancel_left, integral_exp_abs_zero_to_L hl₀ hL]

private lemma exp_int_val_pos {l₀ L : ℝ} (hl₀ : 0 < l₀) (hL : 0 < L) :
    0 < l₀ * (1 - Real.exp (-L / l₀)) :=
  mul_pos hl₀ (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_neg_of_pos (div_pos hL hl₀))))

private lemma exp_int_left_pos {l₀ L : ℝ} (hl₀ : 0 < l₀) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 < ∫ s in (x j - L)..(x j), expNonlocalKernel l₀ x (updateCoord x j s) := by
  rw [integral_expNonlocalKernel_left hl₀ hL.le]; exact exp_int_val_pos hl₀ hL

private lemma exp_int_right_pos {l₀ L : ℝ} (hl₀ : 0 < l₀) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 < ∫ s in (x j)..(x j + L), expNonlocalKernel l₀ x (updateCoord x j s) := by
  rw [integral_expNonlocalKernel_right hl₀ hL.le]; exact exp_int_val_pos hl₀ hL

/-- Closed-form lower frame-invariance multiplier `c_{-_j}^*` for `expNonlocalKernel l₀`. -/
theorem frameInvMultiplierMinus_expNonlocalKernel {l₀ : ℝ} (hl₀ : 0 < l₀)
    {lMinus : EuclideanSpace ℝ (Fin d) → ℝ} (j : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hl : 0 < lMinus x) :
    frameInvMultiplierMinus (expNonlocalKernel l₀) lMinus j x =
      (2 * l₀ * (1 - Real.exp (-lMinus x / l₀)))⁻¹ := by
  rw [frameInvMultiplierMinus_def, integral_expNonlocalKernel_left hl₀ hl.le, mul_assoc]

/-- Closed-form upper frame-invariance multiplier `c_{+_j}^*` for `expNonlocalKernel l₀`. -/
theorem frameInvMultiplierPlus_expNonlocalKernel {l₀ : ℝ} (hl₀ : 0 < l₀)
    {lPlus : EuclideanSpace ℝ (Fin d) → ℝ} (j : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hl : 0 < lPlus x) :
    frameInvMultiplierPlus (expNonlocalKernel l₀) lPlus j x =
      (2 * l₀ * (1 - Real.exp (-lPlus x / l₀)))⁻¹ := by
  rw [frameInvMultiplierPlus_def, integral_expNonlocalKernel_right hl₀ hl.le, mul_assoc]

private lemma intervalIntegrable_powerLawNonlocalKernel {α : ℝ} (hα : α < 1)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ powerLawNonlocalKernel α x (updateCoord x j s)) volume a b := by
  have h0 : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-α)) volume 0 c := fun c ↦ by
    rcases le_total 0 c with hc | hc
    · have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 c :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc] at hr ⊢
      exact hr.congr_fun (fun u hu ↦ by rw [abs_of_pos hu.1]) measurableSet_Ioc
    · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
      have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 (-c) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonneg.mpr hc)] at hr ⊢
      exact hr.congr_fun (fun u hu ↦ by rw [abs_neg, abs_of_pos hu.1]) measurableSet_Ioc
  simp only [powerLawNonlocalKernel_updateCoord_right]
  have hsub := ((h0 (x j - a)).symm.trans (h0 (x j - b))).comp_sub_left (x j)
  rw [sub_sub_cancel, sub_sub_cancel] at hsub; exact hsub.div_const (Real.Gamma (1 - α))

/-- Left-horizon interval integrability of `powerLawNonlocalKernel α` (`α < 1`). -/
theorem intervalIntegrable_powerLawNonlocalKernel_left {α : ℝ} (hα : α < 1) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    IntervalIntegrable (fun s ↦ powerLawNonlocalKernel α x (updateCoord x j s))
      volume (x j - L) (x j) :=
  intervalIntegrable_powerLawNonlocalKernel hα x j (x j - L) (x j)

/-- Right-horizon interval integrability of `powerLawNonlocalKernel α` (`α < 1`). -/
theorem intervalIntegrable_powerLawNonlocalKernel_right {α : ℝ} (hα : α < 1) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    IntervalIntegrable (fun s ↦ powerLawNonlocalKernel α x (updateCoord x j s))
      volume (x j) (x j + L) :=
  intervalIntegrable_powerLawNonlocalKernel hα x j (x j) (x j + L)

/-- Strict spatial decay of `powerLawNonlocalKernel α` (`0 < α`, `α < 1`) with positive distance. -/
theorem powerLawNonlocalKernel_strictAnti_dist {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hpos : 0 < ‖x - x₁‖) (hlt : ‖x - x₁‖ < ‖x - x₂‖) :
    powerLawNonlocalKernel α x x₂ < powerLawNonlocalKernel α x x₁ := by
  rw [powerLawNonlocalKernel_def, powerLawNonlocalKernel_def]
  exact div_lt_div_of_pos_right (Real.rpow_lt_rpow_of_neg hpos hlt (neg_neg_of_pos hα0))
    (Real.Gamma_pos_of_pos (by linarith))

private lemma integral_powerLaw_abs_zero_to_L {α L : ℝ} (hα : α < 1) (hL : 0 ≤ L) :
    (∫ u in (0 : ℝ)..L, |u| ^ (-α) / Real.Gamma (1 - α)) = L ^ (1 - α) / Real.Gamma (2 - α) := by
  have h1α : 1 - α ≠ 0 := by linarith
  have hcongr : (∫ u in (0 : ℝ)..L, |u| ^ (-α)) = ∫ u in (0 : ℝ)..L, u ^ (-α) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hL] at hu; rw [abs_of_nonneg hu.1]
  have hgamma : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 - α : ℝ) = (1 - α) + 1 by ring]; exact Real.Gamma_add_one h1α
  rw [intervalIntegral.integral_div, hcongr, integral_rpow (Or.inl (by linarith)),
    show -α + 1 = 1 - α by ring, Real.zero_rpow h1α, sub_zero, div_div, hgamma]

/-- Exact left-horizon integral of `powerLawNonlocalKernel α` (`α < 1`, `0 ≤ L`). -/
theorem integral_powerLawNonlocalKernel_left {α L : ℝ} (hα : α < 1) (hL : 0 ≤ L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∫ s in (x j - L)..(x j), powerLawNonlocalKernel α x (updateCoord x j s)) =
      L ^ (1 - α) / Real.Gamma (2 - α) := by
  simp only [powerLawNonlocalKernel_updateCoord_right]
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ |u| ^ (-α) / Real.Gamma (1 - α)) (x j),
    sub_self, sub_sub_cancel, integral_powerLaw_abs_zero_to_L hα hL]

/-- Exact right-horizon integral of `powerLawNonlocalKernel α` (`α < 1`, `0 ≤ L`). -/
theorem integral_powerLawNonlocalKernel_right {α L : ℝ} (hα : α < 1) (hL : 0 ≤ L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∫ s in (x j)..(x j + L), powerLawNonlocalKernel α x (updateCoord x j s)) =
      L ^ (1 - α) / Real.Gamma (2 - α) := by
  simp only [powerLawNonlocalKernel_updateCoord_right, abs_sub_comm (x j)]
  rw [intervalIntegral.integral_comp_sub_right (fun u ↦ |u| ^ (-α) / Real.Gamma (1 - α)) (x j),
    sub_self, add_sub_cancel_left, integral_powerLaw_abs_zero_to_L hα hL]

private lemma pl_int_left_pos {α L : ℝ} (hα : α < 1) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 < ∫ s in (x j - L)..(x j), powerLawNonlocalKernel α x (updateCoord x j s) := by
  rw [integral_powerLawNonlocalKernel_left hα hL.le]
  exact div_pos (Real.rpow_pos_of_pos hL (1 - α)) (Real.Gamma_pos_of_pos (by linarith))

private lemma pl_int_right_pos {α L : ℝ} (hα : α < 1) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 < ∫ s in (x j)..(x j + L), powerLawNonlocalKernel α x (updateCoord x j s) := by
  rw [integral_powerLawNonlocalKernel_right hα hL.le]
  exact div_pos (Real.rpow_pos_of_pos hL (1 - α)) (Real.Gamma_pos_of_pos (by linarith))

private lemma pl_mult_inv {α L : ℝ} (hα : α < 1) (hL : 0 < L) :
    (2 * (L ^ (1 - α) / Real.Gamma (2 - α)))⁻¹ =
      (1 / 2 : ℝ) * Real.Gamma (2 - α) * L ^ (α - 1) := by
  have hG : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hLp : L ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hL (1 - α)).ne'
  rw [show (2 * (L ^ (1 - α) / Real.Gamma (2 - α)))⁻¹ =
      (1 / 2 : ℝ) * Real.Gamma (2 - α) * (L ^ (1 - α))⁻¹ by field_simp [hG, hLp],
    ← Real.rpow_neg hL.le, show -(1 - α) = α - 1 by ring]

/-- Closed-form lower frame-invariance multiplier `c_{-_j}^*` for `powerLawNonlocalKernel α`. -/
theorem frameInvMultiplierMinus_powerLawNonlocalKernel {α : ℝ} (hα : α < 1)
    {lMinus : EuclideanSpace ℝ (Fin d) → ℝ} (j : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hl : 0 < lMinus x) :
    frameInvMultiplierMinus (powerLawNonlocalKernel α) lMinus j x =
      (1 / 2 : ℝ) * Real.Gamma (2 - α) * (lMinus x) ^ (α - 1) := by
  rw [frameInvMultiplierMinus_def, integral_powerLawNonlocalKernel_left hα hl.le, pl_mult_inv hα hl]

/-- Closed-form upper frame-invariance multiplier `c_{+_j}^*` for `powerLawNonlocalKernel α`. -/
theorem frameInvMultiplierPlus_powerLawNonlocalKernel {α : ℝ} (hα : α < 1)
    {lPlus : EuclideanSpace ℝ (Fin d) → ℝ} (j : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hl : 0 < lPlus x) :
    frameInvMultiplierPlus (powerLawNonlocalKernel α) lPlus j x =
      (1 / 2 : ℝ) * Real.Gamma (2 - α) * (lPlus x) ^ (α - 1) := by
  rw [frameInvMultiplierPlus_def, integral_powerLawNonlocalKernel_right hα hl.le, pl_mult_inv hα hl]

end ClosedFormMultipliers

end Papers.arxiv_2104_05818
