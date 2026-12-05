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

public import Papers.arxiv_2104_05818.Kinematics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Displacement-Driven Nonlocal Strain, Stress, Stored Energy, Convexity, and Locality Recovery

Nonlocal gradient, deformation gradient, symmetric nonlocal strain tensor, Hooke Cauchy stress
tensor, quadratic stored-energy density and total strain energy, canonical frame-invariance
multipliers, exponential and power-law kernels, repaired `1 / 8` prefactor expansion with a 3D
counterexample to the printed `1 / 2` formula, unconditional positivity and convexity without
kernel symmetry, and strong locality recovery under uniform nonlocal strain.

## Main declarations

- Nonlocal operators, stress, and energy: `nonlocalGrad`, `nonlocalGradMat`, `nonlocalStrain`,
  `nonlocalStress`, `nonlocalEnergyDensity`, `nonlocalTotalEnergy`, `isotropicCompliance`,
  `nonlocalEnergyDensity_eq_half_inner_stress_strain`,
  `nonlocalEnergyDensity_eq_half_sum_stiffness`, `nonlocalEnergyDensity_eq_half_sum_compliance`,
  `tensorComp_isotropicCompliance_isotropicElasticity`,
  `nonlocalEnergyDensity_isotropicElasticity_eq_compliance`.
- Canonical multipliers and kernels: `frameInvMultiplierMinus`, `frameInvMultiplierPlus`,
  `frameInvMultiplierMinus_mul_integral`, `frameInvMultiplierPlus_mul_integral`,
  `expNonlocalKernel`, `powerLawNonlocalKernel`.
- Positivity, convexity, Erratum 1A, and locality recovery: `IsSymmPosSemidefTensor`,
  `IsSymmPosDefTensor`, `frobenius_inner_isotropicElasticity_of_isSymm`,
  `isSymmPosSemidefTensor_isotropicElasticity`, `isSymmPosDefTensor_isotropicElasticity`,
  `nonlocalEnergyDensity_eq_one_eighth_sum`,
  `printed_strain_energy_dd_eq_four_mul_nonlocalEnergyDensity`,
  `nonlocalEnergyDensity_nonneg`, `nonlocalTotalEnergy_nonneg`, `nonlocalEnergyDensity_pos_iff`,
  `nonlocalEnergyDensity_eq_zero_iff`, `convexOn_nonlocalEnergyDensity`,
  `convexOn_contDiff_nonlocalEnergyDensity`, `convexOn_nonlocalTotalEnergy`,
  `convexOn_contDiff_nonlocalTotalEnergy`, `nonlocalStress_eq_of_uniform_nonlocalStrain`,
  `nonlocalEnergyDensity_eq_of_uniform_nonlocalStrain`,
  `locality_recovery_of_uniform_nonlocalStrain`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`:
  - `\label{sec: reformulation}`: `\label{eq: Displacement_driven_PE}` (`nonlocalEnergyDensity`,
    `nonlocalEnergyDensity_eq_half_inner_stress_strain`,
    `nonlocalEnergyDensity_eq_half_sum_stiffness`, `nonlocalEnergyDensity_eq_half_sum_compliance`,
    `nonlocalEnergyDensity_isotropicElasticity_eq_compliance`),
    `\label{eq: stress}` (`nonlocalStrain`, `nonlocalStress`), `\label{eq: grad_operator}`
    (`nonlocalGrad`), `\label{eq: deformation_grad_tensor}` (`nonlocalGradMat`), and
    `\label{eq: strain_energy_DD}` plus `Main.tex:185–190`
    (`nonlocalEnergyDensity_eq_one_eighth_sum`,
    `printed_strain_energy_dd_eq_four_mul_nonlocalEnergyDensity`, `nonlocalEnergyDensity_nonneg`,
    `nonlocalEnergyDensity_pos_iff`, `convexOn_nonlocalEnergyDensity`,
    `convexOn_nonlocalTotalEnergy`, `locality_recovery_of_uniform_nonlocalStrain`).
  - `\label{sec: FI}` (`\label{eq: contants_expression}`–`\label{eq: constants_pl_kernel}`):
    `frameInvMultiplierMinus`, `frameInvMultiplierPlus`, `expNonlocalKernel`,
    `powerLawNonlocalKernel`.

## Formalization Notes

- Statement prefactor discrepancy in `\label{eq: strain_energy_DD}` (`Main.tex:187`, Eq. (8)):
  substituting `\varepsilon_{ij} = \frac{1}{2}(\overline{D}_{x_j} u_i + \overline{D}_{x_i} u_j)`
  into `\mathbb{U} = \frac{1}{2} C_{ijkl} \varepsilon_{ij} \varepsilon_{kl}` gives prefactor
  `1 / 8` (`nonlocalEnergyDensity_eq_one_eighth_sum`), whereas `Main.tex:187` prints `1 / 2`,
  equal to `4 * \mathbb{U}` (`printed_strain_energy_dd_eq_four_mul_nonlocalEnergyDensity`).
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma continuous_coordDeriv_of_contDiff {d : ℕ} (j : Fin d)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (coordDeriv j φ) := by
  rw [show coordDeriv j φ = fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) from
    funext fun x ↦ coordDeriv_eq_fderiv j ((hφ.differentiable one_ne_zero) x)]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma intervalIntegrable_coordDeriv_smul {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {a b : ℝ} {j : Fin d}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (r : ℝ)
    (h : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) volume a b) :
    IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (r • φ) (updateCoord x j s)) volume a b := by
  rw [show (fun s ↦ K x (updateCoord x j s) * coordDeriv j (r • φ) (updateCoord x j s)) =
      fun s ↦ r * (K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) from
    funext fun s ↦ by rw [coordDeriv_smul]; ring]
  exact h.const_mul r

section StrainStressEnergy

variable {d : ℕ} (C : FourthOrderTensor (Fin d))
  (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Nonlocal gradient vector `\overline{∇} φ(x)` of `φ` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def nonlocalGrad (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j φ x
theorem nonlocalGrad_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalGrad K lMinus lPlus cMinus cPlus φ x = WithLp.toLp 2 fun j ↦
      nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j φ x := by rfl
@[simp, grind =] theorem nonlocalGrad_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : nonlocalGrad K lMinus lPlus cMinus cPlus φ x j =
      nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j φ x := by rfl
@[simp] theorem nonlocalGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalGrad K lMinus lPlus cMinus cPlus (fun _ ↦ c) x = 0 := by ext j; simp
@[simp, grind =] theorem nonlocalGrad_zero (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalGrad K lMinus lPlus cMinus cPlus 0 x = 0 := by ext j; simp
theorem nonlocalGrad_smul (c : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : nonlocalGrad K lMinus lPlus cMinus cPlus (c • φ) x =
      c • nonlocalGrad K lMinus lPlus cMinus cPlus φ x := by ext j; simp [nonlocalPartDeriv_smul]

/-- Nonlocal Jacobian matrix `(\overline{∇} u)_{ij}(x) = \overline{D}_{x_j} u_i(x)` of a vector
field `u`, modeling both nonlocal displacement and deformation gradients. -/
noncomputable def nonlocalGradMat (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j (fun y ↦ u y i) x
theorem nonlocalGradMat_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : nonlocalGradMat K lMinus lPlus cMinus cPlus u x =
      Matrix.of fun i j ↦
        nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j (fun y ↦ u y i) x := by rfl
@[simp, grind =] theorem nonlocalGradMat_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : nonlocalGradMat K lMinus lPlus cMinus cPlus u x i j =
      nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j (fun y ↦ u y i) x := by rfl
@[simp] theorem nonlocalGradMat_const (c : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalGradMat K lMinus lPlus cMinus cPlus (fun _ ↦ c) x = 0 := by ext i j; simp
@[simp, grind =] theorem nonlocalGradMat_zero (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalGradMat K lMinus lPlus cMinus cPlus 0 x = 0 := by ext i j; simp
theorem nonlocalGradMat_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : nonlocalGradMat K lMinus lPlus cMinus cPlus (c • u) x =
      c • nonlocalGradMat K lMinus lPlus cMinus cPlus u x := by
  ext i j
  exact nonlocalPartDeriv_smul K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j c (fun y ↦ u y i) x

/-- Infinitesimal displacement-driven nonlocal strain tensor
`ε = (1 / 2) • (\overline{∇} u + (\overline{∇} u)ᵀ)`. -/
noncomputable def nonlocalStrain (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.infinitesimalStrain (nonlocalGradMat K lMinus lPlus cMinus cPlus u x)
theorem nonlocalStrain_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : nonlocalStrain K lMinus lPlus cMinus cPlus u x =
      Matrix.infinitesimalStrain (nonlocalGradMat K lMinus lPlus cMinus cPlus u x) := by rfl
@[simp, grind =] theorem nonlocalStrain_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : nonlocalStrain K lMinus lPlus cMinus cPlus u x i j = (1 / 2 : ℝ) *
      (nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j (fun y ↦ u y i) x +
        nonlocalPartDeriv K (lMinus i) (lPlus i) (cMinus i) (cPlus i) i (fun y ↦ u y j) x) := by
  simp [nonlocalStrain_def]
/-- The displacement-driven nonlocal strain tensor is always symmetric. -/
theorem isSymm_nonlocalStrain (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (nonlocalStrain K lMinus lPlus cMinus cPlus u x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain _
@[simp] theorem nonlocalStrain_const (c : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalStrain K lMinus lPlus cMinus cPlus (fun _ ↦ c) x = 0 := by simp [nonlocalStrain_def]
@[simp, grind =] theorem nonlocalStrain_zero (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalStrain K lMinus lPlus cMinus cPlus 0 x = 0 := by simp [nonlocalStrain_def]
/-- Scalar homogeneity of `nonlocalStrain` under `c • u`. -/
theorem nonlocalStrain_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : nonlocalStrain K lMinus lPlus cMinus cPlus (c • u) x =
      c • nonlocalStrain K lMinus lPlus cMinus cPlus u x := by
  rw [nonlocalStrain_def, nonlocalStrain_def, nonlocalGradMat_smul]
  ext i j; simp only [Matrix.infinitesimalStrain_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Additivity of `nonlocalStrain` for coordinate-line differentiable displacement fields `u, v`. -/
theorem nonlocalStrain_add {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hDiffu : ∀ i j s, DifferentiableAt ℝ (fun t : ℝ ↦ u (updateCoord x j t) i) s)
    (hDiffv : ∀ i j s, DifferentiableAt ℝ (fun t : ℝ ↦ v (updateCoord x j t) i) s)
    (hIntuMinus : ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
      volume (x j - lMinus j x) (x j))
    (hIntvMinus : ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ v y i) (updateCoord x j s))
      volume (x j - lMinus j x) (x j))
    (hIntuPlus : ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
      volume (x j) (x j + lPlus j x))
    (hIntvPlus : ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ v y i) (updateCoord x j s))
      volume (x j) (x j + lPlus j x)) :
    nonlocalStrain K lMinus lPlus cMinus cPlus (u + v) x =
      nonlocalStrain K lMinus lPlus cMinus cPlus u x +
        nonlocalStrain K lMinus lPlus cMinus cPlus v x := by
  ext i j; simp only [nonlocalStrain_apply, Matrix.add_apply]
  have h1 := nonlocalPartDeriv_add K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j
    (φ := fun y ↦ u y i) (ψ := fun y ↦ v y i) (hDiffu i j) (hDiffv i j)
    (hIntuMinus i j) (hIntvMinus i j) (hIntuPlus i j) (hIntvPlus i j)
  have h2 := nonlocalPartDeriv_add K (lMinus i) (lPlus i) (cMinus i) (cPlus i) i
    (φ := fun y ↦ u y j) (ψ := fun y ↦ v y j) (hDiffu j i) (hDiffv j i)
    (hIntuMinus j i) (hIntvMinus j i) (hIntuPlus j i) (hIntvPlus j i)
  change (1 / 2 : ℝ) * (nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j
      ((fun y ↦ u y i) + fun y ↦ v y i) x +
    nonlocalPartDeriv K (lMinus i) (lPlus i) (cMinus i) (cPlus i) i
      ((fun y ↦ u y j) + fun y ↦ v y j) x) = _
  rw [h1, h2]; ring

/-- Subtraction rule for `nonlocalStrain` on coordinate-line differentiable displacement fields. -/
theorem nonlocalStrain_sub {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hDiffu : ∀ i j s, DifferentiableAt ℝ (fun t : ℝ ↦ u (updateCoord x j t) i) s)
    (hDiffv : ∀ i j s, DifferentiableAt ℝ (fun t : ℝ ↦ v (updateCoord x j t) i) s)
    (hIntuMinus : ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
      volume (x j - lMinus j x) (x j))
    (hIntvMinus : ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ v y i) (updateCoord x j s))
      volume (x j - lMinus j x) (x j))
    (hIntuPlus : ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
      volume (x j) (x j + lPlus j x))
    (hIntvPlus : ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ v y i) (updateCoord x j s))
      volume (x j) (x j + lPlus j x)) :
    nonlocalStrain K lMinus lPlus cMinus cPlus (u - v) x =
      nonlocalStrain K lMinus lPlus cMinus cPlus u x -
        nonlocalStrain K lMinus lPlus cMinus cPlus v x := by
  rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v from (neg_one_smul ℝ v).symm,
    nonlocalStrain_add K lMinus lPlus cMinus cPlus hDiffu
      (fun i j s ↦ (hDiffv i j s).const_mul (-1))
      hIntuMinus (fun i j ↦ intervalIntegrable_coordDeriv_smul (-1) (hIntvMinus i j)) hIntuPlus
      (fun i j ↦ intervalIntegrable_coordDeriv_smul (-1) (hIntvPlus i j)),
    nonlocalStrain_smul, neg_one_smul, sub_eq_add_neg]

/-- Displacement-driven nonlocal Cauchy stress tensor `σ(x) = C : ε(x)`. -/
noncomputable def nonlocalStress (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  applyMatrix C (nonlocalStrain K lMinus lPlus cMinus cPlus u x)
theorem nonlocalStress_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : nonlocalStress C K lMinus lPlus cMinus cPlus u x =
      applyMatrix C (nonlocalStrain K lMinus lPlus cMinus cPlus u x) := by rfl
@[simp, grind =] theorem nonlocalStress_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) : nonlocalStress C K lMinus lPlus cMinus cPlus u x i j =
      ∑ k : Fin d, ∑ l : Fin d, C i j k l * nonlocalStrain K lMinus lPlus cMinus cPlus u x k l := by
  rw [nonlocalStress_def, applyMatrix_apply]
@[simp] theorem nonlocalStress_const (c : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalStress C K lMinus lPlus cMinus cPlus (fun _ ↦ c) x = 0 := by simp [nonlocalStress_def]
@[simp, grind =] theorem nonlocalStress_zero (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalStress C K lMinus lPlus cMinus cPlus 0 x = 0 := by simp [nonlocalStress_def]
theorem nonlocalStress_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : nonlocalStress C K lMinus lPlus cMinus cPlus (c • u) x =
      c • nonlocalStress C K lMinus lPlus cMinus cPlus u x := by
  rw [nonlocalStress_def, nonlocalStress_def, nonlocalStrain_smul, applyMatrix_smul_right]

/-- Displacement-driven nonlocal stored-energy density `U(x) = hookeStoredEnergy C (ε(x))`. -/
noncomputable def nonlocalEnergyDensity (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hookeStoredEnergy C (nonlocalStrain K lMinus lPlus cMinus cPlus u x)
theorem nonlocalEnergyDensity_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x =
      hookeStoredEnergy C (nonlocalStrain K lMinus lPlus cMinus cPlus u x) := by rfl
@[simp] theorem nonlocalEnergyDensity_const (c : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus (fun _ ↦ c) x = 0 := by
  simp [nonlocalEnergyDensity_def, hookeStoredEnergy_def]
@[simp, grind =] theorem nonlocalEnergyDensity_zero (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus 0 x = 0 := by
  simp [nonlocalEnergyDensity_def, hookeStoredEnergy_def]
theorem nonlocalEnergyDensity_smul (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus (c • u) x =
      c ^ 2 * nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x := by
  rw [nonlocalEnergyDensity_def, nonlocalEnergyDensity_def, nonlocalStrain_smul,
    hookeStoredEnergy_smul]

/-- Work-conjugate stress-strain representation `U(x) = (1 / 2) * ⟪σ(x), ε(x)⟫_ℝ`. -/
theorem nonlocalEnergyDensity_eq_half_inner_stress_strain
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x =
      (1 / 2 : ℝ) * ⟪nonlocalStress C K lMinus lPlus cMinus cPlus u x,
        nonlocalStrain K lMinus lPlus cMinus cPlus u x⟫_ℝ := by
  rw [nonlocalEnergyDensity_def, hookeStoredEnergy_def, nonlocalStress_def]

/-- Stiffness quadruple-sum representation `U(x) = (1 / 2) * ∑_{i,j,k,l} C_{ijkl} ε_{ij} ε_{kl}`. -/
theorem nonlocalEnergyDensity_eq_half_sum_stiffness
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        C i j k l * nonlocalStrain K lMinus lPlus cMinus cPlus u x i j *
          nonlocalStrain K lMinus lPlus cMinus cPlus u x k l := by
  rw [nonlocalEnergyDensity_def, hookeStoredEnergy_def, frobenius_real_inner_eq_sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [applyMatrix_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Total integrated displacement-driven nonlocal strain energy over a domain `Ω`. -/
noncomputable def nonlocalTotalEnergy (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in Ω, nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x
theorem nonlocalTotalEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω u =
      ∫ x in Ω, nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x := by rfl
@[simp] theorem nonlocalTotalEnergy_const (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) :
    nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω (fun _ ↦ c) = 0 := by
  simp [nonlocalTotalEnergy_def]
@[simp, grind =] theorem nonlocalTotalEnergy_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω 0 = 0 := by simp [nonlocalTotalEnergy_def]
theorem nonlocalTotalEnergy_smul (Ω : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω (c • u) =
      c ^ 2 * nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω u := by
  simp only [nonlocalTotalEnergy_def, nonlocalEnergyDensity_smul, integral_const_mul]

end StrainStressEnergy

section ComplianceAndMinorSymm

variable {d : ℕ} {C S : FourthOrderTensor (Fin d)}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Minor symmetry of `C` guarantees symmetry of `nonlocalStress`. -/
theorem isSymm_nonlocalStress (hC : HasMinorSymm C)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (nonlocalStress C K lMinus lPlus cMinus cPlus u x).IsSymm :=
  isSymm_applyMatrix_of_hasMinorSymm hC _

/-- Under minor symmetry of `C`, `nonlocalStress` acts directly on `nonlocalGradMat`. -/
theorem nonlocalStress_eq_applyMatrix_nonlocalGradMat (hC : HasMinorSymm C)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalStress C K lMinus lPlus cMinus cPlus u x =
      applyMatrix C (nonlocalGradMat K lMinus lPlus cMinus cPlus u x) := by
  rw [nonlocalStress_def, nonlocalStrain_def, applyMatrix_infinitesimalStrain_of_hasMinorSymm hC]

/-- Compliance quadruple-sum representation `U(x) = (1 / 2) * ∑_{i,j,k,l} S_{ijkl} σ_{ij} σ_{kl}`
whenever `tensorComp S C = symmIdentity`. -/
theorem nonlocalEnergyDensity_eq_half_sum_compliance (hSC : tensorComp S C = symmIdentity)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        S i j k l * nonlocalStress C K lMinus lPlus cMinus cPlus u x i j *
          nonlocalStress C K lMinus lPlus cMinus cPlus u x k l := by
  set ε := nonlocalStrain K lMinus lPlus cMinus cPlus u x
  set σ := nonlocalStress C K lMinus lPlus cMinus cPlus u x
  have hinv : applyMatrix S σ = ε := by
    rw [show σ = applyMatrix C ε from nonlocalStress_def C K lMinus lPlus cMinus cPlus u x,
      ← applyMatrix_tensorComp, hSC,
      applyMatrix_symmIdentity_of_isSymm (isSymm_nonlocalStrain K lMinus lPlus cMinus cPlus u x)]
  have hsum : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      S i j k l * σ i j * σ k l) = ⟪applyMatrix S σ, σ⟫_ℝ := by
    rw [frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [applyMatrix_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, hinv, real_inner_comm, nonlocalEnergyDensity_eq_half_inner_stress_strain]

end ComplianceAndMinorSymm

/-- Isotropic fourth-order compliance tensor `S(κ, μ) = (d κ)⁻¹ • J + (2 μ)⁻¹ • K`. -/
noncomputable def isotropicCompliance {ι : Type*} [Fintype ι] [DecidableEq ι] (κ μ : ℝ) :
    FourthOrderTensor ι := isotropicTensor ((Fintype.card ι : ℝ) * κ)⁻¹ (2 * μ)⁻¹
theorem isotropicCompliance_def {ι : Type*} [Fintype ι] [DecidableEq ι] (κ μ : ℝ) :
    (isotropicCompliance κ μ : FourthOrderTensor ι) =
      isotropicTensor ((Fintype.card ι : ℝ) * κ)⁻¹ (2 * μ)⁻¹ := by rfl
@[simp, grind =] theorem isotropicCompliance_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ μ : ℝ) (i j k l : ι) : isotropicCompliance κ μ i j k l =
      ((Fintype.card ι : ℝ) * κ)⁻¹ * sphericalProjector i j k l +
        (2 * μ)⁻¹ * deviatoricProjector i j k l := by
  rw [isotropicCompliance_def, isotropicTensor_apply]

/-- Compliance-stiffness inversion `S(κ, μ) : C(κ, μ) = I_symm` for `κ ≠ 0` and `μ ≠ 0`. -/
theorem tensorComp_isotropicCompliance_isotropicElasticity {d : ℕ} {κ μ : ℝ}
    (hκ : κ ≠ 0) (hμ : μ ≠ 0) :
    tensorComp (isotropicCompliance κ μ : FourthOrderTensor (Fin d)) (isotropicElasticity κ μ) =
      symmIdentity := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · funext i; exact i.elim0
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hd' : (Fintype.card (Fin d) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [isotropicCompliance_def, isotropicElasticity_def, tensorComp_isotropicTensor,
      inv_mul_cancel₀ (mul_ne_zero hd' hκ), inv_mul_cancel₀ (mul_ne_zero two_ne_zero hμ),
      isotropicTensor_def, one_smul, one_smul, sphericalProjector_add_deviatoricProjector]

/-- Explicit three-way stored-energy equivalence instantiated on `isotropicElasticity κ μ` and
`isotropicCompliance κ μ` for `0 < κ` and `0 < μ`. -/
theorem nonlocalEnergyDensity_isotropicElasticity_eq_compliance {d : ℕ} {κ μ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalEnergyDensity (isotropicElasticity κ μ) K lMinus lPlus cMinus cPlus u x =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        isotropicCompliance κ μ i j k l *
          nonlocalStress (isotropicElasticity κ μ) K lMinus lPlus cMinus cPlus u x i j *
          nonlocalStress (isotropicElasticity κ μ) K lMinus lPlus cMinus cPlus u x k l :=
  nonlocalEnergyDensity_eq_half_sum_compliance
    (tensorComp_isotropicCompliance_isotropicElasticity hκ.ne' hμ.ne') u x

/-! #### Canonical Frame-Invariance Multipliers and Nonlocal Kernels -/

section KernelsAndMultipliers

variable {d : ℕ}

/-- Canonical lower frame-invariance scalar multiplier
`c_{-_j}^*(x) = (2 ∫_{x_j - l_-(x)}^{x_j} K(x, updateCoord x j s) ds)⁻¹`. -/
noncomputable def frameInvMultiplierMinus
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lMinus : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * ∫ s in (x j - lMinus x)..(x j), K x (updateCoord x j s))⁻¹
theorem frameInvMultiplierMinus_def (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lMinus : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    frameInvMultiplierMinus K lMinus j x =
      (2 * ∫ s in (x j - lMinus x)..(x j), K x (updateCoord x j s))⁻¹ := by rfl
@[simp, grind =] theorem frameInvMultiplierMinus_zero_kernel
    (lMinus : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    frameInvMultiplierMinus 0 lMinus j x = 0 := by simp [frameInvMultiplierMinus_def]
@[simp, grind =] theorem frameInvMultiplierMinus_zero_horizon
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : frameInvMultiplierMinus K 0 j x = 0 := by
  simp [frameInvMultiplierMinus_def]
@[simp] theorem frameInvMultiplierMinus_const (c : ℝ) (lMinus : EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    frameInvMultiplierMinus (fun _ _ ↦ c) lMinus j x = (2 * (lMinus x * c))⁻¹ := by
  simp [frameInvMultiplierMinus_def]
theorem frameInvMultiplierMinus_mul_integral
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lMinus : EuclideanSpace ℝ (Fin d) → ℝ} {j : Fin d} {x : EuclideanSpace ℝ (Fin d)}
    (hI : (∫ s in (x j - lMinus x)..(x j), K x (updateCoord x j s)) ≠ 0) :
    frameInvMultiplierMinus K lMinus j x *
        (∫ s in (x j - lMinus x)..(x j), K x (updateCoord x j s)) = 1 / 2 := by
  rw [frameInvMultiplierMinus_def]; field_simp [hI]

/-- Canonical upper frame-invariance scalar multiplier
`c_{+_j}^*(x) = (2 ∫_{x_j}^{x_j + l_+(x)} K(x, updateCoord x j s) ds)⁻¹`. -/
noncomputable def frameInvMultiplierPlus
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lPlus : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * ∫ s in (x j)..(x j + lPlus x), K x (updateCoord x j s))⁻¹
theorem frameInvMultiplierPlus_def (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lPlus : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    frameInvMultiplierPlus K lPlus j x =
      (2 * ∫ s in (x j)..(x j + lPlus x), K x (updateCoord x j s))⁻¹ := by rfl
@[simp, grind =] theorem frameInvMultiplierPlus_zero_kernel
    (lPlus : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    frameInvMultiplierPlus 0 lPlus j x = 0 := by simp [frameInvMultiplierPlus_def]
@[simp, grind =] theorem frameInvMultiplierPlus_zero_horizon
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : frameInvMultiplierPlus K 0 j x = 0 := by
  simp [frameInvMultiplierPlus_def]
@[simp] theorem frameInvMultiplierPlus_const (c : ℝ) (lPlus : EuclideanSpace ℝ (Fin d) → ℝ)
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    frameInvMultiplierPlus (fun _ _ ↦ c) lPlus j x = (2 * (lPlus x * c))⁻¹ := by
  simp [frameInvMultiplierPlus_def]
theorem frameInvMultiplierPlus_mul_integral
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lPlus : EuclideanSpace ℝ (Fin d) → ℝ} {j : Fin d} {x : EuclideanSpace ℝ (Fin d)}
    (hI : (∫ s in (x j)..(x j + lPlus x), K x (updateCoord x j s)) ≠ 0) :
    frameInvMultiplierPlus K lPlus j x *
        (∫ s in (x j)..(x j + lPlus x), K x (updateCoord x j s)) = 1 / 2 := by
  rw [frameInvMultiplierPlus_def]; field_simp [hI]

/-- Exponential nonlocal attenuation kernel `K(x, x') = exp(-‖x - x'‖ / l₀)`. -/
noncomputable def expNonlocalKernel (l₀ : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - x'‖ / l₀)
theorem expNonlocalKernel_def (l₀ : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    expNonlocalKernel l₀ x x' = Real.exp (-‖x - x'‖ / l₀) := by rfl
@[simp, grind =] theorem expNonlocalKernel_self (l₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    expNonlocalKernel l₀ x x = 1 := by simp [expNonlocalKernel_def]
@[simp, grind =] theorem expNonlocalKernel_updateCoord_right (l₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    expNonlocalKernel l₀ x (updateCoord x j s) = Real.exp (-|x j - s| / l₀) := by
  simp [expNonlocalKernel_def]
@[simp, grind =] theorem expNonlocalKernel_updateCoord_left (l₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    expNonlocalKernel l₀ (updateCoord x j s) x = Real.exp (-|s - x j| / l₀) := by
  simp [expNonlocalKernel_def]
theorem expNonlocalKernel_symm (l₀ : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    expNonlocalKernel l₀ x x' = expNonlocalKernel l₀ x' x := by
  rw [expNonlocalKernel_def, expNonlocalKernel_def, norm_sub_rev]
theorem expNonlocalKernel_pos (l₀ : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    0 < expNonlocalKernel l₀ x x' := Real.exp_pos _

/-- Fractional power-law nonlocal kernel `K(x, x') = ‖x - x'‖ ^ (-α) / Γ(1 - α)`. -/
noncomputable def powerLawNonlocalKernel (α : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - x'‖ ^ (-α) / Real.Gamma (1 - α)
theorem powerLawNonlocalKernel_def (α : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    powerLawNonlocalKernel α x x' = ‖x - x'‖ ^ (-α) / Real.Gamma (1 - α) := by rfl
@[simp, grind =] theorem powerLawNonlocalKernel_updateCoord_right (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    powerLawNonlocalKernel α x (updateCoord x j s) = |x j - s| ^ (-α) / Real.Gamma (1 - α) := by
  simp [powerLawNonlocalKernel_def]
@[simp, grind =] theorem powerLawNonlocalKernel_updateCoord_left (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    powerLawNonlocalKernel α (updateCoord x j s) x = |s - x j| ^ (-α) / Real.Gamma (1 - α) := by
  simp [powerLawNonlocalKernel_def]
theorem powerLawNonlocalKernel_symm (α : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    powerLawNonlocalKernel α x x' = powerLawNonlocalKernel α x' x := by
  rw [powerLawNonlocalKernel_def, powerLawNonlocalKernel_def, norm_sub_rev]
theorem powerLawNonlocalKernel_pos {α : ℝ} (hα : α < 1)
    {x x' : EuclideanSpace ℝ (Fin d)} (hxx' : x ≠ x') : 0 < powerLawNonlocalKernel α x x' :=
  div_pos (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxx') (-α))
    (Real.Gamma_pos_of_pos (by linarith))

end KernelsAndMultipliers


/-! ### Repaired Stored Energy, Unconditional Positivity/Convexity, and Locality Recovery -/

section PositivityConvexityAndLocality

/-- Repaired displacement-driven stored-energy expansion in terms of nonlocal partial derivatives
of `u`, carrying exact prefactor `1 / 8`. -/
theorem nonlocalEnergyDensity_eq_one_eighth_sum {d : ℕ} (C : FourthOrderTensor (Fin d))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x =
      (1 / 8 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, C i j k l *
        (nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j (fun y ↦ u y i) x +
          nonlocalPartDeriv K (lMinus i) (lPlus i) (cMinus i) (cPlus i) i (fun y ↦ u y j) x) *
        (nonlocalPartDeriv K (lMinus l) (lPlus l) (cMinus l) (cPlus l) l (fun y ↦ u y k) x +
          nonlocalPartDeriv K (lMinus k) (lPlus k) (cMinus k) (cPlus k) k (fun y ↦ u y l) x) := by
  rw [nonlocalEnergyDensity_eq_half_sum_stiffness, show (1 / 8 : ℝ) = (1 / 2 : ℝ) * (1 / 4 : ℝ)
    by norm_num, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [nonlocalStrain_apply]; ring

/-- Positive-semidefiniteness of a fourth-order tensor on symmetric second-order strain matrices. -/
def IsSymmPosSemidefTensor {d : ℕ} (C : FourthOrderTensor (Fin d)) : Prop :=
  ∀ E : Matrix (Fin d) (Fin d) ℝ, E.IsSymm → 0 ≤ ⟪applyMatrix C E, E⟫_ℝ
theorem isSymmPosSemidefTensor_def {d : ℕ} (C : FourthOrderTensor (Fin d)) :
    IsSymmPosSemidefTensor C =
      ∀ E : Matrix (Fin d) (Fin d) ℝ, E.IsSymm → 0 ≤ ⟪applyMatrix C E, E⟫_ℝ := by rfl
@[simp, grind =] theorem isSymmPosSemidefTensor_iff {d : ℕ} {C : FourthOrderTensor (Fin d)} :
    IsSymmPosSemidefTensor C ↔
      ∀ E : Matrix (Fin d) (Fin d) ℝ, E.IsSymm → 0 ≤ ⟪applyMatrix C E, E⟫_ℝ := Iff.rfl

/-- Strict positive-definiteness of a fourth-order tensor on nonzero symmetric strain matrices. -/
def IsSymmPosDefTensor {d : ℕ} (C : FourthOrderTensor (Fin d)) : Prop :=
  ∀ E : Matrix (Fin d) (Fin d) ℝ, E.IsSymm → E ≠ 0 → 0 < ⟪applyMatrix C E, E⟫_ℝ
theorem isSymmPosDefTensor_def {d : ℕ} (C : FourthOrderTensor (Fin d)) :
    IsSymmPosDefTensor C =
      ∀ E : Matrix (Fin d) (Fin d) ℝ, E.IsSymm → E ≠ 0 → 0 < ⟪applyMatrix C E, E⟫_ℝ := by rfl
@[simp, grind =] theorem isSymmPosDefTensor_iff {d : ℕ} {C : FourthOrderTensor (Fin d)} :
    IsSymmPosDefTensor C ↔
      ∀ E : Matrix (Fin d) (Fin d) ℝ, E.IsSymm → E ≠ 0 → 0 < ⟪applyMatrix C E, E⟫_ℝ := Iff.rfl
/-- Every symmetric positive-definite fourth-order tensor is symmetric positive-semidefinite. -/
theorem IsSymmPosDefTensor.isSymmPosSemidefTensor {d : ℕ} {C : FourthOrderTensor (Fin d)}
    (hC : IsSymmPosDefTensor C) : IsSymmPosSemidefTensor C := fun E hEsym ↦ by
  by_cases hE : E = 0; · subst hE; simp
  · exact (hC E hEsym hE).le

/-- Spherical-deviatoric quadratic form identity for `isotropicElasticity κ μ` on symmetric `E`. -/
theorem frobenius_inner_isotropicElasticity_of_isSymm {d : ℕ} (κ μ : ℝ)
    {E : Matrix (Fin d) (Fin d) ℝ} (hE : E.IsSymm) :
    ⟪applyMatrix (isotropicElasticity κ μ) E, E⟫_ℝ =
      κ * E.trace ^ 2 + 2 * μ * ‖deviatoric E‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hE0 : E = 0 := Subsingleton.elim E 0; subst hE0; simp
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hd' : (Fintype.card (Fin d) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hone : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), E⟫_ℝ = E.trace := by
      rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [isotropicElasticity_def, applyMatrix_isotropicTensor_of_isSymm _ _ hE, inner_add_left,
      frobenius_inner_smul_left, RCLike.conj_to_real, frobenius_inner_smul_left,
      RCLike.conj_to_real, hone, frobenius_inner_deviatoric_left, real_inner_self_eq_norm_sq]
    field_simp [hd']

/-- `isotropicElasticity κ μ` is positive-semidefinite on symmetric strains for `0 ≤ κ`, `0 ≤ μ`. -/
theorem isSymmPosSemidefTensor_isotropicElasticity {d : ℕ} {κ μ : ℝ}
    (hκ : 0 ≤ κ) (hμ : 0 ≤ μ) :
    IsSymmPosSemidefTensor (isotropicElasticity κ μ : FourthOrderTensor (Fin d)) :=
  fun E hE ↦ by rw [frobenius_inner_isotropicElasticity_of_isSymm κ μ hE]; positivity

/-- `isotropicElasticity κ μ` is strictly positive-definite on nonzero symmetric strains for
`0 < κ`, `0 < μ`. -/
theorem isSymmPosDefTensor_isotropicElasticity {d : ℕ} {κ μ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) :
    IsSymmPosDefTensor (isotropicElasticity κ μ : FourthOrderTensor (Fin d)) :=
  fun E hEsym hEne ↦ by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact absurd (Subsingleton.elim E 0) hEne
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      rw [frobenius_inner_isotropicElasticity_of_isSymm κ μ hEsym]
      have hnorm : 0 < ‖E‖ ^ 2 := pow_pos (norm_pos_iff.mpr hEne) 2
      rw [frobenius_norm_sq_eq_trace_add_deviatoric] at hnorm
      by_cases htr : E.trace = 0
      · rw [htr] at hnorm ⊢
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
          at hnorm ⊢
        positivity
      · linarith [mul_pos hκ (sq_pos_of_ne_zero htr),
          show (0 : ℝ) ≤ 2 * μ * ‖deviatoric E‖ ^ 2 by positivity]

private lemma integral_exp_zero_pos {l₀ l : ℝ} (hl₀ : 0 < l₀) (hl : 0 < l) :
    0 < ∫ u in (0 : ℝ)..l, Real.exp (-|u| / l₀) := by
  let F : ℝ → ℝ := fun u ↦ -l₀ * Real.exp (-u / l₀)
  have hderiv : ∀ u ∈ Set.uIcc 0 l, HasDerivAt F (Real.exp (-u / l₀)) u := fun u _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -t / l₀) (-l₀⁻¹) u :=
      (((hasDerivAt_id' u).neg).div_const l₀).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp (-u / l₀)).comp u hd).const_mul (-l₀)).congr_deriv
      (by field_simp [hl₀.ne'])
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-u / l₀)) :=
    Real.continuous_exp.comp (continuous_neg.div_const l₀)
  have hcongr : (∫ u in (0 : ℝ)..l, Real.exp (-|u| / l₀)) =
      ∫ u in (0 : ℝ)..l, Real.exp (-u / l₀) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hl.le] at hu; rw [abs_of_nonneg hu.1]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, neg_zero, zero_div, Real.exp_zero, mul_one]
  have hlt : Real.exp (-l / l₀) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_neg_of_pos (div_pos hl hl₀))
  nlinarith

/-- Concrete 3D counterexample to the printed `1 / 2` prefactor in the displacement-driven
stored-energy formula on `Fin 3` with `isotropicElasticity κ μ` (`κ > 0`, `μ > 0`),
`expNonlocalKernel l₀` (`l₀ > 0`), positive horizons, canonical frame-invariance multipliers, and
uniaxial extension `u y = EuclideanSpace.single 0 (y 0)`: `0 < nonlocalEnergyDensity ...` and the
printed `1 / 2` sum equals `4 * nonlocalEnergyDensity ... ≠ nonlocalEnergyDensity ...`. -/
theorem printed_strain_energy_dd_eq_four_mul_nonlocalEnergyDensity
    {κ μ l₀ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hl₀ : 0 < l₀)
    {lMinus lPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hlMinus : ∀ j : Fin 3, 0 < lMinus j x) (hlPlus : ∀ j : Fin 3, 0 < lPlus j x) :
    let C : FourthOrderTensor (Fin 3) := isotropicElasticity κ μ
    let K := expNonlocalKernel (d := 3) l₀
    let cMinus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun j ↦ frameInvMultiplierMinus K (lMinus j) j
    let cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun j ↦ frameInvMultiplierPlus K (lPlus j) j
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun y ↦ EuclideanSpace.single 0 (y 0)
    let printedRHS : ℝ := (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      C i j k l *
        (nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j (fun y ↦ u y i) x +
          nonlocalPartDeriv K (lMinus i) (lPlus i) (cMinus i) (cPlus i) i (fun y ↦ u y j) x) *
        (nonlocalPartDeriv K (lMinus l) (lPlus l) (cMinus l) (cPlus l) l (fun y ↦ u y k) x +
          nonlocalPartDeriv K (lMinus k) (lPlus k) (cMinus k) (cPlus k) k (fun y ↦ u y l) x)
    0 < nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x ∧
      printedRHS = 4 * nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x ∧
      printedRHS ≠ nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x := by
  intro C K cMinus cPlus u printedRHS
  have h4 : printedRHS = 4 * nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x := by
    rw [nonlocalEnergyDensity_eq_one_eighth_sum]; dsimp only [printedRHS]; ring
  have hD00 : nonlocalPartDeriv K (lMinus 0) (lPlus 0) (cMinus 0) (cPlus 0) 0
      (fun y ↦ u y 0) x = 1 := by
    have hIm : (∫ s in (x 0 - lMinus 0 x)..(x 0), K x (updateCoord x 0 s)) ≠ 0 := by
      simp only [K, expNonlocalKernel_updateCoord_right]
      rw [intervalIntegral.integral_comp_sub_left (fun t ↦ Real.exp (-|t| / l₀)) (x 0),
        sub_self, sub_sub_cancel]
      exact (integral_exp_zero_pos hl₀ (hlMinus 0)).ne'
    have hIp : (∫ s in (x 0)..(x 0 + lPlus 0 x), K x (updateCoord x 0 s)) ≠ 0 := by
      simp only [K, expNonlocalKernel_updateCoord_right, abs_sub_comm (x 0)]
      rw [intervalIntegral.integral_comp_sub_right (fun t ↦ Real.exp (-|t| / l₀)) (x 0),
        sub_self, add_sub_cancel_left]
      exact (integral_exp_zero_pos hl₀ (hlPlus 0)).ne'
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ u y 0) = fun y ↦ y 0 from
      funext fun y ↦ by simp [u], nonlocalPartDeriv_def]
    simp only [coordDeriv_coord_same, mul_one, cMinus, cPlus,
      frameInvMultiplierMinus_mul_integral hIm, frameInvMultiplierPlus_mul_integral hIp]; norm_num
  have hstrain_ne : nonlocalStrain K lMinus lPlus cMinus cPlus u x ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    simp only [nonlocalStrain_apply, hD00, Matrix.zero_apply] at h00; norm_num at h00
  have hpos : 0 < nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x := by
    rw [nonlocalEnergyDensity_def, hookeStoredEnergy_def]
    linarith [isSymmPosDefTensor_isotropicElasticity (d := 3) hκ hμ _
      (isSymm_nonlocalStrain K lMinus lPlus cMinus cPlus u x) hstrain_ne]
  exact ⟨hpos, h4, by linarith⟩

section EnergyProperties

variable {d : ℕ} {C : FourthOrderTensor (Fin d)}
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Unconditional pointwise nonnegativity of `nonlocalEnergyDensity` under
`IsSymmPosSemidefTensor C` for any (possibly asymmetric) kernel `K` and multipliers. -/
theorem nonlocalEnergyDensity_nonneg (hC : IsSymmPosSemidefTensor C)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x := by
  rw [nonlocalEnergyDensity_def, hookeStoredEnergy_def]
  exact mul_nonneg (by positivity) (hC _ (isSymm_nonlocalStrain K lMinus lPlus cMinus cPlus u x))

/-- Unconditional nonnegativity of `nonlocalTotalEnergy` over any domain `Ω`. -/
theorem nonlocalTotalEnergy_nonneg (hC : IsSymmPosSemidefTensor C)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω u :=
  integral_nonneg fun x ↦ nonlocalEnergyDensity_nonneg hC u x

/-- For `IsSymmPosDefTensor C` and any kernel `K`, `0 < nonlocalEnergyDensity ...` iff
`nonlocalStrain ... ≠ 0`. -/
theorem nonlocalEnergyDensity_pos_iff (hC : IsSymmPosDefTensor C)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x ↔
      nonlocalStrain K lMinus lPlus cMinus cPlus u x ≠ 0 := by
  refine ⟨fun hpos h0 ↦ ?_, fun hne ↦ ?_⟩
  · rw [nonlocalEnergyDensity_def, h0, hookeStoredEnergy_def, applyMatrix_zero_right,
      inner_zero_left, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · rw [nonlocalEnergyDensity_def, hookeStoredEnergy_def]
    linarith [hC _ (isSymm_nonlocalStrain K lMinus lPlus cMinus cPlus u x) hne]

/-- Under `IsSymmPosDefTensor C`, `nonlocalEnergyDensity` vanishes iff `nonlocalStrain` vanishes. -/
theorem nonlocalEnergyDensity_eq_zero_iff (hC : IsSymmPosDefTensor C)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x = 0 ↔
      nonlocalStrain K lMinus lPlus cMinus cPlus u x = 0 := by
  have hnn : 0 ≤ nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x :=
    nonlocalEnergyDensity_nonneg hC.isSymmPosSemidefTensor u x
  have hpos := nonlocalEnergyDensity_pos_iff (K := K) (lMinus := lMinus) (lPlus := lPlus)
    (cMinus := cMinus) (cPlus := cPlus) hC u x
  refine ⟨fun hz ↦ by by_contra hne; linarith [hpos.mpr hne], fun hz ↦ ?_⟩
  rw [nonlocalEnergyDensity_def, hz, hookeStoredEnergy_def, applyMatrix_zero_right,
    inner_zero_left, mul_zero]

private lemma hookeStoredEnergy_convex_defect (W : FourthOrderTensor (Fin d))
    (E₁ E₂ : Matrix (Fin d) (Fin d) ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * hookeStoredEnergy W E₁ + b * hookeStoredEnergy W E₂ -
        hookeStoredEnergy W (a • E₁ + b • E₂) = a * b * hookeStoredEnergy W (E₁ - E₂) := by
  have hsr : ∀ (r : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ), ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ :=
    fun r A B ↦ by
      rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  simp only [hookeStoredEnergy_def, applyMatrix_add_right, applyMatrix_sub_right,
    applyMatrix_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    frobenius_inner_smul_left, RCLike.conj_to_real, hsr]
  have hb : b = 1 - a := by linarith
  subst hb; ring

/-- Pointwise convexity of `u ↦ nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x` on any
convex set `S` of coordinate-line differentiable displacement fields whose coordinate derivatives
are interval-integrable against `K` at `x`, without requiring symmetry of `K`. -/
theorem convexOn_nonlocalEnergyDensity (hC : IsSymmPosSemidefTensor C)
    {x : EuclideanSpace ℝ (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} (hS : Convex ℝ S)
    (hDiff : ∀ u ∈ S, ∀ i j s, DifferentiableAt ℝ (fun t : ℝ ↦ u (updateCoord x j t) i) s)
    (hIntMinus : ∀ u ∈ S, ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
      volume (x j - lMinus j x) (x j))
    (hIntPlus : ∀ u ∈ S, ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
      volume (x j) (x j + lPlus j x)) :
    ConvexOn ℝ S (fun u ↦ nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x) := by
  refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  have hlin : nonlocalStrain K lMinus lPlus cMinus cPlus (a • u₁ + b • u₂) x =
      a • nonlocalStrain K lMinus lPlus cMinus cPlus u₁ x +
        b • nonlocalStrain K lMinus lPlus cMinus cPlus u₂ x := by
    rw [nonlocalStrain_add K lMinus lPlus cMinus cPlus
      (fun i j s ↦ (hDiff u₁ hu₁ i j s).const_mul a)
      (fun i j s ↦ (hDiff u₂ hu₂ i j s).const_mul b)
      (fun i j ↦ intervalIntegrable_coordDeriv_smul a (hIntMinus u₁ hu₁ i j))
      (fun i j ↦ intervalIntegrable_coordDeriv_smul b (hIntMinus u₂ hu₂ i j))
      (fun i j ↦ intervalIntegrable_coordDeriv_smul a (hIntPlus u₁ hu₁ i j))
      (fun i j ↦ intervalIntegrable_coordDeriv_smul b (hIntPlus u₂ hu₂ i j)),
      nonlocalStrain_smul, nonlocalStrain_smul]
  simp only [nonlocalEnergyDensity_def, hlin, smul_eq_mul]
  set E₁ := nonlocalStrain K lMinus lPlus cMinus cPlus u₁ x
  set E₂ := nonlocalStrain K lMinus lPlus cMinus cPlus u₂ x
  have hdef := hookeStoredEnergy_convex_defect C E₁ E₂ hab
  have hE_nn : 0 ≤ hookeStoredEnergy C (E₁ - E₂) := by
    rw [hookeStoredEnergy_def]
    exact mul_nonneg (by positivity) (hC (E₁ - E₂)
      ((isSymm_nonlocalStrain K lMinus lPlus cMinus cPlus u₁ x).sub
        (isSymm_nonlocalStrain K lMinus lPlus cMinus cPlus u₂ x)))
  linarith [mul_nonneg (mul_nonneg ha hb) hE_nn]

/-- Pointwise convexity of `nonlocalEnergyDensity` on `{u | ContDiff ℝ 1 u}` under continuous
coordinate-line slices of `K` and `IsSymmPosSemidefTensor C`, without kernel symmetry. -/
theorem convexOn_contDiff_nonlocalEnergyDensity (hC : IsSymmPosSemidefTensor C)
    {x : EuclideanSpace ℝ (Fin d)}
    (hK : ∀ j : Fin d, Continuous (fun s : ℝ ↦ K x (updateCoord x j s))) :
    ConvexOn ℝ {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) | ContDiff ℝ 1 u}
      (fun u ↦ nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x) := by
  have hconv : Convex ℝ
      {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) | ContDiff ℝ 1 u} := by
    intro u₁ hu₁ u₂ hu₂ a b _ _ _
    change ContDiff ℝ 1 (fun y ↦ a • u₁ y + b • u₂ y)
    exact ((a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).contDiff.comp hu₁).add
      ((b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).contDiff.comp hu₂)
  have hcd : ∀ {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      ContDiff ℝ 1 u → ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ u y i) := fun hu i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  exact convexOn_nonlocalEnergyDensity hC hconv
    (fun _ hu i j s ↦ (hasDerivAt_comp_updateCoord
      (((hcd hu i).differentiable one_ne_zero) (updateCoord x j s)).hasFDerivAt).differentiableAt)
    (fun _ hu i j ↦ ((hK j).mul ((continuous_coordDeriv_of_contDiff j (hcd hu i)).comp
      (continuous_updateCoord x j))).intervalIntegrable _ _)
    (fun _ hu i j ↦ ((hK j).mul ((continuous_coordDeriv_of_contDiff j (hcd hu i)).comp
      (continuous_updateCoord x j))).intervalIntegrable _ _)

/-- Convexity of the integrated `nonlocalTotalEnergy` over a measurable domain `Ω` on any convex
set `S` of displacement fields with interval-integrable coordinate derivatives and integrable
energy density on `Ω`, without requiring symmetry of `K`. -/
theorem convexOn_nonlocalTotalEnergy (hC : IsSymmPosSemidefTensor C)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {S : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} (hS : Convex ℝ S)
    (hDiff : ∀ u ∈ S, ∀ x ∈ Ω, ∀ i j s, DifferentiableAt ℝ (fun t : ℝ ↦ u (updateCoord x j t) i) s)
    (hIntMinus : ∀ u ∈ S, ∀ x ∈ Ω, ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
      volume (x j - lMinus j x) (x j))
    (hIntPlus : ∀ u ∈ S, ∀ x ∈ Ω, ∀ i j, IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j (fun y ↦ u y i) (updateCoord x j s))
      volume (x j) (x j + lPlus j x))
    (hEnergyInt : ∀ u ∈ S,
      IntegrableOn (fun x ↦ nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x) Ω volume) :
    ConvexOn ℝ S (fun u ↦ nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω u) := by
  refine ⟨hS, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
  have hpt : ∀ x ∈ Ω,
      nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus (a • u₁ + b • u₂) x ≤
        a * nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u₁ x +
          b * nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u₂ x := fun x hx ↦
    (convexOn_nonlocalEnergyDensity hC hS (fun u hu ↦ hDiff u hu x hx)
      (fun u hu ↦ hIntMinus u hu x hx) (fun u hu ↦ hIntPlus u hu x hx)).2 hu₁ hu₂ ha hb hab
  have hInt_rhs : IntegrableOn
      (fun x ↦ a * nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u₁ x +
        b * nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u₂ x) Ω volume :=
    ((hEnergyInt u₁ hu₁).const_mul a).add ((hEnergyInt u₂ hu₂).const_mul b)
  simp only [smul_eq_mul]
  calc nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω (a • u₁ + b • u₂)
      ≤ ∫ x in Ω, (a * nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u₁ x +
          b * nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u₂ x) :=
        setIntegral_mono_on (hEnergyInt _ (hS hu₁ hu₂ ha hb hab)) hInt_rhs hΩ hpt
    _ = a * nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω u₁ +
          b * nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω u₂ := by
        rw [integral_add ((hEnergyInt u₁ hu₁).const_mul a) ((hEnergyInt u₂ hu₂).const_mul b),
          integral_const_mul, integral_const_mul, nonlocalTotalEnergy_def, nonlocalTotalEnergy_def]

/-- Convexity of `nonlocalTotalEnergy` on any convex set `S` of `C^1` displacement fields whose
stored-energy densities are integrable on a measurable domain `Ω`, under continuous coordinate-line
slices of `K`. -/
theorem convexOn_contDiff_nonlocalTotalEnergy (hC : IsSymmPosSemidefTensor C)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hK : ∀ x ∈ Ω, ∀ j : Fin d, Continuous (fun s : ℝ ↦ K x (updateCoord x j s)))
    {S : Set (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))} (hS : Convex ℝ S)
    (hSmooth : ∀ u ∈ S, ContDiff ℝ 1 u)
    (hEnergyInt : ∀ u ∈ S,
      IntegrableOn (fun x ↦ nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x) Ω volume) :
    ConvexOn ℝ S (fun u ↦ nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω u) := by
  have hcd : ∀ {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      ContDiff ℝ 1 u → ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ u y i) := fun hu i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  exact convexOn_nonlocalTotalEnergy hC hΩ hS
    (fun u hu x _ i j s ↦ (hasDerivAt_comp_updateCoord (((hcd (hSmooth u hu) i).differentiable
      one_ne_zero) (updateCoord x j s)).hasFDerivAt).differentiableAt)
    (fun u hu x hx i j ↦ ((hK x hx j).mul ((continuous_coordDeriv_of_contDiff j
      (hcd (hSmooth u hu) i)).comp (continuous_updateCoord x j))).intervalIntegrable _ _)
    (fun u hu x hx i j ↦ ((hK x hx j).mul ((continuous_coordDeriv_of_contDiff j
      (hcd (hSmooth u hu) i)).comp (continuous_updateCoord x j))).intervalIntegrable _ _)
    hEnergyInt

end EnergyProperties

section LocalityRecovery

variable {d : ℕ} (C : FourthOrderTensor (Fin d))
  {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {E₀ : Matrix (Fin d) (Fin d) ℝ}

/-- Strong locality recovery for stress: wherever `nonlocalStrain` equals `E₀` on `Ω`,
`nonlocalStress` equals `applyMatrix C E₀`. -/
theorem nonlocalStress_eq_of_uniform_nonlocalStrain
    (hUnif : ∀ x ∈ Ω, nonlocalStrain K lMinus lPlus cMinus cPlus u x = E₀)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    nonlocalStress C K lMinus lPlus cMinus cPlus u x = applyMatrix C E₀ := by
  rw [nonlocalStress_def, hUnif x hx]

/-- Strong locality recovery for stored energy: wherever `nonlocalStrain` equals `E₀` on `Ω`,
`nonlocalEnergyDensity` equals `hookeStoredEnergy C E₀`. -/
theorem nonlocalEnergyDensity_eq_of_uniform_nonlocalStrain
    (hUnif : ∀ x ∈ Ω, nonlocalStrain K lMinus lPlus cMinus cPlus u x = E₀)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x = hookeStoredEnergy C E₀ := by
  rw [nonlocalEnergyDensity_def, hUnif x hx]

/-- Combined strong locality recovery theorem: if `nonlocalStrain` equals `E₀` throughout `Ω`
(`MeasurableSet Ω`), then on `Ω` both `nonlocalStress` and `nonlocalEnergyDensity` coincide with
`applyMatrix C E₀` and `hookeStoredEnergy C E₀`, and `nonlocalTotalEnergy` equals
`volume.real Ω * hookeStoredEnergy C E₀`, independent of all kernel and horizon parameters. -/
theorem locality_recovery_of_uniform_nonlocalStrain (hΩ : MeasurableSet Ω)
    (hUnif : ∀ x ∈ Ω, nonlocalStrain K lMinus lPlus cMinus cPlus u x = E₀) :
    (∀ x ∈ Ω, nonlocalStress C K lMinus lPlus cMinus cPlus u x = applyMatrix C E₀) ∧
      (∀ x ∈ Ω, nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u x =
        hookeStoredEnergy C E₀) ∧
      nonlocalTotalEnergy C K lMinus lPlus cMinus cPlus Ω u =
        volume.real Ω * hookeStoredEnergy C E₀ := by
  refine ⟨fun x hx ↦ nonlocalStress_eq_of_uniform_nonlocalStrain C hUnif hx,
    fun x hx ↦ nonlocalEnergyDensity_eq_of_uniform_nonlocalStrain C hUnif hx, ?_⟩
  rw [nonlocalTotalEnergy_def, setIntegral_congr_fun hΩ fun x hx ↦
    nonlocalEnergyDensity_eq_of_uniform_nonlocalStrain C hUnif hx,
    setIntegral_const, smul_eq_mul]

end LocalityRecovery

end PositivityConvexityAndLocality


end Papers.arxiv_2104_05818
