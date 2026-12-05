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

public import PaperLib.Analysis.Elasticity.Orthotropic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Displacement-Driven Nonlocal Kinematics and Classical Integral Comparison

Coordinate-line calculus on `EuclideanSpace ℝ (Fin d)`, classical strain-driven and stress-driven
nonlocal integral elasticity with explicit non-positivity and non-convexity counterexamples, and the
basic displacement-driven nonlocal partial derivative `nonlocalPartDeriv`. Nonlocal gradients,
strain/stress tensors, stored energy, `1 / 8` vs. `1 / 2` energy expansion, positivity, convexity,
and locality recovery are developed in `Papers.arxiv_2104_05818.EnergyAndLocality`.

## Main declarations

- Coordinate-line calculus: `updateCoord`, `coordDeriv`, `hasDerivAt_comp_updateCoord`,
  `coordDeriv_of_hasDerivAt`, `coordDeriv_eq_fderiv`, `coordDeriv_smul`, `coordDeriv_add`,
  `coordDeriv_sub`, `coordDeriv_updateCoord`, `coordDeriv_coord_same`, `coordDeriv_coord_ne`.
- Classical strain-driven and stress-driven nonlocal integral models: `strainDrivenStress`,
  `strainDrivenEnergyDensity`, `strainDrivenTotalEnergy`, `isSymm_strainDrivenStress`,
  `stressDrivenStrain`, `stressDrivenEnergyDensity`, `stressDrivenTotalEnergy`,
  `isSymm_stressDrivenStrain`, `exists_smooth_strain_strainDrivenEnergyDensity_neg`,
  `exists_asymmetric_kernel_strainDrivenTotalEnergy_neg_and_not_convexOn`.
- Displacement-driven nonlocal partial derivative: `nonlocalPartDeriv`,
  `nonlocalPartDeriv_eq_single_integral`, `nonlocalPartDeriv_smul`, `nonlocalPartDeriv_add`,
  `nonlocalPartDeriv_sub`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: reformulation}`:
  - `\label{eq: classical_constitutive_expression}` (`strainDrivenStress`, `stressDrivenStrain`).
  - `\label{eq: classical_PE}` and `Main.tex:131–142` (`strainDrivenEnergyDensity`,
    `strainDrivenTotalEnergy`, `stressDrivenEnergyDensity`, `stressDrivenTotalEnergy`,
    `exists_smooth_strain_strainDrivenEnergyDensity_neg`,
    `exists_asymmetric_kernel_strainDrivenTotalEnergy_neg_and_not_convexOn`).
  - `\label{eq: operator_definition}` and `\label{eq: operator_definition_2}`
    (`nonlocalPartDeriv`, `nonlocalPartDeriv_eq_single_integral`).

## Formalization Notes

- In `\label{eq: classical_PE}` (`Main.tex:135`), the outer strain factor in the strain-driven
  integrand is typeset as `\varepsilon_{kl}(\bm{x})` rather than `\varepsilon_{ij}(\bm{x})`;
  `strainDrivenEnergyDensity` contracts `\sigma_{ij}(\bm{x})` with `\varepsilon_{ij}(\bm{x})`,
  matching `\label{eq: classical_constitutive_expression}`.
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Euclidean Coordinate-Line Calculus -/

section CoordCalculus

variable {d : ℕ}

/-- Replaces the `j`-th coordinate of `x : EuclideanSpace ℝ (Fin d)` by `s`. -/
noncomputable def updateCoord (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update x.ofLp j s)
theorem updateCoord_def (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    updateCoord x j s = WithLp.toLp 2 (Function.update x.ofLp j s) := by rfl
@[simp, grind =] theorem updateCoord_apply_same (x : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (s : ℝ) : updateCoord x j s j = s := by simp [updateCoord_def]
@[simp, grind =] theorem updateCoord_apply_ne (x : EuclideanSpace ℝ (Fin d)) {j i : Fin d} (s : ℝ)
    (hij : i ≠ j) : updateCoord x j s i = x i := by simp [updateCoord_def, hij]
@[simp, grind =] theorem updateCoord_self (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    updateCoord x j (x j) = x := by ext i; by_cases hij : i = j <;> simp [hij]
@[simp, grind =] theorem updateCoord_updateCoord (x : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (s t : ℝ) : updateCoord (updateCoord x j s) j t = updateCoord x j t := by
  ext i; by_cases hij : i = j <;> simp [hij]

/-- Algebraic decomposition of `updateCoord x j s` along `EuclideanSpace.single j 1`. -/
theorem updateCoord_eq_add_single (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    updateCoord x j s = x + (s - x j) • EuclideanSpace.single j (1 : ℝ) := by
  ext i; by_cases hij : i = j; · subst hij; simp
  · simp [hij]

/-- Euclidean norm of `x - updateCoord x j s` equals `|x j - s|`. -/
@[simp, grind =] theorem norm_sub_updateCoord (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    ‖x - updateCoord x j s‖ = |x j - s| := by
  have hsub : x - updateCoord x j s = (x j - s) • EuclideanSpace.single j (1 : ℝ) := by
    ext i; by_cases hij : i = j; · subst hij; simp
    · simp [hij]
  rw [hsub, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

/-- Euclidean norm of `updateCoord x j s - x` equals `|s - x j|`. -/
@[simp, grind =] theorem norm_updateCoord_sub (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    ‖updateCoord x j s - x‖ = |s - x j| := by
  rw [← norm_neg, neg_sub, norm_sub_updateCoord, abs_sub_comm]

/-- The coordinate-line curve `t ↦ updateCoord x j t` has derivative `EuclideanSpace.single j 1`. -/
theorem hasDerivAt_updateCoord (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ updateCoord x j t) (EuclideanSpace.single j (1 : ℝ)) s := by
  rw [show (fun t : ℝ ↦ updateCoord x j t) =
      fun t : ℝ ↦ x + (t - x j) • EuclideanSpace.single j (1 : ℝ) from
    funext fun t ↦ updateCoord_eq_add_single x j t]
  exact ((((hasDerivAt_id' s).sub_const (x j)).smul_const
    (EuclideanSpace.single j (1 : ℝ))).const_add x).congr_deriv (by simp)

/-- Continuity of the coordinate-line embedding `s ↦ updateCoord x j s`. -/
theorem continuous_updateCoord (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Continuous (fun s : ℝ ↦ updateCoord x j s) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_updateCoord x j s).continuousAt

/-- Chain rule along a coordinate line: if `φ` has Fréchet derivative `φ'` at `updateCoord x j s`,
then `t ↦ φ (updateCoord x j t)` has scalar derivative `φ' (EuclideanSpace.single j 1)` at `s`. -/
theorem hasDerivAt_comp_updateCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : EuclideanSpace ℝ (Fin d) → E} {φ' : EuclideanSpace ℝ (Fin d) →L[ℝ] E}
    {x : EuclideanSpace ℝ (Fin d)} {j : Fin d} {s : ℝ}
    (hφ : HasFDerivAt φ φ' (updateCoord x j s)) :
    HasDerivAt (fun t : ℝ ↦ φ (updateCoord x j t)) (φ' (EuclideanSpace.single j (1 : ℝ))) s :=
  hφ.comp_hasDerivAt s (hasDerivAt_updateCoord x j s)

/-- First-order partial derivative `D^1_{x_j} φ(x)` along the `j`-th Euclidean coordinate line. -/
noncomputable def coordDeriv (j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := deriv (fun s : ℝ ↦ φ (updateCoord x j s)) (x j)
theorem coordDeriv_def (j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv j φ x = deriv (fun s : ℝ ↦ φ (updateCoord x j s)) (x j) := by rfl
@[simp] theorem coordDeriv_const (j : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv j (fun _ ↦ c) x = 0 := by simp [coordDeriv_def]
@[simp, grind =] theorem coordDeriv_zero (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv j 0 x = 0 := by simp [coordDeriv_def]
/-- Evaluates `coordDeriv j φ x` from a `HasDerivAt` certificate along coordinate `j`. -/
theorem coordDeriv_of_hasDerivAt {j : Fin d} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ φ (updateCoord x j s)) v (x j)) : coordDeriv j φ x = v := h.deriv
/-- When `φ` is Fréchet differentiable at `x`, `coordDeriv j φ x` agrees with
`fderiv ℝ φ x (EuclideanSpace.single j 1)`. -/
theorem coordDeriv_eq_fderiv (j : Fin d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) :
    coordDeriv j φ x = fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) := by
  have hx : HasFDerivAt φ (fderiv ℝ φ x) (updateCoord x j (x j)) := by
    simpa only [updateCoord_self] using hφ.hasFDerivAt
  exact coordDeriv_of_hasDerivAt (hasDerivAt_comp_updateCoord hx)
/-- Scalar homogeneity of `coordDeriv` under `c • φ`. -/
theorem coordDeriv_smul (j : Fin d) (c : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : coordDeriv j (c • φ) x = c * coordDeriv j φ x :=
  deriv_const_mul_field c
/-- Additivity of `coordDeriv` for coordinate-line differentiable scalar fields. -/
theorem coordDeriv_add (j : Fin d) {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ (fun s : ℝ ↦ φ (updateCoord x j s)) (x j))
    (hψ : DifferentiableAt ℝ (fun s : ℝ ↦ ψ (updateCoord x j s)) (x j)) :
    coordDeriv j (φ + ψ) x = coordDeriv j φ x + coordDeriv j ψ x := deriv_add hφ hψ
/-- Subtraction rule for `coordDeriv` for coordinate-line differentiable scalar fields. -/
theorem coordDeriv_sub (j : Fin d) {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ (fun s : ℝ ↦ φ (updateCoord x j s)) (x j))
    (hψ : DifferentiableAt ℝ (fun s : ℝ ↦ ψ (updateCoord x j s)) (x j)) :
    coordDeriv j (φ - ψ) x = coordDeriv j φ x - coordDeriv j ψ x := deriv_sub hφ hψ
/-- The `j`-th coordinate partial derivative of `y ↦ y j` is `1`. -/
@[simp, grind =] theorem coordDeriv_coord_same (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv j (fun y ↦ y j) x = 1 := by simp [coordDeriv_def]
/-- The `j`-th coordinate partial derivative of `y ↦ y i` vanishes for `i ≠ j`. -/
@[simp] theorem coordDeriv_coord_ne {i j : Fin d} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv j (fun y ↦ y i) x = 0 := by simp [coordDeriv_def, hij]
/-- Evaluating `coordDeriv j φ` at `updateCoord x j s` reduces to the 1D derivative at `s`. -/
theorem coordDeriv_updateCoord (j : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    coordDeriv j φ (updateCoord x j s) = deriv (fun t : ℝ ↦ φ (updateCoord x j t)) s := by
  simp [coordDeriv_def]

private lemma continuous_coordDeriv_of_contDiff (j : Fin d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : Continuous (coordDeriv j φ) := by
  rw [show coordDeriv j φ = fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j (1 : ℝ)) from
    funext fun x ↦ coordDeriv_eq_fderiv j ((hφ.differentiable one_ne_zero) x)]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

end CoordCalculus

/-! ### Classical Strain-Driven and Stress-Driven Integral Elasticity -/

section ClassicalIntegralElasticity

section StrainDrivenDefs

variable {d : ℕ} (C : FourthOrderTensor (Fin d))
  (Kε : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (Ω Ωbar : Set (EuclideanSpace ℝ (Fin d)))
  (ε : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))

/-- Classical strain-driven nonlocal Cauchy stress tensor
`σ_{ij}(x) = ∫_{x' ∈ Ωbar} Kε(x, x') (C : ε(x'))_{ij} dx'`. -/
noncomputable def strainDrivenStress : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ x' in Ωbar, Kε x x' * applyMatrix C (ε x') i j
theorem strainDrivenStress_def : strainDrivenStress C Kε Ωbar ε x =
    Matrix.of fun i j ↦ ∫ x' in Ωbar, Kε x x' * applyMatrix C (ε x') i j := by rfl
@[simp, grind =] theorem strainDrivenStress_apply (i j : Fin d) :
    strainDrivenStress C Kε Ωbar ε x i j =
      ∫ x' in Ωbar, Kε x x' * applyMatrix C (ε x') i j := by rfl
@[simp, grind =] theorem strainDrivenStress_zero : strainDrivenStress C Kε Ωbar 0 x = 0 := by
  ext i j; simp
theorem strainDrivenStress_apply_eq_sum (i j : Fin d) :
    strainDrivenStress C Kε Ωbar ε x i j =
      ∫ x' in Ωbar, ∑ k : Fin d, ∑ l : Fin d, C i j k l * Kε x x' * ε x' k l := by
  rw [strainDrivenStress_apply]
  refine congrArg (fun g : EuclideanSpace ℝ (Fin d) → ℝ ↦ ∫ x' in Ωbar, g x') (funext fun x' ↦ ?_)
  simp only [applyMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem strainDrivenStress_neg :
    strainDrivenStress C Kε Ωbar (-ε) x = -strainDrivenStress C Kε Ωbar ε x := by
  ext i j
  have hneg : ∀ x', applyMatrix C (-ε x') = -applyMatrix C (ε x') := fun x' ↦ by
    simpa only [neg_one_smul] using applyMatrix_smul_right C (-1 : ℝ) (ε x')
  simp only [strainDrivenStress_apply, Pi.neg_apply, hneg, Matrix.neg_apply, mul_neg, integral_neg]

/-- Classical strain-driven strain energy density `(1 / 2) * ⟪strainDrivenStress ..., ε x⟫_ℝ`. -/
noncomputable def strainDrivenEnergyDensity : ℝ :=
  (1 / 2 : ℝ) * ⟪strainDrivenStress C Kε Ωbar ε x, ε x⟫_ℝ
theorem strainDrivenEnergyDensity_def : strainDrivenEnergyDensity C Kε Ωbar ε x =
    (1 / 2 : ℝ) * ⟪strainDrivenStress C Kε Ωbar ε x, ε x⟫_ℝ := by rfl
@[simp, grind =] theorem strainDrivenEnergyDensity_zero :
    strainDrivenEnergyDensity C Kε Ωbar 0 x = 0 := by simp [strainDrivenEnergyDensity_def]
theorem strainDrivenEnergyDensity_neg :
    strainDrivenEnergyDensity C Kε Ωbar (-ε) x = strainDrivenEnergyDensity C Kε Ωbar ε x := by
  rw [strainDrivenEnergyDensity_def, strainDrivenEnergyDensity_def, strainDrivenStress_neg,
    Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg]

/-- Classical strain-driven total integrated strain energy over `Ω`. -/
noncomputable def strainDrivenTotalEnergy : ℝ :=
  ∫ y in Ω, strainDrivenEnergyDensity C Kε Ωbar ε y
theorem strainDrivenTotalEnergy_def : strainDrivenTotalEnergy C Kε Ω Ωbar ε =
    ∫ y in Ω, strainDrivenEnergyDensity C Kε Ωbar ε y := by rfl
@[simp, grind =] theorem strainDrivenTotalEnergy_zero :
    strainDrivenTotalEnergy C Kε Ω Ωbar 0 = 0 := by simp [strainDrivenTotalEnergy_def]
theorem strainDrivenTotalEnergy_neg :
    strainDrivenTotalEnergy C Kε Ω Ωbar (-ε) = strainDrivenTotalEnergy C Kε Ω Ωbar ε := by
  simp only [strainDrivenTotalEnergy_def, strainDrivenEnergyDensity_neg]

end StrainDrivenDefs

/-- Minor symmetry of `C` guarantees symmetry of `strainDrivenStress` for every kernel `Kε`. -/
theorem isSymm_strainDrivenStress {d : ℕ} {C : FourthOrderTensor (Fin d)} (hC : HasMinorSymm C)
    (Kε : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ωbar : Set (EuclideanSpace ℝ (Fin d)))
    (ε : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (strainDrivenStress C Kε Ωbar ε x).IsSymm := by
  ext i j; simp only [transpose_apply, strainDrivenStress_apply]
  refine congrArg (fun g : EuclideanSpace ℝ (Fin d) → ℝ ↦ ∫ x' in Ωbar, g x') (funext fun x' ↦ ?_)
  rw [(isSymm_applyMatrix_of_hasMinorSymm hC (ε x')).apply j i]

section StressDrivenDefs

variable {d : ℕ} (S : FourthOrderTensor (Fin d))
  (Kσ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (Ω Ωbar : Set (EuclideanSpace ℝ (Fin d)))
  (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))

/-- Classical stress-driven nonlocal strain tensor
`ε_{ij}(x) = ∫_{x' ∈ Ωbar} Kσ(x, x') (S : σ(x'))_{ij} dx'`. -/
noncomputable def stressDrivenStrain : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ x' in Ωbar, Kσ x x' * applyMatrix S (σ x') i j
theorem stressDrivenStrain_def : stressDrivenStrain S Kσ Ωbar σ x =
    Matrix.of fun i j ↦ ∫ x' in Ωbar, Kσ x x' * applyMatrix S (σ x') i j := by rfl
@[simp, grind =] theorem stressDrivenStrain_apply (i j : Fin d) :
    stressDrivenStrain S Kσ Ωbar σ x i j =
      ∫ x' in Ωbar, Kσ x x' * applyMatrix S (σ x') i j := by rfl
@[simp, grind =] theorem stressDrivenStrain_zero : stressDrivenStrain S Kσ Ωbar 0 x = 0 := by
  ext i j; simp

/-- Classical stress-driven strain energy density `(1 / 2) * ⟪σ x, stressDrivenStrain ...⟫_ℝ`. -/
noncomputable def stressDrivenEnergyDensity : ℝ :=
  (1 / 2 : ℝ) * ⟪σ x, stressDrivenStrain S Kσ Ωbar σ x⟫_ℝ
theorem stressDrivenEnergyDensity_def : stressDrivenEnergyDensity S Kσ Ωbar σ x =
    (1 / 2 : ℝ) * ⟪σ x, stressDrivenStrain S Kσ Ωbar σ x⟫_ℝ := by rfl
@[simp, grind =] theorem stressDrivenEnergyDensity_zero :
    stressDrivenEnergyDensity S Kσ Ωbar 0 x = 0 := by simp [stressDrivenEnergyDensity_def]

/-- Classical stress-driven total integrated strain energy over `Ω`. -/
noncomputable def stressDrivenTotalEnergy : ℝ :=
  ∫ y in Ω, stressDrivenEnergyDensity S Kσ Ωbar σ y
theorem stressDrivenTotalEnergy_def : stressDrivenTotalEnergy S Kσ Ω Ωbar σ =
    ∫ y in Ω, stressDrivenEnergyDensity S Kσ Ωbar σ y := by rfl
@[simp, grind =] theorem stressDrivenTotalEnergy_zero :
    stressDrivenTotalEnergy S Kσ Ω Ωbar 0 = 0 := by simp [stressDrivenTotalEnergy_def]

end StressDrivenDefs

/-- Minor symmetry of `S` guarantees symmetry of `stressDrivenStrain` for every kernel `Kσ`. -/
theorem isSymm_stressDrivenStrain {d : ℕ} {S : FourthOrderTensor (Fin d)} (hS : HasMinorSymm S)
    (Kσ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ωbar : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (stressDrivenStrain S Kσ Ωbar σ x).IsSymm :=
  isSymm_strainDrivenStress hS Kσ Ωbar σ x

private lemma applyMatrix_fin1 (C : FourthOrderTensor (Fin 1)) (A : Matrix (Fin 1) (Fin 1) ℝ) :
    applyMatrix C A 0 0 = C 0 0 0 0 * A 0 0 := by simp [applyMatrix_apply]
private lemma frobenius_inner_fin1 (A B : Matrix (Fin 1) (Fin 1) ℝ) :
    ⟪A, B⟫_ℝ = A 0 0 * B 0 0 := by simp; ring

private lemma setIntegral_fin1_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}, f x) =
      ∫ t in a..b, f (WithLp.toLp 2 fun _ : Fin 1 ↦ t) := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 1))
  have hpre : e ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} = Set.Icc a b := by
    ext t; simp [e]
  have he : ∀ t : ℝ, e t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := fun t ↦ by
    ext i; fin_cases i; simp [e]
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding f, hpre,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  simp only [he]

/-- Pointwise failure of positive-definiteness in classical strain-driven elasticity: even for the
strictly positive symmetric exponential kernel `Kε(x, x') = exp(-‖x - x'‖)` on `Ω = {x | x 0 ∈
[0, 1]}` and any stiffness `C 0 0 0 0 > 0`, there exist a smooth symmetric strain field `ε` and a
point `x ∈ Ω` with `strainDrivenEnergyDensity C Kε Ω ε x < 0`. -/
theorem exists_smooth_strain_strainDrivenEnergyDensity_neg
    (C : FourthOrderTensor (Fin 1)) (hC : 0 < C 0 0 0 0) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let Kε : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x x' ↦ Real.exp (-‖x - x'‖)
    (∀ x x', Kε x x' = Kε x' x) ∧ (∀ x x', 0 < Kε x x') ∧
      ∃ (ε : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
        (x : EuclideanSpace ℝ (Fin 1)),
        ContDiff ℝ ⊤ ε ∧ (∀ y, (ε y).IsSymm) ∧ x ∈ Ω ∧
          strainDrivenEnergyDensity C Kε Ω ε x < 0 := by
  intro Ω Kε
  refine ⟨fun x x' ↦ by dsimp only [Kε]; rw [norm_sub_rev], fun _ _ ↦ Real.exp_pos _, ?_⟩
  let ε : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun y ↦ (1 - 4 * y 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hsmooth : ContDiff ℝ ⊤ ε :=
    (contDiff_const.sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)).smul contDiff_const
  refine ⟨ε, 0, hsmooth, fun _ ↦ isSymm_one.smul _, by simp [Ω], ?_⟩
  have hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, Kε 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ t) *
      applyMatrix C (ε (WithLp.toLp 2 fun _ : Fin 1 ↦ t)) 0 0 =
        C 0 0 0 0 * ((1 - 4 * t) * Real.exp (-t)) := fun t ht ↦ by
    have hn : ‖(0 : EuclideanSpace ℝ (Fin 1)) - WithLp.toLp 2 (fun _ : Fin 1 ↦ t)‖ = t := by
      rw [show WithLp.toLp 2 (fun _ : Fin 1 ↦ t) = updateCoord 0 0 t by ext i; fin_cases i; simp,
        norm_sub_updateCoord]; simp [abs_of_nonneg ht.1]
    rw [applyMatrix_fin1]; simp only [Kε, ε, hn, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]; ring
  have hint : (∫ t in (0 : ℝ)..1, (1 - 4 * t) * Real.exp (-t)) = 7 * Real.exp (-1) - 3 := by
    let F : ℝ → ℝ := fun t ↦ (4 * t + 3) * Real.exp (-t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - 4 * t) * Real.exp (-t)) t :=
      fun t _ ↦ ((((hasDerivAt_id' t).const_mul (4 : ℝ)).add_const 3).mul
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg)).congr_deriv
          (by dsimp only [Function.comp_apply]; ring)
    have hcont : Continuous (fun t : ℝ ↦ (1 - 4 * t) * Real.exp (-t)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp continuous_neg)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp only [F, neg_zero, Real.exp_zero]; ring
  have hstress : strainDrivenStress C Kε Ω ε 0 0 0 = C 0 0 0 0 * (7 * Real.exp (-1) - 3) := by
    rw [strainDrivenStress_apply,
      setIntegral_fin1_Icc_eq_intervalIntegral (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_congr fun t ht ↦
        hnorm t (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht),
      intervalIntegral.integral_const_mul, hint]
  have hexp1 : (64 / 27 : ℝ) ≤ Real.exp 1 := by
    have hpow : (4 / 3 : ℝ) ^ 3 ≤ Real.exp (1 / 3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 3 : ℝ)]) 3
    have hexp3 : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at hpow; linarith
  have h7neg : 7 * Real.exp (-1) - 3 < 0 := by
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hlt : (7 : ℝ) < 3 * Real.exp 1 := by linarith
    have hdiv : 7 * (Real.exp 1)⁻¹ < 3 := by
      calc 7 * (Real.exp 1)⁻¹ < (3 * Real.exp 1) * (Real.exp 1)⁻¹ := by gcongr
        _ = 3 := by field_simp [hexp_pos.ne']
    linarith
  rw [strainDrivenEnergyDensity_def, frobenius_inner_fin1, hstress, show ε 0 0 0 = 1 by simp [ε]]
  nlinarith

private lemma intervalIntegral_quartic_zero_one (a4 a3 a2 a1 a0 : ℝ) :
    (∫ t in (0 : ℝ)..1, a4 * t ^ 4 + a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0) =
      a4 / 5 + a3 / 4 + a2 / 3 + a1 / 2 + a0 := by
  let F : ℝ → ℝ := fun t ↦
    a4 / 5 * t ^ 5 + a3 / 4 * t ^ 4 + a2 / 3 * t ^ 3 + a1 / 2 * t ^ 2 + a0 * t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (a4 * t ^ 4 + a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0) t := fun t _ ↦
    ((((((hasDerivAt_pow 5 t).const_mul (a4 / 5)).add
      ((hasDerivAt_pow 4 t).const_mul (a3 / 4))).add
      ((hasDerivAt_pow 3 t).const_mul (a2 / 3))).add
      ((hasDerivAt_pow 2 t).const_mul (a1 / 2))).add
      ((hasDerivAt_id' t).const_mul a0)).congr_deriv (by push_cast; ring)
  have hcont : Continuous (fun t : ℝ ↦ a4 * t ^ 4 + a3 * t ^ 3 + a2 * t ^ 2 + a1 * t + a0) :=
    ((((continuous_const.mul (continuous_id.pow 4)).add
      (continuous_const.mul (continuous_id.pow 3))).add
      (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul continuous_id)).add continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  dsimp only [F]; ring

/-- Integrated failure of positive-definiteness and convexity under asymmetric kernels in classical
strain-driven elasticity: on `Ω = {x | x 0 ∈ [0, 1]}` with `C 0 0 0 0 > 0`, there exist a smooth
asymmetric kernel `Kε ≥ 1` on `Ω × Ω` and a smooth symmetric strain field `ε` such that
`strainDrivenTotalEnergy C Kε Ω Ω ε = -C 0 0 0 0 / 30 < 0` and `strainDrivenTotalEnergy C Kε Ω Ω`
is not convex on smooth symmetric strain fields. -/
theorem exists_asymmetric_kernel_strainDrivenTotalEnergy_neg_and_not_convexOn
    (C : FourthOrderTensor (Fin 1)) (hC : 0 < C 0 0 0 0) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    ∃ (Kε : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ε : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
      ContDiff ℝ ⊤ (Function.uncurry Kε) ∧ (∀ x ∈ Ω, ∀ y ∈ Ω, 1 ≤ Kε x y) ∧
      (∃ x ∈ Ω, ∃ y ∈ Ω, Kε x y ≠ Kε y x) ∧ ContDiff ℝ ⊤ ε ∧ (∀ x, (ε x).IsSymm) ∧
      strainDrivenTotalEnergy C Kε Ω Ω ε = -C 0 0 0 0 / 30 ∧
      strainDrivenTotalEnergy C Kε Ω Ω ε < 0 ∧
      ¬ ConvexOn ℝ {ε' | ContDiff ℝ ⊤ ε' ∧ ∀ x, (ε' x).IsSymm}
          (strainDrivenTotalEnergy C Kε Ω Ω) := by
  intro Ω
  let p1 : ℝ → ℝ := fun t ↦ 2 * t - 1
  let p2 : ℝ → ℝ := fun t ↦ 6 * t ^ 2 - 6 * t + 1
  let Kε : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x y ↦ 2 + p1 (x 0) * p2 (y 0)
  let ε : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun x ↦ (p1 (x 0) - p2 (x 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hproj : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ p1 (x 0)) :=
    (contDiff_const.mul hproj).sub contDiff_const
  have hp2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ p2 (x 0)) :=
    ((contDiff_const.mul (hproj.pow 2)).sub (contDiff_const.mul hproj)).add contDiff_const
  have hKsmooth : ContDiff ℝ ⊤ (Function.uncurry Kε) :=
    contDiff_const.add ((hp1.comp contDiff_fst).mul (hp2.comp contDiff_snd))
  have hεsmooth : ContDiff ℝ ⊤ ε := (hp1.sub hp2).smul contDiff_const
  have hKge1 : ∀ x ∈ Ω, ∀ y ∈ Ω, 1 ≤ Kε x y := fun x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ ↦ by
    have hp1_abs : -1 ≤ p1 (x 0) ∧ p1 (x 0) ≤ 1 := by refine ⟨?_, ?_⟩ <;> dsimp [p1] <;> linarith
    have hp2_lo : -1 ≤ p2 (y 0) := by
      have hsq : 0 ≤ 6 * (y 0 - 1 / 2) ^ 2 := by positivity
      dsimp [p2]; linarith
    have hp2_hi : p2 (y 0) ≤ 1 := by
      have hprod : 0 ≤ 6 * y 0 * (1 - y 0) := mul_nonneg (by linarith) (by linarith)
      dsimp [p2]; nlinarith
    have hmul : -1 ≤ p1 (x 0) * p2 (y 0) := by
      by_cases hs : 0 ≤ p1 (x 0) <;> nlinarith [hp1_abs.1, hp1_abs.2, hp2_lo, hp2_hi]
    dsimp [Kε]; linarith
  have hasym : ∃ x ∈ Ω, ∃ y ∈ Ω, Kε x y ≠ Kε y x :=
    ⟨0, by simp [Ω], WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)),
      by change (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1; norm_num,
      by change (2 + p1 0 * p2 (1 / 2)) ≠ (2 + p1 (1 / 2) * p2 0); dsimp [p1, p2]; norm_num⟩
  have hstress : ∀ x : EuclideanSpace ℝ (Fin 1),
      strainDrivenStress C Kε Ω ε x 0 0 = -(C 0 0 0 0 / 5) * p1 (x 0) := fun x ↦ by
    rw [strainDrivenStress_apply,
      setIntegral_fin1_Icc_eq_intervalIntegral (by norm_num : (0 : ℝ) ≤ 1)]
    have heq : (fun t : ℝ ↦ Kε x (WithLp.toLp 2 fun _ : Fin 1 ↦ t) *
          applyMatrix C (ε (WithLp.toLp 2 fun _ : Fin 1 ↦ t)) 0 0) =
        fun t : ℝ ↦ (-36 * C 0 0 0 0 * p1 (x 0)) * t ^ 4 + (84 * C 0 0 0 0 * p1 (x 0)) * t ^ 3 +
          (-66 * C 0 0 0 0 * p1 (x 0) - 12 * C 0 0 0 0) * t ^ 2 +
          (20 * C 0 0 0 0 * p1 (x 0) + 16 * C 0 0 0 0) * t +
          (-2 * C 0 0 0 0 * p1 (x 0) - 4 * C 0 0 0 0) := funext fun t ↦ by
      rw [applyMatrix_fin1]
      simp only [Kε, ε, p2, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [show p1 t = 2 * t - 1 from rfl]; ring
    rw [heq, intervalIntegral_quartic_zero_one]; ring
  have htot : strainDrivenTotalEnergy C Kε Ω Ω ε = -C 0 0 0 0 / 30 := by
    rw [strainDrivenTotalEnergy_def,
      setIntegral_fin1_Icc_eq_intervalIntegral (by norm_num : (0 : ℝ) ≤ 1)]
    have heq : (fun s : ℝ ↦ strainDrivenEnergyDensity C Kε Ω ε (WithLp.toLp 2 fun _ : Fin 1 ↦ s)) =
        fun s : ℝ ↦ (0 : ℝ) * s ^ 4 + (6 * C 0 0 0 0 / 5) * s ^ 3 +
          (-11 * C 0 0 0 0 / 5) * s ^ 2 + (6 * C 0 0 0 0 / 5) * s + (-C 0 0 0 0 / 5) :=
      funext fun s ↦ by
        rw [strainDrivenEnergyDensity_def, frobenius_inner_fin1, hstress]
        simp only [ε, p1, p2, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
    rw [heq, intervalIntegral_quartic_zero_one]; ring
  have hneg : strainDrivenTotalEnergy C Kε Ω Ω ε < 0 := by rw [htot]; linarith
  have hnotconv : ¬ ConvexOn ℝ {ε' | ContDiff ℝ ⊤ ε' ∧ ∀ x, (ε' x).IsSymm}
      (strainDrivenTotalEnergy C Kε Ω Ω) := fun hconv ↦ by
    have hmid : strainDrivenTotalEnergy C Kε Ω Ω ((1 / 2 : ℝ) • ε + (1 / 2 : ℝ) • (-ε)) ≤
        (1 / 2 : ℝ) * strainDrivenTotalEnergy C Kε Ω Ω ε +
          (1 / 2 : ℝ) * strainDrivenTotalEnergy C Kε Ω Ω (-ε) :=
      hconv.2 ⟨hεsmooth, fun _ ↦ isSymm_one.smul _⟩ ⟨hεsmooth.neg, fun _ ↦ (isSymm_one.smul _).neg⟩
        (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • ε + (1 / 2 : ℝ) • (-ε) = 0 by ext x i j; simp,
      strainDrivenTotalEnergy_zero, strainDrivenTotalEnergy_neg, htot] at hmid; linarith
  exact ⟨Kε, ε, hKsmooth, hKge1, hasym, hεsmooth, fun _ ↦ isSymm_one.smul _, htot, hneg, hnotconv⟩

end ClassicalIntegralElasticity

/-! ### Displacement-Driven Nonlocal Operators, Strain, Stress, Kernels, and Stored Energy -/

section DisplacementDrivenKinematics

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

section PartDeriv

variable {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (lMinus lPlus cMinus cPlus : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)

/-- Two-sided nonlocal partial derivative operator `\overline{D}_{x_j} φ(x)` with horizons
`lMinus x`, `lPlus x` and scalar multipliers `cMinus x`, `cPlus x`. -/
noncomputable def nonlocalPartDeriv (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cMinus x * (∫ s in (x j - lMinus x)..(x j),
      K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) +
    cPlus x * (∫ s in (x j)..(x j + lPlus x),
      K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s))
theorem nonlocalPartDeriv_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalPartDeriv K lMinus lPlus cMinus cPlus j φ x =
      cMinus x * (∫ s in (x j - lMinus x)..(x j),
          K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) +
        cPlus x * (∫ s in (x j)..(x j + lPlus x),
          K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) := by rfl
@[simp] theorem nonlocalPartDeriv_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalPartDeriv K lMinus lPlus cMinus cPlus j (fun _ ↦ c) x = 0 := by
  simp [nonlocalPartDeriv_def]
@[simp, grind =] theorem nonlocalPartDeriv_zero (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalPartDeriv K lMinus lPlus cMinus cPlus j 0 x = 0 := by simp [nonlocalPartDeriv_def]

/-- When `cMinus x = cPlus x`, `nonlocalPartDeriv` merges into a single interval integral over
`(x j - lMinus x)..(x j + lPlus x)`. -/
theorem nonlocalPartDeriv_eq_single_integral (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hc : cMinus x = cPlus x)
    (hIntMinus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s))
      volume (x j - lMinus x) (x j))
    (hIntPlus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s))
      volume (x j) (x j + lPlus x)) :
    nonlocalPartDeriv K lMinus lPlus cMinus cPlus j φ x =
      cPlus x * ∫ s in (x j - lMinus x)..(x j + lPlus x),
        K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s) := by
  rw [nonlocalPartDeriv_def, hc, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals hIntMinus hIntPlus]

/-- Scalar homogeneity of `nonlocalPartDeriv` under `c • φ`. -/
theorem nonlocalPartDeriv_smul (c : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalPartDeriv K lMinus lPlus cMinus cPlus j (c • φ) x =
      c * nonlocalPartDeriv K lMinus lPlus cMinus cPlus j φ x := by
  have hmul : (fun s ↦ K x (updateCoord x j s) * coordDeriv j (c • φ) (updateCoord x j s)) =
      fun s ↦ c * (K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) :=
    funext fun s ↦ by rw [coordDeriv_smul]; ring
  rw [nonlocalPartDeriv_def, nonlocalPartDeriv_def, hmul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]; ring

/-- Additivity of `nonlocalPartDeriv` for coordinate-line differentiable fields. -/
theorem nonlocalPartDeriv_add {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hDiffφ : ∀ s, DifferentiableAt ℝ (fun t : ℝ ↦ φ (updateCoord x j t)) s)
    (hDiffψ : ∀ s, DifferentiableAt ℝ (fun t : ℝ ↦ ψ (updateCoord x j t)) s)
    (hIntφMinus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s))
      volume (x j - lMinus x) (x j))
    (hIntψMinus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j ψ (updateCoord x j s))
      volume (x j - lMinus x) (x j))
    (hIntφPlus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s))
      volume (x j) (x j + lPlus x))
    (hIntψPlus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j ψ (updateCoord x j s))
      volume (x j) (x j + lPlus x)) :
    nonlocalPartDeriv K lMinus lPlus cMinus cPlus j (φ + ψ) x =
      nonlocalPartDeriv K lMinus lPlus cMinus cPlus j φ x +
        nonlocalPartDeriv K lMinus lPlus cMinus cPlus j ψ x := by
  have hfun : (fun s ↦ K x (updateCoord x j s) * coordDeriv j (φ + ψ) (updateCoord x j s)) =
      fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s) +
        K x (updateCoord x j s) * coordDeriv j ψ (updateCoord x j s) := funext fun s ↦ by
    have hdφ : DifferentiableAt ℝ (fun t ↦ φ (updateCoord (updateCoord x j s) j t))
        (updateCoord x j s j) := by simpa using hDiffφ s
    have hdψ : DifferentiableAt ℝ (fun t ↦ ψ (updateCoord (updateCoord x j s) j t))
        (updateCoord x j s j) := by simpa using hDiffψ s
    rw [coordDeriv_add j hdφ hdψ, mul_add]
  rw [nonlocalPartDeriv_def, nonlocalPartDeriv_def, nonlocalPartDeriv_def, hfun,
    intervalIntegral.integral_add hIntφMinus hIntψMinus,
    intervalIntegral.integral_add hIntφPlus hIntψPlus]; ring

/-- Subtraction rule for `nonlocalPartDeriv`. -/
theorem nonlocalPartDeriv_sub {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hDiffφ : ∀ s, DifferentiableAt ℝ (fun t : ℝ ↦ φ (updateCoord x j t)) s)
    (hDiffψ : ∀ s, DifferentiableAt ℝ (fun t : ℝ ↦ ψ (updateCoord x j t)) s)
    (hIntφMinus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s))
      volume (x j - lMinus x) (x j))
    (hIntψMinus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j ψ (updateCoord x j s))
      volume (x j - lMinus x) (x j))
    (hIntφPlus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s))
      volume (x j) (x j + lPlus x))
    (hIntψPlus : IntervalIntegrable
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j ψ (updateCoord x j s))
      volume (x j) (x j + lPlus x)) :
    nonlocalPartDeriv K lMinus lPlus cMinus cPlus j (φ - ψ) x =
      nonlocalPartDeriv K lMinus lPlus cMinus cPlus j φ x -
        nonlocalPartDeriv K lMinus lPlus cMinus cPlus j ψ x := by
  rw [sub_eq_add_neg, show -ψ = (-1 : ℝ) • ψ from (neg_one_smul ℝ ψ).symm,
    nonlocalPartDeriv_add K lMinus lPlus cMinus cPlus j hDiffφ (fun s ↦ (hDiffψ s).const_mul (-1))
      hIntφMinus (intervalIntegrable_coordDeriv_smul (-1) hIntψMinus) hIntφPlus
      (intervalIntegrable_coordDeriv_smul (-1) hIntψPlus),
    nonlocalPartDeriv_smul, neg_one_mul, sub_eq_add_neg]

end PartDeriv

end DisplacementDrivenKinematics

end Papers.arxiv_2104_05818
