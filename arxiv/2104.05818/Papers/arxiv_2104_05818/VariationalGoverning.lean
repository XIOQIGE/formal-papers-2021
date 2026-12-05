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
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Adjoint Nonlocal Operators and One-Dimensional Variational Integration by Parts

Adjoint nonlocal integral and differ-integral divergence operators, explicit resolution of the
printed horizon/kernel/multiplier swap in `\tilde{I}_{x_j}` (Erratum 4), stress-strain contraction
expansion (`Eq. (49)`), and one-dimensional Fubini interchange and integration by parts
(`Main.tex:680–698`). Multi-dimensional box-domain divergence, Hamilton's principle, the du
Bois–Reymond fundamental lemma, and the strong-form Euler–Lagrange governing equation are
formalized in `Papers.arxiv_2104_05818.HamiltonPrinciple` and `EulerLagrange` (with natural
traction boundary conditions in `BoundaryConditions`).

## Main declarations

- `paperNonlocalIntOp`, `adjointNonlocalIntOp`, `adjointNonlocalPartDeriv`,
  `adjointNonlocalDiv`, `adjointNonlocalNormalTraction`,
  `adjointNonlocalIntOp_eq_paperNonlocalIntOp_of_symm`,
  `exists_adjointNonlocalIntOp_ne_paperNonlocalIntOp`.
- `frobenius_inner_stress_nonlocalStrain_eq_sum`,
  `nonlocalPartDeriv1D`, `adjointNonlocalIntOp1D`,
  `integral_mul_nonlocalPartDeriv1D_eq_fubini`,
  `integral_mul_nonlocalPartDeriv1D_eq_ibp`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`:
  - `\label{sec: GDE}` (`Main.tex:357–382`, Eqs. (29)–(33)):
    `\label{eq: BCs}`–`\label{eq: modified_grad_operator}`
    (`adjointNonlocalNormalTraction`, `adjointNonlocalIntOp`, `adjointNonlocalPartDeriv`,
    `adjointNonlocalDiv`).
  - `\label{sec: Appendix_B}` (`Main.tex:666–698`, Eqs. (49)–(52)):
    `\label{eq: simp1}` (`frobenius_inner_stress_nonlocalStrain_eq_sum`),
    `Main.tex:680–698` (`integral_mul_nonlocalPartDeriv1D_eq_fubini`,
    `integral_mul_nonlocalPartDeriv1D_eq_ibp`).

## Formalization Notes

- In `\label{eq: integral_def}` (`Main.tex:374`, Eq. (32)) and `Main.tex:680–684` (Eqs. (51a–b)),
  the printed nonlocal integral operator swaps the horizons `lMinus` and `lPlus` (writing
  `x_j - l_+` and `x_j + l_-`), evaluates the multipliers `cMinus, cPlus` at the outer point `x`
  rather than inside the integral at `x'`, and leaves `K(x, x')` un-transposed instead of
  `K(x', x)`. `paperNonlocalIntOp` records the printed formula while `adjointNonlocalIntOp` defines
  the exact `L²`-adjoint arising from Fubini's theorem;
  `exists_adjointNonlocalIntOp_ne_paperNonlocalIntOp` exhibits an explicit 1D counterexample with
  `expNonlocalKernel 1` and canonical frame-invariance multipliers under asymmetric horizons.
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 1: Adjoint Nonlocal Integral Operators and Erratum 4 -/

section AdjointOperators

variable {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (lMinus lPlus cMinus cPlus : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d)

/-- The printed nonlocal integral operator `\tilde{I}_{x_j} φ(x)` from Eq. (32) (`Main.tex:374`),
which swaps `lMinus` and `lPlus` and keeps `cMinus x, cPlus x` outside the integrals. -/
noncomputable def paperNonlocalIntOp (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cMinus x * (∫ s in (x j - lPlus x)..(x j),
      K x (updateCoord x j s) * φ (updateCoord x j s)) +
    cPlus x * (∫ s in (x j)..(x j + lMinus x),
      K x (updateCoord x j s) * φ (updateCoord x j s))
theorem paperNonlocalIntOp_def (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    paperNonlocalIntOp K lMinus lPlus cMinus cPlus j φ x =
      cMinus x * (∫ s in (x j - lPlus x)..(x j),
          K x (updateCoord x j s) * φ (updateCoord x j s)) +
        cPlus x * (∫ s in (x j)..(x j + lMinus x),
          K x (updateCoord x j s) * φ (updateCoord x j s)) := by rfl
@[simp, grind =] theorem paperNonlocalIntOp_zero (x : EuclideanSpace ℝ (Fin d)) :
    paperNonlocalIntOp K lMinus lPlus cMinus cPlus j 0 x = 0 := by
  simp [paperNonlocalIntOp_def]
theorem paperNonlocalIntOp_smul (c : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    paperNonlocalIntOp K lMinus lPlus cMinus cPlus j (c • φ) x =
      c * paperNonlocalIntOp K lMinus lPlus cMinus cPlus j φ x := by
  have hfun : (fun s ↦ K x (updateCoord x j s) * (c • φ) (updateCoord x j s)) =
      fun s ↦ c * (K x (updateCoord x j s) * φ (updateCoord x j s)) :=
    funext fun s ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [paperNonlocalIntOp_def, paperNonlocalIntOp_def, hfun,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

/-- The exact `L²`-adjoint nonlocal integral operator `\tilde{I}_{x_j} ψ(x)` obtained by Fubini
interchange of `∫ ψ(x) \overline{D}_{x_j} φ(x) dx`: `cMinus` pairs with `(x j)..(x j + lMinus x)`
and `cPlus` pairs with `(x j - lPlus x)..(x j)`, with transposed kernel `K x' x` and multipliers
evaluated inside the integral at `x' = updateCoord x j s`. -/
noncomputable def adjointNonlocalIntOp (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ s in (x j)..(x j + lMinus x),
      cMinus (updateCoord x j s) * K (updateCoord x j s) x * ψ (updateCoord x j s)) +
    (∫ s in (x j - lPlus x)..(x j),
      cPlus (updateCoord x j s) * K (updateCoord x j s) x * ψ (updateCoord x j s))
theorem adjointNonlocalIntOp_def (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    adjointNonlocalIntOp K lMinus lPlus cMinus cPlus j ψ x =
      (∫ s in (x j)..(x j + lMinus x),
          cMinus (updateCoord x j s) * K (updateCoord x j s) x * ψ (updateCoord x j s)) +
        (∫ s in (x j - lPlus x)..(x j),
          cPlus (updateCoord x j s) * K (updateCoord x j s) x * ψ (updateCoord x j s)) := by rfl
@[simp, grind =] theorem adjointNonlocalIntOp_zero (x : EuclideanSpace ℝ (Fin d)) :
    adjointNonlocalIntOp K lMinus lPlus cMinus cPlus j 0 x = 0 := by
  simp [adjointNonlocalIntOp_def]
theorem adjointNonlocalIntOp_smul (c : ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    adjointNonlocalIntOp K lMinus lPlus cMinus cPlus j (c • ψ) x =
      c * adjointNonlocalIntOp K lMinus lPlus cMinus cPlus j ψ x := by
  have h1 : (fun s ↦ cMinus (updateCoord x j s) * K (updateCoord x j s) x *
        (c • ψ) (updateCoord x j s)) =
      fun s ↦ c * (cMinus (updateCoord x j s) * K (updateCoord x j s) x *
        ψ (updateCoord x j s)) :=
    funext fun s ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : (fun s ↦ cPlus (updateCoord x j s) * K (updateCoord x j s) x *
        (c • ψ) (updateCoord x j s)) =
      fun s ↦ c * (cPlus (updateCoord x j s) * K (updateCoord x j s) x *
        ψ (updateCoord x j s)) :=
    funext fun s ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [adjointNonlocalIntOp_def, adjointNonlocalIntOp_def, h1, h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring

/-- Adjoint nonlocal differ-integral partial derivative `\widetilde{D}_{x_j} ψ(x) =
D^1_{x_j} [\tilde{I}_{x_j} ψ](x)` from Eq. (33) (`Main.tex:379`). -/
noncomputable def adjointNonlocalPartDeriv (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  coordDeriv j (adjointNonlocalIntOp K lMinus lPlus cMinus cPlus j ψ) x
theorem adjointNonlocalPartDeriv_def (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    adjointNonlocalPartDeriv K lMinus lPlus cMinus cPlus j ψ x =
      coordDeriv j (adjointNonlocalIntOp K lMinus lPlus cMinus cPlus j ψ) x := by rfl
@[simp, grind =] theorem adjointNonlocalPartDeriv_zero (x : EuclideanSpace ℝ (Fin d)) :
    adjointNonlocalPartDeriv K lMinus lPlus cMinus cPlus j 0 x = 0 := by
  have h0 : adjointNonlocalIntOp K lMinus lPlus cMinus cPlus j 0 = 0 :=
    funext fun y ↦ adjointNonlocalIntOp_zero K lMinus lPlus cMinus cPlus j y
  rw [adjointNonlocalPartDeriv_def, h0, coordDeriv_zero]

end AdjointOperators

section AdjointDivergenceAndTraction

variable {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Adjoint nonlocal divergence vector `(\widetilde{\nabla} \cdot \sigma)_i(x) =
\sum_j \widetilde{D}_{x_j} \sigma_{ij}(x)` appearing in Eq. (29) (`Main.tex:359`). -/
noncomputable def adjointNonlocalDiv
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin d,
    adjointNonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j
      (fun y ↦ σ y i j) x
theorem adjointNonlocalDiv_def
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    adjointNonlocalDiv K lMinus lPlus cMinus cPlus σ x =
      WithLp.toLp 2 fun i ↦ ∑ j : Fin d,
        adjointNonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j
          (fun y ↦ σ y i j) x := by rfl
@[simp, grind =] theorem adjointNonlocalDiv_apply
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adjointNonlocalDiv K lMinus lPlus cMinus cPlus σ x i =
      ∑ j : Fin d, adjointNonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j
        (fun y ↦ σ y i j) x := by rfl
@[simp, grind =] theorem adjointNonlocalDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    adjointNonlocalDiv K lMinus lPlus cMinus cPlus 0 x = 0 := by
  ext i
  rw [adjointNonlocalDiv_apply, PiLp.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦
    adjointNonlocalPartDeriv_zero K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j x

/-- Nonlocal normal traction vector `(\tilde{I}_{\hat{n}} \cdot \sigma)_i(x) =
\sum_j n_j \tilde{I}_{x_j} \sigma_{ij}(x)` appearing in Eqs. (30)–(31) (`Main.tex:364–369`). -/
noncomputable def adjointNonlocalNormalTraction
    (n : EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin d, n j *
    adjointNonlocalIntOp K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j
      (fun y ↦ σ y i j) x
theorem adjointNonlocalNormalTraction_def
    (n : EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    adjointNonlocalNormalTraction K lMinus lPlus cMinus cPlus n σ x =
      WithLp.toLp 2 fun i ↦ ∑ j : Fin d, n j *
        adjointNonlocalIntOp K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j
          (fun y ↦ σ y i j) x := by rfl
@[simp, grind =] theorem adjointNonlocalNormalTraction_apply
    (n : EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adjointNonlocalNormalTraction K lMinus lPlus cMinus cPlus n σ x i =
      ∑ j : Fin d, n j *
        adjointNonlocalIntOp K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j
          (fun y ↦ σ y i j) x := by rfl
@[simp, grind =] theorem adjointNonlocalNormalTraction_zero
    (n : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    adjointNonlocalNormalTraction K lMinus lPlus cMinus cPlus n 0 x = 0 := by
  ext i
  rw [adjointNonlocalNormalTraction_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : (fun y : EuclideanSpace ℝ (Fin d) ↦
      (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) y i j) = 0 := rfl
  rw [h0, adjointNonlocalIntOp_zero, mul_zero]

end AdjointDivergenceAndTraction

/-- When the kernel is symmetric (`K y y' = K y' y`), both multipliers equal the same constant
`c₀`, and both horizons equal the same constant `ℓ₀`, `adjointNonlocalIntOp` coincides with the
printed `paperNonlocalIntOp`. -/
theorem adjointNonlocalIntOp_eq_paperNonlocalIntOp_of_symm {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lMinus lPlus cMinus cPlus : EuclideanSpace ℝ (Fin d) → ℝ}
    {c₀ ℓ₀ : ℝ} (hK : ∀ y y', K y y' = K y' y)
    (hcMinus : ∀ y, cMinus y = c₀) (hcPlus : ∀ y, cPlus y = c₀)
    (hlMinus : ∀ y, lMinus y = ℓ₀) (hlPlus : ∀ y, lPlus y = ℓ₀)
    (j : Fin d) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointNonlocalIntOp K lMinus lPlus cMinus cPlus j ψ x =
      paperNonlocalIntOp K lMinus lPlus cMinus cPlus j ψ x := by
  have h1 : (fun s ↦ cMinus (updateCoord x j s) * K (updateCoord x j s) x *
        ψ (updateCoord x j s)) =
      fun s ↦ c₀ * (K x (updateCoord x j s) * ψ (updateCoord x j s)) :=
    funext fun s ↦ by rw [hcMinus, hK, mul_assoc]
  have h2 : (fun s ↦ cPlus (updateCoord x j s) * K (updateCoord x j s) x *
        ψ (updateCoord x j s)) =
      fun s ↦ c₀ * (K x (updateCoord x j s) * ψ (updateCoord x j s)) :=
    funext fun s ↦ by rw [hcPlus, hK, mul_assoc]
  rw [adjointNonlocalIntOp_def, paperNonlocalIntOp_def, h1, h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hcMinus, hcPlus, hlMinus, hlPlus]; ring

private lemma integral_exp_neg_abs_zero_right {l : ℝ} (hl : 0 ≤ l) :
    (∫ s in (0 : ℝ)..l, Real.exp (-|s|)) = 1 - Real.exp (-l) := by
  let F : ℝ → ℝ := fun s ↦ -Real.exp (-s)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) l, HasDerivAt F (Real.exp (-s)) s := fun s _ ↦
    (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id' s).neg).neg).congr_deriv (by ring)
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s)) := Real.continuous_exp.comp continuous_neg
  have hcongr : (∫ s in (0 : ℝ)..l, Real.exp (-|s|)) = ∫ s in (0 : ℝ)..l, Real.exp (-s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hl] at hs; rw [abs_of_nonneg hs.1]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, neg_zero, Real.exp_zero]; ring

private lemma integral_exp_neg_abs_left_zero {l : ℝ} (hl : 0 ≤ l) :
    (∫ s in (-l)..(0 : ℝ), Real.exp (-|s|)) = 1 - Real.exp (-l) := by
  have hsub : (∫ s in (-l)..(0 : ℝ), Real.exp (-|s|)) =
      ∫ s in (0 : ℝ)..l, Real.exp (-|s|) := by
    have h1 := intervalIntegral.integral_comp_neg (a := -l) (b := 0) (fun s : ℝ ↦ Real.exp (-|s|))
    simpa [abs_neg] using h1
  rw [hsub, integral_exp_neg_abs_zero_right hl]

/-- Concrete 1D counterexample (Erratum 4): for the symmetric exponential kernel
`K(x, x') = exp(-|x - x'|)` (`l₀ = 1`), constant field `ψ ≡ 1`, asymmetric horizons
`lMinus ≡ 1`, `lPlus ≡ 2` (as near a left physical boundary), and canonical frame-invariance
multipliers `frameInvMultiplierMinus` and `frameInvMultiplierPlus`, the true `L²`-adjoint
operator evaluates to `1` while the printed `paperNonlocalIntOp` evaluates to
`1 + exp(-2) / (2 * (1 + exp(-1))) > 1`. -/
theorem exists_adjointNonlocalIntOp_ne_paperNonlocalIntOp :
    let K := expNonlocalKernel (d := 1) 1
    let lMinus : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let lPlus : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 2
    let cMinus := frameInvMultiplierMinus K lMinus 0
    let cPlus := frameInvMultiplierPlus K lPlus 0
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    adjointNonlocalIntOp K lMinus lPlus cMinus cPlus 0 ψ 0 = 1 ∧
      paperNonlocalIntOp K lMinus lPlus cMinus cPlus 0 ψ 0 =
        1 + Real.exp (-2) / (2 * (1 + Real.exp (-1))) ∧
      adjointNonlocalIntOp K lMinus lPlus cMinus cPlus 0 ψ 0 ≠
        paperNonlocalIntOp K lMinus lPlus cMinus cPlus 0 ψ 0 := by
  intro K lMinus lPlus cMinus cPlus ψ
  have hcM : ∀ y : EuclideanSpace ℝ (Fin 1),
      cMinus y = (2 * (1 - Real.exp (-1)))⁻¹ := fun y ↦ by
    dsimp only [cMinus, K, lMinus]
    rw [frameInvMultiplierMinus_def]
    simp only [expNonlocalKernel_updateCoord_right, div_one]
    have hshift := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ Real.exp (-|t|)) (y 0) (a := y 0 - 1) (b := y 0)
    simp only [sub_self, sub_sub_cancel] at hshift
    rw [hshift, integral_exp_neg_abs_zero_right zero_le_one]
  have hcP : ∀ y : EuclideanSpace ℝ (Fin 1),
      cPlus y = (2 * (1 - Real.exp (-2)))⁻¹ := fun y ↦ by
    dsimp only [cPlus, K, lPlus]
    rw [frameInvMultiplierPlus_def]
    simp only [expNonlocalKernel_updateCoord_right, div_one, abs_sub_comm (y 0)]
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun t : ℝ ↦ Real.exp (-|t|)) (y 0) (a := y 0) (b := y 0 + 2)
    simp only [sub_self, add_sub_cancel_left] at hshift
    rw [hshift, integral_exp_neg_abs_zero_right (by norm_num)]
  have h1ne : 1 - Real.exp (-1) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have h2ne : 1 - Real.exp (-2) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  have hadj : adjointNonlocalIntOp K lMinus lPlus cMinus cPlus 0 ψ 0 = 1 := by
    rw [adjointNonlocalIntOp_def]
    simp only [lMinus, lPlus, ψ, mul_one, hcM, hcP, K,
      expNonlocalKernel_updateCoord_left, div_one, intervalIntegral.integral_const_mul]
    have hz : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    simp only [hz, zero_add, zero_sub, sub_zero,
      integral_exp_neg_abs_zero_right zero_le_one,
      integral_exp_neg_abs_left_zero (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [h1ne, h2ne]; ring
  have hpap : paperNonlocalIntOp K lMinus lPlus cMinus cPlus 0 ψ 0 =
      1 + Real.exp (-2) / (2 * (1 + Real.exp (-1))) := by
    rw [paperNonlocalIntOp_def]
    simp only [lMinus, lPlus, ψ, mul_one, hcM, hcP, K,
      expNonlocalKernel_updateCoord_right, div_one]
    have hz : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    simp only [hz, zero_add, zero_sub, abs_neg,
      integral_exp_neg_abs_left_zero (by norm_num : (0 : ℝ) ≤ 2),
      integral_exp_neg_abs_zero_right zero_le_one]
    have hexp2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hfac : 1 - Real.exp (-2) = (1 - Real.exp (-1)) * (1 + Real.exp (-1)) := by
      rw [hexp2]; ring
    have h1p : 1 + Real.exp (-1) ≠ 0 := by linarith [Real.exp_pos (-1)]
    rw [hfac, hexp2]; field_simp [h1ne, h1p]; ring
  have hpos : 0 < Real.exp (-2) / (2 * (1 + Real.exp (-1))) :=
    div_pos (Real.exp_pos (-2)) (by linarith [Real.exp_pos (-1)])
  exact ⟨hadj, hpap, by linarith⟩

/-! ### Section 2: 1D Fubini Interchange, Integration by Parts, and Box-Domain Divergence -/

/-- Stress-strain contraction identity Eq. (49) (`Main.tex:668`): for any symmetric stress
tensor `σ` (`σ.IsSymm`),
`⟪σ, nonlocalStrain ... η x⟫_ℝ = ∑ i, ∑ j, σ i j * \overline{D}_{x_j} η_i x`. -/
theorem frobenius_inner_stress_nonlocalStrain_eq_sum {d : ℕ}
    {σ : Matrix (Fin d) (Fin d) ℝ} (hσ : σ.IsSymm)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪σ, nonlocalStrain K lMinus lPlus cMinus cPlus η x⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, σ i j *
        nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j (fun y ↦ η y i) x := by
  rw [frobenius_real_inner_eq_sum_mul]
  have hsplit : (∑ i : Fin d, ∑ j : Fin d,
      σ i j * nonlocalStrain K lMinus lPlus cMinus cPlus η x i j) =
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, σ i j *
        nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j (fun y ↦ η y i) x) +
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, σ i j *
        nonlocalPartDeriv K (lMinus i) (lPlus i) (cMinus i) (cPlus i) i (fun y ↦ η y j) x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [nonlocalStrain_apply]; ring
  rw [hsplit]
  have hswap : (∑ i : Fin d, ∑ j : Fin d, σ i j *
      nonlocalPartDeriv K (lMinus i) (lPlus i) (cMinus i) (cPlus i) i (fun y ↦ η y j) x) =
      ∑ i : Fin d, ∑ j : Fin d, σ i j *
        nonlocalPartDeriv K (lMinus j) (lPlus j) (cMinus j) (cPlus j) j (fun y ↦ η y i) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hσ.apply j i]
  rw [hswap]; ring

section OneDimFubini

/-- One-dimensional nonlocal partial derivative with constant horizons `ℓMinus, ℓPlus`. -/
noncomputable def nonlocalPartDeriv1D (K1 : ℝ → ℝ → ℝ) (ℓMinus ℓPlus : ℝ)
    (cMinus cPlus η : ℝ → ℝ) (x : ℝ) : ℝ :=
  cMinus x * (∫ s in (x - ℓMinus)..x, K1 x s * deriv η s) +
    cPlus x * (∫ s in x..(x + ℓPlus), K1 x s * deriv η s)
theorem nonlocalPartDeriv1D_def (K1 : ℝ → ℝ → ℝ) (ℓMinus ℓPlus : ℝ)
    (cMinus cPlus η : ℝ → ℝ) (x : ℝ) :
    nonlocalPartDeriv1D K1 ℓMinus ℓPlus cMinus cPlus η x =
      cMinus x * (∫ s in (x - ℓMinus)..x, K1 x s * deriv η s) +
        cPlus x * (∫ s in x..(x + ℓPlus), K1 x s * deriv η s) := by rfl

/-- One-dimensional `L²`-adjoint nonlocal integral operator with constant horizons
`ℓMinus, ℓPlus`. -/
noncomputable def adjointNonlocalIntOp1D (K1 : ℝ → ℝ → ℝ) (ℓMinus ℓPlus : ℝ)
    (cMinus cPlus σ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ x in s..(s + ℓMinus), cMinus x * K1 x s * σ x) +
    (∫ x in (s - ℓPlus)..s, cPlus x * K1 x s * σ x)
theorem adjointNonlocalIntOp1D_def (K1 : ℝ → ℝ → ℝ) (ℓMinus ℓPlus : ℝ)
    (cMinus cPlus σ : ℝ → ℝ) (s : ℝ) :
    adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ s =
      (∫ x in s..(s + ℓMinus), cMinus x * K1 x s * σ x) +
        (∫ x in (s - ℓPlus)..s, cPlus x * K1 x s * σ x) := by rfl

private lemma integrable_prod_indicator_of_subset {a b c d : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc c d))
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hsub : S ⊆ Set.Icc a b ×ˢ Set.Icc c d) :
    Integrable (S.indicator g) (volume.prod volume) := by
  have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hboxMeas : MeasurableSet (Set.Icc a b ×ˢ Set.Icc c d) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hintBox : Integrable ((Set.Icc a b ×ˢ Set.Icc c d).indicator g) (volume.prod volume) :=
    (hg.integrableOn_compact hcomp).integrable_indicator hboxMeas
  have heqInd : S.indicator ((Set.Icc a b ×ˢ Set.Icc c d).indicator g) = S.indicator g := by
    rw [Set.indicator_indicator, Set.inter_eq_left.mpr hsub]
  have haesm : AEStronglyMeasurable (S.indicator g) (volume.prod volume) := by
    rw [← heqInd]
    exact hintBox.aestronglyMeasurable.indicator hS
  refine hintBox.norm.mono' haesm (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hsub hp)]
  · rw [Set.indicator_of_notMem hp, norm_zero]
    exact norm_nonneg _

private lemma fubini_lower_horizon {a b ℓMinus ℓPlus : ℝ} (hab : a ≤ b)
    (hℓM : 0 ≤ ℓMinus) (hℓP : 0 ≤ ℓPlus)
    {K1 : ℝ → ℝ → ℝ} {cMinus σ η : ℝ → ℝ}
    (hK : Continuous (Function.uncurry K1))
    (hcM : Continuous cMinus) (hσ : ContinuousOn σ (Set.Icc a b))
    (hσOut : ∀ x ∉ Set.Icc a b, σ x = 0)
    (hη : ContDiff ℝ 1 η) :
    (∫ x in a..b, σ x * (cMinus x * ∫ s in (x - ℓMinus)..x, K1 x s * deriv η s)) =
      (∫ s in (a - ℓMinus)..(b + ℓPlus),
        deriv η s * ∫ x in s..(s + ℓMinus), cMinus x * K1 x s * σ x) ∧
    IntervalIntegrable
      (fun s ↦ deriv η s * ∫ x in s..(s + ℓMinus), cMinus x * K1 x s * σ x)
      volume (a - ℓMinus) (b + ℓPlus) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.1 - ℓMinus < p.2 ∧ p.2 ≤ p.1}
  have hS : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
  let g : ℝ × ℝ → ℝ := fun p ↦ σ p.1 * cMinus p.1 * K1 p.1 p.2 * deriv η p.2
  have hg : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc (a - ℓMinus) (b + ℓPlus)) :=
    ((((hσ.comp continuousOn_fst
        fun _ (hp : _ ∈ Set.Icc a b ×ˢ Set.Icc (a - ℓMinus) (b + ℓPlus)) ↦ hp.1).mul
      (hcM.comp continuous_fst).continuousOn).mul
      hK.continuousOn).mul
      ((hη.continuous_deriv le_rfl).comp continuous_snd).continuousOn)
  have hint : Integrable (S.indicator g) (volume.prod volume) :=
    integrable_prod_indicator_of_subset hg hS fun p hp ↦
      ⟨hp.1, ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩⟩
  have hlhs : (∫ x, ∫ s, S.indicator g (x, s)) =
      ∫ x in a..b, σ x * (cMinus x * ∫ s in (x - ℓMinus)..x, K1 x s * deriv η s) := by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hinner : ∀ x : ℝ, (∫ s, S.indicator g (x, s)) =
        (Set.Icc a b).indicator
          (fun x ↦ σ x * (cMinus x * ∫ s in (x - ℓMinus)..x, K1 x s * deriv η s)) x := fun x ↦ by
      by_cases hx : x ∈ Set.Icc a b
      · have hslice : (fun s ↦ S.indicator g (x, s)) =
            (Set.Ioc (x - ℓMinus) x).indicator
              (fun s ↦ σ x * cMinus x * (K1 x s * deriv η s)) :=
          funext fun s ↦ by
            by_cases hs : s ∈ Set.Ioc (x - ℓMinus) x
            · have hp : (x, s) ∈ S := ⟨hx, hs.1, hs.2⟩
              simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hs, g]; ring
            · have hp : (x, s) ∉ S := fun h : (x, s) ∈ S ↦ hs ⟨h.2.1, h.2.2⟩
              simp [hp, hs]
        rw [hslice, integral_indicator measurableSet_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : x - ℓMinus ≤ x),
          intervalIntegral.integral_const_mul, Set.indicator_of_mem hx]; ring
      · have hslice : (fun s ↦ S.indicator g (x, s)) = 0 :=
          funext fun s ↦ Set.indicator_of_notMem (fun h : (x, s) ∈ S ↦ hx h.1) _
        simp [hslice, hx]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Icc]
  have hinner_rhs : ∀ s : ℝ, (∫ x, S.indicator g (x, s)) =
      (Set.Icc (a - ℓMinus) (b + ℓPlus)).indicator
        (fun s ↦ deriv η s * ∫ x in s..(s + ℓMinus), cMinus x * K1 x s * σ x) s := fun s ↦ by
    have hslice : (fun x ↦ S.indicator g (x, s)) =
        (Set.Ico s (s + ℓMinus)).indicator
          (fun x ↦ deriv η s * (cMinus x * K1 x s * σ x)) :=
      funext fun x ↦ by
        by_cases hico : x ∈ Set.Ico s (s + ℓMinus)
        · by_cases hx : x ∈ Set.Icc a b
          · have hp : (x, s) ∈ S := ⟨hx, by linarith [hico.2], hico.1⟩
            simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hico, g]; ring
          · have hp : (x, s) ∉ S := fun h : (x, s) ∈ S ↦ hx h.1
            simp [hp, hico, hσOut x hx]
        · have hp : (x, s) ∉ S := fun h : (x, s) ∈ S ↦ hico ⟨h.2.2, by linarith [h.2.1]⟩
          simp [hp, hico]
    rw [hslice, integral_indicator measurableSet_Ico,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : s ≤ s + ℓMinus),
      intervalIntegral.integral_const_mul]
    by_cases hs : s ∈ Set.Icc (a - ℓMinus) (b + ℓPlus)
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      have hzero : ∀ x ∈ Set.uIcc s (s + ℓMinus), cMinus x * K1 x s * σ x = 0 := fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith : s ≤ s + ℓMinus)] at hx
        have hxout : x ∉ Set.Icc a b := fun hxin ↦
          hs ⟨by linarith [hxin.1, hx.2], by linarith [hxin.2, hx.1]⟩
        simp [hσOut x hxout]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, mul_zero]
  have hrhs : (∫ s, ∫ x, S.indicator g (x, s)) =
      ∫ s in (a - ℓMinus)..(b + ℓPlus),
        deriv η s * ∫ x in s..(s + ℓMinus), cMinus x * K1 x s * σ x := by
    rw [intervalIntegral.integral_of_le (by linarith : a - ℓMinus ≤ b + ℓPlus),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    simp_rw [hinner_rhs]
    rw [integral_indicator measurableSet_Icc]
  have hint_rhs : IntervalIntegrable
      (fun s ↦ deriv η s * ∫ x in s..(s + ℓMinus), cMinus x * K1 x s * σ x)
      volume (a - ℓMinus) (b + ℓPlus) := by
    have hint_s := hint.integral_prod_right
    have heq : Set.EqOn
        (fun s ↦ deriv η s * ∫ x in s..(s + ℓMinus), cMinus x * K1 x s * σ x)
        (fun s ↦ ∫ x, S.indicator g (x, s)) (Set.uIcc (a - ℓMinus) (b + ℓPlus)) := fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith : a - ℓMinus ≤ b + ℓPlus)] at hs
      dsimp only
      rw [hinner_rhs s, Set.indicator_of_mem hs]
    exact hint_s.intervalIntegrable.congr fun s hs ↦ (heq (Set.uIoc_subset_uIcc hs)).symm
  exact ⟨by rw [← hlhs, ← hrhs]; exact MeasureTheory.integral_integral_swap hint, hint_rhs⟩

private lemma fubini_upper_horizon {a b ℓMinus ℓPlus : ℝ} (hab : a ≤ b)
    (hℓM : 0 ≤ ℓMinus) (hℓP : 0 ≤ ℓPlus)
    {K1 : ℝ → ℝ → ℝ} {cPlus σ η : ℝ → ℝ}
    (hK : Continuous (Function.uncurry K1))
    (hcP : Continuous cPlus) (hσ : ContinuousOn σ (Set.Icc a b))
    (hσOut : ∀ x ∉ Set.Icc a b, σ x = 0)
    (hη : ContDiff ℝ 1 η) :
    (∫ x in a..b, σ x * (cPlus x * ∫ s in x..(x + ℓPlus), K1 x s * deriv η s)) =
      (∫ s in (a - ℓMinus)..(b + ℓPlus),
        deriv η s * ∫ x in (s - ℓPlus)..s, cPlus x * K1 x s * σ x) ∧
    IntervalIntegrable
      (fun s ↦ deriv η s * ∫ x in (s - ℓPlus)..s, cPlus x * K1 x s * σ x)
      volume (a - ℓMinus) (b + ℓPlus) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.1 < p.2 ∧ p.2 ≤ p.1 + ℓPlus}
  have hS : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add measurable_const)))
  let g : ℝ × ℝ → ℝ := fun p ↦ σ p.1 * cPlus p.1 * K1 p.1 p.2 * deriv η p.2
  have hg : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc (a - ℓMinus) (b + ℓPlus)) :=
    ((((hσ.comp continuousOn_fst
        fun _ (hp : _ ∈ Set.Icc a b ×ˢ Set.Icc (a - ℓMinus) (b + ℓPlus)) ↦ hp.1).mul
      (hcP.comp continuous_fst).continuousOn).mul
      hK.continuousOn).mul
      ((hη.continuous_deriv le_rfl).comp continuous_snd).continuousOn)
  have hint : Integrable (S.indicator g) (volume.prod volume) :=
    integrable_prod_indicator_of_subset hg hS fun p hp ↦
      ⟨hp.1, ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩⟩
  have hlhs : (∫ x, ∫ s, S.indicator g (x, s)) =
      ∫ x in a..b, σ x * (cPlus x * ∫ s in x..(x + ℓPlus), K1 x s * deriv η s) := by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hinner : ∀ x : ℝ, (∫ s, S.indicator g (x, s)) =
        (Set.Icc a b).indicator
          (fun x ↦ σ x * (cPlus x * ∫ s in x..(x + ℓPlus), K1 x s * deriv η s)) x := fun x ↦ by
      by_cases hx : x ∈ Set.Icc a b
      · have hslice : (fun s ↦ S.indicator g (x, s)) =
            (Set.Ioc x (x + ℓPlus)).indicator
              (fun s ↦ σ x * cPlus x * (K1 x s * deriv η s)) :=
          funext fun s ↦ by
            by_cases hs : s ∈ Set.Ioc x (x + ℓPlus)
            · have hp : (x, s) ∈ S := ⟨hx, hs.1, hs.2⟩
              simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hs, g]; ring
            · have hp : (x, s) ∉ S := fun h : (x, s) ∈ S ↦ hs ⟨h.2.1, h.2.2⟩
              simp [hp, hs]
        rw [hslice, integral_indicator measurableSet_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : x ≤ x + ℓPlus),
          intervalIntegral.integral_const_mul, Set.indicator_of_mem hx]; ring
      · have hslice : (fun s ↦ S.indicator g (x, s)) = 0 :=
          funext fun s ↦ Set.indicator_of_notMem (fun h : (x, s) ∈ S ↦ hx h.1) _
        simp [hslice, hx]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Icc]
  have hinner_rhs : ∀ s : ℝ, (∫ x, S.indicator g (x, s)) =
      (Set.Icc (a - ℓMinus) (b + ℓPlus)).indicator
        (fun s ↦ deriv η s * ∫ x in (s - ℓPlus)..s, cPlus x * K1 x s * σ x) s := fun s ↦ by
    have hslice : (fun x ↦ S.indicator g (x, s)) =
        (Set.Ico (s - ℓPlus) s).indicator
          (fun x ↦ deriv η s * (cPlus x * K1 x s * σ x)) :=
      funext fun x ↦ by
        by_cases hico : x ∈ Set.Ico (s - ℓPlus) s
        · by_cases hx : x ∈ Set.Icc a b
          · have hp : (x, s) ∈ S := ⟨hx, hico.2, by linarith [hico.1]⟩
            simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hico, g]; ring
          · have hp : (x, s) ∉ S := fun h : (x, s) ∈ S ↦ hx h.1
            simp [hp, hico, hσOut x hx]
        · have hp : (x, s) ∉ S := fun h : (x, s) ∈ S ↦ hico ⟨by linarith [h.2.2], h.2.1⟩
          simp [hp, hico]
    rw [hslice, integral_indicator measurableSet_Ico,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : s - ℓPlus ≤ s),
      intervalIntegral.integral_const_mul]
    by_cases hs : s ∈ Set.Icc (a - ℓMinus) (b + ℓPlus)
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs]
      have hzero : ∀ x ∈ Set.uIcc (s - ℓPlus) s, cPlus x * K1 x s * σ x = 0 := fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith : s - ℓPlus ≤ s)] at hx
        have hxout : x ∉ Set.Icc a b := fun hxin ↦
          hs ⟨by linarith [hxin.1, hx.2], by linarith [hxin.2, hx.1]⟩
        simp [hσOut x hxout]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, mul_zero]
  have hrhs : (∫ s, ∫ x, S.indicator g (x, s)) =
      ∫ s in (a - ℓMinus)..(b + ℓPlus),
        deriv η s * ∫ x in (s - ℓPlus)..s, cPlus x * K1 x s * σ x := by
    rw [intervalIntegral.integral_of_le (by linarith : a - ℓMinus ≤ b + ℓPlus),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    simp_rw [hinner_rhs]
    rw [integral_indicator measurableSet_Icc]
  have hint_rhs : IntervalIntegrable
      (fun s ↦ deriv η s * ∫ x in (s - ℓPlus)..s, cPlus x * K1 x s * σ x)
      volume (a - ℓMinus) (b + ℓPlus) := by
    have hint_s := hint.integral_prod_right
    have heq : Set.EqOn
        (fun s ↦ deriv η s * ∫ x in (s - ℓPlus)..s, cPlus x * K1 x s * σ x)
        (fun s ↦ ∫ x, S.indicator g (x, s)) (Set.uIcc (a - ℓMinus) (b + ℓPlus)) := fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith : a - ℓMinus ≤ b + ℓPlus)] at hs
      dsimp only
      rw [hinner_rhs s, Set.indicator_of_mem hs]
    exact hint_s.intervalIntegrable.congr fun s hs ↦ (heq (Set.uIoc_subset_uIcc hs)).symm
  exact ⟨by rw [← hlhs, ← hrhs]; exact MeasureTheory.integral_integral_swap hint, hint_rhs⟩

/-- One-dimensional Fubini interchange identity (`Main.tex:680–684`): for `a ≤ b`, constant
horizons `ℓMinus, ℓPlus ≥ 0`, and scalar stress `σ` vanishing outside `[a, b]`,
`∫ x in a..b, σ x * nonlocalPartDeriv1D ... η x =
  ∫ s in (a - ℓMinus)..(b + ℓPlus), deriv η s * adjointNonlocalIntOp1D ... σ s`. -/
theorem integral_mul_nonlocalPartDeriv1D_eq_fubini {a b ℓMinus ℓPlus : ℝ} (hab : a ≤ b)
    (hℓM : 0 ≤ ℓMinus) (hℓP : 0 ≤ ℓPlus)
    {K1 : ℝ → ℝ → ℝ} {cMinus cPlus σ η : ℝ → ℝ}
    (hK : Continuous (Function.uncurry K1))
    (hcM : Continuous cMinus) (hcP : Continuous cPlus)
    (hσ : ContinuousOn σ (Set.Icc a b)) (hσOut : ∀ x ∉ Set.Icc a b, σ x = 0)
    (hη : ContDiff ℝ 1 η) :
    (∫ x in a..b, σ x * nonlocalPartDeriv1D K1 ℓMinus ℓPlus cMinus cPlus η x) =
      ∫ s in (a - ℓMinus)..(b + ℓPlus),
        deriv η s * adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ s := by
  have hshiftM : ∀ x : ℝ, (∫ s in (x - ℓMinus)..x, K1 x s * deriv η s) =
      ∫ u in (-ℓMinus)..(0 : ℝ), K1 x (u + x) * deriv η (u + x) := fun x ↦ by
    simpa [sub_eq_neg_add] using (intervalIntegral.integral_comp_add_right
      (fun s ↦ K1 x s * deriv η s) x (a := -ℓMinus) (b := 0)).symm
  have hshiftP : ∀ x : ℝ, (∫ s in x..(x + ℓPlus), K1 x s * deriv η s) =
      ∫ u in (0 : ℝ)..ℓPlus, K1 x (u + x) * deriv η (u + x) := fun x ↦ by
    simpa [add_comm] using (intervalIntegral.integral_comp_add_right
      (fun s ↦ K1 x s * deriv η s) x (a := 0) (b := ℓPlus)).symm
  have hkerShift : Continuous (Function.uncurry fun x u ↦ K1 x (u + x) * deriv η (u + x)) :=
    (hK.comp (continuous_fst.prodMk (continuous_snd.add continuous_fst))).mul
      ((hη.continuous_deriv le_rfl).comp (continuous_snd.add continuous_fst))
  have h1 : IntervalIntegrable
      (fun x ↦ σ x * (cMinus x * ∫ s in (x - ℓMinus)..x, K1 x s * deriv η s)) volume a b := by
    simp_rw [hshiftM]
    refine (hσ.mul (hcM.continuousOn.mul ?_)).intervalIntegrable_of_Icc hab
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hkerShift (-ℓMinus) 0).continuousOn
  have h2 : IntervalIntegrable
      (fun x ↦ σ x * (cPlus x * ∫ s in x..(x + ℓPlus), K1 x s * deriv η s)) volume a b := by
    simp_rw [hshiftP]
    refine (hσ.mul (hcP.continuousOn.mul ?_)).intervalIntegrable_of_Icc hab
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hkerShift 0 ℓPlus).continuousOn
  rcases fubini_lower_horizon hab hℓM hℓP hK hcM hσ hσOut hη with ⟨hlow, hint3⟩
  rcases fubini_upper_horizon hab hℓM hℓP hK hcP hσ hσOut hη with ⟨hup, hint4⟩
  have hsplit_lhs : (fun x ↦ σ x * nonlocalPartDeriv1D K1 ℓMinus ℓPlus cMinus cPlus η x) =
      fun x ↦ σ x * (cMinus x * ∫ s in (x - ℓMinus)..x, K1 x s * deriv η s) +
        σ x * (cPlus x * ∫ s in x..(x + ℓPlus), K1 x s * deriv η s) :=
    funext fun x ↦ by simp only [nonlocalPartDeriv1D_def]; ring
  have hsplit_rhs :
      (fun s ↦ deriv η s * adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ s) =
      fun s ↦ deriv η s * (∫ x in s..(s + ℓMinus), cMinus x * K1 x s * σ x) +
        deriv η s * (∫ x in (s - ℓPlus)..s, cPlus x * K1 x s * σ x) :=
    funext fun s ↦ by simp only [adjointNonlocalIntOp1D_def]; ring
  rw [hsplit_lhs, intervalIntegral.integral_add h1 h2, hlow, hup,
    hsplit_rhs, intervalIntegral.integral_add hint3 hint4]

/-- One-dimensional nonlocal integration-by-parts identity (`Main.tex:689–698`): when
`deriv η s = 0` outside `(a, b)`,
`∫ x in a..b, σ x * nonlocalPartDeriv1D ... η x =
  -(∫ s in a..b, deriv (adjointNonlocalIntOp1D ... σ) s * η s) +
    (adjointNonlocalIntOp1D ... σ b * η b - adjointNonlocalIntOp1D ... σ a * η a)`. -/
theorem integral_mul_nonlocalPartDeriv1D_eq_ibp {a b ℓMinus ℓPlus : ℝ} (hab : a ≤ b)
    (hℓM : 0 ≤ ℓMinus) (hℓP : 0 ≤ ℓPlus)
    {K1 : ℝ → ℝ → ℝ} {cMinus cPlus σ η : ℝ → ℝ}
    (hK : Continuous (Function.uncurry K1))
    (hcM : Continuous cMinus) (hcP : Continuous cPlus)
    (hσ : ContinuousOn σ (Set.Icc a b)) (hσOut : ∀ x ∉ Set.Icc a b, σ x = 0)
    (hη : ContDiff ℝ 1 η)
    (hηDerivOut : ∀ s ∉ Set.Ioo a b, deriv η s = 0)
    (hAdjSmooth : ContDiff ℝ 1 (adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ)) :
    (∫ x in a..b, σ x * nonlocalPartDeriv1D K1 ℓMinus ℓPlus cMinus cPlus η x) =
      -(∫ s in a..b, deriv (adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ) s * η s) +
        (adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ b * η b -
          adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ a * η a) := by
  let I : ℝ → ℝ := adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ
  have hFub := integral_mul_nonlocalPartDeriv1D_eq_fubini hab hℓM hℓP hK hcM hcP hσ hσOut hη
  have hInt : IntervalIntegrable (fun s ↦ deriv η s * I s) volume (a - ℓMinus) (b + ℓPlus) := by
    rcases fubini_lower_horizon hab hℓM hℓP hK hcM hσ hσOut hη with ⟨_, h3⟩
    rcases fubini_upper_horizon hab hℓM hℓP hK hcP hσ hσOut hη with ⟨_, h4⟩
    have hsplit : (fun s ↦ deriv η s * I s) =
        fun s ↦ deriv η s * (∫ x in s..(s + ℓMinus), cMinus x * K1 x s * σ x) +
          deriv η s * (∫ x in (s - ℓPlus)..s, cPlus x * K1 x s * σ x) :=
      funext fun s ↦ by simp only [I, adjointNonlocalIntOp1D_def]; ring
    rw [hsplit]; exact h3.add h4
  have hbMem : b ∈ Set.uIcc (a - ℓMinus) (b + ℓPlus) :=
    Set.mem_uIcc_of_le (by linarith) (by linarith)
  have haMem : a ∈ Set.uIcc (a - ℓMinus) b :=
    Set.mem_uIcc_of_le (by linarith) (by linarith)
  have hsplit1 : (∫ s in (a - ℓMinus)..(b + ℓPlus), deriv η s * I s) =
      (∫ s in (a - ℓMinus)..b, deriv η s * I s) +
        (∫ s in b..(b + ℓPlus), deriv η s * I s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hInt.mono_set (Set.uIcc_subset_uIcc_left hbMem))
      (hInt.mono_set (Set.uIcc_subset_uIcc_right hbMem))).symm
  have hIntLeft : IntervalIntegrable (fun s ↦ deriv η s * I s) volume (a - ℓMinus) b :=
    hInt.mono_set (Set.uIcc_subset_uIcc_left hbMem)
  have hsplit2 : (∫ s in (a - ℓMinus)..b, deriv η s * I s) =
      (∫ s in (a - ℓMinus)..a, deriv η s * I s) + (∫ s in a..b, deriv η s * I s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hIntLeft.mono_set (Set.uIcc_subset_uIcc_left haMem))
      (hIntLeft.mono_set (Set.uIcc_subset_uIcc_right haMem))).symm
  have hleft_zero : (∫ s in (a - ℓMinus)..a, deriv η s * I s) = 0 := by
    have hz : Set.EqOn (fun s ↦ deriv η s * I s) (fun _ ↦ 0) (Set.uIcc (a - ℓMinus) a) :=
      fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith : a - ℓMinus ≤ a)] at hs
        have hnot : s ∉ Set.Ioo a b := fun h ↦ by linarith [hs.2, h.1]
        simp [hηDerivOut s hnot]
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  have hright_zero : (∫ s in b..(b + ℓPlus), deriv η s * I s) = 0 := by
    have hz : Set.EqOn (fun s ↦ deriv η s * I s) (fun _ ↦ 0) (Set.uIcc b (b + ℓPlus)) :=
      fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith : b ≤ b + ℓPlus)] at hs
        have hnot : s ∉ Set.Ioo a b := fun h ↦ by linarith [hs.1, h.2]
        simp [hηDerivOut s hnot]
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  have hmain : (∫ s in a..b, deriv η s * I s) =
      I b * η b - I a * η a - ∫ s in a..b, deriv I s * η s := by
    have hcongr : (∫ s in a..b, deriv η s * I s) = ∫ s in a..b, I s * deriv η s :=
      intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
    rw [hcongr]
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hAdjSmooth.continuous.continuousOn hη.continuous.continuousOn
      (fun s _ ↦ (hAdjSmooth.differentiable one_ne_zero s).hasDerivAt)
      (fun s _ ↦ (hη.differentiable one_ne_zero s).hasDerivAt)
      ((hAdjSmooth.continuous_deriv le_rfl).intervalIntegrable a b)
      ((hη.continuous_deriv le_rfl).intervalIntegrable a b)
  rw [hFub, hsplit1, hsplit2, hleft_zero, hright_zero, hmain]; ring

end OneDimFubini

end Papers.arxiv_2104_05818
