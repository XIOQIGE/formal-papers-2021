module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Rozanova, Ilnar Manapov, "Mean field
   game equations with underlying jump-diffusion process", arXiv:2108.00244 (v1),
   https://arxiv.org/abs/2108.00244, DOI: https://doi.org/10.1063/5.0100745. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Riccati
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Hamilton–Jacobi–Bellman Equation and Riccati Reduction for Jump-Diffusion MFGs

This module formalizes under standard Lean axioms the Hamilton–Jacobi–Bellman (HJB)
integro-differential equation, its quadratic ansatz reduction to a terminal-value system of
ordinary differential equations (a scalar Riccati equation for the quadratic coefficient coupled
with linear equations for the linear and constant terms), integrating-factor existence and
uniqueness, finite-time Riccati blowup, and positive, symmetric, and exponential jump-density
examples.

## Main declarations

* `Papers.arxiv_2108_00244.IsJumpDensity`,
  `Papers.arxiv_2108_00244.IsJumpDensity.integrable`,
  `Papers.arxiv_2108_00244.IsJumpDensity.integrable_mul_id`: jump probability density predicate
  requiring measurability, nonnegativity, unit integral, and finite second moment, together with
  integrability of the density and its first moment integrand.
* `Papers.arxiv_2108_00244.jumpMoment1`, `Papers.arxiv_2108_00244.jumpMoment2`: first and
  second moments of a jump density.
* `Papers.arxiv_2108_00244.hjbGenerator`, `Papers.arxiv_2108_00244.hjbOperator`,
  `Papers.arxiv_2108_00244.hjbGenerator_sup_attained`: controlled jump-diffusion infinitesimal
  generator, maximized HJB integro-differential operator, and strict pointwise maximization at
  `α = ∂ₓΦ(t, x)`.
* `Papers.arxiv_2108_00244.SatisfiesHjbPde`,
  `Papers.arxiv_2108_00244.kffpOperator`,
  `Papers.arxiv_2108_00244.SatisfiesKffpPde`,
  `Papers.arxiv_2108_00244.SatisfiesLinearizedKffpPde`,
  `Papers.arxiv_2108_00244.satisfiesKffpPde_quadratic_iff`,
  `Papers.arxiv_2108_00244.SatisfiesRiccatiSystem`,
  `Papers.arxiv_2108_00244.isRiccatiSolOn_iff_riccati`,
  `Papers.arxiv_2108_00244.lemma1_hjb_quadratic_reduction`: classical terminal-value HJB PDE and
  initial-value spatial KFFP PDE predicates (`Eqs. (3)–(6)` and `Eq. (11)`), quadratic drift
  specialization `∂ₓ(m ∂ₓΦ) = (2 A x + B) ∂ₓm + 2 A m` (`Eq. (4) ↔ Eq. (11)`), and equivalence
  between the quadratic HJB problem and the coupled Riccati–linear ODE system for `(A, B, C)`.
* `Papers.arxiv_2108_00244.lemma1_unique_riccati_A`,
  `Papers.arxiv_2108_00244.riccatiB`, `Papers.arxiv_2108_00244.riccatiC`,
  `Papers.arxiv_2108_00244.lemma1_existsUnique_B_C`,
  `Papers.arxiv_2108_00244.lemma1_unique_riccatiSystem`: uniqueness of `A` on `[0, T]` and
  explicit integrating-factor construction and uniqueness of `(B, C)` given `A`.
* `Papers.arxiv_2108_00244.remark1_riccati_finite_time_blowup`: explicit finite-time blowup at
  `t = 1 / 2` for `a = 0`, `A(1) = 1`, `T = 1` and nonexistence of a solution on `[0, 1]`.
* `Papers.arxiv_2108_00244.example1_positive_jumps`,
  `Papers.arxiv_2108_00244.example1_symmetric_jumps`,
  `Papers.arxiv_2108_00244.expJumpDensity`,
  `Papers.arxiv_2108_00244.example1_exp_positive_jumps`,
  `Papers.arxiv_2108_00244.example1_exp_symmetric_jumps`: one-sided positive jump densities,
  symmetrized zero-mean jump densities, and explicit exponential jump-density witnesses.

## Source correspondence

Formalization of Sections 1.1 and 2.1 of Olga Rozanova and Ilnar Manapov, *"Mean field game
equations with underlying jump-diffusion process"*, `arXiv:2108.00244v1`
(`Rozanova_Manapov_corr.tex`):
* Section 1.1, Eqs. `(2)`–`(6)` (`\label{HJ}`, `\label{HJB}`–`\label{BC_HJB}`): `IsJumpDensity`,
  `jumpMoment1`, `jumpMoment2`, `hjbGenerator`, `hjbOperator`, `hjbGenerator_sup_attained`,
  `SatisfiesHjbPde`, `kffpOperator`, `SatisfiesKffpPde`. Note that `\label{HJB}` (`Eq. (3)`) and
  `\label{KFP}` (`Eq. (4)`) print truncated `0..x` integrals (whereas `Eq. (11)`, `\label{m1}`,
  restores `∫_{-∞}^∞ m(t, x - z) p(z) dz - m`), and Eq. `(2)`/`(3)` write `Φ(x - z)` whereas
  SDE `(1)` and ODE `(10)` (`\label{AB}`) correspond to forward jump shift `Φ(t, x + z)` over `ℝ`.
* Section 2.1, Eqs. `(7)`–`(11)` (`\label{g}`, `\label{f2}`, `\label{f2K}`, `\label{AB}`,
  `\label{m1}`) and Lemma 1: `SatisfiesLinearizedKffpPde`, `satisfiesKffpPde_quadratic_iff`,
  `SatisfiesRiccatiSystem`, `isRiccatiSolOn_iff_riccati`, `lemma1_hjb_quadratic_reduction`,
  `lemma1_unique_riccati_A`, `lemma1_existsUnique_B_C`, `lemma1_unique_riccatiSystem`. Lemma 1 in
  the preprint writes out the ODEs for `A` and `B` in Eq. `(10)` (`\label{AB}`) and states the
  linear equation for `C` in prose; `SatisfiesRiccatiSystem` includes all three equations
  explicitly.
* Section 2.1, Remark 1: `remark1_riccati_finite_time_blowup`.
* Section 2.1, Example 1: `example1_positive_jumps`, `example1_symmetric_jumps`,
  `expJumpDensity`, `example1_exp_positive_jumps`, `example1_exp_symmetric_jumps`.

## Formalization notes (`arXiv:2108.00244v1`)

1. Eq. `(2)` (`\label{HJ}`) writes `Φ(x - z)` instead of `Φ(x + z)` and Eqs. `(3)`–`(4)`
   (`\label{HJB}`, `\label{KFP}`) print `∫_0^x` instead of `∫_ℝ` (already restored to `∫_{-∞}^∞`
   for `m` in Eq. `(11)`). See `README.md#formalization-notes`.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2108_00244

/-! ### 1. Jump probability densities and moments -/

/-- A function `p : ℝ → ℝ` is a jump probability density with finite second moment if it is
measurable, everywhere nonnegative, integrates to `1` over `ℝ`, and `z ↦ z ^ 2 * p z` is
integrable on `ℝ`. -/
def IsJumpDensity (p : ℝ → ℝ) : Prop :=
  Measurable p ∧ (∀ z : ℝ, 0 ≤ p z) ∧ (∫ z : ℝ, p z = 1) ∧
    Integrable (fun z : ℝ ↦ z ^ 2 * p z)

/-- Explicit defining formula for `IsJumpDensity`. -/
theorem isJumpDensity_def (p : ℝ → ℝ) :
    IsJumpDensity p =
      (Measurable p ∧ (∀ z : ℝ, 0 ≤ p z) ∧ (∫ z : ℝ, p z = 1) ∧
        Integrable (fun z : ℝ ↦ z ^ 2 * p z)) := by
  rfl

/-- Characterization of `IsJumpDensity`. -/
@[grind =]
theorem isJumpDensity_iff {p : ℝ → ℝ} :
    IsJumpDensity p ↔
      Measurable p ∧ (∀ z : ℝ, 0 ≤ p z) ∧ (∫ z : ℝ, p z = 1) ∧
        Integrable (fun z : ℝ ↦ z ^ 2 * p z) := by
  rfl

/-- Every jump density `p` is Lebesgue integrable on `ℝ`. -/
theorem IsJumpDensity.integrable {p : ℝ → ℝ} (hp : IsJumpDensity p) : Integrable p := by
  by_contra hnot
  have hint := hp.2.2.1
  rw [integral_undef hnot] at hint
  exact zero_ne_one hint

/-- Every jump density `p` with finite second moment has an integrable first-moment integrand
`z ↦ z * p z`, bounded pointwise via `|z| ≤ 1 + z ^ 2`. -/
theorem IsJumpDensity.integrable_mul_id {p : ℝ → ℝ} (hp : IsJumpDensity p) :
    Integrable (fun z : ℝ ↦ z * p z) := by
  have hdom : Integrable (fun z : ℝ ↦ p z + z ^ 2 * p z) := hp.integrable.add hp.2.2.2
  refine hdom.mono' (measurable_id.mul hp.1).aestronglyMeasurable ?_
  filter_upwards with z
  have hpz : 0 ≤ p z := hp.2.1 z
  have habs : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpz]
  nlinarith

/-- First moment `∫ z : ℝ, z * p z` of a jump density `p`. -/
noncomputable def jumpMoment1 (p : ℝ → ℝ) : ℝ := ∫ z : ℝ, z * p z

/-- Explicit defining formula for `jumpMoment1`. -/
theorem jumpMoment1_def (p : ℝ → ℝ) : jumpMoment1 p = ∫ z : ℝ, z * p z := by rfl

/-- Second moment `∫ z : ℝ, z ^ 2 * p z` of a jump density `p`. -/
noncomputable def jumpMoment2 (p : ℝ → ℝ) : ℝ := ∫ z : ℝ, z ^ 2 * p z

/-- Explicit defining formula for `jumpMoment2`. -/
theorem jumpMoment2_def (p : ℝ → ℝ) : jumpMoment2 p = ∫ z : ℝ, z ^ 2 * p z := by rfl

/-! ### 2. Controlled jump-diffusion generator and HJB operator -/

/-- Infinitesimal generator of the controlled jump-diffusion process at control `α` and state-time
point `(t, x)`. -/
noncomputable def hjbGenerator (δ lam : ℝ) (p : ℝ → ℝ) (α : ℝ)
    (Φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ Φ s x) t + α * deriv (fun y ↦ Φ t y) x +
    (δ ^ 2 / 2) * deriv (deriv (fun y ↦ Φ t y)) x +
    lam * ∫ z : ℝ, (Φ t (x + z) - Φ t x) * p z

/-- Explicit defining formula for `hjbGenerator`. -/
theorem hjbGenerator_def (δ lam : ℝ) (p : ℝ → ℝ) (α : ℝ) (Φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    hjbGenerator δ lam p α Φ t x =
      deriv (fun s ↦ Φ s x) t + α * deriv (fun y ↦ Φ t y) x +
        (δ ^ 2 / 2) * deriv (deriv (fun y ↦ Φ t y)) x +
        lam * ∫ z : ℝ, (Φ t (x + z) - Φ t x) * p z := by
  rfl

/-- Maximized Hamilton–Jacobi–Bellman integro-differential operator evaluated at `(t, x)`. -/
noncomputable def hjbOperator (δ lam : ℝ) (p : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ Φ s x) t + (1 / 2) * (deriv (fun y ↦ Φ t y) x) ^ 2 +
    (δ ^ 2 / 2) * deriv (deriv (fun y ↦ Φ t y)) x +
    lam * ∫ z : ℝ, (Φ t (x + z) - Φ t x) * p z

/-- Explicit defining formula for `hjbOperator`. -/
theorem hjbOperator_def (δ lam : ℝ) (p : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    hjbOperator δ lam p Φ t x =
      deriv (fun s ↦ Φ s x) t + (1 / 2) * (deriv (fun y ↦ Φ t y) x) ^ 2 +
        (δ ^ 2 / 2) * deriv (deriv (fun y ↦ Φ t y)) x +
        lam * ∫ z : ℝ, (Φ t (x + z) - Φ t x) * p z := by
  rfl

private theorem hjbGenerator_eq_hjbOperator_sub (δ lam : ℝ) (p : ℝ → ℝ) (α : ℝ)
    (Φ : ℝ → ℝ → ℝ) (t x : ℝ) :
    hjbGenerator δ lam p α Φ t x =
      hjbOperator δ lam p Φ t x + (1 / 2) * α ^ 2 -
        (1 / 2) * (α - deriv (fun y ↦ Φ t y) x) ^ 2 := by
  rw [hjbGenerator_def, hjbOperator_def]
  ring

/-- Pointwise optimality of the feedback control `αStar = deriv (fun y ↦ Φ t y) x` in the
Hamilton–Jacobi–Bellman maximization: `-(1 / 2) * α ^ 2 + g t x + hjbGenerator δ lam p α Φ t x` is
bounded above by `hjbOperator δ lam p Φ t x + g t x` for all `α`, strictly so whenever
`α ≠ αStar`, and equals `hjbOperator δ lam p Φ t x + g t x` at `α = αStar`. -/
theorem hjbGenerator_sup_attained (δ lam : ℝ) (p : ℝ → ℝ) (Φ g : ℝ → ℝ → ℝ) (t x : ℝ) :
    (∀ α : ℝ, -(1 / 2) * α ^ 2 + g t x + hjbGenerator δ lam p α Φ t x ≤
      hjbOperator δ lam p Φ t x + g t x) ∧
    (∀ α : ℝ, α ≠ deriv (fun y ↦ Φ t y) x →
      -(1 / 2) * α ^ 2 + g t x + hjbGenerator δ lam p α Φ t x <
        hjbOperator δ lam p Φ t x + g t x) ∧
    -(1 / 2) * (deriv (fun y ↦ Φ t y) x) ^ 2 + g t x +
        hjbGenerator δ lam p (deriv (fun y ↦ Φ t y) x) Φ t x =
      hjbOperator δ lam p Φ t x + g t x := by
  refine ⟨fun α ↦ ?_, fun α hne ↦ ?_, ?_⟩
  · rw [hjbGenerator_eq_hjbOperator_sub]
    nlinarith [sq_nonneg (α - deriv (fun y ↦ Φ t y) x)]
  · rw [hjbGenerator_eq_hjbOperator_sub]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  · rw [hjbGenerator_eq_hjbOperator_sub]
    ring

/-! ### 3. HJB PDE, coupled Riccati ODE system, and quadratic reduction -/

/-- Classical terminal-value solution predicate for the Hamilton–Jacobi–Bellman
integro-differential equation on `[0, T] × ℝ` with terminal condition `Φ(T, x) = K(x)`. -/
def SatisfiesHjbPde (δ lam T : ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (K : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
    HasDerivWithinAt (fun s ↦ Φ s x) (deriv (fun s ↦ Φ s x) t) (Set.Icc 0 T) t ∧
    Differentiable ℝ (fun y ↦ Φ t y) ∧
    Differentiable ℝ (deriv (fun y ↦ Φ t y)) ∧
    Integrable (fun z ↦ (Φ t (x + z) - Φ t x) * p z) ∧
    hjbOperator δ lam p Φ t x = -g t x) ∧
  ∀ x : ℝ, Φ T x = K x

/-- Explicit defining formula for `SatisfiesHjbPde`. -/
theorem satisfiesHjbPde_def (δ lam T : ℝ) (p : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (K : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) :
    SatisfiesHjbPde δ lam T p g K Φ =
      ((∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ Φ s x) (deriv (fun s ↦ Φ s x) t) (Set.Icc 0 T) t ∧
        Differentiable ℝ (fun y ↦ Φ t y) ∧
        Differentiable ℝ (deriv (fun y ↦ Φ t y)) ∧
        Integrable (fun z ↦ (Φ t (x + z) - Φ t x) * p z) ∧
        hjbOperator δ lam p Φ t x = -g t x) ∧
      ∀ x : ℝ, Φ T x = K x) := by
  rfl

/-- Characterization of `SatisfiesHjbPde`. -/
@[grind =]
theorem satisfiesHjbPde_iff {δ lam T : ℝ} {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ} :
    SatisfiesHjbPde δ lam T p g K Φ ↔
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ Φ s x) (deriv (fun s ↦ Φ s x) t) (Set.Icc 0 T) t ∧
        Differentiable ℝ (fun y ↦ Φ t y) ∧
        Differentiable ℝ (deriv (fun y ↦ Φ t y)) ∧
        Integrable (fun z ↦ (Φ t (x + z) - Φ t x) * p z) ∧
        hjbOperator δ lam p Φ t x = -g t x) ∧
      ∀ x : ℝ, Φ T x = K x := by
  rfl

/-- Spatial Kolmogorov–Feller–Fokker–Planck (KFFP) integro-differential operator evaluated on a
density `m` and value function `Φ` at `(t, x)`:
`∂_t m + ∂_x (m ∂_x Φ) - (δ ^ 2 / 2) ∂²_{xx} m - lam * ∫ z, (m(t, x - z) - m(t, x)) p(z) dz`. -/
noncomputable def kffpOperator (δ lam : ℝ) (p : ℝ → ℝ) (Φ m : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ m s x) t + deriv (fun y ↦ m t y * deriv (fun u ↦ Φ t u) y) x -
    (δ ^ 2 / 2) * deriv (deriv (fun y ↦ m t y)) x -
    lam * ∫ z : ℝ, (m t (x - z) - m t x) * p z

/-- Explicit defining formula for `kffpOperator`. -/
theorem kffpOperator_def (δ lam : ℝ) (p : ℝ → ℝ) (Φ m : ℝ → ℝ → ℝ) (t x : ℝ) :
    kffpOperator δ lam p Φ m t x =
      deriv (fun s ↦ m s x) t + deriv (fun y ↦ m t y * deriv (fun u ↦ Φ t u) y) x -
        (δ ^ 2 / 2) * deriv (deriv (fun y ↦ m t y)) x -
        lam * ∫ z : ℝ, (m t (x - z) - m t x) * p z := by
  rfl

/-- Classical initial-value solution predicate for the spatial Kolmogorov–Feller–Fokker–Planck
equation `kffpOperator δ lam p Φ m t x = 0` on `[0, T] × ℝ` with initial density `m(0, x) = m₀(x)`
(`Eqs. (4)–(5)` and `(25)`). -/
def SatisfiesKffpPde (δ lam T : ℝ) (p : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m₀ : ℝ → ℝ)
    (m : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
    HasDerivWithinAt (fun s ↦ m s x) (deriv (fun s ↦ m s x) t) (Set.Icc 0 T) t ∧
    Differentiable ℝ (fun y ↦ m t y) ∧
    Differentiable ℝ (deriv (fun y ↦ m t y)) ∧
    Differentiable ℝ (fun y ↦ m t y * deriv (fun u ↦ Φ t u) y) ∧
    Integrable (fun z ↦ (m t (x - z) - m t x) * p z) ∧
    kffpOperator δ lam p Φ m t x = 0) ∧
  ∀ x : ℝ, m 0 x = m₀ x

/-- Explicit defining formula for `SatisfiesKffpPde`. -/
theorem satisfiesKffpPde_def (δ lam T : ℝ) (p : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (m₀ : ℝ → ℝ)
    (m : ℝ → ℝ → ℝ) :
    SatisfiesKffpPde δ lam T p Φ m₀ m =
      ((∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ m s x) (deriv (fun s ↦ m s x) t) (Set.Icc 0 T) t ∧
        Differentiable ℝ (fun y ↦ m t y) ∧
        Differentiable ℝ (deriv (fun y ↦ m t y)) ∧
        Differentiable ℝ (fun y ↦ m t y * deriv (fun u ↦ Φ t u) y) ∧
        Integrable (fun z ↦ (m t (x - z) - m t x) * p z) ∧
        kffpOperator δ lam p Φ m t x = 0) ∧
      ∀ x : ℝ, m 0 x = m₀ x) := by
  rfl

/-- Characterization of `SatisfiesKffpPde`. -/
@[grind =]
theorem satisfiesKffpPde_iff {δ lam T : ℝ} {p : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {m₀ : ℝ → ℝ}
    {m : ℝ → ℝ → ℝ} :
    SatisfiesKffpPde δ lam T p Φ m₀ m ↔
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ m s x) (deriv (fun s ↦ m s x) t) (Set.Icc 0 T) t ∧
        Differentiable ℝ (fun y ↦ m t y) ∧
        Differentiable ℝ (deriv (fun y ↦ m t y)) ∧
        Differentiable ℝ (fun y ↦ m t y * deriv (fun u ↦ Φ t u) y) ∧
        Integrable (fun z ↦ (m t (x - z) - m t x) * p z) ∧
        kffpOperator δ lam p Φ m t x = 0) ∧
      ∀ x : ℝ, m 0 x = m₀ x := by
  rfl

/-- Classical initial-value solution predicate for the affine-drift spatial KFFP equation
`∂_t m + (2 A(t) x + B(t)) ∂_x m + 2 A(t) m - (δ ^ 2 / 2) ∂²_{xx} m - lam * ∫ z, (m(t, x - z) -
m(t, x)) p(z) dz = 0` on `[0, T] × ℝ` (`Eq. (11)`, `\label{m1}`). -/
def SatisfiesLinearizedKffpPde (δ lam T : ℝ) (p A B m₀ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
    HasDerivWithinAt (fun s ↦ m s x) (deriv (fun s ↦ m s x) t) (Set.Icc 0 T) t ∧
    Differentiable ℝ (fun y ↦ m t y) ∧
    Differentiable ℝ (deriv (fun y ↦ m t y)) ∧
    Integrable (fun z ↦ (m t (x - z) - m t x) * p z) ∧
    deriv (fun s ↦ m s x) t + (2 * A t * x + B t) * deriv (fun y ↦ m t y) x +
      2 * A t * m t x - (δ ^ 2 / 2) * deriv (deriv (fun y ↦ m t y)) x -
      lam * ∫ z : ℝ, (m t (x - z) - m t x) * p z = 0) ∧
  ∀ x : ℝ, m 0 x = m₀ x

/-- Explicit defining formula for `SatisfiesLinearizedKffpPde`. -/
theorem satisfiesLinearizedKffpPde_def (δ lam T : ℝ) (p A B m₀ : ℝ → ℝ)
    (m : ℝ → ℝ → ℝ) :
    SatisfiesLinearizedKffpPde δ lam T p A B m₀ m =
      ((∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ m s x) (deriv (fun s ↦ m s x) t) (Set.Icc 0 T) t ∧
        Differentiable ℝ (fun y ↦ m t y) ∧
        Differentiable ℝ (deriv (fun y ↦ m t y)) ∧
        Integrable (fun z ↦ (m t (x - z) - m t x) * p z) ∧
        deriv (fun s ↦ m s x) t + (2 * A t * x + B t) * deriv (fun y ↦ m t y) x +
          2 * A t * m t x - (δ ^ 2 / 2) * deriv (deriv (fun y ↦ m t y)) x -
          lam * ∫ z : ℝ, (m t (x - z) - m t x) * p z = 0) ∧
      ∀ x : ℝ, m 0 x = m₀ x) := by
  rfl

/-- Characterization of `SatisfiesLinearizedKffpPde`. -/
@[grind =]
theorem satisfiesLinearizedKffpPde_iff {δ lam T : ℝ} {p A B m₀ : ℝ → ℝ}
    {m : ℝ → ℝ → ℝ} :
    SatisfiesLinearizedKffpPde δ lam T p A B m₀ m ↔
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ m s x) (deriv (fun s ↦ m s x) t) (Set.Icc 0 T) t ∧
        Differentiable ℝ (fun y ↦ m t y) ∧
        Differentiable ℝ (deriv (fun y ↦ m t y)) ∧
        Integrable (fun z ↦ (m t (x - z) - m t x) * p z) ∧
        deriv (fun s ↦ m s x) t + (2 * A t * x + B t) * deriv (fun y ↦ m t y) x +
          2 * A t * m t x - (δ ^ 2 / 2) * deriv (deriv (fun y ↦ m t y)) x -
          lam * ∫ z : ℝ, (m t (x - z) - m t x) * p z = 0) ∧
      ∀ x : ℝ, m 0 x = m₀ x := by
  rfl

/-- Equivalence between the spatial KFFP PDE (`Eq. (4)`, `\label{KFP}`) for a quadratic value
function `Φ(t, x) = A(t) x ^ 2 + B(t) x + C(t)` and the affine-drift KFFP PDE (`Eq. (11)`,
`\label{m1}`): `∂_x (m ∂_x Φ) = (2 A(t) x + B(t)) ∂_x m + 2 A(t) m`. -/
theorem satisfiesKffpPde_quadratic_iff {δ lam T : ℝ} {p A B C m₀ : ℝ → ℝ}
    {Φ m : ℝ → ℝ → ℝ} (hΦ : ∀ t x : ℝ, Φ t x = A t * x ^ 2 + B t * x + C t) :
    SatisfiesKffpPde δ lam T p Φ m₀ m ↔
      SatisfiesLinearizedKffpPde δ lam T p A B m₀ m := by
  rw [satisfiesKffpPde_iff, satisfiesLinearizedKffpPde_iff]
  refine and_congr (forall₂_congr fun t _ ↦ ?_) Iff.rfl
  have hΦ_deriv : deriv (fun u ↦ Φ t u) = fun y ↦ 2 * A t * y + B t := by
    ext y
    have hd : HasDerivAt (fun u ↦ Φ t u) (2 * A t * y + B t) y := by
      simp_rw [hΦ]
      refine (((hasDerivAt_pow 2 y).const_mul (A t)).add
        ((hasDerivAt_id y).const_mul (B t))).add (hasDerivAt_const y (C t)) |>.congr_deriv ?_
      ring
    exact hd.deriv
  refine forall_congr' fun x ↦ ?_
  constructor
  · rintro ⟨hdt, hm1, hm2, _, hint, hpde⟩
    have hprod : HasDerivAt (fun y ↦ m t y * deriv (fun u ↦ Φ t u) y)
        (deriv (fun y ↦ m t y) x * (2 * A t * x + B t) + m t x * (2 * A t)) x := by
      rw [hΦ_deriv]
      refine (hm1 x).hasDerivAt.mul ?_
      exact (((hasDerivAt_id x).const_mul (2 * A t)).add (hasDerivAt_const x (B t))).congr_deriv
        (by ring)
    refine ⟨hdt, hm1, hm2, hint, ?_⟩
    rw [kffpOperator_def, hprod.deriv] at hpde
    linarith
  · rintro ⟨hdt, hm1, hm2, hint, hpde⟩
    have hprod_all : ∀ y : ℝ, HasDerivAt (fun w ↦ m t w * deriv (fun u ↦ Φ t u) w)
        (deriv (fun w ↦ m t w) y * (2 * A t * y + B t) + m t y * (2 * A t)) y := fun y ↦ by
      rw [hΦ_deriv]
      refine (hm1 y).hasDerivAt.mul ?_
      exact (((hasDerivAt_id y).const_mul (2 * A t)).add (hasDerivAt_const y (B t))).congr_deriv
        (by ring)
    refine ⟨hdt, hm1, hm2, fun y ↦ (hprod_all y).differentiableAt, hint, ?_⟩
    rw [kffpOperator_def, (hprod_all x).deriv]
    linarith

/-- Terminal-value ODE system for the quadratic value-function coefficients `(A, B, C)` on
`[0, T]`: a scalar Riccati equation for `A` coupled with linear equations for `B` and `C`. -/
def SatisfiesRiccatiSystem (lam M M₂ δ T : ℝ) (a b c : ℝ → ℝ) (AT BT CT : ℝ)
    (A B C : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt A (-a t - 2 * A t ^ 2) (Set.Icc 0 T) t ∧
    HasDerivWithinAt B (-2 * A t * B t - 2 * lam * M * A t - b t) (Set.Icc 0 T) t ∧
    HasDerivWithinAt C
      (-(1 / 2) * B t ^ 2 - δ ^ 2 * A t - lam * (A t * M₂ + B t * M) - c t)
      (Set.Icc 0 T) t) ∧
  A T = AT ∧ B T = BT ∧ C T = CT

/-- Explicit defining formula for `SatisfiesRiccatiSystem`. -/
theorem satisfiesRiccatiSystem_def (lam M M₂ δ T : ℝ) (a b c : ℝ → ℝ) (AT BT CT : ℝ)
    (A B C : ℝ → ℝ) :
    SatisfiesRiccatiSystem lam M M₂ δ T a b c AT BT CT A B C =
      ((∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt A (-a t - 2 * A t ^ 2) (Set.Icc 0 T) t ∧
        HasDerivWithinAt B (-2 * A t * B t - 2 * lam * M * A t - b t) (Set.Icc 0 T) t ∧
        HasDerivWithinAt C
          (-(1 / 2) * B t ^ 2 - δ ^ 2 * A t - lam * (A t * M₂ + B t * M) - c t)
          (Set.Icc 0 T) t) ∧
      A T = AT ∧ B T = BT ∧ C T = CT) := by
  rfl

/-- Characterization of `SatisfiesRiccatiSystem`. -/
@[grind =]
theorem satisfiesRiccatiSystem_iff {lam M M₂ δ T : ℝ} {a b c : ℝ → ℝ} {AT BT CT : ℝ}
    {A B C : ℝ → ℝ} :
    SatisfiesRiccatiSystem lam M M₂ δ T a b c AT BT CT A B C ↔
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt A (-a t - 2 * A t ^ 2) (Set.Icc 0 T) t ∧
        HasDerivWithinAt B (-2 * A t * B t - 2 * lam * M * A t - b t) (Set.Icc 0 T) t ∧
        HasDerivWithinAt C
          (-(1 / 2) * B t ^ 2 - δ ^ 2 * A t - lam * (A t * M₂ + B t * M) - c t)
          (Set.Icc 0 T) t) ∧
      A T = AT ∧ B T = BT ∧ C T = CT := by
  rfl

/-- Equivalence between the scalar Riccati ODE `A' = -a - 2 * A ^ 2` on `[0, T]` and
`ODE.IsRiccatiSolOn (fun t ↦ -a t) 0 (fun _ ↦ -2) A (Set.Icc 0 T)`. -/
theorem isRiccatiSolOn_iff_riccati (a A : ℝ → ℝ) (T : ℝ) :
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt A (-a t - 2 * A t ^ 2) (Set.Icc 0 T) t) ↔
      ODE.IsRiccatiSolOn (fun t ↦ -a t) 0 (fun _ ↦ -2) A (Set.Icc 0 T) := by
  simp only [ODE.isRiccatiSolOn_iff, Pi.zero_apply, zero_mul, add_zero]
  refine forall₂_congr fun t _ ↦ ?_
  rw [sub_eq_add_neg, neg_mul]

private theorem quadratic_eq_zero_iff (c₂ c₁ c₀ : ℝ) :
    (∀ x : ℝ, c₂ * x ^ 2 + c₁ * x + c₀ = 0) ↔ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have hm1 := h (-1)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩ x
    ring

private theorem quadratic_hjbOperator_eval (δ lam : ℝ) {p : ℝ → ℝ} (hp : IsJumpDensity p)
    {A B C : ℝ → ℝ} {t : ℝ} (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t)
    (hC : DifferentiableAt ℝ C t) {Φ : ℝ → ℝ → ℝ}
    (hΦ : ∀ s x : ℝ, Φ s x = A s * x ^ 2 + B s * x + C s) (x : ℝ) :
    HasDerivAt (fun s ↦ Φ s x) (deriv A t * x ^ 2 + deriv B t * x + deriv C t) t ∧
    Differentiable ℝ (fun y ↦ Φ t y) ∧
    Differentiable ℝ (deriv (fun y ↦ Φ t y)) ∧
    Integrable (fun z ↦ (Φ t (x + z) - Φ t x) * p z) ∧
    hjbOperator δ lam p Φ t x =
      (deriv A t + 2 * A t ^ 2) * x ^ 2 +
      (deriv B t + 2 * A t * B t + 2 * lam * jumpMoment1 p * A t) * x +
      (deriv C t + (1 / 2) * B t ^ 2 + δ ^ 2 * A t +
        lam * (A t * jumpMoment2 p + B t * jumpMoment1 p)) := by
  have hdt : HasDerivAt (fun s ↦ Φ s x)
      (deriv A t * x ^ 2 + deriv B t * x + deriv C t) t := by
    simp_rw [hΦ]
    exact ((hA.hasDerivAt.mul_const (x ^ 2)).add (hB.hasDerivAt.mul_const x)).add hC.hasDerivAt
  have hdy : ∀ y : ℝ, HasDerivAt (fun u ↦ Φ t u) (2 * A t * y + B t) y := by
    intro y
    simp_rw [hΦ]
    have h1 : HasDerivAt (fun u : ℝ ↦ A t * u ^ 2) (A t * (2 * y ^ 1)) y :=
      (hasDerivAt_pow 2 y).const_mul (A t)
    have h2 : HasDerivAt (fun u : ℝ ↦ B t * u) (B t * 1) y :=
      (hasDerivAt_id y).const_mul (B t)
    refine ((h1.add h2).add (hasDerivAt_const y (C t))).congr_deriv ?_
    ring
  have hdy_eq : deriv (fun y ↦ Φ t y) = fun y ↦ 2 * A t * y + B t :=
    funext fun y ↦ (hdy y).deriv
  have hd2y : ∀ y : ℝ, HasDerivAt (deriv (fun u ↦ Φ t u)) (2 * A t) y := by
    intro y
    rw [hdy_eq]
    refine (((hasDerivAt_id y).const_mul (2 * A t)).add (hasDerivAt_const y (B t))).congr_deriv ?_
    ring
  have hj_eq : (fun z : ℝ ↦ (Φ t (x + z) - Φ t x) * p z) =
      fun z : ℝ ↦ (2 * A t * x + B t) * (z * p z) + A t * (z ^ 2 * p z) := by
    ext z
    rw [hΦ t (x + z), hΦ t x]
    ring
  have hj_int : Integrable (fun z ↦ (Φ t (x + z) - Φ t x) * p z) := by
    rw [hj_eq]
    exact (hp.integrable_mul_id.const_mul _).add (hp.2.2.2.const_mul _)
  refine ⟨hdt, fun y ↦ (hdy y).differentiableAt, fun y ↦ (hd2y y).differentiableAt, hj_int, ?_⟩
  rw [hjbOperator_def, hdt.deriv, (hdy x).deriv, (hd2y x).deriv, hj_eq,
    integral_add (hp.integrable_mul_id.const_mul _) (hp.2.2.2.const_mul _),
    integral_const_mul, integral_const_mul, ← jumpMoment1_def, ← jumpMoment2_def]
  ring

private theorem hasDerivWithinAt_Icc_iff_deriv {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc 0 T)
    {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f t) (v : ℝ) :
    HasDerivWithinAt f v (Set.Icc 0 T) t ↔ deriv f t = v :=
  ⟨fun h ↦ (hf.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
    (h.derivWithin (uniqueDiffOn_Icc hT t ht)),
    fun h ↦ h ▸ hf.hasDerivAt.hasDerivWithinAt⟩

/-- Equivalence between the terminal-value HJB problem for a quadratic ansatz
`Φ(t, x) = A(t) x ^ 2 + B(t) x + C(t)` with quadratic running cost
`g(t, x) = a(t) x ^ 2 + b(t) x + c(t)` and terminal payoff `K(x) = AT x ^ 2 + BT x + CT` on
`[0, T] × ℝ` (`0 < T`), and the coupled Riccati–linear terminal-value ODE system for `(A, B, C)`. -/
theorem lemma1_hjb_quadratic_reduction {δ lam T : ℝ} (hT : 0 < T)
    {p : ℝ → ℝ} (hp : IsJumpDensity p)
    {a b c : ℝ → ℝ} {AT BT CT : ℝ} {A B C : ℝ → ℝ}
    (hA : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ A t)
    (hB : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ B t)
    (hC : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ C t)
    {g : ℝ → ℝ → ℝ} (hg : ∀ t x : ℝ, g t x = a t * x ^ 2 + b t * x + c t)
    {K : ℝ → ℝ} (hK : ∀ x : ℝ, K x = AT * x ^ 2 + BT * x + CT)
    {Φ : ℝ → ℝ → ℝ} (hΦ : ∀ t x : ℝ, Φ t x = A t * x ^ 2 + B t * x + C t) :
    SatisfiesHjbPde δ lam T p g K Φ ↔
      SatisfiesRiccatiSystem lam (jumpMoment1 p) (jumpMoment2 p) δ T a b c AT BT CT A B C := by
  rw [satisfiesHjbPde_iff, satisfiesRiccatiSystem_iff]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun t ht ↦ ?_
    have hpde_iff :
        (∀ x : ℝ,
          HasDerivWithinAt (fun s ↦ Φ s x) (deriv (fun s ↦ Φ s x) t) (Set.Icc 0 T) t ∧
          Differentiable ℝ (fun y ↦ Φ t y) ∧
          Differentiable ℝ (deriv (fun y ↦ Φ t y)) ∧
          Integrable (fun z ↦ (Φ t (x + z) - Φ t x) * p z) ∧
          hjbOperator δ lam p Φ t x = -g t x) ↔
        (∀ x : ℝ,
          (deriv A t + 2 * A t ^ 2 + a t) * x ^ 2 +
          (deriv B t + 2 * A t * B t + 2 * lam * jumpMoment1 p * A t + b t) * x +
          (deriv C t + (1 / 2) * B t ^ 2 + δ ^ 2 * A t +
            lam * (A t * jumpMoment2 p + B t * jumpMoment1 p) + c t) = 0) := by
      refine forall_congr' fun x ↦ ?_
      obtain ⟨hdt, hd1, hd2, hj, hop⟩ :=
        quadratic_hjbOperator_eval δ lam hp (hA t ht) (hB t ht) (hC t ht) hΦ x
      simp only [hdt.deriv ▸ hdt.hasDerivWithinAt, hd1, hd2, hj, true_and, hop, hg t x,
        eq_neg_iff_add_eq_zero]
      constructor <;> intro h <;> linear_combination h
    rw [hpde_iff, quadratic_eq_zero_iff,
      hasDerivWithinAt_Icc_iff_deriv hT ht (hA t ht),
      hasDerivWithinAt_Icc_iff_deriv hT ht (hB t ht),
      hasDerivWithinAt_Icc_iff_deriv hT ht (hC t ht)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have hterm_iff :
        (∀ x : ℝ, Φ T x = K x) ↔
          ∀ x : ℝ, (A T - AT) * x ^ 2 + (B T - BT) * x + (C T - CT) = 0 := by
      refine forall_congr' fun x ↦ ?_
      rw [hΦ T x, hK x, ← sub_eq_zero]
      constructor <;> intro h <;> linear_combination h
    rw [hterm_iff, quadratic_eq_zero_iff, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### 4. Uniqueness and integrating-factor construction for `(A, B, C)` -/

/-- Uniqueness on `[0, T]` (`0 ≤ T`) of a solution `A` to the terminal-value scalar Riccati ODE
`A' = -a - 2 * A ^ 2` with `A T = AT`. -/
theorem lemma1_unique_riccati_A {T : ℝ} (hT : 0 ≤ T) {a A₁ A₂ : ℝ → ℝ}
    (hA₁ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt A₁ (-a t - 2 * A₁ t ^ 2) (Set.Icc 0 T) t)
    (hA₂ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt A₂ (-a t - 2 * A₂ t ^ 2) (Set.Icc 0 T) t)
    (hAT : A₁ T = A₂ T) :
    Set.EqOn A₁ A₂ (Set.Icc 0 T) := by
  intro t ht
  have hcont₁ : ContinuousOn A₁ (Set.Icc 0 T) := fun s hs ↦ (hA₁ s hs).continuousWithinAt
  have hcont₂ : ContinuousOn A₂ (Set.Icc 0 T) := fun s hs ↦ (hA₂ s hs).continuousWithinAt
  have hg : ContinuousOn (fun s ↦ -2 * (A₁ s + A₂ s)) (Set.Icc 0 T) :=
    continuousOn_const.mul (hcont₁.add hcont₂)
  have hdiff : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun u ↦ A₁ u - A₂ u)
        ((-2 * (A₁ s + A₂ s)) • (A₁ s - A₂ s)) (Set.Icc 0 T) s := by
    intro s hs
    refine ((hA₁ s hs).sub (hA₂ s hs)).congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    Set.ordConnected_Icc hg hdiff ⟨hT, le_rfl⟩ ht
  rw [sub_eq_zero.mpr hAT, smul_zero, sub_eq_zero] at hsol
  exact hsol

/-- Explicit integrating-factor formula for the linear coefficient `B(t)` on `[0, T]` given `A`
and terminal condition `B(T) = BT`. -/
noncomputable def riccatiB (lam M : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (b : ℝ → ℝ) (BT : ℝ) (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  let AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
  let bExt : ℝ → ℝ := fun u ↦ b (Set.projIcc 0 T hT u)
  let I : ℝ → ℝ := fun s ↦ ∫ u in T..s, 2 * AExt u
  Real.exp (-I t) * (BT - ∫ u in T..t, Real.exp (I u) * (2 * lam * M * AExt u + bExt u))

/-- Explicit antiderivative formula for the constant-term coefficient `C(t)` on `[0, T]` given
`A`, `B`, and terminal condition `C(T) = CT`. -/
noncomputable def riccatiC (lam M M₂ δ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (c : ℝ → ℝ) (CT : ℝ) (A B : ℝ → ℝ) (t : ℝ) : ℝ :=
  let AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
  let cExt : ℝ → ℝ := fun u ↦ c (Set.projIcc 0 T hT u)
  CT + ∫ u in T..t,
    (-(1 / 2) * B u ^ 2 - δ ^ 2 * AExt u - lam * (AExt u * M₂ + B u * M) - cExt u)

private theorem continuous_comp_projIcc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    Continuous (fun u : ℝ ↦ f (Set.projIcc 0 T hT u)) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _

private theorem riccatiB_spec (lam M : ℝ) {T : ℝ} (hT : 0 ≤ T) {b A : ℝ → ℝ}
    (hb : ContinuousOn b (Set.Icc 0 T)) (hA : ContinuousOn A (Set.Icc 0 T)) (BT : ℝ) :
    let B := riccatiB lam M hT b BT A
    Differentiable ℝ B ∧
    (∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt B (-2 * A t * B t - 2 * lam * M * A t - b t) (Set.Icc 0 T) t) ∧
    B T = BT := by
  intro B
  set AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
  set bExt : ℝ → ℝ := fun u ↦ b (Set.projIcc 0 T hT u)
  set I : ℝ → ℝ := fun s ↦ ∫ u in T..s, 2 * AExt u
  set J : ℝ → ℝ := fun s ↦ ∫ u in T..s, Real.exp (I u) * (2 * lam * M * AExt u + bExt u)
  have hAExt : Continuous AExt := continuous_comp_projIcc hT hA
  have hbExt : Continuous bExt := continuous_comp_projIcc hT hb
  have hI_deriv : ∀ t : ℝ, HasDerivAt I (2 * AExt t) t := fun t ↦
    ((continuous_const.mul hAExt).integral_hasStrictDerivAt T t).hasDerivAt
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun t ↦ (hI_deriv t).continuousAt
  have hJ_cont_integrand : Continuous (fun u ↦ Real.exp (I u) * (2 * lam * M * AExt u + bExt u)) :=
    hI_cont.rexp.mul ((continuous_const.mul hAExt).add hbExt)
  have hJ_deriv : ∀ t : ℝ,
      HasDerivAt J (Real.exp (I t) * (2 * lam * M * AExt t + bExt t)) t := fun t ↦
    (hJ_cont_integrand.integral_hasStrictDerivAt T t).hasDerivAt
  have hB_deriv : ∀ t : ℝ,
      HasDerivAt B (-2 * AExt t * B t - 2 * lam * M * AExt t - bExt t) t := by
    intro t
    have hprod := (hI_deriv t).neg.exp.mul ((hasDerivAt_const t BT).sub (hJ_deriv t))
    refine hprod.congr_deriv ?_
    have hexp : Real.exp (-I t) * Real.exp (I t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hBt : B t = Real.exp (-I t) * (BT - J t) := rfl
    calc
      Real.exp (-I t) * -(2 * AExt t) * (BT - J t) +
          Real.exp (-I t) * (0 - Real.exp (I t) * (2 * lam * M * AExt t + bExt t))
          = -2 * AExt t * (Real.exp (-I t) * (BT - J t)) -
              (Real.exp (-I t) * Real.exp (I t)) * (2 * lam * M * AExt t + bExt t) := by ring
      _ = -2 * AExt t * B t - 2 * lam * M * AExt t - bExt t := by
        rw [hBt, hexp, one_mul]
        ring
  refine ⟨fun t ↦ (hB_deriv t).differentiableAt, fun t ht ↦ ?_, ?_⟩
  · refine (hB_deriv t).hasDerivWithinAt.congr_deriv ?_
    simp only [AExt, bExt, Set.projIcc_of_mem hT ht]
  · simp only [B, riccatiB, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
      sub_zero, one_mul]

private theorem riccatiC_spec (lam M M₂ δ : ℝ) {T : ℝ} (hT : 0 ≤ T) {c A B : ℝ → ℝ}
    (hc : ContinuousOn c (Set.Icc 0 T)) (hA : ContinuousOn A (Set.Icc 0 T))
    (hB : Continuous B) (CT : ℝ) :
    let C := riccatiC lam M M₂ δ hT c CT A B
    Differentiable ℝ C ∧
    (∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt C
        (-(1 / 2) * B t ^ 2 - δ ^ 2 * A t - lam * (A t * M₂ + B t * M) - c t)
        (Set.Icc 0 T) t) ∧
    C T = CT := by
  intro C
  set AExt : ℝ → ℝ := fun u ↦ A (Set.projIcc 0 T hT u)
  set cExt : ℝ → ℝ := fun u ↦ c (Set.projIcc 0 T hT u)
  set integrand : ℝ → ℝ := fun u ↦
    -(1 / 2) * B u ^ 2 - δ ^ 2 * AExt u - lam * (AExt u * M₂ + B u * M) - cExt u
  have hAExt : Continuous AExt := continuous_comp_projIcc hT hA
  have hcExt : Continuous cExt := continuous_comp_projIcc hT hc
  have hint_cont : Continuous integrand :=
    (((continuous_const.mul (hB.pow 2)).sub (continuous_const.mul hAExt)).sub
      (continuous_const.mul ((hAExt.mul continuous_const).add (hB.mul continuous_const)))).sub
      hcExt
  have hC_deriv : ∀ t : ℝ, HasDerivAt C (integrand t) t := fun t ↦
    ((hint_cont.integral_hasStrictDerivAt T t).const_add CT).hasDerivAt
  refine ⟨fun t ↦ (hC_deriv t).differentiableAt, fun t ht ↦ ?_, ?_⟩
  · refine (hC_deriv t).hasDerivWithinAt.congr_deriv ?_
    simp only [integrand, AExt, cExt, Set.projIcc_of_mem hT ht]
  · simp only [C, riccatiC, intervalIntegral.integral_same, add_zero]

/-- Given continuous coefficients `b, c` on `[0, T]` (`0 ≤ T`) and a solution `A` to the Riccati
equation on `[0, T]` with `A T = AT`, there exist unique differentiable coefficients `B, C` on
`[0, T]` solving the coupled linear terminal-value equations with `B T = BT` and `C T = CT`. -/
theorem lemma1_existsUnique_B_C (lam M M₂ δ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {a b c : ℝ → ℝ} (hb : ContinuousOn b (Set.Icc 0 T)) (hc : ContinuousOn c (Set.Icc 0 T))
    (AT BT CT : ℝ) {A : ℝ → ℝ}
    (hA : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt A (-a t - 2 * A t ^ 2) (Set.Icc 0 T) t)
    (hAT : A T = AT) :
    ∃ B C : ℝ → ℝ,
      Differentiable ℝ B ∧ Differentiable ℝ C ∧
      SatisfiesRiccatiSystem lam M M₂ δ T a b c AT BT CT A B C ∧
      ∀ B' C' : ℝ → ℝ, SatisfiesRiccatiSystem lam M M₂ δ T a b c AT BT CT A B' C' →
        Set.EqOn B' B (Set.Icc 0 T) ∧ Set.EqOn C' C (Set.Icc 0 T) := by
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := fun t ht ↦ (hA t ht).continuousWithinAt
  obtain ⟨hB_diff, hB_ode, hBT⟩ := riccatiB_spec lam M hT hb hA_cont BT
  set B := riccatiB lam M hT b BT A
  obtain ⟨hC_diff, hC_ode, hCT⟩ := riccatiC_spec lam M M₂ δ hT hc hA_cont hB_diff.continuous CT
  set C := riccatiC lam M M₂ δ hT c CT A B
  refine ⟨B, C, hB_diff, hC_diff, ⟨fun t ht ↦ ⟨hA t ht, hB_ode t ht, hC_ode t ht⟩,
    hAT, hBT, hCT⟩, ?_⟩
  rintro B' C' ⟨hode', _, hBT', hCT'⟩
  have hB_eq : Set.EqOn B' B (Set.Icc 0 T) := by
    intro t ht
    have hg : ContinuousOn (fun s ↦ -2 * A s) (Set.Icc 0 T) := continuousOn_const.mul hA_cont
    have hdiff : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun u ↦ B' u - B u) ((-2 * A s) • (B' s - B s)) (Set.Icc 0 T) s := by
      intro s hs
      refine (((hode' s hs).2.1).sub (hB_ode s hs)).congr_deriv ?_
      simp only [smul_eq_mul]
      ring
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
      Set.ordConnected_Icc hg hdiff ⟨hT, le_rfl⟩ ht
    rw [hBT', hBT, sub_self, smul_zero, sub_eq_zero] at hsol
    exact hsol
  refine ⟨hB_eq, fun t ht ↦ ?_⟩
  have hdiff : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun u ↦ C' u - C u) ((0 : ℝ) • (C' s - C s)) (Set.Icc 0 T) s := by
    intro s hs
    refine (((hode' s hs).2.2).sub (hC_ode s hs)).congr_deriv ?_
    rw [hB_eq hs, zero_smul, sub_self]
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    Set.ordConnected_Icc continuousOn_const hdiff ⟨hT, le_rfl⟩ ht
  rw [hCT', hCT, sub_self, smul_zero, sub_eq_zero] at hsol
  exact hsol

/-- Full uniqueness on `[0, T]` (`0 ≤ T`) of solutions `(A, B, C)` to `SatisfiesRiccatiSystem`. -/
theorem lemma1_unique_riccatiSystem (lam M M₂ δ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {a b c : ℝ → ℝ} {AT BT CT : ℝ} {A₁ B₁ C₁ A₂ B₂ C₂ : ℝ → ℝ}
    (h₁ : SatisfiesRiccatiSystem lam M M₂ δ T a b c AT BT CT A₁ B₁ C₁)
    (h₂ : SatisfiesRiccatiSystem lam M M₂ δ T a b c AT BT CT A₂ B₂ C₂) :
    Set.EqOn A₁ A₂ (Set.Icc 0 T) ∧ Set.EqOn B₁ B₂ (Set.Icc 0 T) ∧
      Set.EqOn C₁ C₂ (Set.Icc 0 T) := by
  have hA_eq : Set.EqOn A₁ A₂ (Set.Icc 0 T) :=
    lemma1_unique_riccati_A hT (fun t ht ↦ (h₁.1 t ht).1) (fun t ht ↦ (h₂.1 t ht).1)
      (h₁.2.1.trans h₂.2.1.symm)
  have hA₁_cont : ContinuousOn A₁ (Set.Icc 0 T) := fun t ht ↦ (h₁.1 t ht).1.continuousWithinAt
  have hB_eq : Set.EqOn B₁ B₂ (Set.Icc 0 T) := by
    intro t ht
    have hg : ContinuousOn (fun s ↦ -2 * A₁ s) (Set.Icc 0 T) := continuousOn_const.mul hA₁_cont
    have hdiff : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun u ↦ B₁ u - B₂ u)
          ((-2 * A₁ s) • (B₁ s - B₂ s)) (Set.Icc 0 T) s := by
      intro s hs
      refine (((h₁.1 s hs).2.1).sub ((h₂.1 s hs).2.1)).congr_deriv ?_
      rw [← hA_eq hs]
      simp only [smul_eq_mul]
      ring
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
      Set.ordConnected_Icc hg hdiff ⟨hT, le_rfl⟩ ht
    rw [h₁.2.2.1, h₂.2.2.1, sub_self, smul_zero, sub_eq_zero] at hsol
    exact hsol
  refine ⟨hA_eq, hB_eq, fun t ht ↦ ?_⟩
  have hdiff : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun u ↦ C₁ u - C₂ u) ((0 : ℝ) • (C₁ s - C₂ s)) (Set.Icc 0 T) s := by
    intro s hs
    refine (((h₁.1 s hs).2.2).sub ((h₂.1 s hs).2.2)).congr_deriv ?_
    rw [hA_eq hs, hB_eq hs, zero_smul, sub_self]
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    Set.ordConnected_Icc continuousOn_const hdiff ⟨hT, le_rfl⟩ ht
  rw [h₁.2.2.2, h₂.2.2.2, sub_self, smul_zero, sub_eq_zero] at hsol
  exact hsol

/-! ### 5. Finite-time blowup of the Riccati coefficient -/

/-- Explicit finite-time blowup for `a = 0`, `AT = 1`, `T = 1`: the rational profile
`A(t) = (2 * t - 1)⁻¹` solves `A' = -2 * A ^ 2` on `(1 / 2, ∞)` with `A(1) = 1`, blows up as
`t → (1 / 2)⁺` with `1 / 2 ∈ (0, 1)`, and no function satisfies the Riccati equation on `[0, 1]`
with `A(1) = 1` (hence no solution to `SatisfiesRiccatiSystem` exists on `[0, 1]`). -/
theorem remark1_riccati_finite_time_blowup :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ t ∈ Set.Ioi (1 / 2 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ (2 * s - 1)⁻¹)
        (-2 * ((2 * t - 1)⁻¹) ^ 2) (Set.Ioi (1 / 2)) t) ∧
    ((2 * (1 : ℝ) - 1)⁻¹ : ℝ) = 1 ∧
    Filter.Tendsto (fun t : ℝ ↦ |(2 * t - 1)⁻¹|)
      (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) Filter.atTop ∧
    (¬ ∃ A : ℝ → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt A (-(0 : ℝ) - 2 * A t ^ 2) (Set.Icc 0 1) t) ∧
      A 1 = 1) ∧
    (∀ (lam M M₂ δ : ℝ) (b c : ℝ → ℝ) (BT CT : ℝ) (A B C : ℝ → ℝ),
      ¬ SatisfiesRiccatiSystem lam M M₂ δ 1 (fun _ ↦ 0) b c 1 BT CT A B C) := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hsol_Ioi : ∀ t ∈ Set.Ioi (1 / 2 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ (2 * s - 1)⁻¹)
        (-2 * ((2 * t - 1)⁻¹) ^ 2) (Set.Ioi (1 / 2)) t := by
    intro t (ht : 1 / 2 < t)
    have hne : 2 * t - 1 ≠ 0 := by linarith
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
      refine (((hasDerivAt_id t).const_mul 2).sub_const 1).congr_deriv ?_
      ring
    refine (hd.inv hne).hasDerivWithinAt.congr_deriv ?_
    field_simp [hne]
  have hval1 : ((2 * (1 : ℝ) - 1)⁻¹ : ℝ) = 1 := by norm_num
  have hblow : Filter.Tendsto (fun t : ℝ ↦ |(2 * t - 1)⁻¹|)
      (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) Filter.atTop := by
    have hlin : Filter.Tendsto (fun t : ℝ ↦ 2 * t - 1)
        (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t : ℝ ↦ 2 * t - 1) (1 / 2) :=
          (continuousAt_id.const_mul 2).sub_const 1
        have hzero : (2 * (1 / 2 : ℝ) - 1 : ℝ) = 0 := by norm_num
        rw [← hzero]
        exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
      · exact eventually_mem_nhdsWithin.mono fun t (ht : 1 / 2 < t) ↦
          (by linarith : (0 : ℝ) < 2 * t - 1)
    refine (tendsto_inv_nhdsGT_zero.comp hlin).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun t (ht : 1 / 2 < t) ↦
      (abs_of_pos (inv_pos.mpr (by linarith))).symm
  have hno_A : ¬ ∃ A : ℝ → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt A (-(0 : ℝ) - 2 * A t ^ 2) (Set.Icc 0 1) t) ∧
      A 1 = 1 := by
    rintro ⟨A, hA, hA1⟩
    set Q : ℝ → ℝ := fun t ↦ 1 - A t * (2 * t - 1)
    have hA_cont : ContinuousOn A (Set.Icc 0 1) := fun t ht ↦ (hA t ht).continuousWithinAt
    have hg : ContinuousOn (fun t ↦ -2 * A t) (Set.Icc 0 1) := continuousOn_const.mul hA_cont
    have hQ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt Q ((-2 * A t) • Q t) (Set.Icc 0 1) t := by
      intro t ht
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ 2 * s - 1) 2 (Set.Icc 0 1) t := by
        refine (((hasDerivAt_id t).const_mul 2).sub_const 1).hasDerivWithinAt.congr_deriv ?_
        norm_num
      refine ((hasDerivWithinAt_const t (Set.Icc 0 1) 1).sub
        ((hA t ht).mul hlin)).congr_deriv ?_
      simp only [Q, smul_eq_mul]
      ring
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hone_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
      Set.ordConnected_Icc hg hQ_deriv hone_mem hhalf_mem
    have hQ1 : Q 1 = 0 := by
      simp only [Q, hA1]
      norm_num
    have hQhalf : Q (1 / 2) = 1 := by
      simp only [Q]
      norm_num
    rw [hQ1, smul_zero, hQhalf] at hsol
    exact one_ne_zero hsol
  refine ⟨hmem, hsol_Ioi, hval1, hblow, hno_A, fun lam M M₂ δ b c BT CT A B C hsys ↦ ?_⟩
  exact hno_A ⟨A, fun t ht ↦ (hsys.1 t ht).1, hsys.2.1⟩

/-! ### 6. Positive, symmetric, and exponential jump-density examples -/

/-- A nonnegative measurable function `pPlus : ℝ → ℝ` vanished on `(-∞, 0)` with unit integral
and finite second moment on `[0, ∞)` defines a jump density on `ℝ` whose first moment is
nonnegative. -/
theorem example1_positive_jumps {pPlus : ℝ → ℝ}
    (hp_meas : Measurable pPlus)
    (hp_nonneg : ∀ z : ℝ, 0 ≤ pPlus z)
    (hp_supp : ∀ z : ℝ, z < 0 → pPlus z = 0)
    (hp_int : ∫ z in Set.Ici (0 : ℝ), pPlus z = 1)
    (hp_mom2 : IntegrableOn (fun z : ℝ ↦ z ^ 2 * pPlus z) (Set.Ici 0)) :
    IsJumpDensity pPlus ∧ 0 ≤ jumpMoment1 pPlus := by
  have hind₁ : (Set.Ici (0 : ℝ)).indicator pPlus = pPlus := by
    ext z
    by_cases hz : 0 ≤ z
    · simp [hz]
    · simp [hz, hp_supp z (not_le.mp hz)]
  have hind₂ : (Set.Ici (0 : ℝ)).indicator (fun z : ℝ ↦ z ^ 2 * pPlus z) =
      fun z : ℝ ↦ z ^ 2 * pPlus z := by
    ext z
    by_cases hz : 0 ≤ z
    · simp [hz]
    · simp [hz, hp_supp z (not_le.mp hz)]
  have hint_full : ∫ z : ℝ, pPlus z = 1 := by
    calc
      ∫ z : ℝ, pPlus z = ∫ z : ℝ, (Set.Ici (0 : ℝ)).indicator pPlus z := by rw [hind₁]
      _ = ∫ z in Set.Ici (0 : ℝ), pPlus z := integral_indicator measurableSet_Ici
      _ = 1 := hp_int
  have hmom2_full : Integrable (fun z : ℝ ↦ z ^ 2 * pPlus z) := by
    rw [← hind₂]
    exact (integrable_indicator_iff measurableSet_Ici).mpr hp_mom2
  refine ⟨⟨hp_meas, hp_nonneg, hint_full, hmom2_full⟩, ?_⟩
  rw [jumpMoment1_def]
  refine integral_nonneg fun z ↦ ?_
  by_cases hz : 0 ≤ z
  · exact mul_nonneg hz (hp_nonneg z)
  · simp [hp_supp z (not_le.mp hz)]

private theorem integrable_symmetrize_helper {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ici 0)) :
    Integrable (fun z : ℝ ↦ (Set.Ici (0 : ℝ)).indicator f z +
      (Set.Iio (0 : ℝ)).indicator (fun w ↦ f (-w)) z) ∧
    ∫ z : ℝ, ((Set.Ici (0 : ℝ)).indicator f z +
      (Set.Iio (0 : ℝ)).indicator (fun w ↦ f (-w)) z) =
      2 * ∫ z in Set.Ici (0 : ℝ), f z := by
  have hpos : Integrable ((Set.Ici (0 : ℝ)).indicator f) :=
    (integrable_indicator_iff measurableSet_Ici).mpr hf
  have hIoi : Integrable ((Set.Ioi (0 : ℝ)).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (hf.congr_set_ae (Ioi_ae_eq_Ici (a := (0 : ℝ))))
  have hind_neg : (fun z : ℝ ↦ (Set.Iio (0 : ℝ)).indicator (fun w ↦ f (-w)) z) =
      fun z : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator f (-z) := by
    ext z
    by_cases hz : z < 0
    · have hposz : 0 < -z := neg_pos.mpr hz
      simp [hz, hposz]
    · have hnposz : ¬ (0 < -z) := not_lt.mpr (neg_nonpos.mpr (not_lt.mp hz))
      simp [hz, hnposz]
  have hneg : Integrable (fun z : ℝ ↦ (Set.Iio (0 : ℝ)).indicator (fun w ↦ f (-w)) z) := by
    rw [hind_neg]
    exact hIoi.comp_neg
  refine ⟨hpos.add hneg, ?_⟩
  rw [integral_add hpos hneg, integral_indicator measurableSet_Ici, hind_neg,
    integral_neg_eq_self, integral_indicator measurableSet_Ioi, ← integral_Ici_eq_integral_Ioi]
  ring

/-- Given a nonnegative measurable function `pPlus : ℝ → ℝ` with unit integral and finite second
moment on `[0, ∞)`, its symmetrization `pSym(z) = (1 / 2) * (if 0 ≤ z then pPlus z else pPlus (-z))`
is a jump density on `ℝ` with zero first moment `jumpMoment1 pSym = 0`. -/
theorem example1_symmetric_jumps {pPlus : ℝ → ℝ}
    (hp_meas : Measurable pPlus)
    (hp_nonneg : ∀ z : ℝ, 0 ≤ pPlus z)
    (hp_int : ∫ z in Set.Ici (0 : ℝ), pPlus z = 1)
    (hp_mom2 : IntegrableOn (fun z : ℝ ↦ z ^ 2 * pPlus z) (Set.Ici 0)) :
    IsJumpDensity (fun z : ℝ ↦ (1 / 2) * (if 0 ≤ z then pPlus z else pPlus (-z))) ∧
    jumpMoment1 (fun z : ℝ ↦ (1 / 2) * (if 0 ≤ z then pPlus z else pPlus (-z))) = 0 := by
  set pSym : ℝ → ℝ := fun z ↦ (1 / 2) * (if 0 ≤ z then pPlus z else pPlus (-z))
  have hpSym_meas : Measurable pSym :=
    measurable_const.mul (Measurable.ite measurableSet_Ici hp_meas (hp_meas.comp measurable_neg))
  have hpSym_nonneg : ∀ z : ℝ, 0 ≤ pSym z := by
    intro z
    dsimp only [pSym]
    split_ifs <;> exact mul_nonneg (by norm_num) (hp_nonneg _)
  have hpPlus_int : IntegrableOn pPlus (Set.Ici 0) := by
    by_contra hnot
    have hint := hp_int
    rw [integral_undef hnot] at hint
    exact zero_ne_one hint
  have hpSym_split : pSym = fun z : ℝ ↦
      (Set.Ici (0 : ℝ)).indicator (fun w ↦ (1 / 2) * pPlus w) z +
      (Set.Iio (0 : ℝ)).indicator (fun w ↦ (1 / 2) * pPlus (-w)) z := by
    ext z
    by_cases hz : 0 ≤ z
    · have hnlt : ¬ (z < 0) := not_lt.mpr hz
      simp [pSym, hz, hnlt]
    · have hlt : z < 0 := not_le.mp hz
      simp [pSym, hz, hlt]
  have h1 := integrable_symmetrize_helper (hpPlus_int.const_mul (1 / 2))
  have hpSym_int : ∫ z : ℝ, pSym z = 1 := by
    rw [hpSym_split, h1.2, integral_const_mul, hp_int]
    norm_num
  have hpSym_mom2_split : (fun z : ℝ ↦ z ^ 2 * pSym z) = fun z : ℝ ↦
      (Set.Ici (0 : ℝ)).indicator (fun w ↦ (1 / 2) * (w ^ 2 * pPlus w)) z +
      (Set.Iio (0 : ℝ)).indicator (fun w ↦ (1 / 2) * ((-w) ^ 2 * pPlus (-w))) z := by
    ext z
    by_cases hz : 0 ≤ z
    · have hnlt : ¬ (z < 0) := not_lt.mpr hz
      simp [pSym, hz, hnlt]
      ring
    · have hlt : z < 0 := not_le.mp hz
      simp [pSym, hz, hlt]
      ring
  have h2 := integrable_symmetrize_helper (hp_mom2.const_mul (1 / 2))
  have hpSym_mom2 : Integrable (fun z : ℝ ↦ z ^ 2 * pSym z) := by
    rw [hpSym_mom2_split]
    exact h2.1
  refine ⟨⟨hpSym_meas, hpSym_nonneg, hpSym_int, hpSym_mom2⟩, ?_⟩
  have hpSym_even : ∀ z : ℝ, pSym (-z) = pSym z := by
    intro z
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have hnle : ¬ (0 ≤ z) := not_le.mpr hz
      have hneg_nonneg : 0 ≤ -z := (neg_pos.mpr hz).le
      simp [pSym, hnle, hneg_nonneg]
    · simp [pSym]
    · have hnonneg : 0 ≤ z := hz.le
      have hneg_nle : ¬ (0 ≤ -z) := not_le.mpr (neg_lt_zero.mpr hz)
      simp [pSym, hnonneg, hneg_nle]
  rw [jumpMoment1_def]
  have hneg : ∫ z : ℝ, z * pSym z = - ∫ z : ℝ, z * pSym z := by
    calc
      ∫ z : ℝ, z * pSym z
          = ∫ z : ℝ, (-z) * pSym (-z) :=
            (integral_neg_eq_self (fun z : ℝ ↦ z * pSym z) volume).symm
      _ = ∫ z : ℝ, -(z * pSym z) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [hpSym_even z, neg_mul]
      _ = - ∫ z : ℝ, z * pSym z := integral_neg _
  linarith

/-- Standard unit-rate exponential jump density supported on `[0, ∞)`: `exp (-z)` for `0 ≤ z` and
`0` for `z < 0`. -/
noncomputable def expJumpDensity (z : ℝ) : ℝ :=
  if 0 ≤ z then Real.exp (-z) else 0

/-- Explicit defining formula for `expJumpDensity`. -/
theorem expJumpDensity_def (z : ℝ) :
    expJumpDensity z = if 0 ≤ z then Real.exp (-z) else 0 := by
  rfl

private theorem expJumpDensity_hypotheses :
    Measurable expJumpDensity ∧
    (∀ z : ℝ, 0 ≤ expJumpDensity z) ∧
    (∀ z : ℝ, z < 0 → expJumpDensity z = 0) ∧
    (∫ z in Set.Ici (0 : ℝ), expJumpDensity z = 1) ∧
    IntegrableOn (fun z : ℝ ↦ z ^ 2 * expJumpDensity z) (Set.Ici 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite measurableSet_Ici continuous_neg.rexp.measurable measurable_const
  · intro z
    by_cases hz : 0 ≤ z
    · simp [expJumpDensity, hz, (Real.exp_pos (-z)).le]
    · simp [expJumpDensity, hz]
  · intro z hz
    simp [expJumpDensity, not_le.mpr hz]
  · rw [integral_Ici_eq_integral_Ioi]
    have hcongr : Set.EqOn expJumpDensity (fun z : ℝ ↦ Real.exp (-z)) (Set.Ioi 0) := by
      intro z (hz : 0 < z)
      simp [expJumpDensity, hz.le]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact integral_exp_neg_Ioi_zero
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hcongr : Set.EqOn (fun z : ℝ ↦ z ^ 2 * expJumpDensity z)
        (fun z : ℝ ↦ Real.exp (-z) * z ^ ((3 : ℝ) - 1)) (Set.Ioi 0) := by
      intro z (hz : 0 < z)
      have hpow : z ^ ((3 : ℝ) - 1) = z ^ 2 := by
        have h31 : (3 : ℝ) - 1 = (2 : ℕ) := by norm_num
        rw [h31, Real.rpow_natCast]
      simp [expJumpDensity, hz.le, hpow, mul_comm]
    exact (Real.GammaIntegral_convergent (s := 3) (by norm_num)).congr_fun
      hcongr.symm measurableSet_Ioi

/-- Explicit positive-jump density witness: `expJumpDensity` is a jump density with nonnegative
first moment. -/
theorem example1_exp_positive_jumps :
    IsJumpDensity expJumpDensity ∧ 0 ≤ jumpMoment1 expJumpDensity := by
  obtain ⟨hm, hn, hs, hi, hm2⟩ := expJumpDensity_hypotheses
  exact example1_positive_jumps hm hn hs hi hm2

/-- Explicit symmetric-jump density witness: the symmetrized exponential density
`z ↦ (1 / 2) * exp (-|z|)` is a jump density with zero first moment. -/
theorem example1_exp_symmetric_jumps :
    IsJumpDensity (fun z : ℝ ↦ (1 / 2) * (if 0 ≤ z then expJumpDensity z
      else expJumpDensity (-z))) ∧
    jumpMoment1 (fun z : ℝ ↦ (1 / 2) * (if 0 ≤ z then expJumpDensity z
      else expJumpDensity (-z))) = 0 := by
  obtain ⟨hm, hn, _, hi, hm2⟩ := expJumpDensity_hypotheses
  exact example1_symmetric_jumps hm hn hi hm2

end Papers.arxiv_2108_00244

end
