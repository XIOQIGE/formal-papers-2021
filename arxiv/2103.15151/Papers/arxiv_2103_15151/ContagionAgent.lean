module
/-
Source paper attribution (adapted work):
Authors: Daewa Kim and Annalisa Quaini.
Title: "A kinetic theory approach to model crowd dynamics with disease contagion",
arXiv:2103.15151 (arXiv:2103.15151v2), https://arxiv.org/abs/2103.15151.
Copyright (c) 2021 Daewa Kim and Annalisa Quaini, retained under CC BY 4.0:
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Microscopic Agent-Based Contagion Model in One Dimension

This module formalizes the one-dimensional microscopic agent-based disease contagion model from
Section 3 of Daewa Kim and Annalisa Quaini,
*"A kinetic theory approach to model crowd dynamics with disease contagion"*,
arXiv:2103.15151v2 (`crowd_dynamics_v2.tex`, lines 931–967 and
1088–1091).

For a group of `N` individuals on the line with positions `x_n(t)`, prescribed walking speeds
`v_n(t)` and walking directions `θ_n(t)`, and exposure levels `q_n(t) ∈ [0, 1]` (where
`q_n ∈ [0, 1)` represents a healthy or not-yet-spreading individual's exposure and `q_n = 1`
represents an individual in the spreading phase), the microscopic dynamics are governed by

$$\frac{\mathrm{d}x_n}{\mathrm{d}t} = v_n \cos\theta_n, \qquad
  \frac{\mathrm{d}q_n}{\mathrm{d}t} = \gamma \max\{q_n^* - q_n, 0\}, \qquad
  q_n^* = \frac{\sum_{m=1}^{N} \kappa_{n,m} q_m}{\sum_{m=1}^{N} \kappa_{n,m}},$$

weighted by the Cauchy interaction kernel

$$\kappa_{n,m} = \kappa(|x_n - x_m|) = \frac{R}{(|x_n - x_m|^2 + R^2)\pi}$$

with interaction radius `R > 0` and contagion strength `γ ≥ 0`.

## Main declarations

* `contagionKernel`, `pairwiseKernel`: the one-dimensional Cauchy
  interaction kernel `\eqref{kappa}` and pairwise agent weights, together with positivity,
  symmetry, strict decrease in mutual distance (`strictAntiOn_contagionKernel`), smoothness
  (`contDiff_contagionKernel`), global `1 / (π R²)`-Lipschitz continuity
  (`abs_contagionKernel_sub_le`), unit integral normalization (`integral_contagionKernel`), and
  the benchmark value `contagionKernel 1 2 = 1 / (5 * π)` (`contagionKernel_one_two`).
* `surroundingSickness`: the weighted average surrounding sickness level `q_n^*` in
  `\eqref{eq:diseasef}`, together with convex-hull bounds (`surroundingSickness_mem_Icc`),
  monotonicity (`surroundingSickness_mono`), and `1`-Lipschitz continuity in the sup norm
  (`abs_surroundingSickness_sub_le_norm`).
* `IsMicroContagionSolution`: solution predicate on `[a, b]` for the coupled position
  and exposure ODE system `\eqref{eq:diseasef}`.
* `exists_microContagionSolution`, `eqOn_of_isMicroContagionSolution`:
  global existence and uniqueness on `[0, T]` for continuous prescribed velocities via weighted
  Picard contraction and Grönwall uniqueness.
* Qualitative properties of `\eqref{eq:diseasef}` on `[0, T]`:
  * `exposure_eq_init_of_gamma_zero`: stationary exposure when `γ = 0`.
  * `monotoneOn_exposure`: exposure is nondecreasing in time when `0 ≤ γ`.
  * `exposure_le_one_of_init_le_one`,
    `exposure_mem_Icc_of_init_mem_Icc`: forward invariance of `[0, 1]`.
  * `spreading_exposure_eq_one`: spreading agents (`q_n(0) = 1`) remain at
    `q_n(t) = 1`.
  * `healthy_exposure_mem_Ico`: healthy agents (`q_n(0) ∈ [0, 1)`) satisfy the
    exponential barrier `(1 - q_n(0)) e^{-γ t} ≤ 1 - q_n(t)` and remain in `[0, 1)` on `[0, T]`.
  * `exposure_le_of_gamma_le`: cooperative monotonicity of exposure with respect to
    contagion strength `γ₁ ≤ γ₂`.
  * `twoAgentStationaryExposure`,
    `isMicroContagionSolution_twoAgentStationary`,
    `twoAgentStationaryExposure_pos_and_lt_one`: explicit closed-form two-agent
    stationary witness (`N = 2`, `v = 0`, `q_0(0) = 0`, `q_1(0) = 1`) exhibiting strict exposure
    growth for `0 < γ`.

## Source correspondence

* `crowd_dynamics_v2.tex` (`arXiv:2103.15151v2`), Section 3: equations `\label{eq:diseasef}`
  (line 945) and `\label{kappa}`
  (line 955), qualitative discussion on lines 934–966, and benchmark parameter choice `R = 1` at
  distance `2` on lines 958–959 and 1089–1090.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_15151

open MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

/-! ### 1. Cauchy Contagion Interaction Kernel -/

section ContagionKernel

/-- One-dimensional Cauchy contagion interaction kernel
`κ(r) = R / ((r² + R²) π)` parametrized by interaction distance `R`. -/
noncomputable def contagionKernel (R r : ℝ) : ℝ :=
  R / ((r ^ 2 + R ^ 2) * Real.pi)

/-- Definitional expansion of `contagionKernel`. -/
theorem contagionKernel_def (R r : ℝ) :
    contagionKernel R r = R / ((r ^ 2 + R ^ 2) * Real.pi) :=
  rfl

/-- For `0 < R`, the contagion kernel is strictly positive everywhere. -/
theorem contagionKernel_pos {R : ℝ} (hR : 0 < R) (r : ℝ) :
    0 < contagionKernel R r := by
  rw [contagionKernel_def]
  positivity

/-- For `0 ≤ R`, the contagion kernel is nonnegative everywhere. -/
theorem contagionKernel_nonneg {R : ℝ} (hR : 0 ≤ R) (r : ℝ) :
    0 ≤ contagionKernel R r := by
  rw [contagionKernel_def]
  positivity

@[simp, grind =]
theorem contagionKernel_neg (R r : ℝ) :
    contagionKernel R (-r) = contagionKernel R r := by
  simp [contagionKernel_def]

@[simp, grind =]
theorem contagionKernel_abs (R r : ℝ) :
    contagionKernel R |r| = contagionKernel R r := by
  simp [contagionKernel_def]

/-- Value of the contagion kernel at zero distance for `0 < R`. -/
theorem contagionKernel_zero {R : ℝ} (hR : 0 < R) :
    contagionKernel R 0 = 1 / (Real.pi * R) := by
  have hne : R ≠ 0 := hR.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [contagionKernel_def]
  field_simp
  ring

/-- The contagion kernel attains its global maximum `1 / (π R)` at zero distance for `0 < R`. -/
theorem contagionKernel_le_zero {R : ℝ} (hR : 0 < R) (r : ℝ) :
    contagionKernel R r ≤ 1 / (Real.pi * R) := by
  rw [← contagionKernel_zero hR, contagionKernel_def, contagionKernel_def]
  have hden₀ : 0 < (0 ^ 2 + R ^ 2) * Real.pi := by positivity
  have hle : (0 ^ 2 + R ^ 2) * Real.pi ≤ (r ^ 2 + R ^ 2) * Real.pi :=
    mul_le_mul_of_nonneg_right (by linarith [sq_nonneg r]) Real.pi_pos.le
  exact div_le_div_of_nonneg_left hR.le hden₀ hle

/-- For `0 < R`, the contagion kernel is strictly decreasing in mutual distance on `[0, ∞)`. -/
theorem strictAntiOn_contagionKernel {R : ℝ} (hR : 0 < R) :
    StrictAntiOn (contagionKernel R) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ _ hlt
  rw [contagionKernel_def, contagionKernel_def]
  have hr₁_nonneg : 0 ≤ r₁ := hr₁
  have hsq : r₁ ^ 2 < r₂ ^ 2 := sq_lt_sq.mpr (by
    rwa [abs_of_nonneg hr₁_nonneg, abs_of_nonneg (hr₁_nonneg.trans hlt.le)])
  have hden₁ : 0 < (r₁ ^ 2 + R ^ 2) * Real.pi := by positivity
  have hden_lt : (r₁ ^ 2 + R ^ 2) * Real.pi < (r₂ ^ 2 + R ^ 2) * Real.pi :=
    mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  exact div_lt_div_of_pos_left hR hden₁ hden_lt

/-- For `0 < R`, the contagion kernel is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_contagionKernel {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ⊤ (contagionKernel R) := by
  rw [funext (contagionKernel_def R)]
  refine contDiff_const.div (((contDiff_id.pow 2).add contDiff_const).mul contDiff_const) ?_
  intro r
  positivity

/-- For `0 < R`, the contagion kernel is continuous on `ℝ`. -/
theorem continuous_contagionKernel {R : ℝ} (hR : 0 < R) :
    Continuous (contagionKernel R) :=
  (contDiff_contagionKernel hR).continuous

/-- Global Lipschitz bound for `contagionKernel R` (`0 < R`):
`|κ(r₁) - κ(r₂)| ≤ (1 / (π R²)) |r₁ - r₂|`. -/
theorem abs_contagionKernel_sub_le {R : ℝ} (hR : 0 < R) (r₁ r₂ : ℝ) :
    |contagionKernel R r₁ - contagionKernel R r₂| ≤
      (1 / (Real.pi * R ^ 2)) * |r₁ - r₂| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd₁ : 0 < r₁ ^ 2 + R ^ 2 := by positivity
  have hd₂ : 0 < r₂ ^ 2 + R ^ 2 := by positivity
  have habs : |R ^ 3 * (r₂ + r₁)| ≤ (r₁ ^ 2 + R ^ 2) * (r₂ ^ 2 + R ^ 2) := by
    rw [abs_le]
    constructor
    · have hid : (r₁ ^ 2 + R ^ 2) * (r₂ ^ 2 + R ^ 2) + R ^ 3 * (r₂ + r₁) =
          (r₁ * r₂) ^ 2 + R ^ 2 * (r₁ + R / 2) ^ 2 + R ^ 2 * (r₂ + R / 2) ^ 2 +
            R ^ 4 / 2 := by ring
      have hnn : 0 ≤ (r₁ * r₂) ^ 2 + R ^ 2 * (r₁ + R / 2) ^ 2 +
          R ^ 2 * (r₂ + R / 2) ^ 2 + R ^ 4 / 2 := by positivity
      linarith
    · have hid : (r₁ ^ 2 + R ^ 2) * (r₂ ^ 2 + R ^ 2) - R ^ 3 * (r₂ + r₁) =
          (r₁ * r₂) ^ 2 + R ^ 2 * (r₁ - R / 2) ^ 2 + R ^ 2 * (r₂ - R / 2) ^ 2 +
            R ^ 4 / 2 := by ring
      have hnn : 0 ≤ (r₁ * r₂) ^ 2 + R ^ 2 * (r₁ - R / 2) ^ 2 +
          R ^ 2 * (r₂ - R / 2) ^ 2 + R ^ 4 / 2 := by positivity
      linarith
  have hsub : contagionKernel R r₁ - contagionKernel R r₂ =
      R ^ 3 * (r₂ + r₁) * (r₂ - r₁) /
        (R ^ 2 * ((r₁ ^ 2 + R ^ 2) * (r₂ ^ 2 + R ^ 2) * Real.pi)) := by
    rw [contagionKernel_def, contagionKernel_def]
    field_simp
    ring
  have hden_pos : 0 < R ^ 2 * ((r₁ ^ 2 + R ^ 2) * (r₂ ^ 2 + R ^ 2) * Real.pi) := by positivity
  rw [hsub, abs_div, abs_mul, abs_of_pos hden_pos, abs_sub_comm r₂ r₁]
  calc
    |R ^ 3 * (r₂ + r₁)| * |r₁ - r₂| /
        (R ^ 2 * ((r₁ ^ 2 + R ^ 2) * (r₂ ^ 2 + R ^ 2) * Real.pi))
      ≤ ((r₁ ^ 2 + R ^ 2) * (r₂ ^ 2 + R ^ 2)) * |r₁ - r₂| /
          (R ^ 2 * ((r₁ ^ 2 + R ^ 2) * (r₂ ^ 2 + R ^ 2) * Real.pi)) := by
        gcongr
    _ = (1 / (Real.pi * R ^ 2)) * |r₁ - r₂| := by
        field_simp

private lemma contagionKernel_eq_cauchyPDFReal {R : ℝ} (hR : 0 < R) (z : ℝ) :
    contagionKernel R z = ProbabilityTheory.cauchyPDFReal 0 (Real.toNNReal R) z := by
  rw [contagionKernel_def, ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal R hR.le]
  simp only [sub_zero]
  field_simp

/-- For `0 < R`, `z ↦ contagionKernel R |z|` is integrable on `ℝ`. -/
theorem integrable_contagionKernel {R : ℝ} (hR : 0 < R) :
    Integrable (fun z : ℝ ↦ contagionKernel R |z|) := by
  have heq : (fun z : ℝ ↦ contagionKernel R |z|) =
      ProbabilityTheory.cauchyPDFReal 0 (Real.toNNReal R) := by
    ext z
    rw [contagionKernel_abs, contagionKernel_eq_cauchyPDFReal hR]
  rw [heq]
  exact ProbabilityTheory.integrable_cauchyPDFReal 0

/-- Cauchy normalization of the contagion kernel for `0 < R`:
`∫ z : ℝ, contagionKernel R |z| = 1`. -/
theorem integral_contagionKernel {R : ℝ} (hR : 0 < R) :
    (∫ z : ℝ, contagionKernel R |z|) = 1 := by
  have hne : Real.toNNReal R ≠ 0 := (Real.toNNReal_pos.mpr hR).ne'
  have heq : (fun z : ℝ ↦ contagionKernel R |z|) =
      ProbabilityTheory.cauchyPDFReal 0 (Real.toNNReal R) := by
    ext z
    rw [contagionKernel_abs, contagionKernel_eq_cauchyPDFReal hR]
  rw [heq]
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 hne

/-- Benchmark value of the contagion kernel at `R = 1` m and mutual distance `r = 2` m
(about `6` ft), yielding `1 / (5 π)`. -/
theorem contagionKernel_one_two :
    contagionKernel 1 2 = 1 / (5 * Real.pi) := by
  rw [contagionKernel_def]
  norm_num

/-- Pairwise contagion weight `κ_{n,m} = κ(|x_n - x_m|)` between agents `n` and `m`. -/
noncomputable def pairwiseKernel {N : ℕ} (R : ℝ) (x : Fin N → ℝ) (n m : Fin N) : ℝ :=
  contagionKernel R |x n - x m|

/-- Definitional expansion of `pairwiseKernel`. -/
theorem pairwiseKernel_def {N : ℕ} (R : ℝ) (x : Fin N → ℝ) (n m : Fin N) :
    pairwiseKernel R x n m = contagionKernel R |x n - x m| :=
  rfl

/-- Symmetry of the pairwise contagion weight: `κ_{n,m} = κ_{m,n}`. -/
theorem pairwiseKernel_symm {N : ℕ} (R : ℝ) (x : Fin N → ℝ) (n m : Fin N) :
    pairwiseKernel R x n m = pairwiseKernel R x m n := by
  rw [pairwiseKernel_def, pairwiseKernel_def, abs_sub_comm]

/-- Strict positivity of every pairwise contagion weight for `0 < R`. -/
theorem pairwiseKernel_pos {N : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin N → ℝ) (n m : Fin N) :
    0 < pairwiseKernel R x n m :=
  contagionKernel_pos hR |x n - x m|

/-- Diagonal value of the pairwise contagion weight: `κ_{n,n} = 1 / (π R)` for `0 < R`. -/
theorem pairwiseKernel_self {N : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin N → ℝ) (n : Fin N) :
    pairwiseKernel R x n n = 1 / (Real.pi * R) := by
  rw [pairwiseKernel_def, sub_self, abs_zero, contagionKernel_zero hR]

/-- Upper bound `κ_{n,m} ≤ 1 / (π R)` on every pairwise contagion weight for `0 < R`. -/
theorem pairwiseKernel_le_self {N : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin N → ℝ) (n m : Fin N) :
    pairwiseKernel R x n m ≤ 1 / (Real.pi * R) := by
  rw [pairwiseKernel_def]
  exact contagionKernel_le_zero hR |x n - x m|

/-- Continuity of `x ↦ pairwiseKernel R x n m` on `Fin N → ℝ` for `0 < R`. -/
theorem continuous_pairwiseKernel {N : ℕ} {R : ℝ} (hR : 0 < R) (n m : Fin N) :
    Continuous (fun x : Fin N → ℝ ↦ pairwiseKernel R x n m) := by
  refine (continuous_contagionKernel hR).comp ?_
  exact ((continuous_apply n).sub (continuous_apply m)).abs

end ContagionKernel

/-! ### 2. Weighted Surrounding Sickness Level `q_n^*` -/

section SurroundingSickness

/-- Weighted average surrounding sickness level around agent `n`:
`q_n^* = (∑ m, κ_{n,m} q_m) / (∑ m, κ_{n,m})`. -/
noncomputable def surroundingSickness {N : ℕ} (R : ℝ) (x q : Fin N → ℝ) (n : Fin N) : ℝ :=
  (∑ m : Fin N, pairwiseKernel R x n m * q m) / (∑ m : Fin N, pairwiseKernel R x n m)

/-- Definitional expansion of `surroundingSickness`. -/
theorem surroundingSickness_def {N : ℕ} (R : ℝ) (x q : Fin N → ℝ) (n : Fin N) :
    surroundingSickness R x q n =
      (∑ m : Fin N, pairwiseKernel R x n m * q m) / (∑ m : Fin N, pairwiseKernel R x n m) :=
  rfl

/-- Lower bound `1 / (π R) ≤ ∑ m, κ_{n,m}` on the normalization denominator from the self-weight
`m = n` when `0 < R`. -/
theorem one_div_le_sum_pairwiseKernel {N : ℕ} {R : ℝ} (hR : 0 < R)
    (x : Fin N → ℝ) (n : Fin N) :
    1 / (Real.pi * R) ≤ ∑ m : Fin N, pairwiseKernel R x n m := by
  rw [← pairwiseKernel_self hR x n]
  exact Finset.single_le_sum (fun m _ ↦ (pairwiseKernel_pos hR x n m).le) (Finset.mem_univ n)

/-- Strict positivity `0 < ∑ m, κ_{n,m}` of the normalization denominator for `0 < R`. -/
theorem sum_pairwiseKernel_pos {N : ℕ} {R : ℝ} (hR : 0 < R)
    (x : Fin N → ℝ) (n : Fin N) :
    0 < ∑ m : Fin N, pairwiseKernel R x n m := by
  have hpos : 0 < 1 / (Real.pi * R) := by positivity
  exact hpos.trans_le (one_div_le_sum_pairwiseKernel hR x n)

/-- If every agent's exposure is at least `c`, then `c ≤ q_n^*`. -/
theorem le_surroundingSickness_of_forall_le {N : ℕ} {R c : ℝ} (hR : 0 < R)
    {x q : Fin N → ℝ} (hq : ∀ m, c ≤ q m) (n : Fin N) :
    c ≤ surroundingSickness R x q n := by
  rw [surroundingSickness_def, le_div_iff₀ (sum_pairwiseKernel_pos hR x n)]
  calc
    c * ∑ m : Fin N, pairwiseKernel R x n m
      = ∑ m : Fin N, pairwiseKernel R x n m * c := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ mul_comm c _
    _ ≤ ∑ m : Fin N, pairwiseKernel R x n m * q m := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hq m) (pairwiseKernel_pos hR x n m).le

/-- If every agent's exposure is at most `c`, then `q_n^* ≤ c`. -/
theorem surroundingSickness_le_of_forall_le {N : ℕ} {R c : ℝ} (hR : 0 < R)
    {x q : Fin N → ℝ} (hq : ∀ m, q m ≤ c) (n : Fin N) :
    surroundingSickness R x q n ≤ c := by
  rw [surroundingSickness_def, div_le_iff₀ (sum_pairwiseKernel_pos hR x n)]
  calc
    ∑ m : Fin N, pairwiseKernel R x n m * q m
      ≤ ∑ m : Fin N, pairwiseKernel R x n m * c := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hq m) (pairwiseKernel_pos hR x n m).le
    _ = c * ∑ m : Fin N, pairwiseKernel R x n m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ c

/-- If every agent's exposure lies in `[a, b]`, then `q_n^* ∈ [a, b]`. -/
theorem surroundingSickness_mem_Icc {N : ℕ} {R a b : ℝ} (hR : 0 < R)
    {x q : Fin N → ℝ} (hq : ∀ m, q m ∈ Set.Icc a b) (n : Fin N) :
    surroundingSickness R x q n ∈ Set.Icc a b :=
  ⟨le_surroundingSickness_of_forall_le hR (fun m ↦ (hq m).1) n,
    surroundingSickness_le_of_forall_le hR (fun m ↦ (hq m).2) n⟩

/-- Constant exposure profiles are preserved by `surroundingSickness`. -/
@[simp]
theorem surroundingSickness_const {N : ℕ} {R : ℝ} (hR : 0 < R)
    (x : Fin N → ℝ) (c : ℝ) (n : Fin N) :
    surroundingSickness R x (fun _ ↦ c) n = c :=
  le_antisymm (surroundingSickness_le_of_forall_le hR (fun _ ↦ le_rfl) n)
    (le_surroundingSickness_of_forall_le hR (fun _ ↦ le_rfl) n)

/-- Pointwise monotonicity of `surroundingSickness` in the exposure profile `q`. -/
theorem surroundingSickness_mono {N : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin N → ℝ)
    {q₁ q₂ : Fin N → ℝ} (hq : q₁ ≤ q₂) (n : Fin N) :
    surroundingSickness R x q₁ n ≤ surroundingSickness R x q₂ n := by
  rw [surroundingSickness_def, surroundingSickness_def]
  refine div_le_div_of_nonneg_right ?_ (sum_pairwiseKernel_pos hR x n).le
  refine Finset.sum_le_sum fun m _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hq m) (pairwiseKernel_pos hR x n m).le

/-- `surroundingSickness` is `1`-Lipschitz in `q` with respect to the `L^∞` norm on `Fin N → ℝ`. -/
theorem abs_surroundingSickness_sub_le_norm {N : ℕ} {R : ℝ} (hR : 0 < R)
    (x q₁ q₂ : Fin N → ℝ) (n : Fin N) :
    |surroundingSickness R x q₁ n - surroundingSickness R x q₂ n| ≤ ‖q₁ - q₂‖ := by
  have hden : 0 < ∑ m : Fin N, pairwiseKernel R x n m := sum_pairwiseKernel_pos hR x n
  have hsub : surroundingSickness R x q₁ n - surroundingSickness R x q₂ n =
      (∑ m : Fin N, pairwiseKernel R x n m * (q₁ m - q₂ m)) /
        (∑ m : Fin N, pairwiseKernel R x n m) := by
    rw [surroundingSickness_def, surroundingSickness_def, ← sub_div, ← Finset.sum_sub_distrib]
    refine congrArg (· / ∑ m : Fin N, pairwiseKernel R x n m) ?_
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsub, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc
    |∑ m : Fin N, pairwiseKernel R x n m * (q₁ m - q₂ m)|
      ≤ ∑ m : Fin N, |pairwiseKernel R x n m * (q₁ m - q₂ m)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m : Fin N, pairwiseKernel R x n m * |q₁ m - q₂ m| := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [abs_mul, abs_of_pos (pairwiseKernel_pos hR x n m)]
    _ ≤ ∑ m : Fin N, pairwiseKernel R x n m * ‖q₁ - q₂‖ := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (pairwiseKernel_pos hR x n m).le
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) m
    _ = ‖q₁ - q₂‖ * ∑ m : Fin N, pairwiseKernel R x n m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ ‖q₁ - q₂‖

/-- Joint continuity of `(x, q) ↦ surroundingSickness R x q n` for `0 < R`. -/
theorem continuous_surroundingSickness {N : ℕ} {R : ℝ} (hR : 0 < R) (n : Fin N) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ surroundingSickness R p.1 p.2 n) := by
  have hp : ∀ m : Fin N, Continuous (fun x : Fin N → ℝ ↦ pairwiseKernel R x n m) :=
    fun m ↦ continuous_pairwiseKernel hR n m
  have hnum : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      ∑ m : Fin N, pairwiseKernel R p.1 n m * p.2 m) := by fun_prop
  have hden : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      ∑ m : Fin N, pairwiseKernel R p.1 n m) := by fun_prop
  exact hnum.div hden fun p ↦ (sum_pairwiseKernel_pos hR p.1 n).ne'

end SurroundingSickness

/-! ### 3. Microscopic Agent-Based Contagion ODE System -/

section MicroODE

/-- Solution predicate on `[a, b]` for the one-dimensional microscopic crowd contagion ODE system
`x_n'(t) = v_n(t) cos θ_n(t)` and `q_n'(t) = γ max(q_n^*(t) - q_n(t), 0)`. -/
structure IsMicroContagionSolution {N : ℕ} (R γ : ℝ) (v θ : ℝ → Fin N → ℝ)
    (x q : ℝ → Fin N → ℝ) (a b : ℝ) : Prop where
  /-- Each agent's horizontal position has derivative `v_n(t) cos θ_n(t)` within `[a, b]`. -/
  hasDerivWithinAt_pos : ∀ t ∈ Set.Icc a b, ∀ n : Fin N,
    HasDerivWithinAt (fun s ↦ x s n) (v t n * Real.cos (θ t n)) (Set.Icc a b) t
  /-- Each agent's exposure has derivative `γ max(q_n^*(t) - q_n(t), 0)` within `[a, b]`. -/
  hasDerivWithinAt_exposure : ∀ t ∈ Set.Icc a b, ∀ n : Fin N,
    HasDerivWithinAt (fun s ↦ q s n)
      (γ * max (surroundingSickness R (x t) (q t) n - q t n) 0) (Set.Icc a b) t

/-- Construct `IsMicroContagionSolution` from ambient `HasDerivAt` derivatives on `[a, b]`. -/
theorem IsMicroContagionSolution.of_hasDerivAt {N : ℕ} {R γ a b : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (hx : ∀ t ∈ Set.Icc a b, ∀ n : Fin N,
      HasDerivAt (fun s ↦ x s n) (v t n * Real.cos (θ t n)) t)
    (hq : ∀ t ∈ Set.Icc a b, ∀ n : Fin N,
      HasDerivAt (fun s ↦ q s n)
        (γ * max (surroundingSickness R (x t) (q t) n - q t n) 0) t) :
    IsMicroContagionSolution R γ v θ x q a b :=
  ⟨fun t ht n ↦ (hx t ht n).hasDerivWithinAt,
    fun t ht n ↦ (hq t ht n).hasDerivWithinAt⟩

/-- Coordinatewise continuity of `x` on `[a, b]` for any microscopic contagion solution. -/
theorem IsMicroContagionSolution.continuousOn_pos_coord {N : ℕ} {R γ a b : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (h : IsMicroContagionSolution R γ v θ x q a b) (n : Fin N) :
    ContinuousOn (fun t ↦ x t n) (Set.Icc a b) :=
  fun t ht ↦ (h.hasDerivWithinAt_pos t ht n).continuousWithinAt

/-- Coordinatewise continuity of `q` on `[a, b]` for any microscopic contagion solution. -/
theorem IsMicroContagionSolution.continuousOn_exposure_coord {N : ℕ} {R γ a b : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (h : IsMicroContagionSolution R γ v θ x q a b) (n : Fin N) :
    ContinuousOn (fun t ↦ q t n) (Set.Icc a b) :=
  fun t ht ↦ (h.hasDerivWithinAt_exposure t ht n).continuousWithinAt

/-- Continuity of the position trajectory `x` on `[a, b]`. -/
theorem IsMicroContagionSolution.continuousOn_pos {N : ℕ} {R γ a b : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (h : IsMicroContagionSolution R γ v θ x q a b) :
    ContinuousOn x (Set.Icc a b) :=
  continuousOn_pi.mpr h.continuousOn_pos_coord

/-- Continuity of the exposure trajectory `q` on `[a, b]`. -/
theorem IsMicroContagionSolution.continuousOn_exposure {N : ℕ} {R γ a b : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (h : IsMicroContagionSolution R γ v θ x q a b) :
    ContinuousOn q (Set.Icc a b) :=
  continuousOn_pi.mpr h.continuousOn_exposure_coord

/-- Interior `HasDerivAt` for agent `n`'s position at any `t ∈ Set.Ioo a b`. -/
theorem IsMicroContagionSolution.hasDerivAt_pos_of_mem_Ioo {N : ℕ} {R γ a b : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (h : IsMicroContagionSolution R γ v θ x q a b) {t : ℝ} (ht : t ∈ Set.Ioo a b) (n : Fin N) :
    HasDerivAt (fun s ↦ x s n) (v t n * Real.cos (θ t n)) t :=
  (h.hasDerivWithinAt_pos t (Set.Ioo_subset_Icc_self ht) n).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Interior `HasDerivAt` for agent `n`'s exposure at any `t ∈ Set.Ioo a b`. -/
theorem IsMicroContagionSolution.hasDerivAt_exposure_of_mem_Ioo {N : ℕ} {R γ a b : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (h : IsMicroContagionSolution R γ v θ x q a b) {t : ℝ} (ht : t ∈ Set.Ioo a b) (n : Fin N) :
    HasDerivAt (fun s ↦ q s n)
      (γ * max (surroundingSickness R (x t) (q t) n - q t n) 0) t :=
  (h.hasDerivWithinAt_exposure t (Set.Ioo_subset_Icc_self ht) n).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-! #### Weighted Picard Construction & Uniqueness on `[0, T]` -/

private noncomputable def exposureField {N : ℕ} (R γ : ℝ) (x : Fin N → ℝ)
    (q : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ γ * max (surroundingSickness R x q n - q n) 0

private lemma exposureField_zero {N : ℕ} {R : ℝ} (hR : 0 < R) (γ : ℝ) (x : Fin N → ℝ) :
    exposureField R γ x 0 = 0 := by
  ext n
  have h0 : (0 : Fin N → ℝ) = fun _ ↦ 0 := rfl
  simp [exposureField, h0, surroundingSickness_const hR]

private lemma norm_exposureField_sub_le {N : ℕ} {R : ℝ} (hR : 0 < R) (γ : ℝ)
    (x q₁ q₂ : Fin N → ℝ) :
    ‖exposureField R γ x q₁ - exposureField R γ x q₂‖ ≤ (2 * |γ|) * ‖q₁ - q₂‖ := by
  refine pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun n ↦ ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs, exposureField, ← mul_sub, abs_mul]
  have hmax : |max (surroundingSickness R x q₁ n - q₁ n) 0 -
        max (surroundingSickness R x q₂ n - q₂ n) 0| ≤
      |(surroundingSickness R x q₁ n - q₁ n) - (surroundingSickness R x q₂ n - q₂ n)| := by
    rw [abs_le]
    constructor <;> grind
  have htri : |(surroundingSickness R x q₁ n - q₁ n) - (surroundingSickness R x q₂ n - q₂ n)| ≤
      |surroundingSickness R x q₁ n - surroundingSickness R x q₂ n| + |q₁ n - q₂ n| := by
    have heq : (surroundingSickness R x q₁ n - q₁ n) - (surroundingSickness R x q₂ n - q₂ n) =
        (surroundingSickness R x q₁ n - surroundingSickness R x q₂ n) - (q₁ n - q₂ n) := by ring
    rw [heq]
    exact abs_sub _ _
  have hqn : |q₁ n - q₂ n| ≤ ‖q₁ - q₂‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (q₁ - q₂) n
  have hs := abs_surroundingSickness_sub_le_norm hR x q₁ q₂ n
  calc
    |γ| * |max (surroundingSickness R x q₁ n - q₁ n) 0 -
        max (surroundingSickness R x q₂ n - q₂ n) 0|
      ≤ |γ| * (‖q₁ - q₂‖ + ‖q₁ - q₂‖) :=
        mul_le_mul_of_nonneg_left (hmax.trans (htri.trans (add_le_add hs hqn))) (abs_nonneg γ)
    _ = (2 * |γ|) * ‖q₁ - q₂‖ := by ring

private lemma lipschitzWith_exposureField {N : ℕ} {R : ℝ} (hR : 0 < R) (γ : ℝ)
    (x : Fin N → ℝ) :
    LipschitzWith (Real.toNNReal (2 * |γ|)) (exposureField R γ x) :=
  LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
    rw [Real.coe_toNNReal (2 * |γ|) (by positivity), dist_eq_norm, dist_eq_norm]
    exact norm_exposureField_sub_le hR γ x q₁ q₂

private noncomputable def weightedCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (q₀ : E) (u : ℝ →ᵇ E) (t : ℝ) : E :=
  q₀ + Real.cosh (2 * k * t) • u t

private lemma weightedCurve_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (q₀ : E) (u : ℝ →ᵇ E) (t : ℝ) :
    weightedCurve k q₀ u t = q₀ + Real.cosh (2 * k * t) • u t := rfl

private lemma continuous_weightedCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (q₀ : E) (u : ℝ →ᵇ E) :
    Continuous (weightedCurve k q₀ u) := by
  have hu : Continuous (⇑u) := u.continuous
  rw [funext (weightedCurve_def k q₀ u)]
  fun_prop

private noncomputable def timeDepPicardMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℝ → E → E) (k : ℝ) (q₀ : E) (u : ℝ →ᵇ E) (t : ℝ) : E :=
  (Real.cosh (2 * k * t))⁻¹ • ∫ s in (0 : ℝ)..t, W s (weightedCurve k q₀ u s)

private lemma exists_global_timeDep_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E → E} (hWc : Continuous (Function.uncurry W))
    {K : ℝ} (hK : 0 ≤ K) (hW0 : ∀ t, W t 0 = 0)
    (hWL : ∀ t y₁ y₂, ‖W t y₁ - W t y₂‖ ≤ K * ‖y₁ - y₂‖) (q₀ : E) :
    ∃ q : ℝ → E, q 0 = q₀ ∧ ∀ t, HasDerivAt q (W t (q t)) t := by
  set k : ℝ := K + 1
  have hk : 0 < k := by positivity
  have hWLk : ∀ t y₁ y₂, ‖W t y₁ - W t y₂‖ ≤ k * ‖y₁ - y₂‖ := fun t y₁ y₂ ↦
    (hWL t y₁ y₂).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hcont_map : ∀ u : ℝ →ᵇ E, Continuous (timeDepPicardMap W k q₀ u) := by
    intro u
    have hcomp : Continuous fun s ↦ W s (weightedCurve k q₀ u s) :=
      hWc.comp (continuous_id.prodMk (continuous_weightedCurve k q₀ u))
    have hint : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, W s (weightedCurve k q₀ u s) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hcomp.intervalIntegrable a b) 0
    have hinv : Continuous fun t : ℝ ↦ (Real.cosh (2 * k * t))⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun t ↦ (Real.cosh_pos _).ne'
    exact hinv.smul hint
  have hnorm_map : ∀ (u : ℝ →ᵇ E) (t : ℝ),
      ‖timeDepPicardMap W k q₀ u t‖ ≤ (k * ‖q₀‖ + k * ‖u‖) / (2 * k) := by
    intro u t
    have hCnn : 0 ≤ k * ‖q₀‖ + k * ‖u‖ := by positivity
    have hbound : ∀ s : ℝ,
        ‖W s (weightedCurve k q₀ u s)‖ ≤ (k * ‖q₀‖ + k * ‖u‖) * Real.cosh (2 * k * s) := by
      intro s
      have hsub0 : ‖W s (weightedCurve k q₀ u s)‖ ≤ k * ‖weightedCurve k q₀ u s‖ := by
        simpa [hW0 s] using hWLk s (weightedCurve k q₀ u s) 0
      have hw : ‖weightedCurve k q₀ u s‖ ≤ ‖q₀‖ + Real.cosh (2 * k * s) * ‖u‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        rw [norm_smul, Real.norm_of_nonneg (Real.cosh_pos _).le]
        exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm s) (Real.cosh_pos _).le
      have h1 : 1 ≤ Real.cosh (2 * k * s) := Real.one_le_cosh _
      calc
        ‖W s (weightedCurve k q₀ u s)‖
          ≤ k * (‖q₀‖ + Real.cosh (2 * k * s) * ‖u‖) :=
            hsub0.trans (mul_le_mul_of_nonneg_left hw hk.le)
        _ ≤ k * (Real.cosh (2 * k * s) * ‖q₀‖ + Real.cosh (2 * k * s) * ‖u‖) := by
            gcongr
            simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg q₀)
        _ = (k * ‖q₀‖ + k * ‖u‖) * Real.cosh (2 * k * s) := by ring
    have hstep : ‖∫ s in (0 : ℝ)..t, W s (weightedCurve k q₀ u s)‖ ≤
        (k * ‖q₀‖ + k * ‖u‖) * Real.cosh (2 * k * t) / (2 * k) :=
      (TauCeti.norm_intervalIntegral_le_cosh (by positivity) hCnn t (.of_forall hbound)).trans_eq
        (by rw [abs_of_pos (by positivity)])
    have hcosh : 0 < Real.cosh (2 * k * t) := Real.cosh_pos _
    rw [timeDepPicardMap, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcosh),
      inv_mul_le_iff₀ hcosh]
    refine hstep.trans_eq ?_
    field_simp
  let P : (ℝ →ᵇ E) → (ℝ →ᵇ E) := fun u ↦
    BoundedContinuousFunction.ofNormedAddCommGroup (timeDepPicardMap W k q₀ u)
      (hcont_map u) _ (hnorm_map u)
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) P := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcast, BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    have hcosh : 0 < Real.cosh (2 * k * t) := Real.cosh_pos _
    have hi : ∀ u : ℝ →ᵇ E, ∀ a b : ℝ,
        IntervalIntegrable (fun s ↦ W s (weightedCurve k q₀ u s)) volume a b := fun u a b ↦
      (hWc.comp (continuous_id.prodMk (continuous_weightedCurve k q₀ u))).intervalIntegrable a b
    have hbound : ∀ s : ℝ,
        ‖W s (weightedCurve k q₀ u₁ s) - W s (weightedCurve k q₀ u₂ s)‖ ≤
          (k * dist u₁ u₂) * Real.cosh (2 * k * s) := by
      intro s
      have hdiff : weightedCurve k q₀ u₁ s - weightedCurve k q₀ u₂ s =
          Real.cosh (2 * k * s) • (u₁ s - u₂ s) := by
        simp [weightedCurve, smul_sub]
      have hu_le : ‖u₁ s - u₂ s‖ ≤ dist u₁ u₂ := by
        rw [← dist_eq_norm]
        exact u₁.dist_coe_le_dist s
      calc
        ‖W s (weightedCurve k q₀ u₁ s) - W s (weightedCurve k q₀ u₂ s)‖
          ≤ k * ‖weightedCurve k q₀ u₁ s - weightedCurve k q₀ u₂ s‖ := hWLk s _ _
        _ = k * (Real.cosh (2 * k * s) * ‖u₁ s - u₂ s‖) := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg (Real.cosh_pos _).le]
        _ ≤ k * (Real.cosh (2 * k * s) * dist u₁ u₂) := by gcongr
        _ = (k * dist u₁ u₂) * Real.cosh (2 * k * s) := by ring
    have hsub : ∫ s in (0 : ℝ)..t,
          (W s (weightedCurve k q₀ u₁ s) - W s (weightedCurve k q₀ u₂ s)) =
        (∫ s in (0 : ℝ)..t, W s (weightedCurve k q₀ u₁ s)) -
          ∫ s in (0 : ℝ)..t, W s (weightedCurve k q₀ u₂ s) :=
      intervalIntegral.integral_sub (hi u₁ 0 t) (hi u₂ 0 t)
    have hint := TauCeti.norm_intervalIntegral_le_cosh (F := fun s ↦
      W s (weightedCurve k q₀ u₁ s) - W s (weightedCurve k q₀ u₂ s))
      (by positivity) (mul_nonneg hk.le dist_nonneg) t (.of_forall hbound)
    rw [hsub, abs_of_pos (by positivity)] at hint
    change dist (timeDepPicardMap W k q₀ u₁ t) (timeDepPicardMap W k q₀ u₂ t) ≤
      1 / 2 * dist u₁ u₂
    rw [dist_eq_norm, timeDepPicardMap, timeDepPicardMap, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hcosh), inv_mul_le_iff₀ hcosh]
    refine hint.trans_eq ?_
    field_simp
  let uStar : ℝ →ᵇ E := ContractingWith.fixedPoint P hcontract
  have hfix : P uStar = uStar := ContractingWith.fixedPoint_isFixedPt hcontract
  let q : ℝ → E := weightedCurve k q₀ uStar
  have hq_int : ∀ t : ℝ, q t = q₀ + ∫ s in (0 : ℝ)..t, W s (q s) := by
    intro t
    have hpt := congrArg (fun w : ℝ →ᵇ E ↦ w t) hfix
    change timeDepPicardMap W k q₀ uStar t = uStar t at hpt
    simp only [timeDepPicardMap] at hpt
    rw [show q t = q₀ + Real.cosh (2 * k * t) • uStar t from rfl, ← hpt,
      smul_inv_smul₀ (Real.cosh_pos (2 * k * t)).ne']
  refine ⟨q, by simpa using hq_int 0, fun t ↦ ?_⟩
  have hcomp : Continuous fun s ↦ W s (q s) :=
    hWc.comp (continuous_id.prodMk (continuous_weightedCurve k q₀ uStar))
  have hprim : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, W s (q s)) (W t (q t)) t :=
    intervalIntegral.integral_hasDerivAt_right (hcomp.intervalIntegrable _ _)
      (hcomp.stronglyMeasurableAtFilter _ _) hcomp.continuousAt
  exact (hprim.const_add q₀).congr_of_eventuallyEq (.of_forall hq_int)

/-- **Global existence** on `[0, T]` for the one-dimensional microscopic crowd contagion ODE system
`IsMicroContagionSolution` with continuous prescribed velocity `t ↦ (n ↦ v t n * cos (θ t n))`. -/
theorem exists_microContagionSolution {N : ℕ} {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (γ : ℝ) {v θ : ℝ → Fin N → ℝ}
    (hv : ContinuousOn (fun t n ↦ v t n * Real.cos (θ t n)) (Set.Icc 0 T))
    (x₀ q₀ : Fin N → ℝ) :
    ∃ x q : ℝ → Fin N → ℝ,
      IsMicroContagionSolution R γ v θ x q 0 T ∧ x 0 = x₀ ∧ q 0 = q₀ := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min T t)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc 0 T := fun t ↦
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc 0 T, clamp t = t := fun t ht ↦ by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let vel : ℝ → Fin N → ℝ := fun t ↦ (fun s n ↦ v s n * Real.cos (θ s n)) (clamp t)
  have hvel_cont : Continuous vel := hv.comp_continuous hclamp_cont hclamp_mem
  let x : ℝ → Fin N → ℝ := fun t ↦ x₀ + ∫ s in (0 : ℝ)..t, vel s
  have hx₀ : x 0 = x₀ := by simp [x]
  have hx_cont : Continuous x :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hvel_cont.intervalIntegrable a b) 0)
  have hx_deriv : ∀ t ∈ Set.Icc 0 T, ∀ n : Fin N,
      HasDerivAt (fun s ↦ x s n) (v t n * Real.cos (θ t n)) t := by
    intro t ht
    have hd : HasDerivAt x (vel t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hvel_cont.intervalIntegrable 0 t)
        (hvel_cont.stronglyMeasurableAtFilter _ _) hvel_cont.continuousAt).const_add x₀
    have hvel_t : vel t = fun n ↦ v t n * Real.cos (θ t n) := by
      simp only [vel, hclamp_eq t ht]
    rw [hvel_t] at hd
    exact hasDerivAt_pi.mp hd
  let W : ℝ → (Fin N → ℝ) → (Fin N → ℝ) := fun t q ↦ exposureField R γ (x t) q
  have hWc : Continuous (Function.uncurry W) := by
    refine continuous_pi fun n ↦ ?_
    refine continuous_const.mul ?_
    refine (((continuous_surroundingSickness hR n).comp
      ((hx_cont.comp continuous_fst).prodMk continuous_snd)).sub
      ((continuous_apply n).comp continuous_snd)).max continuous_const
  obtain ⟨q, hq₀, hq_deriv⟩ := exists_global_timeDep_ode hWc (K := 2 * |γ|) (by positivity)
    (fun t ↦ exposureField_zero hR γ (x t))
    (fun t y₁ y₂ ↦ norm_exposureField_sub_le hR γ (x t) y₁ y₂) q₀
  refine ⟨x, q, IsMicroContagionSolution.of_hasDerivAt hx_deriv ?_, hx₀, hq₀⟩
  intro t _
  exact hasDerivAt_pi.mp (hq_deriv t)

private lemma eqOn_const_of_hasDerivWithinAt_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg_deriv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt g 0 (Set.Icc a b) s) :
    ∀ t ∈ Set.Icc a b, g t = g a := by
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun s hs ↦ (hg_deriv s hs).continuousWithinAt
  have hg_int : ∀ s ∈ interior (Set.Icc a b),
      HasDerivWithinAt g 0 (interior (Set.Icc a b)) s :=
    fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset
  have hmono : MonotoneOn g (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hg_int fun _ _ ↦ le_rfl
  have hanti : AntitoneOn g (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hg_int fun _ _ ↦ le_rfl
  intro t ht
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  exact le_antisymm (hanti ha_mem ht ht.1) (hmono ha_mem ht ht.1)

/-- **Uniqueness** on `[0, T]` for `IsMicroContagionSolution`: for `0 < R`, any two solutions on
`[0, T]` sharing the same initial state `(x(0), q(0))` agree everywhere on `[0, T]`. -/
theorem eqOn_of_isMicroContagionSolution {N : ℕ} {R γ T : ℝ} (hR : 0 < R)
    {v θ x₁ q₁ x₂ q₂ : ℝ → Fin N → ℝ}
    (h₁ : IsMicroContagionSolution R γ v θ x₁ q₁ 0 T)
    (h₂ : IsMicroContagionSolution R γ v θ x₂ q₂ 0 T)
    (hx₀ : x₁ 0 = x₂ 0) (hq₀ : q₁ 0 = q₂ 0) :
    Set.EqOn x₁ x₂ (Set.Icc 0 T) ∧ Set.EqOn q₁ q₂ (Set.Icc 0 T) := by
  have hx_eq : Set.EqOn x₁ x₂ (Set.Icc 0 T) := by
    intro t ht
    ext n
    have hg := eqOn_const_of_hasDerivWithinAt_zero (g := fun s ↦ x₁ s n - x₂ s n)
      (fun s hs ↦ by
        convert (h₁.hasDerivWithinAt_pos s hs n).fun_sub (h₂.hasDerivWithinAt_pos s hs n) using 1
        ring) t ht
    simpa [hx₀, sub_eq_zero] using hg
  refine ⟨hx_eq, ?_⟩
  intro t ht
  have hIci : ∀ {f : ℝ → Fin N → ℝ} {f' : Fin N → ℝ} {s : ℝ},
      s ∈ Set.Ico 0 T → HasDerivWithinAt f f' (Set.Icc 0 T) s →
        HasDerivWithinAt f f' (Set.Ici s) s := by
    intro f f' s hs hd
    refine hd.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio T, Iio_mem_nhds hs.2, ?_⟩
    rintro τ ⟨hτT, hτs⟩
    exact ⟨hs.1.trans hτs, hτT.le⟩
  have hq_eq : Set.EqOn q₁ q₂ (Set.Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right
      (v := fun s q ↦ exposureField R γ (x₁ s) q)
      (s := fun _ ↦ Set.univ) (K := Real.toNNReal (2 * |γ|))
      (fun s _ ↦ (lipschitzWith_exposureField hR γ (x₁ s)).lipschitzOnWith)
      h₁.continuousOn_exposure
      (fun s hs ↦ hIci hs (hasDerivWithinAt_pi.mpr (h₁.hasDerivWithinAt_exposure s
        ⟨hs.1, hs.2.le⟩)))
      (fun _ _ ↦ trivial)
      h₂.continuousOn_exposure
      (fun s hs ↦ by
        have hxs : x₁ s = x₂ s := hx_eq ⟨hs.1, hs.2.le⟩
        rw [hxs]
        exact hIci hs (hasDerivWithinAt_pi.mpr (h₂.hasDerivWithinAt_exposure s ⟨hs.1, hs.2.le⟩)))
      (fun _ _ ↦ trivial)
      hq₀
  exact hq_eq ht

/-! #### 4. Qualitative & Comparison Properties of Exposure Trajectories -/

/-- For zero contagion strength `γ = 0`, every agent's exposure remains constant on `[0, T]`. -/
theorem exposure_eq_init_of_gamma_zero {N : ℕ} {R γ T : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (hsol : IsMicroContagionSolution R γ v θ x q 0 T) (hγ : γ = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ n : Fin N, q t n = q 0 n := by
  intro t ht n
  exact eqOn_const_of_hasDerivWithinAt_zero
    (fun s hs ↦ by simpa [hγ] using hsol.hasDerivWithinAt_exposure s hs n) t ht

/-- For `0 ≤ γ`, every agent's exposure level is nondecreasing in time on `[0, T]`. -/
theorem monotoneOn_exposure {N : ℕ} {R γ T : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (hsol : IsMicroContagionSolution R γ v θ x q 0 T) (hγ : 0 ≤ γ) (n : Fin N) :
    MonotoneOn (fun t ↦ q t n) (Set.Icc 0 T) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (hsol.continuousOn_exposure_coord n)
    (fun s hs ↦ (hsol.hasDerivWithinAt_exposure s (interior_subset hs) n).mono interior_subset)
    fun _ _ ↦ mul_nonneg hγ (le_max_right _ _)

private lemma hasDerivAt_max_zero_sq (r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ max u 0 ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 r := Iio_mem_nhds hr
    have hev : (fun u : ℝ ↦ max u 0 ^ 2) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with u hu
      simp [max_eq_right (le_of_lt hu)]
    simpa [max_eq_right hr.le] using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have h_right : HasDerivWithinAt (fun u : ℝ ↦ max u 0 ^ 2) 0 (Set.Ici 0) 0 := by
      refine hp.hasDerivWithinAt.congr (fun u hu ↦ ?_) (by simp)
      simp [max_eq_left hu]
    have h_left : HasDerivWithinAt (fun u : ℝ ↦ max u 0 ^ 2) 0 (Set.Iic 0) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun u hu ↦ ?_) (by simp))
      simp [max_eq_right hu]
    have hunion : HasDerivWithinAt (fun u : ℝ ↦ max u 0 ^ 2) 0 (Set.Ici 0 ∪ Set.Iic 0) 0 := by
      simpa using h_right.union h_left
    rw [Ici_union_Iic, hasDerivWithinAt_univ] at hunion
    simpa using hunion
  · have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 r := Ioi_mem_nhds hr
    have hev : (fun u : ℝ ↦ max u 0 ^ 2) =ᶠ[𝓝 r] fun u ↦ u ^ 2 := by
      filter_upwards [hmem] with u hu
      simp [max_eq_left (le_of_lt hu)]
    simpa [max_eq_left hr.le] using (hasDerivAt_pow 2 r).congr_of_eventuallyEq hev

private lemma eq_zero_of_hasDerivWithinAt_le_mul {Φ Φ' : ℝ → ℝ} {K a b : ℝ}
    (hΦ_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ Φ t)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Φ (Φ' t) (Set.Icc a b) t)
    (hbound : ∀ t ∈ Set.Icc a b, Φ' t ≤ K * Φ t)
    (ha : Φ a ≤ 0) :
    ∀ t ∈ Set.Icc a b, Φ t = 0 := by
  intro t ht
  let G : ℝ → ℝ := fun s ↦ Φ s * Real.exp (-K * s)
  have hG_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt G ((Φ' s - K * Φ s) * Real.exp (-K * s)) (Set.Icc a b) s := by
    intro s hs
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-K * τ)) (-K * Real.exp (-K * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-K)).exp
    convert (hderiv s hs).mul hexp.hasDerivWithinAt using 1
    ring
  have hG_cont : ContinuousOn G (Set.Icc a b) := fun s hs ↦ (hG_deriv s hs).continuousWithinAt
  have hG_int : ∀ s ∈ interior (Set.Icc a b),
      HasDerivWithinAt G ((Φ' s - K * Φ s) * Real.exp (-K * s)) (interior (Set.Icc a b)) s :=
    fun s hs ↦ (hG_deriv s (interior_subset hs)).mono interior_subset
  have hanti : AntitoneOn G (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hG_cont hG_int fun s hs ↦
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound s (interior_subset hs)))
        (Real.exp_pos _).le
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hGa : G a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (Real.exp_pos _).le
  have hGt_le : G t ≤ 0 := (hanti ha_mem ht ht.1).trans hGa
  have hGt_ge : 0 ≤ G t := mul_nonneg (hΦ_nonneg t ht) (Real.exp_pos _).le
  have hGt_zero : Φ t * Real.exp (-K * t) = 0 := le_antisymm hGt_le hGt_ge
  exact (mul_eq_zero.mp hGt_zero).resolve_right (Real.exp_pos _).ne'

/-- Cooperative monotonicity in contagion strength `γ`: if `(x, q₁)` and `(x, q₂)` satisfy
`IsMicroContagionSolution` on `[0, T]` along the same spatial trajectory `x` with `0 < R`,
`0 ≤ γ₁ ≤ γ₂`, and `q₁(0) ≤ q₂(0)`, then `q₁(t) ≤ q₂(t)` everywhere on `[0, T]`. -/
theorem exposure_le_of_gamma_le {N : ℕ} {R γ₁ γ₂ T : ℝ}
    {v θ x q₁ q₂ : ℝ → Fin N → ℝ}
    (hsol₁ : IsMicroContagionSolution R γ₁ v θ x q₁ 0 T)
    (hsol₂ : IsMicroContagionSolution R γ₂ v θ x q₂ 0 T)
    (hR : 0 < R) (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂)
    (hq₀ : ∀ m, q₁ 0 m ≤ q₂ 0 m) :
    ∀ t ∈ Set.Icc 0 T, ∀ n : Fin N, q₁ t n ≤ q₂ t n := by
  let d : ℝ → Fin N → ℝ := fun t n ↦ max (q₁ t n - q₂ t n) 0
  let Ψ : ℝ → ℝ := fun t ↦ ∑ n : Fin N, d t n ^ 2
  let Ψ' : ℝ → ℝ := fun t ↦
    ∑ n : Fin N, 2 * d t n *
      (γ₁ * max (surroundingSickness R (x t) (q₁ t) n - q₁ t n) 0 -
        γ₂ * max (surroundingSickness R (x t) (q₂ t) n - q₂ t n) 0)
  have hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Ψ (Ψ' t) (Set.Icc 0 T) t := by
    intro t ht
    refine HasDerivWithinAt.fun_sum fun n _ ↦ ?_
    exact (hasDerivAt_max_zero_sq (q₁ t n - q₂ t n)).comp_hasDerivWithinAt t
      ((hsol₁.hasDerivWithinAt_exposure t ht n).fun_sub
        (hsol₂.hasDerivWithinAt_exposure t ht n))
  have hbound : ∀ t ∈ Set.Icc 0 T, Ψ' t ≤ (2 * γ₁ * N) * Ψ t := by
    intro t _
    have hsum_d_nonneg : 0 ≤ ∑ m : Fin N, d t m :=
      Finset.sum_nonneg fun m _ ↦ le_max_right _ _
    have hterm : ∀ n : Fin N,
        2 * d t n *
          (γ₁ * max (surroundingSickness R (x t) (q₁ t) n - q₁ t n) 0 -
            γ₂ * max (surroundingSickness R (x t) (q₂ t) n - q₂ t n) 0) ≤
          2 * γ₁ * d t n * ∑ m : Fin N, d t m := by
      intro n
      by_cases hqn : q₁ t n ≤ q₂ t n
      · have hdn : d t n = 0 := max_eq_right (sub_nonpos.mpr hqn)
        simp [hdn]
      · push Not at hqn
        have hdn_nonneg : 0 ≤ d t n := le_max_right _ _
        have hden : 0 < ∑ m : Fin N, pairwiseKernel R (x t) n m :=
          sum_pairwiseKernel_pos hR (x t) n
        have hsurr_diff : surroundingSickness R (x t) (q₁ t) n -
            surroundingSickness R (x t) (q₂ t) n ≤ ∑ m : Fin N, d t m := by
          have hsub : surroundingSickness R (x t) (q₁ t) n -
              surroundingSickness R (x t) (q₂ t) n =
              (∑ m : Fin N, pairwiseKernel R (x t) n m * (q₁ t m - q₂ t m)) /
                (∑ m : Fin N, pairwiseKernel R (x t) n m) := by
            rw [surroundingSickness_def, surroundingSickness_def, ← sub_div,
              ← Finset.sum_sub_distrib]
            refine congrArg (· / ∑ m : Fin N, pairwiseKernel R (x t) n m) ?_
            exact Finset.sum_congr rfl fun m _ ↦ by ring
          rw [hsub, div_le_iff₀ hden]
          calc
            ∑ m : Fin N, pairwiseKernel R (x t) n m * (q₁ t m - q₂ t m)
              ≤ ∑ m : Fin N, pairwiseKernel R (x t) n m * (∑ k : Fin N, d t k) := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                refine mul_le_mul_of_nonneg_left ?_ (pairwiseKernel_pos hR (x t) n m).le
                have hle_m : q₁ t m - q₂ t m ≤ d t m := le_max_left _ _
                exact hle_m.trans
                  (Finset.single_le_sum (fun k _ ↦ le_max_right (q₁ t k - q₂ t k) 0)
                    (Finset.mem_univ m))
            _ = (∑ k : Fin N, d t k) * ∑ m : Fin N, pairwiseKernel R (x t) n m := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
        have hγ_step :
            γ₁ * max (surroundingSickness R (x t) (q₁ t) n - q₁ t n) 0 -
              γ₂ * max (surroundingSickness R (x t) (q₂ t) n - q₂ t n) 0 ≤
              γ₁ * (∑ m : Fin N, d t m) := by
          have hm2 : γ₁ * max (surroundingSickness R (x t) (q₂ t) n - q₂ t n) 0 ≤
              γ₂ * max (surroundingSickness R (x t) (q₂ t) n - q₂ t n) 0 :=
            mul_le_mul_of_nonneg_right hγ₁₂ (le_max_right _ _)
          have hmax_diff :
              max (surroundingSickness R (x t) (q₁ t) n - q₁ t n) 0 -
                max (surroundingSickness R (x t) (q₂ t) n - q₂ t n) 0 ≤
                ∑ m : Fin N, d t m := by
            have hle_b : 0 ≤ max (surroundingSickness R (x t) (q₂ t) n - q₂ t n) 0 :=
              le_max_right _ _
            have hle_ab : surroundingSickness R (x t) (q₁ t) n - q₁ t n ≤
                max (surroundingSickness R (x t) (q₂ t) n - q₂ t n) 0 +
                  ∑ m : Fin N, d t m := by
              have hb : surroundingSickness R (x t) (q₂ t) n - q₂ t n ≤
                  max (surroundingSickness R (x t) (q₂ t) n - q₂ t n) 0 := le_max_left _ _
              linarith
            have hmax_le : max (surroundingSickness R (x t) (q₁ t) n - q₁ t n) 0 ≤
                max (surroundingSickness R (x t) (q₂ t) n - q₂ t n) 0 +
                  ∑ m : Fin N, d t m :=
              max_le hle_ab (add_nonneg hle_b hsum_d_nonneg)
            linarith
          have hmul := mul_le_mul_of_nonneg_left hmax_diff hγ₁
          linarith
        calc
          2 * d t n *
              (γ₁ * max (surroundingSickness R (x t) (q₁ t) n - q₁ t n) 0 -
                γ₂ * max (surroundingSickness R (x t) (q₂ t) n - q₂ t n) 0)
            ≤ 2 * d t n * (γ₁ * ∑ m : Fin N, d t m) :=
              mul_le_mul_of_nonneg_left hγ_step (by positivity)
          _ = 2 * γ₁ * d t n * ∑ m : Fin N, d t m := by ring
    have hcs : (∑ n : Fin N, d t n) ^ 2 ≤ N * Ψ t := by
      simpa [Ψ, Finset.card_fin] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun n : Fin N ↦ d t n))
    calc
      Ψ' t ≤ ∑ n : Fin N, 2 * γ₁ * d t n * ∑ m : Fin N, d t m :=
        Finset.sum_le_sum fun n _ ↦ hterm n
      _ = ∑ n : Fin N, (2 * γ₁ * ∑ m : Fin N, d t m) * d t n :=
        Finset.sum_congr rfl fun n _ ↦ by ring
      _ = (2 * γ₁ * ∑ m : Fin N, d t m) * ∑ n : Fin N, d t n :=
        (Finset.mul_sum _ _ _).symm
      _ = 2 * γ₁ * (∑ n : Fin N, d t n) ^ 2 := by ring
      _ ≤ 2 * γ₁ * (N * Ψ t) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (2 * γ₁ * N) * Ψ t := by ring
  have hΨ0 : Ψ 0 ≤ 0 := by
    have h0 : ∀ n : Fin N, d 0 n = 0 := fun n ↦ max_eq_right (sub_nonpos.mpr (hq₀ n))
    simp [Ψ, h0]
  have hΨ_zero := eq_zero_of_hasDerivWithinAt_le_mul
    (fun t _ ↦ Finset.sum_nonneg fun n _ ↦ sq_nonneg _) hderiv hbound hΨ0
  intro t ht n
  have hsum_zero : ∑ m : Fin N, d t m ^ 2 = 0 := hΨ_zero t ht
  have hsq_zero : d t n ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum (fun m _ ↦ sq_nonneg (d t m)) (Finset.mem_univ n)).trans
        hsum_zero.le)
      (sq_nonneg _)
  have hd_zero : max (q₁ t n - q₂ t n) 0 = 0 := sq_eq_zero_iff.mp hsq_zero
  have hle : q₁ t n - q₂ t n ≤ 0 := (le_max_left _ _).trans hd_zero.le
  linarith

/-- Upper barrier `q_n(t) ≤ 1`: if `0 < R`, `0 ≤ γ`, and all initial exposures satisfy `q_m(0) ≤ 1`,
then `q_n(t) ≤ 1` for all `t ∈ [0, T]` and all `n`. -/
theorem exposure_le_one_of_init_le_one {N : ℕ} {R γ T : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (hsol : IsMicroContagionSolution R γ v θ x q 0 T)
    (hR : 0 < R) (hγ : 0 ≤ γ) (hq₀ : ∀ m, q 0 m ≤ 1) :
    ∀ t ∈ Set.Icc 0 T, ∀ n : Fin N, q t n ≤ 1 := by
  have hconst : IsMicroContagionSolution R γ v θ x (fun _ _ ↦ 1) 0 T :=
    ⟨hsol.hasDerivWithinAt_pos, fun t _ n ↦ by
      simpa [surroundingSickness_const hR] using
        hasDerivWithinAt_const t (Set.Icc 0 T) (1 : ℝ)⟩
  exact exposure_le_of_gamma_le hsol hconst hR hγ le_rfl hq₀

/-- Forward invariance of `[0, 1]`: if `0 < R`, `0 ≤ γ`, and all initial exposures lie in `[0, 1]`,
then `q_n(t) ∈ [0, 1]` for all `t ∈ [0, T]` and all `n`. -/
theorem exposure_mem_Icc_of_init_mem_Icc {N : ℕ} {R γ T : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (hsol : IsMicroContagionSolution R γ v θ x q 0 T)
    (hR : 0 < R) (hγ : 0 ≤ γ) (hq₀ : ∀ m, q 0 m ∈ Set.Icc 0 1) :
    ∀ t ∈ Set.Icc 0 T, ∀ n : Fin N, q t n ∈ Set.Icc 0 1 := by
  intro t ht n
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  refine ⟨?_, exposure_le_one_of_init_le_one hsol hR hγ (fun m ↦ (hq₀ m).2) t ht n⟩
  exact (hq₀ n).1.trans (monotoneOn_exposure hsol hγ n h0_mem ht ht.1)

/-- Spreading individuals (`q_n(0) = 1`) maintain constant exposure `q_n(t) = 1` on `[0, T]`. -/
theorem spreading_exposure_eq_one {N : ℕ} {R γ T : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (hsol : IsMicroContagionSolution R γ v θ x q 0 T)
    (hR : 0 < R) (hγ : 0 ≤ γ) (hq₀ : ∀ m, q 0 m ≤ 1)
    {n : Fin N} (hn : q 0 n = 1) :
    ∀ t ∈ Set.Icc 0 T, q t n = 1 := by
  intro t ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hge : 1 ≤ q t n := hn ▸ monotoneOn_exposure hsol hγ n h0_mem ht ht.1
  have hle : q t n ≤ 1 := exposure_le_one_of_init_le_one hsol hR hγ hq₀ t ht n
  exact le_antisymm hle hge

/-- Healthy or not-yet-spreading individuals (`q_n(0) ∈ [0, 1)`) satisfy the exponential lower
barrier `(1 - q_n(0)) e^{-γ t} ≤ 1 - q_n(t)` and remain in `[0, 1)` for all `t ∈ [0, T]`. -/
theorem healthy_exposure_mem_Ico {N : ℕ} {R γ T : ℝ}
    {v θ x q : ℝ → Fin N → ℝ}
    (hsol : IsMicroContagionSolution R γ v θ x q 0 T)
    (hR : 0 < R) (hγ : 0 ≤ γ) (hq₀ : ∀ m, q 0 m ≤ 1)
    {n : Fin N} (hn : q 0 n ∈ Set.Ico 0 1) :
    ∀ t ∈ Set.Icc 0 T,
      (1 - q 0 n) * Real.exp (-γ * t) ≤ 1 - q t n ∧ q t n ∈ Set.Ico 0 1 := by
  have hle_one := exposure_le_one_of_init_le_one hsol hR hγ hq₀
  let H : ℝ → ℝ := fun s ↦ (1 - q s n) * Real.exp (γ * s)
  let H' : ℝ → ℝ := fun s ↦
    (-(γ * max (surroundingSickness R (x s) (q s) n - q s n) 0) +
      γ * (1 - q s n)) * Real.exp (γ * s)
  have hH_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt H (H' s) (Set.Icc 0 T) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun τ ↦ 1 - q τ n)
        (-(γ * max (surroundingSickness R (x s) (q s) n - q s n) 0)) (Set.Icc 0 T) s := by
      convert (hasDerivWithinAt_const s (Set.Icc 0 T) (1 : ℝ)).fun_sub
        (hsol.hasDerivWithinAt_exposure s hs n) using 1
      ring
    have h2 : HasDerivAt (fun τ ↦ Real.exp (γ * τ)) (γ * Real.exp (γ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul γ).exp
    convert h1.mul h2.hasDerivWithinAt using 1
    simp only [H']
    ring
  have hH_nonneg : ∀ s ∈ Set.Icc 0 T, 0 ≤ H' s := by
    intro s hs
    refine mul_nonneg ?_ (Real.exp_pos _).le
    have hs_surr : surroundingSickness R (x s) (q s) n ≤ 1 :=
      surroundingSickness_le_of_forall_le hR (hle_one s hs) n
    have hs_qn : q s n ≤ 1 := hle_one s hs n
    have hmax_le : max (surroundingSickness R (x s) (q s) n - q s n) 0 ≤ 1 - q s n :=
      max_le (by linarith) (by linarith)
    have hmul_le : γ * max (surroundingSickness R (x s) (q s) n - q s n) 0 ≤
        γ * (1 - q s n) := mul_le_mul_of_nonneg_left hmax_le hγ
    linarith
  have hH_mono : MonotoneOn H (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun s hs ↦ (hH_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hH_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hH_nonneg s (interior_subset hs))
  intro t ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hH_le : H 0 ≤ H t := hH_mono h0_mem ht ht.1
  have hbar : (1 - q 0 n) * Real.exp (-γ * t) ≤ 1 - q t n := by
    have hmul := mul_le_mul_of_nonneg_right hH_le (Real.exp_pos (-γ * t)).le
    simpa [H, mul_assoc, ← Real.exp_add] using hmul
  refine ⟨hbar, ?_, ?_⟩
  · exact hn.1.trans (monotoneOn_exposure hsol hγ n h0_mem ht ht.1)
  · have hpos : 0 < (1 - q 0 n) * Real.exp (-γ * t) :=
      mul_pos (sub_pos.mpr hn.2) (Real.exp_pos _)
    linarith

/-! #### 5. Non-Vacuous Two-Agent Stationary Witness (`N = 2`, `v = 0`) -/

/-- Exact closed-form exposure trajectory for a stationary two-agent system (`N = 2`, `v = 0`)
at positions `x₀ : Fin 2 → ℝ` with agent `0` initially unexposed (`q_0(0) = 0`) and agent `1`
spreading (`q_1(0) = 1`):
`q_0(t) = 1 - exp(-γ (κ_{0,1} / (κ_{0,0} + κ_{0,1})) t)` and `q_1(t) = 1`. -/
noncomputable def twoAgentStationaryExposure (R γ : ℝ) (x₀ : Fin 2 → ℝ)
    (t : ℝ) (n : Fin 2) : ℝ :=
  if n = 0 then
    1 - Real.exp (-(γ *
      (pairwiseKernel R x₀ 0 1 / (pairwiseKernel R x₀ 0 0 + pairwiseKernel R x₀ 0 1)) * t))
  else 1

/-- Definitional expansion of `twoAgentStationaryExposure`. -/
theorem twoAgentStationaryExposure_def (R γ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) (n : Fin 2) :
    twoAgentStationaryExposure R γ x₀ t n =
      if n = 0 then
        1 - Real.exp (-(γ *
          (pairwiseKernel R x₀ 0 1 / (pairwiseKernel R x₀ 0 0 + pairwiseKernel R x₀ 0 1)) * t))
      else 1 :=
  rfl

@[simp, grind =]
theorem twoAgentStationaryExposure_init_zero (R γ : ℝ) (x₀ : Fin 2 → ℝ) :
    twoAgentStationaryExposure R γ x₀ 0 0 = 0 := by
  simp [twoAgentStationaryExposure_def]

@[simp, grind =]
theorem twoAgentStationaryExposure_spreader (R γ : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    twoAgentStationaryExposure R γ x₀ t 1 = 1 := by
  simp [twoAgentStationaryExposure_def]

/-- The explicit profile `(fun _ ↦ x₀, twoAgentStationaryExposure R γ x₀)` is an exact solution of
`IsMicroContagionSolution R γ (fun _ _ ↦ 0) θ` on `[0, T]` for every `0 < R` and `γ : ℝ`. -/
theorem isMicroContagionSolution_twoAgentStationary {R T : ℝ}
    (hR : 0 < R) (γ : ℝ) (θ : ℝ → Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) :
    IsMicroContagionSolution R γ (fun _ _ ↦ 0) θ (fun _ ↦ x₀)
      (twoAgentStationaryExposure R γ x₀) 0 T := by
  refine IsMicroContagionSolution.of_hasDerivAt ?_ ?_
  · intro t _ n
    simpa using hasDerivAt_const t (x₀ n)
  · intro t _ n
    set w₀ : ℝ := pairwiseKernel R x₀ 0 0
    set w₁ : ℝ := pairwiseKernel R x₀ 0 1
    have hw₀ : 0 < w₀ := pairwiseKernel_pos hR x₀ 0 0
    have hw₁ : 0 < w₁ := pairwiseKernel_pos hR x₀ 0 1
    have hsum_pos : 0 < w₀ + w₁ := add_pos hw₀ hw₁
    set α : ℝ := w₁ / (w₀ + w₁)
    have hα_pos : 0 < α := div_pos hw₁ hsum_pos
    have h0_eq : ∀ s : ℝ, twoAgentStationaryExposure R γ x₀ s 0 =
        1 - Real.exp (-(γ * α * s)) := fun s ↦ by
      simp [twoAgentStationaryExposure_def, α, w₀, w₁]
    fin_cases n
    · simp only [Fin.zero_eta, Fin.isValue]
      have hfn : (fun s ↦ twoAgentStationaryExposure R γ x₀ s 0) =
          fun s ↦ 1 - Real.exp (-(γ * α * s)) := funext h0_eq
      have hsurr : surroundingSickness R x₀ (twoAgentStationaryExposure R γ x₀ t) 0 -
          twoAgentStationaryExposure R γ x₀ t 0 = α * Real.exp (-(γ * α * t)) := by
        rw [surroundingSickness_def, Fin.sum_univ_two, Fin.sum_univ_two,
          h0_eq t, twoAgentStationaryExposure_spreader, mul_one]
        change (w₀ * (1 - Real.exp (-(γ * α * t))) + w₁) / (w₀ + w₁) -
          (1 - Real.exp (-(γ * α * t))) = (w₁ / (w₀ + w₁)) * Real.exp (-(γ * α * t))
        field_simp [hsum_pos.ne']
        ring
      have hmax : max (surroundingSickness R x₀ (twoAgentStationaryExposure R γ x₀ t) 0 -
          twoAgentStationaryExposure R γ x₀ t 0) 0 = α * Real.exp (-(γ * α * t)) := by
        rw [hsurr]
        exact max_eq_left (mul_nonneg hα_pos.le (Real.exp_pos _).le)
      rw [hfn, hmax]
      have hexp : HasDerivAt (fun s ↦ Real.exp (-(γ * α * s)))
          (-(γ * α) * Real.exp (-(γ * α * t))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -(γ * α) * s) (-(γ * α)) t := by
          simpa using (hasDerivAt_id t).const_mul (-(γ * α))
        have heq : (fun s : ℝ ↦ Real.exp (-(γ * α * s))) =
            fun s : ℝ ↦ Real.exp (-(γ * α) * s) := by
          ext s; ring_nf
        rw [heq]
        simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.exp
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub hexp using 1
      ring
    · simp only [Fin.mk_one, Fin.isValue]
      have hfn : (fun s ↦ twoAgentStationaryExposure R γ x₀ s 1) = fun _ ↦ (1 : ℝ) :=
        funext (twoAgentStationaryExposure_spreader R γ x₀)
      have hq_le_one : ∀ m : Fin 2, twoAgentStationaryExposure R γ x₀ t m ≤ 1 := by
        intro m
        fin_cases m
        · simp only [Fin.zero_eta, Fin.isValue, h0_eq t]
          linarith [Real.exp_pos (-(γ * α * t))]
        · simp only [Fin.mk_one, Fin.isValue, twoAgentStationaryExposure_spreader, le_rfl]
      have hsurr_le : surroundingSickness R x₀ (twoAgentStationaryExposure R γ x₀ t) 1 ≤ 1 :=
        surroundingSickness_le_of_forall_le hR hq_le_one 1
      have hmax : max (surroundingSickness R x₀ (twoAgentStationaryExposure R γ x₀ t) 1 -
          twoAgentStationaryExposure R γ x₀ t 1) 0 = 0 := by
        rw [twoAgentStationaryExposure_spreader]
        exact max_eq_right (by linarith)
      rw [hfn, hmax, mul_zero]
      exact hasDerivAt_const t 1

/-- Strict contagion in the stationary two-agent witness: for `0 < R`, `0 < γ`, and every positive
time `0 < t`, the healthy agent's exposure satisfies `0 < q_0(t) < 1`. -/
theorem twoAgentStationaryExposure_pos_and_lt_one {R γ t : ℝ}
    (hR : 0 < R) (hγ : 0 < γ) (ht : 0 < t) (x₀ : Fin 2 → ℝ) :
    0 < twoAgentStationaryExposure R γ x₀ t 0 ∧
      twoAgentStationaryExposure R γ x₀ t 0 < 1 := by
  rw [twoAgentStationaryExposure_def, ite_eq_left rfl]
  have hw₀ : 0 < pairwiseKernel R x₀ 0 0 := pairwiseKernel_pos hR x₀ 0 0
  have hw₁ : 0 < pairwiseKernel R x₀ 0 1 := pairwiseKernel_pos hR x₀ 0 1
  have hα : 0 < pairwiseKernel R x₀ 0 1 / (pairwiseKernel R x₀ 0 0 + pairwiseKernel R x₀ 0 1) :=
    div_pos hw₁ (add_pos hw₀ hw₁)
  have hexp_lt : Real.exp (-(γ *
      (pairwiseKernel R x₀ 0 1 / (pairwiseKernel R x₀ 0 0 + pairwiseKernel R x₀ 0 1)) * t)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (mul_pos hγ hα) ht))
  have hexp_pos : 0 < Real.exp (-(γ *
      (pairwiseKernel R x₀ 0 1 / (pairwiseKernel R x₀ 0 0 + pairwiseKernel R x₀ 0 1)) * t)) :=
    Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

/-- Any stationary two-agent (`N = 2`, `v = 0`) solution of `IsMicroContagionSolution` on `[0, T]`
with `q_0(0) = 0` and `q_1(0) = 1` exhibits strictly positive healthy exposure `0 < q_0(t) < 1`
at every `t ∈ (0, T]` when `0 < R` and `0 < γ`. -/
theorem strict_exposure_of_twoAgent_stationary {R γ T : ℝ}
    {θ x q : ℝ → Fin 2 → ℝ}
    (hsol : IsMicroContagionSolution R γ (fun _ _ ↦ 0) θ x q 0 T)
    (hR : 0 < R) (hγ : 0 < γ) (hq₀0 : q 0 0 = 0) (hq₀1 : q 0 1 = 1) :
    ∀ t ∈ Set.Ioc 0 T, 0 < q t 0 ∧ q t 0 < 1 := by
  intro t ht
  have hinit : q 0 = twoAgentStationaryExposure R γ (x 0) 0 := by
    ext m
    fin_cases m
    · simp [hq₀0]
    · simp [hq₀1]
  have heq := (eqOn_of_isMicroContagionSolution hR hsol
    (isMicroContagionSolution_twoAgentStationary hR γ θ (x 0)) rfl hinit).2
    ⟨ht.1.le, ht.2⟩
  rw [heq]
  exact twoAgentStationaryExposure_pos_and_lt_one hR hγ ht.1 (x 0)

end MicroODE

end Papers.arxiv_2103_15151
