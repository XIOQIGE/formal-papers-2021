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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Velocity Geometry, Discrete Directions, Scaling, and Cubic Walking Speed Law

Formalization under standard Lean axioms of the foundational velocity-space geometry, discrete
angular grid and cyclic adjacency structure, Dirac-sum reduced velocity distribution and local
pedestrian density, dimensionless reference scaling, and piecewise-cubic Hermite walking speed
law from Section 2 of Daewa Kim and Annalisa Quaini, *A kinetic theory approach to model crowd
dynamics with disease contagion* (`arXiv:2103.15151v2`).

## Main declarations

- **2D velocity geometry on `EuclideanSpace ℝ (Fin 2)`**:
  - `unitVelocityVec`, `velocityVec`: polar unit direction vector
    $(\cos\theta, \sin\theta)$ and velocity vector $\mathbf{v} = v(\cos\theta, \sin\theta)$.
  - `norm_unitVelocityVec`, `norm_velocityVec`,
    `inner_unitVelocityVec`, `unitVelocityVec_add_two_pi`.
- **Discrete velocity directions and cyclic adjacency**:
  - `discreteAngleStep`, `discreteAngle`,
    `discreteAngleSet`: uniform angular grid
    $I_\theta = \{\theta_i = \frac{i-1}{N_d} 2\pi : i = 1, \dots, N_d\}$ (0-indexed over `Fin Nd`).
  - `discreteAngle_mem_Ico`, `discreteAngle_strictMono`,
    `discreteAngle_injective`, `ncard_discreteAngleSet`,
    `discreteAngle_eight_two`, `discreteAngle_eight_six`.
  - `adjPrev`, `adjNext`, `adjNextPerm`: cyclic adjacent
    direction indices with wraparound at $0$ and $N_d - 1$, inverse identities, and distinctness
    for $N_d \ge 2$ and $N_d \ge 3$.
- **Reduced velocity distribution and local pedestrian density**:
  - `reducedVelocityMeasure`, `localDensity`: empirical Dirac-sum
    angular measure $\sum_{i=1}^{N_d} f^i(t, \mathbf{x})\,\delta_{\theta_i}$ and local density
    $\rho(t, \mathbf{x}) = \sum_{i=1}^{N_d} f^i(t, \mathbf{x})$.
  - `localDensity_nonneg`, `reducedVelocityMeasure_real_univ`,
    `integral_reducedVelocityMeasure`.
- **Dimensionless reference scaling**:
  - `refTime`, `dimlessPosEquiv`, `dimlessTimeEquiv`,
    `dimlessSpeed`, `dimlessDist`,
    `localDensity_dimlessDist`.
- **Cubic Hermite walking speed law**:
  - `criticalDensity`, `speedDenom`, `speedCoeff0`,
    `speedCoeff1`, `speedCoeff2`, `speedCoeff3`,
    `slowdownPoly`, `slowdownPolynomial`, `walkingSpeed`,
    `walkingSpeedDeriv`.
  - `speedDenom_eq_pow`, `slowdownPoly_eq_factored`,
    `hasDerivAt_slowdownPoly`, `slowdownPoly_criticalDensity`,
    `deriv_slowdownPoly_criticalDensity`, `slowdownPoly_one`,
    `deriv_slowdownPoly_one`.
  - `eval_eq_slowdownPoly_of_hermite`, `eq_slowdownPolynomial_of_hermite`:
    uniqueness of the degree-$\le 3$ polynomial satisfying the four Hermite conditions.
  - `hasDerivAt_walkingSpeed`, `contDiff_walkingSpeed`,
    `antitoneOn_walkingSpeed`, `walkingSpeed_mem_Icc`,
    `abs_walkingSpeed_le_one`, and concrete evaluations at
    $\alpha \in \{0, \frac{3}{10}, \frac{3}{5}, 1\}$.

## Source correspondence

- Section 2 (`\label{sec:ped_model}`, `lines 190–314`):
  - Velocity representation $\mathbf{v} = v(\cos\theta, \sin\theta)$ (`lines 200–207`):
    `unitVelocityVec`, `velocityVec`.
  - Discrete direction set $I_\theta$ (`lines 212–214`):
    `discreteAngleStep`, `discreteAngle`,
    `discreteAngleSet`.
  - Reduced velocity distribution (`\label{eq:f}`, `lines 220–226`) and dimensionless local density
    (`\label{eq:rho}`, `lines 237–241`):
    `reducedVelocityMeasure`, `localDensity`.
  - Reference scales $D, T = D/V_M, \rho_M$ and dimensionless variables (`lines 227–236`):
    `refTime`, `dimlessPosEquiv`, `dimlessTimeEquiv`,
    `dimlessSpeed`, `dimlessDist`.
  - Piecewise-cubic walking speed $v(\rho)$ and Hermite coefficients $a_0, a_1, a_2, a_3$
    (`\label{eq:v}`, `lines 246–278`, Fig. 1(a)):
    `criticalDensity`, `speedDenom`, `speedCoeff0`–`3`,
    `slowdownPoly`, `walkingSpeed`,
    `eval_eq_slowdownPoly_of_hermite`, `contDiff_walkingSpeed`,
    `antitoneOn_walkingSpeed`.
- Section 2.1.1 (`lines 383–387`):
  - Adjacent clockwise/counterclockwise directions $\theta_{h-1}, \theta_{h+1}$ with cyclic
    wraparound at $h = 1$ and $h = N_d$:
    `adjPrev`, `adjNext`, `adjNextPerm`.
- Section 2.4 (`\label{sec:crowd_dyn_num_res}`, `lines 730–735, 782–784`):
  - Hobby Airport $N_d = 8$ directions ($\theta_3 = \pi/2$, $\theta_7 = 3\pi/2$) and reference
    quantities $D = 137.5$, $V_M = 2$, $\rho_M = 7$:
    `discreteAngle_eight_two`, `discreteAngle_eight_six`,
    `refTime_hobbyAirport`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_15151

/-! ### 1. 2D Velocity Geometry on `EuclideanSpace ℝ (Fin 2)` -/

section VelocityGeometry

/-- Unit velocity vector $(\cos\theta, \sin\theta) \in \mathbb{R}^2$ associated with walking
angle $\theta \in \mathbb{R}$. -/
noncomputable def unitVelocityVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

theorem unitVelocityVec_def (θ : ℝ) :
    unitVelocityVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl

@[simp, grind =]
theorem unitVelocityVec_apply_zero (θ : ℝ) : unitVelocityVec θ 0 = Real.cos θ := rfl

@[simp, grind =]
theorem unitVelocityVec_apply_one (θ : ℝ) : unitVelocityVec θ 1 = Real.sin θ := rfl

/-- Two-dimensional velocity vector $\mathbf{v} = v(\cos\theta, \sin\theta) \in \mathbb{R}^2$ with
speed scalar $v$ and direction angle $\theta$. -/
noncomputable def velocityVec (v θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  v • unitVelocityVec θ

theorem velocityVec_def (v θ : ℝ) : velocityVec v θ = v • unitVelocityVec θ := rfl

@[simp, grind =]
theorem velocityVec_apply_zero (v θ : ℝ) : velocityVec v θ 0 = v * Real.cos θ := by
  simp [velocityVec_def]

@[simp, grind =]
theorem velocityVec_apply_one (v θ : ℝ) : velocityVec v θ 1 = v * Real.sin θ := by
  simp [velocityVec_def]

@[simp]
theorem velocityVec_zero_left (θ : ℝ) : velocityVec 0 θ = 0 := by simp [velocityVec_def]

@[simp]
theorem velocityVec_one_left (θ : ℝ) : velocityVec 1 θ = unitVelocityVec θ := by
  simp [velocityVec_def]

@[simp]
theorem smul_velocityVec (c v θ : ℝ) : c • velocityVec v θ = velocityVec (c * v) θ := by
  rw [velocityVec_def, velocityVec_def, mul_smul]

/-- Every direction vector `unitVelocityVec θ` has Euclidean norm $1$. -/
@[simp, grind =]
theorem norm_unitVelocityVec (θ : ℝ) : ‖unitVelocityVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [unitVelocityVec_apply_zero, unitVelocityVec_apply_one, Real.norm_eq_abs, sq_abs,
    Real.cos_sq_add_sin_sq, Real.sqrt_one]

@[simp]
theorem unitVelocityVec_ne_zero (θ : ℝ) : unitVelocityVec θ ≠ 0 := by
  intro h
  have hnorm : ‖unitVelocityVec θ‖ = 0 := by simp [h]
  linarith [norm_unitVelocityVec θ]

/-- The Euclidean norm of `velocityVec v θ` is $|v|$. -/
@[simp, grind =]
theorem norm_velocityVec (v θ : ℝ) : ‖velocityVec v θ‖ = |v| := by
  rw [velocityVec_def, norm_smul, Real.norm_eq_abs, norm_unitVelocityVec, mul_one]

/-- The Euclidean inner product of two unit velocity vectors is $\cos(\theta_1 - \theta_2)$. -/
@[simp, grind =]
theorem inner_unitVelocityVec (θ₁ θ₂ : ℝ) :
    inner ℝ (unitVelocityVec θ₁) (unitVelocityVec θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [unitVelocityVec_apply_zero, unitVelocityVec_apply_one, RCLike.inner_apply,
    conj_trivial, Real.cos_sub]
  ring

/-- The Euclidean inner product of two velocity vectors. -/
theorem inner_velocityVec (v₁ θ₁ v₂ θ₂ : ℝ) :
    inner ℝ (velocityVec v₁ θ₁) (velocityVec v₂ θ₂) = v₁ * v₂ * Real.cos (θ₁ - θ₂) := by
  rw [velocityVec_def, velocityVec_def, inner_smul_left, inner_smul_right, inner_unitVelocityVec]
  simp only [conj_trivial]
  ring

/-- `unitVelocityVec` is $2\pi$-periodic. -/
@[simp]
theorem unitVelocityVec_add_two_pi (θ : ℝ) :
    unitVelocityVec (θ + 2 * Real.pi) = unitVelocityVec θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

@[simp]
theorem velocityVec_add_two_pi (v θ : ℝ) :
    velocityVec v (θ + 2 * Real.pi) = velocityVec v θ := by
  rw [velocityVec_def, velocityVec_def, unitVelocityVec_add_two_pi]

end VelocityGeometry

/-! ### 2. Discrete Velocity Directions and Cyclic Adjacency -/

section DiscreteDirections

/-- Uniform angular spacing $\Delta\theta = 2\pi / N_d$ between discrete walking directions. -/
noncomputable def discreteAngleStep (Nd : ℕ) : ℝ := 2 * Real.pi / (Nd : ℝ)

theorem discreteAngleStep_def (Nd : ℕ) : discreteAngleStep Nd = 2 * Real.pi / (Nd : ℝ) := rfl

@[simp]
theorem discreteAngleStep_zero : discreteAngleStep 0 = 0 := by simp [discreteAngleStep_def]

/-- The angular step $\Delta\theta = 2\pi / N_d$ is always nonnegative. -/
theorem discreteAngleStep_nonneg (Nd : ℕ) : 0 ≤ discreteAngleStep Nd := by
  rw [discreteAngleStep_def]
  positivity

/-- For any positive number of directions $N_d$, the angular step $2\pi / N_d$ is strictly
positive. -/
theorem discreteAngleStep_pos (Nd : ℕ) [NeZero Nd] : 0 < discreteAngleStep Nd := by
  rw [discreteAngleStep_def]
  have hNd : (0 : ℝ) < (Nd : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Nd))
  positivity

/-- Discrete velocity angle $\theta_i = \frac{i}{N_d} 2\pi$ for `0`-indexed `i : Fin Nd`
(matching the 1-indexed $\theta_i = \frac{i-1}{N_d} 2\pi$ for $i = 1, \dots, N_d$). -/
noncomputable def discreteAngle (Nd : ℕ) (i : Fin Nd) : ℝ :=
  ((i : ℕ) : ℝ) * discreteAngleStep Nd

theorem discreteAngle_def (Nd : ℕ) (i : Fin Nd) :
    discreteAngle Nd i = ((i : ℕ) : ℝ) * discreteAngleStep Nd := rfl

@[simp, grind =]
theorem discreteAngle_zero (Nd : ℕ) [NeZero Nd] : discreteAngle Nd 0 = 0 := by
  simp [discreteAngle_def]

/-- Every discrete velocity angle is nonnegative. -/
theorem discreteAngle_nonneg {Nd : ℕ} (i : Fin Nd) : 0 ≤ discreteAngle Nd i := by
  rw [discreteAngle_def]
  exact mul_nonneg (Nat.cast_nonneg _) (discreteAngleStep_nonneg Nd)

/-- Every discrete velocity angle is strictly less than $2\pi$. -/
theorem discreteAngle_lt_two_pi {Nd : ℕ} (i : Fin Nd) : discreteAngle Nd i < 2 * Real.pi := by
  rw [discreteAngle_def, discreteAngleStep_def]
  have hNd_pos : (0 : ℝ) < (Nd : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hi_lt : ((i : ℕ) : ℝ) < (Nd : ℝ) := Nat.cast_lt.mpr i.isLt
  calc
    ((i : ℕ) : ℝ) * (2 * Real.pi / (Nd : ℝ))
      < (Nd : ℝ) * (2 * Real.pi / (Nd : ℝ)) :=
        mul_lt_mul_of_pos_right hi_lt (div_pos (by positivity) hNd_pos)
    _ = 2 * Real.pi := mul_div_cancel₀ _ hNd_pos.ne'

/-- Every discrete velocity angle lies in $[0, 2\pi)$. -/
theorem discreteAngle_mem_Ico {Nd : ℕ} (i : Fin Nd) :
    discreteAngle Nd i ∈ Set.Ico 0 (2 * Real.pi) :=
  ⟨discreteAngle_nonneg i, discreteAngle_lt_two_pi i⟩

/-- `discreteAngle Nd` is strictly increasing on `Fin Nd`. -/
theorem discreteAngle_strictMono (Nd : ℕ) : StrictMono (discreteAngle Nd) := by
  intro i j hij
  have hNd : NeZero Nd := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
  rw [discreteAngle_def, discreteAngle_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (discreteAngleStep_pos Nd)

/-- `discreteAngle Nd` is injective on `Fin Nd`. -/
theorem discreteAngle_injective (Nd : ℕ) : Function.Injective (discreteAngle Nd) :=
  (discreteAngle_strictMono Nd).injective

/-- Set $I_\theta = \{\theta_i : i \in \mathrm{Fin}\,N_d\}$ of discrete walking angles. -/
noncomputable def discreteAngleSet (Nd : ℕ) : Set ℝ := Set.range (discreteAngle Nd)

theorem discreteAngleSet_def (Nd : ℕ) : discreteAngleSet Nd = Set.range (discreteAngle Nd) := rfl

@[simp, grind =]
theorem mem_discreteAngleSet_iff {Nd : ℕ} {θ : ℝ} :
    θ ∈ discreteAngleSet Nd ↔ ∃ i : Fin Nd, discreteAngle Nd i = θ := Iff.rfl

/-- Every indexed angle `discreteAngle Nd i` belongs to `discreteAngleSet Nd`. -/
theorem discreteAngle_mem_discreteAngleSet {Nd : ℕ} (i : Fin Nd) :
    discreteAngle Nd i ∈ discreteAngleSet Nd := ⟨i, rfl⟩

/-- The discrete angle set $I_\theta$ is contained in $[0, 2\pi)$. -/
theorem discreteAngleSet_subset_Ico (Nd : ℕ) :
    discreteAngleSet Nd ⊆ Set.Ico 0 (2 * Real.pi) := by
  rintro _ ⟨i, rfl⟩
  exact discreteAngle_mem_Ico i

/-- The cardinality of `discreteAngleSet Nd` is exactly `Nd`. -/
@[simp, grind =]
theorem ncard_discreteAngleSet (Nd : ℕ) : (discreteAngleSet Nd).ncard = Nd := by
  rw [discreteAngleSet_def, Set.ncard_range_of_injective (discreteAngle_injective Nd),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- In the $N_d = 8$ Hobby Airport discretization, index `2` (1-indexed $\theta_3$, initial
direction of the left-wing passenger group) equals $\pi / 2$. -/
@[simp]
theorem discreteAngle_eight_two : discreteAngle 8 2 = Real.pi / 2 := by
  rw [discreteAngle_def, discreteAngleStep_def]
  norm_num
  ring

/-- In the $N_d = 8$ Hobby Airport discretization, index `6` (1-indexed $\theta_7$, initial
direction of the right-wing and entering passenger groups) equals $3\pi / 2$. -/
@[simp]
theorem discreteAngle_eight_six : discreteAngle 8 6 = 3 * Real.pi / 2 := by
  rw [discreteAngle_def, discreteAngleStep_def]
  norm_num
  ring

/-- Clockwise adjacent direction index (`h - 1` with cyclic wraparound from `0` to `Nd - 1`). -/
def adjPrev {Nd : ℕ} (h : Fin Nd) : Fin Nd :=
  if (h : ℕ) = 0 then ⟨Nd - 1, by have hlt := h.isLt; omega⟩
  else ⟨(h : ℕ) - 1, by have hlt := h.isLt; omega⟩

theorem adjPrev_def {Nd : ℕ} (h : Fin Nd) :
    adjPrev h =
      if (h : ℕ) = 0 then ⟨Nd - 1, by have hlt := h.isLt; omega⟩
      else ⟨(h : ℕ) - 1, by have hlt := h.isLt; omega⟩ := rfl

/-- Counterclockwise adjacent direction index (`h + 1` with cyclic wraparound from `Nd - 1` to
`0`). -/
def adjNext {Nd : ℕ} (h : Fin Nd) : Fin Nd :=
  if hlt : (h : ℕ) + 1 < Nd then ⟨(h : ℕ) + 1, hlt⟩
  else ⟨0, Nat.zero_lt_of_lt h.isLt⟩

theorem adjNext_def {Nd : ℕ} (h : Fin Nd) :
    adjNext h =
      if hlt : (h : ℕ) + 1 < Nd then ⟨(h : ℕ) + 1, hlt⟩
      else ⟨0, Nat.zero_lt_of_lt h.isLt⟩ := rfl

@[simp, grind =]
theorem val_adjPrev_zero {Nd : ℕ} [NeZero Nd] :
    ((adjPrev (0 : Fin Nd) : Fin Nd) : ℕ) = Nd - 1 := by simp [adjPrev_def]

/-- Wraparound of `adjPrev` at index `0` as an equality in `Fin Nd`. -/
theorem adjPrev_zero {Nd : ℕ} [NeZero Nd] :
    adjPrev (0 : Fin Nd) = ⟨Nd - 1, Nat.sub_one_lt (NeZero.ne Nd)⟩ := by
  ext
  exact val_adjPrev_zero

/-- Value of `adjPrev h` when `0 < h.val`. -/
theorem val_adjPrev_of_pos {Nd : ℕ} {h : Fin Nd} (hpos : 0 < (h : ℕ)) :
    (adjPrev h : ℕ) = (h : ℕ) - 1 := by
  have hne : (h : ℕ) ≠ 0 := Nat.ne_of_gt hpos
  simp [adjPrev_def, hne]

/-- Value of `adjNext h` when `h.val + 1 < Nd`. -/
theorem val_adjNext_of_lt {Nd : ℕ} {h : Fin Nd} (hlt : (h : ℕ) + 1 < Nd) :
    (adjNext h : ℕ) = (h : ℕ) + 1 := by simp [adjNext_def, hlt]

/-- Wraparound of `adjNext h` when `h.val + 1 = Nd`. -/
theorem val_adjNext_of_succ_eq {Nd : ℕ} {h : Fin Nd} (heq : (h : ℕ) + 1 = Nd) :
    (adjNext h : ℕ) = 0 := by
  have hnot : ¬ (h : ℕ) + 1 < Nd := by omega
  simp [adjNext_def, hnot]

@[simp, grind =]
theorem adjNext_last {Nd : ℕ} [NeZero Nd] :
    adjNext (⟨Nd - 1, Nat.sub_one_lt (NeZero.ne Nd)⟩ : Fin Nd) = 0 := by
  ext
  have hpos : 0 < Nd := Nat.pos_of_ne_zero (NeZero.ne Nd)
  exact val_adjNext_of_succ_eq (Nat.sub_add_cancel hpos)

@[simp, grind =]
theorem adjPrev_adjNext {Nd : ℕ} (h : Fin Nd) : adjPrev (adjNext h) = h := by
  ext
  have hlt_bound := h.isLt
  by_cases hlt : (h : ℕ) + 1 < Nd
  · simp [adjNext_def, hlt, adjPrev_def]
  · simp only [adjNext_def, hlt, ↓reduceDIte, adjPrev_def, ↓reduceIte]
    omega

@[simp, grind =]
theorem adjNext_adjPrev {Nd : ℕ} (h : Fin Nd) : adjNext (adjPrev h) = h := by
  ext
  have hlt_bound := h.isLt
  by_cases h0 : (h : ℕ) = 0
  · have hnot : ¬ (Nd - 1 + 1 < Nd) := by omega
    simp [adjPrev_def, h0, adjNext_def, hnot]
  · have hsub : (h : ℕ) - 1 + 1 < Nd := by omega
    simp only [adjPrev_def, h0, ↓reduceIte, adjNext_def, hsub, ↓reduceDIte]
    omega

/-- Cyclic counterclockwise step bundled as a permutation of `Fin Nd` with inverse `adjPrev`. -/
def adjNextPerm (Nd : ℕ) : Equiv.Perm (Fin Nd) where
  toFun := adjNext
  invFun := adjPrev
  left_inv := adjPrev_adjNext
  right_inv := adjNext_adjPrev

@[simp, grind =]
theorem adjNextPerm_apply {Nd : ℕ} (h : Fin Nd) : adjNextPerm Nd h = adjNext h := rfl

@[simp, grind =]
theorem adjNextPerm_symm_apply {Nd : ℕ} (h : Fin Nd) : (adjNextPerm Nd).symm h = adjPrev h := rfl

/-- When $N_d \ge 2$, the counterclockwise neighbor `adjNext h` is distinct from `h`. -/
theorem adjNext_ne_self {Nd : ℕ} (hNd : 2 ≤ Nd) (h : Fin Nd) : adjNext h ≠ h := by
  intro heq
  have hval : (adjNext h : ℕ) = (h : ℕ) := congrArg Fin.val heq
  have hlt_bound := h.isLt
  by_cases hlt : (h : ℕ) + 1 < Nd
  · rw [val_adjNext_of_lt hlt] at hval
    omega
  · rw [val_adjNext_of_succ_eq (by omega)] at hval
    omega

/-- When $N_d \ge 2$, the clockwise neighbor `adjPrev h` is distinct from `h`. -/
theorem adjPrev_ne_self {Nd : ℕ} (hNd : 2 ≤ Nd) (h : Fin Nd) : adjPrev h ≠ h := by
  intro heq
  have hnext : h = adjNext h := by simpa [heq] using (adjNext_adjPrev h).symm
  exact adjNext_ne_self hNd h hnext.symm

/-- When $N_d \ge 3$, the two adjacent directions `adjPrev h` and `adjNext h` are distinct. -/
theorem adjPrev_ne_adjNext {Nd : ℕ} (hNd : 3 ≤ Nd) (h : Fin Nd) : adjPrev h ≠ adjNext h := by
  intro heq
  have hp : (adjPrev h : ℕ) = (adjNext h : ℕ) := congrArg Fin.val heq
  have hlt_bound := h.isLt
  by_cases h0 : (h : ℕ) = 0
  · have hlt : (h : ℕ) + 1 < Nd := by omega
    simp only [adjPrev_def, h0, ↓reduceIte, val_adjNext_of_lt hlt] at hp
    omega
  · have hpos : 0 < (h : ℕ) := Nat.pos_of_ne_zero h0
    rw [val_adjPrev_of_pos hpos] at hp
    by_cases hlt : (h : ℕ) + 1 < Nd
    · rw [val_adjNext_of_lt hlt] at hp
      omega
    · rw [val_adjNext_of_succ_eq (by omega)] at hp
      omega

end DiscreteDirections

/-! ### 3. Reduced Velocity Distribution and Local Pedestrian Density -/

section VelocityDistribution

/-- Reduced angular velocity measure
$f(t, \mathbf{x}, \cdot) = \sum_{i=1}^{N_d} f^i(t, \mathbf{x})\,\delta_{\theta_i}$ at time $t$
and position $\mathbf{x} \in \mathbb{R}^2$. -/
noncomputable def reducedVelocityMeasure {Nd : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : MeasureTheory.Measure ℝ :=
  ∑ i : Fin Nd, ENNReal.ofReal (f t x i) • MeasureTheory.Measure.dirac (discreteAngle Nd i)

theorem reducedVelocityMeasure_def {Nd : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    reducedVelocityMeasure f t x =
      ∑ i : Fin Nd, ENNReal.ofReal (f t x i) • MeasureTheory.Measure.dirac (discreteAngle Nd i) :=
  rfl

/-- Local pedestrian density $\rho(t, \mathbf{x}) = \sum_{i=1}^{N_d} f^i(t, \mathbf{x})$. -/
def localDensity {Nd : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin Nd, f t x i

theorem localDensity_def {Nd : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    localDensity f t x = ∑ i : Fin Nd, f t x i := rfl

@[simp, grind =]
theorem localDensity_zero (Nd : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    localDensity (0 : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ) t x = 0 := by
  simp [localDensity_def]

@[simp]
theorem localDensity_add {Nd : ℕ}
    (f g : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    localDensity (f + g) t x = localDensity f t x + localDensity g t x := by
  simp [localDensity_def, Finset.sum_add_distrib]

@[simp]
theorem localDensity_smul {Nd : ℕ} (c : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    localDensity (c • f) t x = c * localDensity f t x := by
  simp [localDensity_def, Finset.mul_sum]

/-- If every directional density component $f^i(t, \mathbf{x})$ is nonnegative, then
$\rho(t, \mathbf{x}) \ge 0$. -/
theorem localDensity_nonneg {Nd : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ i, 0 ≤ f t x i) :
    0 ≤ localDensity f t x :=
  Finset.sum_nonneg fun i _ ↦ hf i

@[simp]
theorem reducedVelocityMeasure_apply {Nd : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) {s : Set ℝ} (hs : MeasurableSet s) :
    reducedVelocityMeasure f t x s =
      ∑ i : Fin Nd, ENNReal.ofReal (f t x i) * s.indicator 1 (discreteAngle Nd i) := by
  rw [reducedVelocityMeasure_def]
  simp only [sum_apply, smul_apply, MeasureTheory.Measure.dirac_apply' _ hs, smul_eq_mul]

/-- Total `ℝ≥0∞` mass of `reducedVelocityMeasure` equals `ENNReal.ofReal (localDensity f t x)`
when all directional components are nonnegative. -/
theorem reducedVelocityMeasure_univ {Nd : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ i, 0 ≤ f t x i) :
    reducedVelocityMeasure f t x Set.univ = ENNReal.ofReal (localDensity f t x) := by
  rw [reducedVelocityMeasure_apply f t x MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [localDensity_def, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf i]

/-- `reducedVelocityMeasure f t x` is always a finite Borel measure on $\mathbb{R}$. -/
instance instIsFiniteMeasureReducedVelocityMeasure {Nd : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    MeasureTheory.IsFiniteMeasure (reducedVelocityMeasure f t x) where
  measure_univ_lt_top := by
    rw [reducedVelocityMeasure_apply f t x MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.ofReal_lt_top

/-- Total real-valued mass `(reducedVelocityMeasure f t x).real Set.univ` equals the local
pedestrian density `localDensity f t x` whenever all directional densities are nonnegative. -/
@[simp]
theorem reducedVelocityMeasure_real_univ {Nd : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ i, 0 ≤ f t x i) :
    (reducedVelocityMeasure f t x).real Set.univ = localDensity f t x := by
  rw [MeasureTheory.measureReal_def, reducedVelocityMeasure_univ hf,
    ENNReal.toReal_ofReal (localDensity_nonneg hf)]

/-- Every test function $\varphi : \mathbb{R} \to \mathbb{R}$ is Bochner-integrable against the
finite discrete measure `reducedVelocityMeasure f t x`. -/
theorem integrable_reducedVelocityMeasure {Nd : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (φ : ℝ → ℝ) :
    MeasureTheory.Integrable φ (reducedVelocityMeasure f t x) := by
  rw [reducedVelocityMeasure_def]
  exact MeasureTheory.integrable_finsetSum_measure.mpr fun i _ ↦
    (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Integrating a test function $\varphi : \mathbb{R} \to \mathbb{R}$ against
`reducedVelocityMeasure f t x` evaluates the discrete angular sum
$\sum_{i=1}^{N_d} f^i(t, \mathbf{x})\,\varphi(\theta_i)$ whenever $f^i(t, \mathbf{x}) \ge 0$. -/
theorem integral_reducedVelocityMeasure {Nd : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ i, 0 ≤ f t x i) (φ : ℝ → ℝ) :
    ∫ θ, φ θ ∂(reducedVelocityMeasure f t x) =
      ∑ i : Fin Nd, f t x i * φ (discreteAngle Nd i) := by
  rw [reducedVelocityMeasure_def, MeasureTheory.integral_finsetSum_measure fun i _ ↦
    (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
    ENNReal.toReal_ofReal (hf i), smul_eq_mul]

end VelocityDistribution

/-! ### 4. Dimensionless Reference Scaling -/

section DimensionlessScaling

/-- Reference time scale $T = D / V_M$ determined by characteristic domain length $D$ and maximal
walking speed $V_M$. -/
noncomputable def refTime (D VM : ℝ) : ℝ := D / VM

theorem refTime_def (D VM : ℝ) : refTime D VM = D / VM := rfl

/-- For positive reference length $D > 0$ and maximal speed $V_M > 0$, `refTime D VM` is strictly
positive. -/
theorem refTime_pos {D VM : ℝ} (hD : 0 < D) (hV : 0 < VM) : 0 < refTime D VM := div_pos hD hV

/-- When $D \ne 0$ and $V_M \ne 0$, `refTime D VM` is nonzero. -/
theorem refTime_ne_zero {D VM : ℝ} (hD : D ≠ 0) (hV : VM ≠ 0) : refTime D VM ≠ 0 :=
  div_ne_zero hD hV

/-- Reference time $T = 137.5 / 2 = 68.75\text{ s}$ for the Hobby Airport simulations
($D = 137.5\text{ m}$, $V_M = 2\text{ m/s}$). -/
theorem refTime_hobbyAirport : refTime (275 / 2) 2 = 275 / 4 := by
  rw [refTime_def]
  norm_num

/-- Linear equivalence $\mathbf{x} \mapsto D^{-1} \mathbf{x}$ mapping dimensional position
$\mathbf{x} \in \mathbb{R}^2$ to dimensionless position $\hat{\mathbf{x}} = \mathbf{x} / D$. -/
noncomputable def dimlessPosEquiv (D : ℝ) (hD : 0 < D) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := D⁻¹ • x
  map_add' x y := smul_add D⁻¹ x y
  map_smul' c x := by simp [smul_comm D⁻¹ c x]
  invFun xHat := D • xHat
  left_inv x := by simp [smul_smul, hD.ne']
  right_inv xHat := by simp [smul_smul, hD.ne']

@[simp, grind =]
theorem dimlessPosEquiv_apply (D : ℝ) (hD : 0 < D) (x : EuclideanSpace ℝ (Fin 2)) :
    dimlessPosEquiv D hD x = D⁻¹ • x := rfl

@[simp, grind =]
theorem dimlessPosEquiv_symm_apply (D : ℝ) (hD : 0 < D) (xHat : EuclideanSpace ℝ (Fin 2)) :
    (dimlessPosEquiv D hD).symm xHat = D • xHat := rfl

/-- Euclidean norm under `dimlessPosEquiv` divides by $D$. -/
theorem norm_dimlessPosEquiv (D : ℝ) (hD : 0 < D) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖dimlessPosEquiv D hD x‖ = ‖x‖ / D := by
  rw [dimlessPosEquiv_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hD, inv_mul_eq_div]

/-- Linear equivalence $t \mapsto t / T$ mapping dimensional time $t \in \mathbb{R}$ to
dimensionless time $\hat{t} = t / \mathrm{refTime}(D, V_M)$. -/
noncomputable def dimlessTimeEquiv (D VM : ℝ) (hD : 0 < D) (hV : 0 < VM) : ℝ ≃ₗ[ℝ] ℝ where
  toFun t := t / refTime D VM
  map_add' t₁ t₂ := add_div t₁ t₂ (refTime D VM)
  map_smul' c t := by simp only [RingHom.id_apply, smul_eq_mul, mul_div_assoc]
  invFun tHat := tHat * refTime D VM
  left_inv t := div_mul_cancel₀ t (refTime_pos hD hV).ne'
  right_inv tHat := mul_div_cancel_right₀ tHat (refTime_pos hD hV).ne'

@[simp, grind =]
theorem dimlessTimeEquiv_apply (D VM : ℝ) (hD : 0 < D) (hV : 0 < VM) (t : ℝ) :
    dimlessTimeEquiv D VM hD hV t = t / refTime D VM := rfl

@[simp, grind =]
theorem dimlessTimeEquiv_symm_apply (D VM : ℝ) (hD : 0 < D) (hV : 0 < VM) (tHat : ℝ) :
    (dimlessTimeEquiv D VM hD hV).symm tHat = tHat * refTime D VM := rfl

/-- Dimensionless walking speed $\hat{v} = v / V_M$. -/
noncomputable def dimlessSpeed (VM v : ℝ) : ℝ := v / VM

theorem dimlessSpeed_def (VM v : ℝ) : dimlessSpeed VM v = v / VM := rfl

@[simp, grind =]
theorem dimlessSpeed_zero (VM : ℝ) : dimlessSpeed VM 0 = 0 := zero_div VM

@[simp]
theorem dimlessSpeed_self {VM : ℝ} (hV : VM ≠ 0) : dimlessSpeed VM VM = 1 := div_self hV

/-- For $V_M > 0$, dimensional speeds $v \in [0, V_M]$ normalize into $[0, 1]$. -/
theorem dimlessSpeed_mem_Icc {VM v : ℝ} (hV : 0 < VM) (hv : v ∈ Set.Icc 0 VM) :
    dimlessSpeed VM v ∈ Set.Icc 0 1 :=
  ⟨div_nonneg hv.1 hV.le, (div_le_one hV).mpr hv.2⟩

/-- Dimensionless directional distribution
$\hat{f}^i(\hat{t}, \hat{\mathbf{x}}) = f^i(\hat{t} T, D \hat{\mathbf{x}}) / \rho_M$. -/
noncomputable def dimlessDist {Nd : ℕ} (D VM ρM : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (tHat : ℝ) (xHat : EuclideanSpace ℝ (Fin 2)) (i : Fin Nd) : ℝ :=
  f (tHat * refTime D VM) (D • xHat) i / ρM

theorem dimlessDist_def {Nd : ℕ} (D VM ρM : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (tHat : ℝ) (xHat : EuclideanSpace ℝ (Fin 2)) (i : Fin Nd) :
    dimlessDist D VM ρM f tHat xHat i = f (tHat * refTime D VM) (D • xHat) i / ρM := rfl

@[simp]
theorem dimlessDist_zero {Nd : ℕ} (D VM ρM : ℝ)
    (tHat : ℝ) (xHat : EuclideanSpace ℝ (Fin 2)) (i : Fin Nd) :
    dimlessDist D VM ρM (0 : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ) tHat xHat i = 0 := by
  simp [dimlessDist_def]

/-- Evaluating `dimlessDist` at the dimensionless images of `(t, x)` recovers `f t x i / ρM`. -/
theorem dimlessDist_dimlessCoords {Nd : ℕ} {D VM : ℝ} (hD : 0 < D) (hV : 0 < VM) (ρM : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin Nd) :
    dimlessDist D VM ρM f (dimlessTimeEquiv D VM hD hV t) (dimlessPosEquiv D hD x) i =
      f t x i / ρM := by
  rw [dimlessDist_def, dimlessTimeEquiv_apply, div_mul_cancel₀ t (refTime_pos hD hV).ne',
    dimlessPosEquiv_apply, smul_inv_smul₀ hD.ne']

/-- Local density of the dimensionless distribution `dimlessDist` equals the dimensional local
density evaluated at $(\hat{t} T, D \hat{\mathbf{x}})$ divided by $\rho_M$. -/
@[simp, grind =]
theorem localDensity_dimlessDist {Nd : ℕ} (D VM ρM : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → Fin Nd → ℝ)
    (tHat : ℝ) (xHat : EuclideanSpace ℝ (Fin 2)) :
    localDensity (dimlessDist D VM ρM f) tHat xHat =
      localDensity f (tHat * refTime D VM) (D • xHat) / ρM := by
  simp only [localDensity_def, dimlessDist_def, Finset.sum_div]

end DimensionlessScaling

/-! ### 5. Cubic Hermite Walking Speed Law -/

section CubicWalkingSpeed

/-- Critical dimensionless density $\rho_c(\alpha) = \alpha / 5$ separating the free-flow regime
from the slowdown zone. -/
noncomputable def criticalDensity (α : ℝ) : ℝ := α / 5

theorem criticalDensity_def (α : ℝ) : criticalDensity α = α / 5 := rfl

@[simp, grind =]
theorem criticalDensity_zero : criticalDensity 0 = 0 := by norm_num [criticalDensity_def]

/-- When $\alpha < 5$, the critical density satisfies $\rho_c(\alpha) < 1$. -/
theorem criticalDensity_lt_one {α : ℝ} (hα : α < 5) : criticalDensity α < 1 := by
  rw [criticalDensity_def]
  linarith

/-- Denominator $\alpha^3 - 15\alpha^2 + 75\alpha - 125$ of the cubic walking-speed coefficients
$a_0, a_1, a_2, a_3$. -/
def speedDenom (α : ℝ) : ℝ := α ^ 3 - 15 * α ^ 2 + 75 * α - 125

theorem speedDenom_def (α : ℝ) : speedDenom α = α ^ 3 - 15 * α ^ 2 + 75 * α - 125 := rfl

/-- Exact cube factorization $\alpha^3 - 15\alpha^2 + 75\alpha - 125 = (\alpha - 5)^3$. -/
theorem speedDenom_eq_pow (α : ℝ) : speedDenom α = (α - 5) ^ 3 := by
  rw [speedDenom_def]
  ring

/-- For $\alpha < 5$, `speedDenom α` is strictly negative. -/
theorem speedDenom_neg {α : ℝ} (hα : α < 5) : speedDenom α < 0 := by
  rw [speedDenom_eq_pow]
  exact Odd.pow_neg (by decide) (by linarith)

/-- For $\alpha \ne 5$, `speedDenom α` is nonzero. -/
theorem speedDenom_ne_zero {α : ℝ} (hα : α ≠ 5) : speedDenom α ≠ 0 := by
  rw [speedDenom_eq_pow]
  exact pow_ne_zero 3 (sub_ne_zero.mpr hα)

/-- Constant coefficient $a_0(\alpha) = \frac{75\alpha^2 - 125\alpha}{\mathrm{speedDenom}(\alpha)}$
of the slowdown cubic. -/
noncomputable def speedCoeff0 (α : ℝ) : ℝ := (1 / speedDenom α) * (75 * α ^ 2 - 125 * α)

theorem speedCoeff0_def (α : ℝ) : speedCoeff0 α = (1 / speedDenom α) * (75 * α ^ 2 - 125 * α) := rfl

/-- Linear coefficient $a_1(\alpha) = \frac{-150\alpha^2}{\mathrm{speedDenom}(\alpha)}$ of the
slowdown cubic. -/
noncomputable def speedCoeff1 (α : ℝ) : ℝ := (1 / speedDenom α) * (-150 * α ^ 2)

theorem speedCoeff1_def (α : ℝ) : speedCoeff1 α = (1 / speedDenom α) * (-150 * α ^ 2) := rfl

/-- Quadratic coefficient
$a_2(\alpha) = \frac{75\alpha^2 + 375\alpha}{\mathrm{speedDenom}(\alpha)}$ of the slowdown cubic. -/
noncomputable def speedCoeff2 (α : ℝ) : ℝ := (1 / speedDenom α) * (75 * α ^ 2 + 375 * α)

theorem speedCoeff2_def (α : ℝ) : speedCoeff2 α = (1 / speedDenom α) * (75 * α ^ 2 + 375 * α) := rfl

/-- Cubic coefficient $a_3(\alpha) = \frac{-250\alpha}{\mathrm{speedDenom}(\alpha)}$ of the
slowdown cubic. -/
noncomputable def speedCoeff3 (α : ℝ) : ℝ := (1 / speedDenom α) * (-250 * α)

theorem speedCoeff3_def (α : ℝ) : speedCoeff3 α = (1 / speedDenom α) * (-250 * α) := rfl

/-- Heuristic third-order polynomial $a_3 \rho^3 + a_2 \rho^2 + a_1 \rho + a_0$ governing pedestrian
walking speed in the high-density slowdown zone $\rho > \rho_c(\alpha)$. -/
noncomputable def slowdownPoly (α ρ : ℝ) : ℝ :=
  speedCoeff3 α * ρ ^ 3 + speedCoeff2 α * ρ ^ 2 + speedCoeff1 α * ρ + speedCoeff0 α

theorem slowdownPoly_def (α ρ : ℝ) :
    slowdownPoly α ρ =
      speedCoeff3 α * ρ ^ 3 + speedCoeff2 α * ρ ^ 2 + speedCoeff1 α * ρ + speedCoeff0 α := rfl

@[simp]
theorem slowdownPoly_zero_left (ρ : ℝ) : slowdownPoly 0 ρ = 0 := by
  simp [slowdownPoly_def, speedCoeff0_def, speedCoeff1_def, speedCoeff2_def, speedCoeff3_def]

/-- Factored form of `slowdownPoly` exhibiting its double root at $\rho = 1$:
$P_\alpha(\rho) = \frac{\alpha(\rho - 1)^2 (-250\rho + 75\alpha - 125)}{(\alpha - 5)^3}$ for
$\alpha \ne 5$. -/
theorem slowdownPoly_eq_factored {α : ℝ} (hα : α ≠ 5) (ρ : ℝ) :
    slowdownPoly α ρ = α * (ρ - 1) ^ 2 * (-250 * ρ + 75 * α - 125) / (α - 5) ^ 3 := by
  have hd : speedDenom α ≠ 0 := speedDenom_ne_zero hα
  have hsub : (α - 5) ^ 3 ≠ 0 := by rwa [← speedDenom_eq_pow]
  rw [slowdownPoly_def, speedCoeff0_def, speedCoeff1_def, speedCoeff2_def, speedCoeff3_def,
    speedDenom_eq_pow]
  field_simp [hsub]
  ring

/-- Exact derivative of `slowdownPoly α` at any density $\rho \in \mathbb{R}$ for $\alpha \ne 5$:
$P_\alpha'(\rho) = \frac{750\,\alpha\,(\rho - 1)\,(\rho_c(\alpha) - \rho)}{(\alpha - 5)^3}$. -/
theorem hasDerivAt_slowdownPoly {α : ℝ} (hα : α ≠ 5) (ρ : ℝ) :
    HasDerivAt (slowdownPoly α)
      (750 * α * (ρ - 1) * (criticalDensity α - ρ) / (α - 5) ^ 3) ρ := by
  have hraw : HasDerivAt (slowdownPoly α)
      (speedCoeff3 α * (3 * ρ ^ 2) + speedCoeff2 α * (2 * ρ) + speedCoeff1 α * 1) ρ := by
    rw [funext (slowdownPoly_def α)]
    have h3 : HasDerivAt (fun x : ℝ ↦ speedCoeff3 α * x ^ 3)
        (speedCoeff3 α * (3 * ρ ^ 2)) ρ := by
      simpa using (hasDerivAt_pow 3 ρ).const_mul (speedCoeff3 α)
    have h2 : HasDerivAt (fun x : ℝ ↦ speedCoeff2 α * x ^ 2)
        (speedCoeff2 α * (2 * ρ)) ρ := by
      simpa using (hasDerivAt_pow 2 ρ).const_mul (speedCoeff2 α)
    have h1 : HasDerivAt (fun x : ℝ ↦ speedCoeff1 α * x) (speedCoeff1 α * 1) ρ :=
      (hasDerivAt_id ρ).const_mul (speedCoeff1 α)
    simpa using ((h3.add h2).add h1).add_const (speedCoeff0 α)
  refine hraw.congr_deriv ?_
  have hsub : (α - 5) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hα)
  rw [speedCoeff1_def, speedCoeff2_def, speedCoeff3_def, speedDenom_eq_pow, criticalDensity_def]
  field_simp [hsub]
  ring

/-- Formula for `deriv (slowdownPoly α) ρ` for $\alpha \ne 5$. -/
theorem deriv_slowdownPoly {α : ℝ} (hα : α ≠ 5) (ρ : ℝ) :
    deriv (slowdownPoly α) ρ =
      750 * α * (ρ - 1) * (criticalDensity α - ρ) / (α - 5) ^ 3 :=
  (hasDerivAt_slowdownPoly hα ρ).deriv

/-- Equivalent denominator-cleared numerator form of `deriv (slowdownPoly α) ρ`:
$P_\alpha'(\rho) = \frac{150\,\alpha\,(\rho - 1)\,(\alpha - 5\rho)}{(\alpha - 5)^3}$. -/
theorem deriv_slowdownPoly_eq {α : ℝ} (hα : α ≠ 5) (ρ : ℝ) :
    deriv (slowdownPoly α) ρ = 150 * α * (ρ - 1) * (α - 5 * ρ) / (α - 5) ^ 3 := by
  rw [deriv_slowdownPoly hα, criticalDensity_def]
  ring

/-- First Hermite interpolation condition: $P_\alpha(\rho_c(\alpha)) = \alpha$ for
$\alpha \ne 5$. -/
theorem slowdownPoly_criticalDensity {α : ℝ} (hα : α ≠ 5) :
    slowdownPoly α (criticalDensity α) = α := by
  have hsub : (α - 5) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hα)
  rw [slowdownPoly_eq_factored hα, criticalDensity_def]
  field_simp [hsub]
  ring

/-- Second Hermite interpolation condition: $P_\alpha'(\rho_c(\alpha)) = 0$ for $\alpha \ne 5$. -/
theorem deriv_slowdownPoly_criticalDensity {α : ℝ} (hα : α ≠ 5) :
    deriv (slowdownPoly α) (criticalDensity α) = 0 := by
  rw [deriv_slowdownPoly hα, sub_self, mul_zero, zero_div]

/-- Third Hermite interpolation condition: $P_\alpha(1) = 0$ for $\alpha \ne 5$. -/
theorem slowdownPoly_one {α : ℝ} (hα : α ≠ 5) : slowdownPoly α 1 = 0 := by
  rw [slowdownPoly_eq_factored hα]
  ring

/-- Fourth Hermite interpolation condition: $P_\alpha'(1) = 0$ for $\alpha \ne 5$. -/
theorem deriv_slowdownPoly_one {α : ℝ} (hα : α ≠ 5) : deriv (slowdownPoly α) 1 = 0 := by
  rw [deriv_slowdownPoly hα, sub_self, mul_zero, zero_mul, zero_div]

/-- Bundled polynomial $P_\alpha \in \mathbb{R}[X]$ whose evaluation is `slowdownPoly α`. -/
noncomputable def slowdownPolynomial (α : ℝ) : Polynomial ℝ :=
  Polynomial.C (speedCoeff3 α) * Polynomial.X ^ 3 +
    Polynomial.C (speedCoeff2 α) * Polynomial.X ^ 2 +
    Polynomial.C (speedCoeff1 α) * Polynomial.X +
    Polynomial.C (speedCoeff0 α)

theorem slowdownPolynomial_def (α : ℝ) :
    slowdownPolynomial α =
      Polynomial.C (speedCoeff3 α) * Polynomial.X ^ 3 +
        Polynomial.C (speedCoeff2 α) * Polynomial.X ^ 2 +
        Polynomial.C (speedCoeff1 α) * Polynomial.X +
        Polynomial.C (speedCoeff0 α) := rfl

@[simp, grind =]
theorem eval_slowdownPolynomial (α ρ : ℝ) :
    (slowdownPolynomial α).eval ρ = slowdownPoly α ρ := by
  simp [slowdownPolynomial_def, slowdownPoly_def]

/-- `slowdownPolynomial α` has degree at most $3$. -/
theorem natDegree_slowdownPolynomial_le (α : ℝ) : (slowdownPolynomial α).natDegree ≤ 3 := by
  rw [slowdownPolynomial_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le ?_ ((by compute_degree : _ ≤ 1).trans (by decide)))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · compute_degree
  · exact (by compute_degree : _ ≤ 2).trans (by decide)

/-- Evaluating the algebraic derivative `(slowdownPolynomial α).derivative` at $\rho$ agrees with
`deriv (slowdownPoly α) ρ` for $\alpha \ne 5$. -/
theorem eval_derivative_slowdownPolynomial {α : ℝ} (hα : α ≠ 5) (ρ : ℝ) :
    (slowdownPolynomial α).derivative.eval ρ = deriv (slowdownPoly α) ρ := by
  have hsub : (α - 5) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.mpr hα)
  rw [slowdownPolynomial_def, deriv_slowdownPoly hα]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_X, mul_one, add_zero,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [speedCoeff1_def, speedCoeff2_def, speedCoeff3_def, speedDenom_eq_pow, criticalDensity_def]
  field_simp [hsub]
  ring

private lemma hermite_cubic_coeffs_zero {r : ℝ} (hr : r ≠ 1) {d₀ d₁ d₂ d₃ : ℝ}
    (h1 : d₀ + d₁ * r + d₂ * r ^ 2 + d₃ * r ^ 3 = 0)
    (h2 : d₁ + 2 * d₂ * r + 3 * d₃ * r ^ 2 = 0)
    (h3 : d₀ + d₁ + d₂ + d₃ = 0)
    (h4 : d₁ + 2 * d₂ + 3 * d₃ = 0) :
    d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 := by
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hd3_cube : (r - 1) ^ 3 * d₃ = 0 := by
    linear_combination -2 * h1 + (r - 1) * h2 + 2 * h3 + (r - 1) * h4
  have hd3 : d₃ = 0 := (mul_eq_zero.mp hd3_cube).resolve_left (pow_ne_zero 3 hsub)
  have hd2_lin : 2 * (r - 1) * d₂ = 0 := by
    linear_combination h2 - h4 - 3 * (r ^ 2 - 1) * hd3
  have hd2 : d₂ = 0 :=
    (mul_eq_zero.mp hd2_lin).resolve_left (mul_ne_zero two_ne_zero hsub)
  have hd1 : d₁ = 0 := by linear_combination h4 - 2 * hd2 - 3 * hd3
  have hd0 : d₀ = 0 := by linear_combination h3 - hd1 - hd2 - hd3
  exact ⟨hd0, hd1, hd2, hd3⟩

private lemma poly_eval_cubic_of_natDegree_le_three {P : Polynomial ℝ} (hdeg : P.natDegree ≤ 3) :
    (∀ x : ℝ, P.eval x =
      P.coeff 0 + P.coeff 1 * x + P.coeff 2 * x ^ 2 + P.coeff 3 * x ^ 3) ∧
    (∀ x : ℝ, P.derivative.eval x =
      P.coeff 1 + 2 * P.coeff 2 * x + 3 * P.coeff 3 * x ^ 2) := by
  have hP : P = ∑ i ∈ Finset.range 4, Polynomial.monomial i (P.coeff i) :=
    Polynomial.as_sum_range' P 4 (Nat.lt_succ_of_le hdeg)
  constructor
  · intro x
    conv_lhs => rw [hP]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Polynomial.eval_add, Polynomial.eval_monomial]
    ring
  · intro x
    conv_lhs => rw [hP]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Polynomial.derivative_add, Polynomial.derivative_monomial, Nat.cast_zero, mul_zero,
      Polynomial.monomial_zero_right, Polynomial.eval_add,
      Polynomial.eval_monomial, Nat.cast_one, Nat.cast_ofNat]
    ring

/-- Hermite uniqueness for the slowdown law: for $\alpha \ne 5$, any real polynomial $P$ of degree
at most $3$ satisfying $P(\rho_c(\alpha)) = \alpha$, $P'(\rho_c(\alpha)) = 0$, $P(1) = 0$, and
$P'(1) = 0$ evaluates everywhere to `slowdownPoly α`. -/
theorem eval_eq_slowdownPoly_of_hermite {α : ℝ} (hα : α ≠ 5) {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ 3)
    (h_val_c : P.eval (criticalDensity α) = α)
    (h_der_c : P.derivative.eval (criticalDensity α) = 0)
    (h_val_one : P.eval 1 = 0)
    (h_der_one : P.derivative.eval 1 = 0) :
    ∀ ρ : ℝ, P.eval ρ = slowdownPoly α ρ := by
  let Q : Polynomial ℝ := P - slowdownPolynomial α
  have hQdeg : Q.natDegree ≤ 3 :=
    (Polynomial.natDegree_sub_le P (slowdownPolynomial α)).trans
      (max_le hdeg (natDegree_slowdownPolynomial_le α))
  obtain ⟨hevalQ, hderQ⟩ := poly_eval_cubic_of_natDegree_le_three hQdeg
  have hrc_ne : criticalDensity α ≠ 1 := by
    rw [criticalDensity_def]
    intro h
    apply hα
    linarith
  have hQ_val_c : Q.eval (criticalDensity α) = 0 := by
    simp [Q, h_val_c, slowdownPoly_criticalDensity hα]
  have hQ_der_c : Q.derivative.eval (criticalDensity α) = 0 := by
    simp [Q, Polynomial.derivative_sub, h_der_c, eval_derivative_slowdownPolynomial hα,
      deriv_slowdownPoly_criticalDensity hα]
  have hQ_val_one : Q.eval 1 = 0 := by
    simp [Q, h_val_one, slowdownPoly_one hα]
  have hQ_der_one : Q.derivative.eval 1 = 0 := by
    simp [Q, Polynomial.derivative_sub, h_der_one, eval_derivative_slowdownPolynomial hα,
      deriv_slowdownPoly_one hα]
  rw [hevalQ] at hQ_val_c hQ_val_one
  rw [hderQ] at hQ_der_c hQ_der_one
  simp only [mul_one, one_pow] at hQ_val_one hQ_der_one
  obtain ⟨hd0, hd1, hd2, hd3⟩ :=
    hermite_cubic_coeffs_zero hrc_ne hQ_val_c hQ_der_c hQ_val_one hQ_der_one
  intro ρ
  have hQρ : Q.eval ρ = 0 := by
    rw [hevalQ, hd0, hd1, hd2, hd3]
    ring
  have hsub : P.eval ρ - slowdownPoly α ρ = 0 := by simpa [Q] using hQρ
  exact sub_eq_zero.mp hsub

/-- Polynomial-level Hermite uniqueness: any `P : Polynomial ℝ` of degree at most $3$ satisfying
the four Hermite conditions for $\alpha \ne 5$ is equal to `slowdownPolynomial α`. -/
theorem eq_slowdownPolynomial_of_hermite {α : ℝ} (hα : α ≠ 5) {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ 3)
    (h_val_c : P.eval (criticalDensity α) = α)
    (h_der_c : P.derivative.eval (criticalDensity α) = 0)
    (h_val_one : P.eval 1 = 0)
    (h_der_one : P.derivative.eval 1 = 0) :
    P = slowdownPolynomial α := by
  refine Polynomial.funext fun ρ ↦ ?_
  rw [eval_eq_slowdownPoly_of_hermite hα hdeg h_val_c h_der_c h_val_one h_der_one ρ,
    eval_slowdownPolynomial]

/-- Piecewise-cubic dimensionless walking speed $v(\rho)$: constant $\alpha$ in the free-flow
regime $\rho \le \rho_c(\alpha) = \alpha / 5$ and equal to `slowdownPoly α ρ` in the slowdown zone
$\rho > \rho_c(\alpha)$. -/
noncomputable def walkingSpeed (α ρ : ℝ) : ℝ :=
  if ρ ≤ criticalDensity α then α else slowdownPoly α ρ

theorem walkingSpeed_def (α ρ : ℝ) :
    walkingSpeed α ρ = if ρ ≤ criticalDensity α then α else slowdownPoly α ρ := rfl

/-- Free-flow evaluation of `walkingSpeed` when $\rho \le \rho_c(\alpha)$. -/
theorem walkingSpeed_of_le {α ρ : ℝ} (hρ : ρ ≤ criticalDensity α) : walkingSpeed α ρ = α := by
  simp [walkingSpeed_def, hρ]

/-- Slowdown-zone evaluation of `walkingSpeed` when $\rho_c(\alpha) < \rho$. -/
theorem walkingSpeed_of_gt {α ρ : ℝ} (hρ : criticalDensity α < ρ) :
    walkingSpeed α ρ = slowdownPoly α ρ := by
  have hnot : ¬ ρ ≤ criticalDensity α := not_le.mpr hρ
  simp [walkingSpeed_def, hnot]

/-- Continuity-extended slowdown evaluation: for $\alpha \ne 5$ and $\rho_c(\alpha) \le \rho$,
`walkingSpeed α ρ` agrees with `slowdownPoly α ρ`. -/
theorem walkingSpeed_of_ge {α ρ : ℝ} (hα : α ≠ 5) (hρ : criticalDensity α ≤ ρ) :
    walkingSpeed α ρ = slowdownPoly α ρ := by
  rcases hρ.eq_or_lt with rfl | hlt
  · rw [walkingSpeed_of_le le_rfl, slowdownPoly_criticalDensity hα]
  · exact walkingSpeed_of_gt hlt

@[simp, grind =]
theorem walkingSpeed_criticalDensity (α : ℝ) : walkingSpeed α (criticalDensity α) = α := by
  simp [walkingSpeed_def]

/-- At zero density $\rho = 0$ with $\alpha \ge 0$, the walking speed equals $\alpha$. -/
theorem walkingSpeed_zero {α : ℝ} (hα : 0 ≤ α) : walkingSpeed α 0 = α := by
  refine walkingSpeed_of_le ?_
  rw [criticalDensity_def]
  positivity

/-- At maximal dimensionless density $\rho = 1$ (with $\alpha < 5$ so $\rho_c(\alpha) < 1$),
pedestrians stop: $v(1) = 0$. -/
theorem walkingSpeed_one {α : ℝ} (hα : α < 5) : walkingSpeed α 1 = 0 := by
  rw [walkingSpeed_of_gt (criticalDensity_lt_one hα), slowdownPoly_one hα.ne]

/-- Explicit derivative function of `walkingSpeed α` on $\mathbb{R}$. -/
noncomputable def walkingSpeedDeriv (α ρ : ℝ) : ℝ :=
  if ρ ≤ criticalDensity α then 0
  else 750 * α * (ρ - 1) * (criticalDensity α - ρ) / (α - 5) ^ 3

theorem walkingSpeedDeriv_def (α ρ : ℝ) :
    walkingSpeedDeriv α ρ =
      if ρ ≤ criticalDensity α then 0
      else 750 * α * (ρ - 1) * (criticalDensity α - ρ) / (α - 5) ^ 3 := rfl

/-- Global differentiability of `walkingSpeed α` on $\mathbb{R}$ for $\alpha \ne 5$, with
derivative `walkingSpeedDeriv α ρ`. -/
theorem hasDerivAt_walkingSpeed {α : ℝ} (hα : α ≠ 5) (ρ : ℝ) :
    HasDerivAt (walkingSpeed α) (walkingSpeedDeriv α ρ) ρ := by
  rcases lt_trichotomy ρ (criticalDensity α) with hlt | rfl | hgt
  · simp only [walkingSpeedDeriv_def, hlt.le, ↓reduceIte]
    refine (hasDerivAt_const ρ α).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with y hy
    exact walkingSpeed_of_le hy.le
  · simp only [walkingSpeedDeriv_def, le_rfl, ↓reduceIte]
    have hleft : HasDerivWithinAt (walkingSpeed α) 0 (Set.Iic (criticalDensity α))
        (criticalDensity α) :=
      (hasDerivAt_const (criticalDensity α) α).hasDerivWithinAt.congr
        (fun y hy ↦ walkingSpeed_of_le hy) (walkingSpeed_criticalDensity α)
    have hpoly : HasDerivAt (slowdownPoly α) 0 (criticalDensity α) := by
      simpa using hasDerivAt_slowdownPoly hα (criticalDensity α)
    have hright : HasDerivWithinAt (walkingSpeed α) 0 (Set.Ici (criticalDensity α))
        (criticalDensity α) :=
      hpoly.hasDerivWithinAt.congr
        (fun y hy ↦ walkingSpeed_of_ge hα hy)
        (walkingSpeed_of_ge hα le_rfl)
    have hunion : HasDerivWithinAt (walkingSpeed α) 0
        (Set.Iic (criticalDensity α) ∪ Set.Ici (criticalDensity α)) (criticalDensity α) :=
      hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · have hnot : ¬ ρ ≤ criticalDensity α := not_le.mpr hgt
    simp only [walkingSpeedDeriv_def, hnot, ↓reduceIte]
    refine (hasDerivAt_slowdownPoly hα ρ).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with y hy
    exact walkingSpeed_of_gt hy

/-- Pointwise formula for `deriv (walkingSpeed α) ρ` when $\alpha \ne 5$. -/
theorem deriv_walkingSpeed {α : ℝ} (hα : α ≠ 5) (ρ : ℝ) :
    deriv (walkingSpeed α) ρ = walkingSpeedDeriv α ρ :=
  (hasDerivAt_walkingSpeed hα ρ).deriv

/-- `walkingSpeedDeriv α` is continuous on $\mathbb{R}$ because both branches vanish at
$\rho = \rho_c(\alpha)$. -/
theorem continuous_walkingSpeedDeriv (α : ℝ) : Continuous (walkingSpeedDeriv α) := by
  rw [funext (walkingSpeedDeriv_def α)]
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun ρ hρ ↦ ?_
  · fun_prop
  · rw [hρ, sub_self, mul_zero, zero_div]

/-- Global $C^1(\mathbb{R})$ regularity of the piecewise-cubic walking speed `walkingSpeed α` for
every $\alpha \ne 5$. -/
theorem contDiff_walkingSpeed {α : ℝ} (hα : α ≠ 5) : ContDiff ℝ 1 (walkingSpeed α) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun ρ ↦ (hasDerivAt_walkingSpeed hα ρ).differentiableAt, ?_⟩
  have hfun : deriv (walkingSpeed α) = walkingSpeedDeriv α := funext (deriv_walkingSpeed hα)
  rw [hfun]
  exact continuous_walkingSpeedDeriv α

/-- Smooth zero-slope transition at the critical density:
$\partial_\rho v(\rho_c(\alpha)) = 0$ for $\alpha \ne 5$. -/
theorem deriv_walkingSpeed_criticalDensity {α : ℝ} (hα : α ≠ 5) :
    deriv (walkingSpeed α) (criticalDensity α) = 0 := by
  simp [deriv_walkingSpeed hα, walkingSpeedDeriv_def]

/-- Zero slope at maximal pedestrian density: $\partial_\rho v(1) = 0$ for $\alpha < 5$. -/
theorem deriv_walkingSpeed_one {α : ℝ} (hα : α < 5) : deriv (walkingSpeed α) 1 = 0 := by
  have hnot : ¬ (1 : ℝ) ≤ criticalDensity α := not_le.mpr (criticalDensity_lt_one hα)
  simp [deriv_walkingSpeed hα.ne, walkingSpeedDeriv_def, hnot]

/-- Nonpositivity of `deriv (walkingSpeed α) ρ` across $(-\infty, 1]$ for physical domain-quality
parameters $\alpha \in [0, 1]$. -/
theorem deriv_walkingSpeed_nonpos {α ρ : ℝ} (hα : α ∈ Set.Icc 0 1) (hρ : ρ ≤ 1) :
    deriv (walkingSpeed α) ρ ≤ 0 := by
  have hα5 : α < 5 := by linarith [hα.2]
  rw [deriv_walkingSpeed hα5.ne, walkingSpeedDeriv_def]
  split_ifs with hle
  · exact le_rfl
  · have hgt : criticalDensity α < ρ := not_le.mp hle
    have hnum_nonneg : 0 ≤ 750 * α * (ρ - 1) * (criticalDensity α - ρ) := by
      rw [mul_assoc]
      exact mul_nonneg (mul_nonneg (by norm_num) hα.1)
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    have hden_neg : (α - 5) ^ 3 < 0 := by
      rw [← speedDenom_eq_pow]
      exact speedDenom_neg hα5
    exact div_nonpos_of_nonneg_of_nonpos hnum_nonneg hden_neg.le

/-- Monotone decreasing property of `walkingSpeed α` on $[0, 1]$ for $\alpha \in [0, 1]$. -/
theorem antitoneOn_walkingSpeed {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    AntitoneOn (walkingSpeed α) (Set.Icc 0 1) := by
  have hα5 : α ≠ 5 := by linarith [hα.2]
  have hdiff : Differentiable ℝ (walkingSpeed α) :=
    fun ρ ↦ (hasDerivAt_walkingSpeed hα5 ρ).differentiableAt
  exact antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun ρ hρ ↦ deriv_walkingSpeed_nonpos hα (interior_subset hρ).2

/-- Nonnegativity of `walkingSpeed α ρ` for $\alpha \in [0, 1]$ and $\rho \in [0, 1]$. -/
theorem walkingSpeed_nonneg {α ρ : ℝ} (hα : α ∈ Set.Icc 0 1) (hρ : ρ ∈ Set.Icc 0 1) :
    0 ≤ walkingSpeed α ρ := by
  have hα5 : α < 5 := by linarith [hα.2]
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  calc
    0 = walkingSpeed α 1 := (walkingSpeed_one hα5).symm
    _ ≤ walkingSpeed α ρ := antitoneOn_walkingSpeed hα hρ h1 hρ.2

/-- Upper bound `walkingSpeed α ρ ≤ α` for $\alpha \in [0, 1]$ and $\rho \in [0, 1]$. -/
theorem walkingSpeed_le_alpha {α ρ : ℝ} (hα : α ∈ Set.Icc 0 1) (hρ : ρ ∈ Set.Icc 0 1) :
    walkingSpeed α ρ ≤ α := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  calc
    walkingSpeed α ρ ≤ walkingSpeed α 0 := antitoneOn_walkingSpeed hα h0 hρ hρ.1
    _ = α := walkingSpeed_zero hα.1

/-- Dimensionless walking speed lies in $[0, 1]$ for all $\alpha \in [0, 1]$ and
$\rho \in [0, 1]$. -/
theorem walkingSpeed_mem_Icc {α ρ : ℝ} (hα : α ∈ Set.Icc 0 1) (hρ : ρ ∈ Set.Icc 0 1) :
    walkingSpeed α ρ ∈ Set.Icc 0 1 :=
  ⟨walkingSpeed_nonneg hα hρ, (walkingSpeed_le_alpha hα hρ).trans hα.2⟩

/-- Uniform unit speed bound $|v(\rho)| \le 1$ for $\alpha \in [0, 1]$ and $\rho \in [0, 1]$. -/
theorem abs_walkingSpeed_le_one {α ρ : ℝ} (hα : α ∈ Set.Icc 0 1) (hρ : ρ ∈ Set.Icc 0 1) :
    |walkingSpeed α ρ| ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := walkingSpeed_mem_Icc hα hρ
  exact abs_le.mpr ⟨by linarith, hhi⟩

/-! #### Concrete Figure 1(a) Benchmarks ($\alpha \in \{0, 3/10, 3/5, 1\}$) -/

@[simp, grind =]
theorem walkingSpeed_zero_left (ρ : ℝ) : walkingSpeed 0 ρ = 0 := by
  rw [walkingSpeed_def]
  split_ifs
  · rfl
  · exact slowdownPoly_zero_left ρ

/-- Walking-speed evaluation at domain-quality parameter $\alpha = 3/10$: critical density
$\rho_c(3/10) = 3/50$, free-flow transition speed $v(3/50) = 3/10$, and midpoint walking speed
$v(1/2) = 34125 / 207646$. -/
theorem walkingSpeed_three_tenths_eval :
    criticalDensity (3 / 10) = 3 / 50 ∧
      walkingSpeed (3 / 10) (3 / 50) = 3 / 10 ∧
      walkingSpeed (3 / 10) (1 / 2) = 34125 / 207646 := by
  refine ⟨by norm_num [criticalDensity_def],
    walkingSpeed_of_le (by norm_num [criticalDensity_def]), ?_⟩
  rw [walkingSpeed_of_gt (by norm_num [criticalDensity_def]), slowdownPoly_def,
    speedCoeff0_def, speedCoeff1_def, speedCoeff2_def, speedCoeff3_def, speedDenom_def]
  norm_num

/-- Walking-speed evaluation at domain-quality parameter $\alpha = 3/5$: critical density
$\rho_c(3/5) = 3/25$, free-flow transition speed $v(3/25) = 3/5$, and midpoint walking speed
$v(1/2) = 15375 / 42592$. -/
theorem walkingSpeed_three_fifths_eval :
    criticalDensity (3 / 5) = 3 / 25 ∧
      walkingSpeed (3 / 5) (3 / 25) = 3 / 5 ∧
      walkingSpeed (3 / 5) (1 / 2) = 15375 / 42592 := by
  refine ⟨by norm_num [criticalDensity_def],
    walkingSpeed_of_le (by norm_num [criticalDensity_def]), ?_⟩
  rw [walkingSpeed_of_gt (by norm_num [criticalDensity_def]), slowdownPoly_def,
    speedCoeff0_def, speedCoeff1_def, speedCoeff2_def, speedCoeff3_def, speedDenom_def]
  norm_num

/-- Clear-domain ($\alpha = 1$) slowdown polynomial:
$P_1(\rho) = \frac{25(\rho - 1)^2(5\rho + 1)}{32}$. -/
theorem slowdownPoly_one_left (ρ : ℝ) :
    slowdownPoly 1 ρ = 25 * (ρ - 1) ^ 2 * (5 * ρ + 1) / 32 := by
  rw [slowdownPoly_def, speedCoeff0_def, speedCoeff1_def, speedCoeff2_def, speedCoeff3_def,
    speedDenom_def]
  norm_num
  ring

/-- Clear-domain walking-speed evaluation at $\alpha = 1$: critical density $\rho_c(1) = 1/5$,
free-flow transition speed $v(1/5) = 1$, and midpoint walking speed $v(1/2) = 175 / 256$. -/
theorem walkingSpeed_one_left_eval :
    criticalDensity 1 = 1 / 5 ∧
      walkingSpeed 1 (1 / 5) = 1 ∧
      walkingSpeed 1 (1 / 2) = 175 / 256 := by
  refine ⟨by norm_num [criticalDensity_def], walkingSpeed_criticalDensity _, ?_⟩
  rw [walkingSpeed_of_gt (by norm_num [criticalDensity_def]), slowdownPoly_one_left]
  norm_num

end CubicWalkingSpeed

end Papers.arxiv_2103_15151
