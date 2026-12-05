module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihong Xia, Tingjie Zhou, "Symmetry in
   n-body problem via group representations", arXiv:2106.06346,
   https://arxiv.org/abs/2106.06346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.McGehee.Potential
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Tauto
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Planar Four-Body Coordinate Flattening, Potential Hessians, and Rotating Linearization

This module develops the coordinate-space Fréchet calculus for the planar Newtonian four-body
problem in Lean under standard Lean axioms, bridging the abstract configuration space
$\mathrm{Fin}\, 4 \to \mathbb{R}^2$ to flattened coordinates
$z = (x_1, y_1, x_2, y_2, x_3, y_3, x_4, y_4) \in \mathbb{R}^8$ and sixteen-dimensional
rotating-frame phase space $\mathbb{R}^{16}$:

- **Planar four-body coordinate flattening**: the continuous linear equivalence `vec8EquivConfig`
  identifying $\mathrm{Fin}\, 8 \to \mathbb{R}$ with
  $\mathrm{Fin}\, 4 \to \mathrm{EuclideanSpace}\, \mathbb{R}\, (\mathrm{Fin}\, 2)$, together with
  coordinate-indexing helpers (`bodyOfIdx`, `coordOfIdx`, `flatIdx`), pairwise Euclidean distances
  `pairDist4`, moment of inertia `inertiaVec4`, Newtonian potential `potentialVec4`, and inertia-
  scaled potentials `scaledPotentialVec4` ($\sqrt{I}\, U$) and `sqrtTwoInertiaPotentialVec4`
  ($\sqrt{2 I}\, U$).
- **Genuine Fréchet gradients and Hessian matrices**: coordinate Fréchet gradient `gradVec` and
  Fréchet Hessian matrix `hessianMatrix` on $\mathrm{Fin}\, d \to \mathbb{R}$, critical-point
  equivalence `fderiv_eq_zero_iff_gradVec_eq_zero`, compatibility with `iteratedFDeriv`, and a
  second-order product rule for `ContDiffAt` functions.
- **Closed-form algebraic gradients and Hessians**: away from collisions, explicit entrywise
  algebraic formulas `explicitPotentialGrad4`, `explicitPotentialHessian4`, and
  `explicitSqrtTwoInertiaHessian4` for the gradients and Hessian matrices of $U$, $\sqrt{I}\, U$,
  and $\sqrt{2 I}\, U$, together with Hessian symmetry and simplified critical-point formulas.
- **Sixteen-dimensional rotating-frame linearization**: the $8 \times 8$ block symplectic-rotation
  matrix `blockJ8`, inverse-mass matrix `invMassDiag8`, first-order rotating phase-space vector
  field `rotatingPhaseField4` on $\mathrm{Fin}\, 16 \to \mathbb{R}$, and exact identification of
  its Fréchet Jacobian at any collision-free rest point with `linearizedRotatingMatrix16`.

## Main declarations

- `Papers.«arxiv-2106.06346».vec8EquivConfig`: continuous linear equivalence between flattened
  vectors in $\mathrm{Fin}\, 8 \to \mathbb{R}$ and planar four-body configurations in
  $\mathrm{Fin}\, 4 \to \mathrm{EuclideanSpace}\, \mathbb{R}\, (\mathrm{Fin}\, 2)$.
- `Papers.«arxiv-2106.06346».inertiaVec4`, `Papers.«arxiv-2106.06346».potentialVec4`,
  `Papers.«arxiv-2106.06346».scaledPotentialVec4`,
  `Papers.«arxiv-2106.06346».sqrtTwoInertiaPotentialVec4`: planar four-body moment of inertia,
  Newtonian potential, and scaled potentials on $\mathrm{Fin}\, 8 \to \mathbb{R}$.
- `Papers.«arxiv-2106.06346».gradVec`, `Papers.«arxiv-2106.06346».hessianMatrix`: genuine Fréchet
  gradient vector and Fréchet Hessian matrix on $\mathrm{Fin}\, d \to \mathbb{R}$.
- `Papers.«arxiv-2106.06346».gradVec_potentialVec4`,
  `Papers.«arxiv-2106.06346».hessianMatrix_potentialVec4_eq`,
  `Papers.«arxiv-2106.06346».hessianMatrix_sqrtTwoInertiaPotentialVec4_eq`: closed-form algebraic
  evaluations of the Fréchet gradient and Hessian matrices away from collisions.
- `Papers.«arxiv-2106.06346».blockJ8`, `Papers.«arxiv-2106.06346».rotatingPhaseField4`,
  `Papers.«arxiv-2106.06346».linearizedRotatingMatrix16`,
  `Papers.«arxiv-2106.06346».fderiv_rotatingPhaseField4_eq_linearizedRotatingMatrix16`: rotating-
  frame phase-space flow and its exact sixteen-dimensional Fréchet linearization.

## Source correspondence

From `main_rev.tex`:
- Section 2.1 (`Planar Central Configurations`): `inertiaVec4`, `potentialVec4`,
  `scaledPotentialVec4`, `sqrtTwoInertiaPotentialVec4`.
- Section 2.2 (`Hamiltonian of the n Body Problem`, `\label{con:inventoryflow}`): `blockJ8`,
  `massVec8`, `invMassDiag8`, `rotatingPhaseField4`.
- Sections 3.2 and 3.3 (`The Square Configuration`, `The Center + Equilateral Triangle
  Configuration`): `hessianMatrix_sqrtTwoInertiaPotentialVec4_eq`,
  `explicitSqrtTwoInertiaHessian4`, `hessianMatrix_sqrtTwoInertiaPotentialVec4_isSymm`.
- Sections 4.1 and 4.2 (`Triangle + center problem`, `Square configuration`):
  `hessianMatrix_potentialVec4_eq`, `explicitPotentialHessian4`,
  `hessianMatrix_potentialVec4_isSymm`, `linearizedRotatingMatrix16`,
  `fderiv_rotatingPhaseField4_eq_linearizedRotatingMatrix16`.
-/

public section

namespace Papers.arxiv_2106_06346

open scoped InnerProductSpace Matrix

/-! ### Coordinate indexing helpers and planar four-body flattening -/

/-- Particle index $\lfloor i / 2 \rfloor \in \mathrm{Fin}\, 4$ associated with a flattened
coordinate index $i \in \mathrm{Fin}\, 8$. -/
def bodyOfIdx (idx : Fin 8) : Fin 4 := ⟨idx.1 / 2, by omega⟩

/-- Definitional equality for `bodyOfIdx`. -/
lemma bodyOfIdx_def (idx : Fin 8) : bodyOfIdx idx = ⟨idx.1 / 2, by omega⟩ := by rfl

/-- Spatial axis index $i \bmod 2 \in \mathrm{Fin}\, 2$ associated with a flattened coordinate
index $i \in \mathrm{Fin}\, 8$. -/
def coordOfIdx (idx : Fin 8) : Fin 2 := ⟨idx.1 % 2, by omega⟩

/-- Definitional equality for `coordOfIdx`. -/
lemma coordOfIdx_def (idx : Fin 8) : coordOfIdx idx = ⟨idx.1 % 2, by omega⟩ := by rfl

/-- Flattened coordinate index $2 k + c \in \mathrm{Fin}\, 8$ of particle $k \in \mathrm{Fin}\, 4$
and spatial coordinate $c \in \mathrm{Fin}\, 2$. -/
def flatIdx (k : Fin 4) (c : Fin 2) : Fin 8 := ⟨2 * k.1 + c.1, by omega⟩

/-- Definitional equality for `flatIdx`. -/
lemma flatIdx_def (k : Fin 4) (c : Fin 2) : flatIdx k c = ⟨2 * k.1 + c.1, by omega⟩ := by rfl

@[simp, grind =] lemma bodyOfIdx_zero : bodyOfIdx 0 = 0 := by rfl
@[simp, grind =] lemma bodyOfIdx_one : bodyOfIdx 1 = 0 := by rfl
@[simp, grind =] lemma bodyOfIdx_two : bodyOfIdx 2 = 1 := by rfl
@[simp, grind =] lemma bodyOfIdx_three : bodyOfIdx 3 = 1 := by rfl
@[simp, grind =] lemma bodyOfIdx_four : bodyOfIdx 4 = 2 := by rfl
@[simp, grind =] lemma bodyOfIdx_five : bodyOfIdx 5 = 2 := by rfl
@[simp, grind =] lemma bodyOfIdx_six : bodyOfIdx 6 = 3 := by rfl
@[simp, grind =] lemma bodyOfIdx_seven : bodyOfIdx 7 = 3 := by rfl

@[simp, grind =] lemma coordOfIdx_zero : coordOfIdx 0 = 0 := by rfl
@[simp, grind =] lemma coordOfIdx_one : coordOfIdx 1 = 1 := by rfl
@[simp, grind =] lemma coordOfIdx_two : coordOfIdx 2 = 0 := by rfl
@[simp, grind =] lemma coordOfIdx_three : coordOfIdx 3 = 1 := by rfl
@[simp, grind =] lemma coordOfIdx_four : coordOfIdx 4 = 0 := by rfl
@[simp, grind =] lemma coordOfIdx_five : coordOfIdx 5 = 1 := by rfl
@[simp, grind =] lemma coordOfIdx_six : coordOfIdx 6 = 0 := by rfl
@[simp, grind =] lemma coordOfIdx_seven : coordOfIdx 7 = 1 := by rfl

@[simp, grind =] lemma flatIdx_zero_zero : flatIdx 0 0 = 0 := by rfl
@[simp, grind =] lemma flatIdx_zero_one : flatIdx 0 1 = 1 := by rfl
@[simp, grind =] lemma flatIdx_one_zero : flatIdx 1 0 = 2 := by rfl
@[simp, grind =] lemma flatIdx_one_one : flatIdx 1 1 = 3 := by rfl
@[simp, grind =] lemma flatIdx_two_zero : flatIdx 2 0 = 4 := by rfl
@[simp, grind =] lemma flatIdx_two_one : flatIdx 2 1 = 5 := by rfl
@[simp, grind =] lemma flatIdx_three_zero : flatIdx 3 0 = 6 := by rfl
@[simp, grind =] lemma flatIdx_three_one : flatIdx 3 1 = 7 := by rfl

/-- Reassembling `bodyOfIdx` and `coordOfIdx` via `flatIdx` recovers the original index. -/
@[simp, grind =]
lemma flatIdx_bodyOfIdx_coordOfIdx (idx : Fin 8) :
    flatIdx (bodyOfIdx idx) (coordOfIdx idx) = idx := by
  fin_cases idx <;> rfl

/-- Extracting the particle index from `flatIdx k c` yields `k`. -/
@[simp, grind =]
lemma bodyOfIdx_flatIdx (k : Fin 4) (c : Fin 2) : bodyOfIdx (flatIdx k c) = k := by
  fin_cases k <;> fin_cases c <;> rfl

/-- Extracting the axis index from `flatIdx k c` yields `c`. -/
@[simp, grind =]
lemma coordOfIdx_flatIdx (k : Fin 4) (c : Fin 2) : coordOfIdx (flatIdx k c) = c := by
  fin_cases k <;> fin_cases c <;> rfl

/-- Equality of `flatIdx` pairs reduces to equality of both particle and axis indices. -/
@[simp, grind =]
lemma flatIdx_inj {k₁ k₂ : Fin 4} {c₁ c₂ : Fin 2} :
    flatIdx k₁ c₁ = flatIdx k₂ c₂ ↔ k₁ = k₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · simpa using congrArg bodyOfIdx h
  · simpa using congrArg coordOfIdx h

private def vec8LinearEquivConfig :
    (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 4 → EuclideanSpace ℝ (Fin 2)) where
  toFun z k := WithLp.toLp 2 ![z ⟨2 * k.1, by omega⟩, z ⟨2 * k.1 + 1, by omega⟩]
  invFun q idx := q ⟨idx.1 / 2, by omega⟩ ⟨idx.1 % 2, by omega⟩
  map_add' x y := by ext k c; fin_cases k <;> fin_cases c <;> simp
  map_smul' r x := by ext k c; fin_cases k <;> fin_cases c <;> simp
  left_inv z := by ext idx; fin_cases idx <;> rfl
  right_inv q := by ext k c; fin_cases k <;> fin_cases c <;> rfl

/-- Continuous linear equivalence identifying flattened coordinates
$z = (x_1, y_1, x_2, y_2, x_3, y_3, x_4, y_4) \in \mathrm{Fin}\, 8 \to \mathbb{R}$ with planar
four-body configurations in $\mathrm{Fin}\, 4 \to \mathrm{EuclideanSpace}\, \mathbb{R}\,
(\mathrm{Fin}\, 2)$. -/
def vec8EquivConfig : (Fin 8 → ℝ) ≃L[ℝ] (Fin 4 → EuclideanSpace ℝ (Fin 2)) where
  toLinearEquiv := vec8LinearEquivConfig
  continuous_toFun := vec8LinearEquivConfig.toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := vec8LinearEquivConfig.symm.toLinearMap.continuous_of_finiteDimensional

/-- Particle-level evaluation of `vec8EquivConfig`. -/
lemma vec8EquivConfig_apply (z : Fin 8 → ℝ) (k : Fin 4) :
    vec8EquivConfig z k =
      WithLp.toLp 2 ![z ⟨2 * k.1, by omega⟩, z ⟨2 * k.1 + 1, by omega⟩] := by rfl

/-- Coordinate-level evaluation of `vec8EquivConfig.symm`. -/
lemma vec8EquivConfig_symm_apply (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) (idx : Fin 8) :
    vec8EquivConfig.symm q idx = q ⟨idx.1 / 2, by omega⟩ ⟨idx.1 % 2, by omega⟩ := by rfl

/-- Scalar component evaluation of `vec8EquivConfig` via `flatIdx`. -/
@[simp, grind =]
lemma vec8EquivConfig_apply_coord (z : Fin 8 → ℝ) (k : Fin 4) (c : Fin 2) :
    vec8EquivConfig z k c = z (flatIdx k c) := by
  fin_cases k <;> fin_cases c <;> rfl

@[simp, grind =] lemma vec8EquivConfig_zero (z : Fin 8 → ℝ) :
    vec8EquivConfig z 0 = WithLp.toLp 2 ![z 0, z 1] := by rfl
@[simp, grind =] lemma vec8EquivConfig_one (z : Fin 8 → ℝ) :
    vec8EquivConfig z 1 = WithLp.toLp 2 ![z 2, z 3] := by rfl
@[simp, grind =] lemma vec8EquivConfig_two (z : Fin 8 → ℝ) :
    vec8EquivConfig z 2 = WithLp.toLp 2 ![z 4, z 5] := by rfl
@[simp, grind =] lemma vec8EquivConfig_three (z : Fin 8 → ℝ) :
    vec8EquivConfig z 3 = WithLp.toLp 2 ![z 6, z 7] := by rfl
@[simp, grind =] lemma vec8EquivConfig_symm_zero (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    vec8EquivConfig.symm q 0 = q 0 0 := by rfl
@[simp, grind =] lemma vec8EquivConfig_symm_one (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    vec8EquivConfig.symm q 1 = q 0 1 := by rfl
@[simp, grind =] lemma vec8EquivConfig_symm_two (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    vec8EquivConfig.symm q 2 = q 1 0 := by rfl
@[simp, grind =] lemma vec8EquivConfig_symm_three (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    vec8EquivConfig.symm q 3 = q 1 1 := by rfl
@[simp, grind =] lemma vec8EquivConfig_symm_four (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    vec8EquivConfig.symm q 4 = q 2 0 := by rfl
@[simp, grind =] lemma vec8EquivConfig_symm_five (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    vec8EquivConfig.symm q 5 = q 2 1 := by rfl
@[simp, grind =] lemma vec8EquivConfig_symm_six (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    vec8EquivConfig.symm q 6 = q 3 0 := by rfl
@[simp, grind =] lemma vec8EquivConfig_symm_seven (q : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    vec8EquivConfig.symm q 7 = q 3 1 := by rfl

/-- Flattened eight-component mass vector $(m_1, m_1, m_2, m_2, m_3, m_3, m_4, m_4)$ repeating
each particle mass across its two planar coordinates. -/
def massVec8 (m : Fin 4 → ℝ) : Fin 8 → ℝ := fun idx ↦ m ⟨idx.1 / 2, by omega⟩

/-- Definitional equality for `massVec8`. -/
lemma massVec8_def (m : Fin 4 → ℝ) : massVec8 m = fun idx ↦ m ⟨idx.1 / 2, by omega⟩ := by rfl

/-- Evaluation of `massVec8` in terms of `bodyOfIdx`. -/
lemma massVec8_apply (m : Fin 4 → ℝ) (idx : Fin 8) : massVec8 m idx = m (bodyOfIdx idx) := by rfl

@[simp, grind =] lemma massVec8_zero (m : Fin 4 → ℝ) : massVec8 m 0 = m 0 := by rfl
@[simp, grind =] lemma massVec8_one (m : Fin 4 → ℝ) : massVec8 m 1 = m 0 := by rfl
@[simp, grind =] lemma massVec8_two (m : Fin 4 → ℝ) : massVec8 m 2 = m 1 := by rfl
@[simp, grind =] lemma massVec8_three (m : Fin 4 → ℝ) : massVec8 m 3 = m 1 := by rfl
@[simp, grind =] lemma massVec8_four (m : Fin 4 → ℝ) : massVec8 m 4 = m 2 := by rfl
@[simp, grind =] lemma massVec8_five (m : Fin 4 → ℝ) : massVec8 m 5 = m 2 := by rfl
@[simp, grind =] lemma massVec8_six (m : Fin 4 → ℝ) : massVec8 m 6 = m 3 := by rfl
@[simp, grind =] lemma massVec8_seven (m : Fin 4 → ℝ) : massVec8 m 7 = m 3 := by rfl

@[simp, grind =]
lemma massVec8_flatIdx (m : Fin 4 → ℝ) (k : Fin 4) (c : Fin 2) :
    massVec8 m (flatIdx k c) = m k := by
  rw [massVec8_apply, bodyOfIdx_flatIdx]

/-- Euclidean distance $\sqrt{(x_a - x_b)^2 + (y_a - y_b)^2}$ between particles $a$ and $b$ in
flattened coordinates $z \in \mathrm{Fin}\, 8 \to \mathbb{R}$. -/
noncomputable def pairDist4 (z : Fin 8 → ℝ) (a b : Fin 4) : ℝ :=
  Real.sqrt ((z (flatIdx a 0) - z (flatIdx b 0)) ^ 2 + (z (flatIdx a 1) - z (flatIdx b 1)) ^ 2)

/-- Definitional equality for `pairDist4`. -/
lemma pairDist4_def (z : Fin 8 → ℝ) (a b : Fin 4) :
    pairDist4 z a b =
      Real.sqrt
        ((z (flatIdx a 0) - z (flatIdx b 0)) ^ 2 + (z (flatIdx a 1) - z (flatIdx b 1)) ^ 2) := by
  rfl

/-- Symmetry of `pairDist4` in the two particle indices. -/
lemma pairDist4_comm (z : Fin 8 → ℝ) (a b : Fin 4) : pairDist4 z a b = pairDist4 z b a := by
  rw [pairDist4_def, pairDist4_def]
  congr 1
  ring

/-- The distance from a particle to itself vanishes. -/
@[simp, grind =]
lemma pairDist4_self (z : Fin 8 → ℝ) (a : Fin 4) : pairDist4 z a a = 0 := by
  simp [pairDist4_def]

/-- Squared Euclidean norm of the $k$-th particle position in flattened coordinates. -/
lemma norm_sq_vec8EquivConfig (z : Fin 8 → ℝ) (k : Fin 4) :
    ‖vec8EquivConfig z k‖ ^ 2 = z (flatIdx k 0) ^ 2 + z (flatIdx k 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp

/-- The Euclidean distance `‖vec8EquivConfig z a - vec8EquivConfig z b‖` coincides with
`pairDist4 z a b`. -/
lemma norm_vec8EquivConfig_sub (z : Fin 8 → ℝ) (a b : Fin 4) :
    ‖vec8EquivConfig z a - vec8EquivConfig z b‖ = pairDist4 z a b := by
  rw [EuclideanSpace.norm_eq, pairDist4_def, Fin.sum_univ_two]
  simp

/-- Strict positivity of `pairDist4 z a b` for distinct particles in a collision-free
configuration. -/
lemma pairDist4_pos_of_isCollisionFree {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z)) {a b : Fin 4} (hab : a ≠ b) :
    0 < pairDist4 z a b := by
  rw [← norm_vec8EquivConfig_sub]
  exact hq.norm_sub_pos hab

/-! ### Moment of inertia and Newtonian potentials on `Fin 8 → ℝ` -/

/-- Planar four-body moment of inertia
$I(z) = \frac{1}{2} \sum_{k=1}^4 m_k (x_k^2 + y_k^2)$ on $\mathrm{Fin}\, 8 \to \mathbb{R}$. -/
noncomputable def inertiaVec4 (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Dynamics.massNormSq m (vec8EquivConfig z)

/-- Definitional equality for `inertiaVec4`. -/
lemma inertiaVec4_def (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    inertiaVec4 m z = (1 / 2 : ℝ) * Dynamics.massNormSq m (vec8EquivConfig z) := by rfl

/-- Doubling `inertiaVec4` recovers `Dynamics.massNormSq` of the configuration. -/
@[simp, grind =]
lemma two_mul_inertiaVec4 (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    2 * inertiaVec4 m z = Dynamics.massNormSq m (vec8EquivConfig z) := by
  rw [inertiaVec4_def]; ring

/-- Positivity of `inertiaVec4` is equivalent to positivity of `Dynamics.massNormSq`. -/
lemma inertiaVec4_pos_iff (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    0 < inertiaVec4 m z ↔ 0 < Dynamics.massNormSq m (vec8EquivConfig z) := by
  rw [inertiaVec4_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit coordinate sum formula for `Dynamics.massNormSq m (vec8EquivConfig z)` over the four
particles. -/
theorem massNormSq_vec8EquivConfig_eq_sum (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    Dynamics.massNormSq m (vec8EquivConfig z) =
      ∑ k : Fin 4, m k * (z ⟨2 * k.1, by omega⟩ ^ 2 + z ⟨2 * k.1 + 1, by omega⟩ ^ 2) := by
  rw [Dynamics.massNormSq_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_sq_vec8EquivConfig]; rfl

/-- Unrolled four-particle coordinate formula for `Dynamics.massNormSq m (vec8EquivConfig z)`. -/
theorem massNormSq_vec8EquivConfig_eq_four_terms (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    Dynamics.massNormSq m (vec8EquivConfig z) =
      m 0 * (z 0 ^ 2 + z 1 ^ 2) + m 1 * (z 2 ^ 2 + z 3 ^ 2) +
        m 2 * (z 4 ^ 2 + z 5 ^ 2) + m 3 * (z 6 ^ 2 + z 7 ^ 2) := by
  rw [massNormSq_vec8EquivConfig_eq_sum, Fin.sum_univ_four]; rfl

/-- Eight-coordinate diagonal quadratic-form representation of `Dynamics.massNormSq`. -/
theorem massNormSq_vec8EquivConfig_eq_sum_fin8 (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    Dynamics.massNormSq m (vec8EquivConfig z) =
      ∑ idx : Fin 8, massVec8 m idx * z idx ^ 2 := by
  rw [massNormSq_vec8EquivConfig_eq_four_terms, Fin.sum_univ_eight]
  simp only [massVec8_zero, massVec8_one, massVec8_two, massVec8_three, massVec8_four,
    massVec8_five, massVec8_six, massVec8_seven]
  ring

/-- Explicit coordinate sum formula for `inertiaVec4`. -/
theorem inertiaVec4_eq_sum (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    inertiaVec4 m z =
      (1 / 2 : ℝ) *
        ∑ k : Fin 4, m k * (z ⟨2 * k.1, by omega⟩ ^ 2 + z ⟨2 * k.1 + 1, by omega⟩ ^ 2) := by
  rw [inertiaVec4_def, massNormSq_vec8EquivConfig_eq_sum]

/-- Unrolled four-particle coordinate formula for `inertiaVec4`. -/
theorem inertiaVec4_eq_four_terms (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    inertiaVec4 m z =
      (1 / 2 : ℝ) *
        (m 0 * (z 0 ^ 2 + z 1 ^ 2) + m 1 * (z 2 ^ 2 + z 3 ^ 2) +
          m 2 * (z 4 ^ 2 + z 5 ^ 2) + m 3 * (z 6 ^ 2 + z 7 ^ 2)) := by
  rw [inertiaVec4_def, massNormSq_vec8EquivConfig_eq_four_terms]

/-- Planar four-body Newtonian self-potential
$U(z) = \sum_{0 \le a < b < 4} m_a m_b / \|q_a - q_b\|$ on $\mathrm{Fin}\, 8 \to \mathbb{R}$. -/
noncomputable def potentialVec4 (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) : ℝ :=
  Dynamics.newtonianPotential m (vec8EquivConfig z)

/-- Definitional equality for `potentialVec4`. -/
lemma potentialVec4_def (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    potentialVec4 m z = Dynamics.newtonianPotential m (vec8EquivConfig z) := by rfl

/-- Explicit pairwise coordinate sum formula for `potentialVec4`. -/
theorem potentialVec4_eq_sum (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    potentialVec4 m z =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
        m p.1 * m p.2 /
          Real.sqrt
            ((z ⟨2 * p.1.1, by omega⟩ - z ⟨2 * p.2.1, by omega⟩) ^ 2 +
              (z ⟨2 * p.1.1 + 1, by omega⟩ - z ⟨2 * p.2.1 + 1, by omega⟩) ^ 2) := by
  rw [potentialVec4_def, Dynamics.newtonianPotential_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [norm_vec8EquivConfig_sub, pairDist4_def]; rfl

private lemma filter_lt_fin_four :
    Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp

/-- Unrolled six-pair formula for `potentialVec4` in terms of `pairDist4`. -/
theorem potentialVec4_eq_six_terms (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    potentialVec4 m z =
      m 0 * m 1 / pairDist4 z 0 1 + m 0 * m 2 / pairDist4 z 0 2 +
        m 0 * m 3 / pairDist4 z 0 3 + m 1 * m 2 / pairDist4 z 1 2 +
        m 1 * m 3 / pairDist4 z 1 3 + m 2 * m 3 / pairDist4 z 2 3 := by
  rw [potentialVec4_def, Dynamics.newtonianPotential_def, filter_lt_fin_four]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Fin.reduceEq, and_false, false_and, or_self, not_false_eq_true, Finset.sum_singleton,
    norm_vec8EquivConfig_sub]
  ring

/-- Inertia-scaled Newtonian potential $\sqrt{I(z)}\, U(z)$ whose critical points characterize
planar four-body central configurations up to rotation and dilation. -/
noncomputable def scaledPotentialVec4 (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) : ℝ :=
  Real.sqrt (inertiaVec4 m z) * potentialVec4 m z

/-- Definitional equality for `scaledPotentialVec4`. -/
lemma scaledPotentialVec4_def (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    scaledPotentialVec4 m z = Real.sqrt (inertiaVec4 m z) * potentialVec4 m z := by rfl

/-- Normalized inertia-scaled Newtonian potential $\sqrt{2 I(z)}\, U(z) = \|q\|_M\, U(q)$. -/
noncomputable def sqrtTwoInertiaPotentialVec4 (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) : ℝ :=
  Real.sqrt (2 * inertiaVec4 m z) * potentialVec4 m z

/-- Definitional equality for `sqrtTwoInertiaPotentialVec4`. -/
lemma sqrtTwoInertiaPotentialVec4_def (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    sqrtTwoInertiaPotentialVec4 m z = Real.sqrt (2 * inertiaVec4 m z) * potentialVec4 m z := by rfl

/-- Rewriting `sqrtTwoInertiaPotentialVec4` directly via `Dynamics.massNormSq`. -/
lemma sqrtTwoInertiaPotentialVec4_eq_sqrt_massNormSq_mul (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    sqrtTwoInertiaPotentialVec4 m z =
      Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z)) * potentialVec4 m z := by
  rw [sqrtTwoInertiaPotentialVec4_def, two_mul_inertiaVec4]

/-- Global proportionality $\sqrt{2 I(z)}\, U(z) = \sqrt{2}\, (\sqrt{I(z)}\, U(z))$. -/
lemma sqrtTwoInertiaPotentialVec4_eq_sqrt_two_mul (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    sqrtTwoInertiaPotentialVec4 m z = Real.sqrt 2 * scaledPotentialVec4 m z := by
  rw [sqrtTwoInertiaPotentialVec4_def, scaledPotentialVec4_def,
    Real.sqrt_mul zero_le_two (inertiaVec4 m z), mul_assoc]

/-- Global proportionality $\sqrt{I(z)}\, U(z) = (\sqrt{2})^{-1} (\sqrt{2 I(z)}\, U(z))$. -/
lemma scaledPotentialVec4_eq_inv_sqrt_two_mul (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    scaledPotentialVec4 m z = (Real.sqrt 2)⁻¹ * sqrtTwoInertiaPotentialVec4 m z := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [sqrtTwoInertiaPotentialVec4_eq_sqrt_two_mul, inv_mul_cancel_left₀ h2]

/-! ### Genuine Fréchet gradient and Hessian matrix on `Fin d → ℝ` -/

/-- Coordinate Fréchet gradient vector of $f : (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$
at $z$, with $i$-th component `fderiv ℝ f z (Pi.single i 1)`. -/
noncomputable def gradVec {d : ℕ} (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ fderiv ℝ f z (Pi.single i 1)

/-- Definitional equality for `gradVec`. -/
lemma gradVec_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) :
    gradVec f z = fun i ↦ fderiv ℝ f z (Pi.single i 1) := by rfl

/-- Componentwise evaluation of `gradVec`. -/
@[simp, grind =]
lemma gradVec_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) (i : Fin d) :
    gradVec f z i = fderiv ℝ f z (Pi.single i 1) := by rfl

private lemma pi_eq_sum_single {d : ℕ} (v : Fin d → ℝ) :
    v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

/-- Expansion of the Fréchet derivative `fderiv ℝ f z v` in the standard coordinate basis via
`gradVec`. -/
theorem fderiv_apply_eq_sum_gradVec {d : ℕ} (f : (Fin d → ℝ) → ℝ) (z v : Fin d → ℝ) :
    fderiv ℝ f z v = ∑ i : Fin d, gradVec f z i * v i := by
  conv_lhs => rw [pi_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, gradVec_apply]

/-- Vanishing of the Fréchet derivative `fderiv ℝ f z` is unconditionally equivalent to vanishing
of its coordinate gradient vector `gradVec f z`. -/
theorem fderiv_eq_zero_iff_gradVec_eq_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) :
    fderiv ℝ f z = 0 ↔ gradVec f z = 0 := by
  refine ⟨fun h ↦ by ext i; simp [h], fun h ↦ ?_⟩
  ext v
  rw [fderiv_apply_eq_sum_gradVec, h]
  simp

private lemma fderiv_const_smul_real {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (g : (Fin d → ℝ) → F) (z : Fin d → ℝ) :
    fderiv ℝ (fun y ↦ c • g y) z = c • fderiv ℝ g z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · let _ := invertibleOfNonzero hc
    exact fderiv_const_smul_of_invertible c

/-- Scalar multiplication rule for `gradVec`. -/
lemma gradVec_const_mul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) :
    gradVec (fun y ↦ c * f y) z = c • gradVec f z := by
  ext i
  change fderiv ℝ (fun y ↦ c • f y) z (Pi.single i 1) = c * fderiv ℝ f z (Pi.single i 1)
  rw [fderiv_const_smul_real]
  rfl

/-- Coordinate Fréchet Hessian matrix of $f : (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$
at $z$, with $(i, j)$ entry `fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single j 1)`. -/
noncomputable def hessianMatrix {d : ℕ} (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single j 1)

/-- Definitional equality for `hessianMatrix`. -/
lemma hessianMatrix_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) :
    hessianMatrix f z =
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =]
lemma hessianMatrix_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) (i j : Fin d) :
    hessianMatrix f z i j = fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Identification of `hessianMatrix` entries with the second iterated Fréchet derivative
`iteratedFDeriv ℝ 2 f z`. -/
theorem hessianMatrix_apply_eq_iteratedFDeriv {d : ℕ} (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ)
    (i j : Fin d) :
    hessianMatrix f z i j = iteratedFDeriv ℝ 2 f z ![Pi.single i 1, Pi.single j 1] := by
  rw [iteratedFDeriv_two_apply]; rfl

/-- Scalar multiplication rule for `hessianMatrix`. -/
lemma hessianMatrix_const_mul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) :
    hessianMatrix (fun y ↦ c * f y) z = c • hessianMatrix f z := by
  ext i j
  have h1 : (fun y ↦ fderiv ℝ (fun w ↦ c * f w) y) = fun y ↦ c • fderiv ℝ f y :=
    funext fun y ↦ fderiv_const_smul_real c f y
  change fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ c * f w) y) z (Pi.single i 1) (Pi.single j 1) =
    c * fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single j 1)
  rw [h1, fderiv_const_smul_real]
  rfl

/-- Differentiability of `gradVec f` at $z$ whenever `fderiv ℝ f` is differentiable at $z$. -/
lemma hasFDerivAt_gradVec_of_differentiableAt {d : ℕ} {f : (Fin d → ℝ) → ℝ} {z : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) :
    HasFDerivAt (gradVec f)
      (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).comp (fderiv ℝ (fderiv ℝ f) z)) z := by
  rw [hasFDerivAt_pi]
  intro i
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).hasFDerivAt.comp z hf.hasFDerivAt

/-- Evaluating the Fréchet derivative of `gradVec f` on `Pi.single j 1` at coordinate `i` yields
`hessianMatrix f z j i` whenever `fderiv ℝ f` is differentiable at $z$. -/
lemma fderiv_gradVec_single_apply {d : ℕ} {f : (Fin d → ℝ) → ℝ} {z : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) z) (i j : Fin d) :
    fderiv ℝ (gradVec f) z (Pi.single j 1) i = hessianMatrix f z j i := by
  rw [(hasFDerivAt_gradVec_of_differentiableAt hf).fderiv]; rfl

/-- Product rule for `hessianMatrix` of two `ContDiffAt ℝ 2` scalar functions on `Fin d → ℝ`. -/
theorem hessianMatrix_mul {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {z : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (i j : Fin d) :
    hessianMatrix (fun y ↦ f y * g y) z i j =
      g z * hessianMatrix f z i j + gradVec f z i * gradVec g z j +
        gradVec f z j * gradVec g z i + f z * hessianMatrix g z i j := by
  have hdf : DifferentiableAt ℝ f z := hf.differentiableAt (by decide)
  have hdg : DifferentiableAt ℝ g z := hg.differentiableAt (by decide)
  have hd2f : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd2g : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : fderiv ℝ (fun y ↦ f y * g y) =ᶠ[nhds z]
      fun y ↦ f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    have hp : HasFDerivAt (fun w ↦ f w * g w) (f y • fderiv ℝ g y + g y • fderiv ℝ f y) y :=
      (hyf.differentiableAt (by decide)).hasFDerivAt.mul
        (hyg.differentiableAt (by decide)).hasFDerivAt
    exact hp.fderiv
  have h12 : HasFDerivAt (fun y ↦ f y • fderiv ℝ g y + g y • fderiv ℝ f y)
      ((f z • fderiv ℝ (fderiv ℝ g) z + (fderiv ℝ f z).smulRight (fderiv ℝ g z)) +
        (g z • fderiv ℝ (fderiv ℝ f) z + (fderiv ℝ g z).smulRight (fderiv ℝ f z))) z :=
    (hdf.hasFDerivAt.smul hd2g.hasFDerivAt).add (hdg.hasFDerivAt.smul hd2f.hasFDerivAt)
  rw [hessianMatrix_apply, hev.fderiv_eq, h12.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    gradVec_apply, hessianMatrix_apply]
  ring

/-! ### Closed-form gradients and Hessians of `potentialVec4` and `sqrtTwoInertiaPotentialVec4` -/

/-- Explicit algebraic coordinate gradient vector of the planar four-body Newtonian potential $U$
on $\mathrm{Fin}\, 8 \to \mathbb{R}$. -/
noncomputable def explicitPotentialGrad4 (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun idx ↦
    ∑ b : Fin 4,
      if b = bodyOfIdx idx then 0
      else
        m (bodyOfIdx idx) * m b *
          (z (flatIdx b (coordOfIdx idx)) - z idx) / pairDist4 z (bodyOfIdx idx) b ^ 3

/-- Definitional equality for `explicitPotentialGrad4`. -/
lemma explicitPotentialGrad4_def (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    explicitPotentialGrad4 m z =
      fun idx ↦
        ∑ b : Fin 4,
          if b = bodyOfIdx idx then 0
          else
            m (bodyOfIdx idx) * m b *
              (z (flatIdx b (coordOfIdx idx)) - z idx) / pairDist4 z (bodyOfIdx idx) b ^ 3 := by
  rfl

/-- Componentwise evaluation of `explicitPotentialGrad4`. -/
@[simp, grind =]
lemma explicitPotentialGrad4_apply (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) (idx : Fin 8) :
    explicitPotentialGrad4 m z idx =
      ∑ b : Fin 4,
        if b = bodyOfIdx idx then 0
        else
          m (bodyOfIdx idx) * m b *
            (z (flatIdx b (coordOfIdx idx)) - z idx) / pairDist4 z (bodyOfIdx idx) b ^ 3 := by
  rfl

/-- Off-diagonal $2 \times 2$ interaction block entry between distinct particles $a$ and $b$ in the
algebraic Hessian of the planar four-body Newtonian potential. -/
noncomputable def potentialHessianPairTerm4 (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) (a b : Fin 4)
    (c d : Fin 2) : ℝ :=
  m a * m b *
    ((if c = d then 1 else 0) / pairDist4 z a b ^ 3 -
      3 * (z (flatIdx a c) - z (flatIdx b c)) * (z (flatIdx a d) - z (flatIdx b d)) /
        pairDist4 z a b ^ 5)

/-- Definitional equality for `potentialHessianPairTerm4`. -/
lemma potentialHessianPairTerm4_def (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) (a b : Fin 4) (c d : Fin 2) :
    potentialHessianPairTerm4 m z a b c d =
      m a * m b *
        ((if c = d then 1 else 0) / pairDist4 z a b ^ 3 -
          3 * (z (flatIdx a c) - z (flatIdx b c)) * (z (flatIdx a d) - z (flatIdx b d)) /
            pairDist4 z a b ^ 5) := by rfl

private lemma potentialHessianPairTerm4_swap (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) (a b : Fin 4)
    (c d : Fin 2) :
    potentialHessianPairTerm4 m z b a d c = potentialHessianPairTerm4 m z a b c d := by
  rw [potentialHessianPairTerm4_def, potentialHessianPairTerm4_def, pairDist4_comm z b a]
  have hcd : (if d = c then (1 : ℝ) else 0) = if c = d then 1 else 0 := by
    by_cases h : c = d <;> simp [h, eq_comm]
  rw [hcd]; ring

private lemma potentialHessianPairTerm4_swap_coord (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) (a k : Fin 4)
    (c d : Fin 2) :
    potentialHessianPairTerm4 m z a k d c = potentialHessianPairTerm4 m z a k c d := by
  rw [potentialHessianPairTerm4_def, potentialHessianPairTerm4_def]
  have hcd : (if d = c then (1 : ℝ) else 0) = if c = d then 1 else 0 := by
    by_cases h : c = d <;> simp [h, eq_comm]
  rw [hcd]; ring

/-- Explicit algebraic $8 \times 8$ Hessian matrix of the planar four-body Newtonian potential
$U(z)$ built purely from arithmetic and pairwise distances `pairDist4`. -/
noncomputable def explicitPotentialHessian4 (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    if bodyOfIdx i = bodyOfIdx j then
      -∑ k : Fin 4,
        if k = bodyOfIdx i then 0
        else potentialHessianPairTerm4 m z (bodyOfIdx i) k (coordOfIdx i) (coordOfIdx j)
    else
      potentialHessianPairTerm4 m z (bodyOfIdx i) (bodyOfIdx j) (coordOfIdx i) (coordOfIdx j)

/-- Definitional equality for `explicitPotentialHessian4`. -/
lemma explicitPotentialHessian4_def (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    explicitPotentialHessian4 m z =
      Matrix.of fun i j ↦
        if bodyOfIdx i = bodyOfIdx j then
          -∑ k : Fin 4,
            if k = bodyOfIdx i then 0
            else potentialHessianPairTerm4 m z (bodyOfIdx i) k (coordOfIdx i) (coordOfIdx j)
        else
          potentialHessianPairTerm4 m z (bodyOfIdx i) (bodyOfIdx j)
            (coordOfIdx i) (coordOfIdx j) := by rfl

/-- Entrywise evaluation of `explicitPotentialHessian4`. -/
@[simp, grind =]
lemma explicitPotentialHessian4_apply (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) (i j : Fin 8) :
    explicitPotentialHessian4 m z i j =
      if bodyOfIdx i = bodyOfIdx j then
        -∑ k : Fin 4,
          if k = bodyOfIdx i then 0
          else potentialHessianPairTerm4 m z (bodyOfIdx i) k (coordOfIdx i) (coordOfIdx j)
      else
        potentialHessianPairTerm4 m z (bodyOfIdx i) (bodyOfIdx j)
          (coordOfIdx i) (coordOfIdx j) := by rfl

/-- Symmetry of `explicitPotentialHessian4 m z` for all mass vectors and coordinates. -/
theorem explicitPotentialHessian4_isSymm (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    (explicitPotentialHessian4 m z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, explicitPotentialHessian4_apply]
  by_cases hab : bodyOfIdx i = bodyOfIdx j
  · simp only [hab, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = bodyOfIdx j
    · simp [hk]
    · simp [hk, potentialHessianPairTerm4_swap_coord]
  · have hba : bodyOfIdx j ≠ bodyOfIdx i := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]
    exact potentialHessianPairTerm4_swap m z (bodyOfIdx i) (bodyOfIdx j)
      (coordOfIdx i) (coordOfIdx j)

/-- Explicit algebraic $8 \times 8$ Hessian matrix of $\sqrt{2 I(z)}\, U(z)$ built from
$s = \sqrt{\|q\|_M^2}$, $U = U(z)$, `explicitPotentialGrad4`, and `explicitPotentialHessian4`. -/
noncomputable def explicitSqrtTwoInertiaHessian4 (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    let s := Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z))
    potentialVec4 m z *
        ((if i = j then massVec8 m i else 0) / s -
          (massVec8 m i * z i) * (massVec8 m j * z j) / s ^ 3) +
      (massVec8 m i * z i / s) * explicitPotentialGrad4 m z j +
      (massVec8 m j * z j / s) * explicitPotentialGrad4 m z i +
      s * explicitPotentialHessian4 m z i j

/-- Definitional equality for `explicitSqrtTwoInertiaHessian4`. -/
lemma explicitSqrtTwoInertiaHessian4_def (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    explicitSqrtTwoInertiaHessian4 m z =
      Matrix.of fun i j ↦
        let s := Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z))
        potentialVec4 m z *
            ((if i = j then massVec8 m i else 0) / s -
              (massVec8 m i * z i) * (massVec8 m j * z j) / s ^ 3) +
          (massVec8 m i * z i / s) * explicitPotentialGrad4 m z j +
          (massVec8 m j * z j / s) * explicitPotentialGrad4 m z i +
          s * explicitPotentialHessian4 m z i j := by rfl

/-- Entrywise evaluation of `explicitSqrtTwoInertiaHessian4`. -/
@[simp, grind =]
lemma explicitSqrtTwoInertiaHessian4_apply (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) (i j : Fin 8) :
    explicitSqrtTwoInertiaHessian4 m z i j =
      let s := Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z))
      potentialVec4 m z *
          ((if i = j then massVec8 m i else 0) / s -
            (massVec8 m i * z i) * (massVec8 m j * z j) / s ^ 3) +
        (massVec8 m i * z i / s) * explicitPotentialGrad4 m z j +
        (massVec8 m j * z j / s) * explicitPotentialGrad4 m z i +
        s * explicitPotentialHessian4 m z i j := by rfl

/-- Symmetry of `explicitSqrtTwoInertiaHessian4 m z`. -/
theorem explicitSqrtTwoInertiaHessian4_isSymm (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    (explicitSqrtTwoInertiaHessian4 m z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, explicitSqrtTwoInertiaHessian4_apply]
  have hH : explicitPotentialHessian4 m z j i = explicitPotentialHessian4 m z i j :=
    (explicitPotentialHessian4_isSymm m z).apply i j
  have hij : (if j = i then massVec8 m j else 0) = (if i = j then massVec8 m i else 0) := by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hH, hij]; ring

private lemma euclidean2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private def pairDiffCLM (a b : Fin 4) : (Fin 8 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) a) -
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) b)).comp
    vec8EquivConfig.toContinuousLinearMap

private lemma pairDiffCLM_apply (a b : Fin 4) (z : Fin 8 → ℝ) :
    pairDiffCLM a b z = vec8EquivConfig z a - vec8EquivConfig z b := rfl

private lemma potentialVec4_eq_sum_rpow (m : Fin 4 → ℝ) :
    potentialVec4 m =
      fun z ↦
        ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
          (m p.1 * m p.2) * ‖pairDiffCLM p.1 p.2 z‖ ^ (-1 : ℝ) := by
  ext z
  rw [potentialVec4_def, Dynamics.newtonianPotential_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pairDiffCLM_apply, Real.rpow_neg_one, div_eq_mul_inv]

/-- Smoothness (`ContDiffAt ℝ 2`) of `potentialVec4 m` at any collision-free configuration $z$. -/
theorem contDiffAt_potentialVec4 (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z)) :
    ContDiffAt ℝ 2 (potentialVec4 m) z := by
  rw [potentialVec4_eq_sum_rpow]
  refine ContDiffAt.sum fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hne : pairDiffCLM p.1 p.2 z ≠ 0 := hq.sub_ne_zero (ne_of_lt hp)
  exact contDiffAt_const.mul
    (((contDiffAt_norm ℝ hne).rpow_const_of_ne (norm_ne_zero_iff.mpr hne)).comp z
      (pairDiffCLM p.1 p.2).contDiff.contDiffAt)

/-- Fréchet differentiability of `potentialVec4 m` at any collision-free configuration $z$. -/
theorem differentiableAt_potentialVec4 (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z)) :
    DifferentiableAt ℝ (potentialVec4 m) z :=
  (contDiffAt_potentialVec4 m hq).differentiableAt (by decide)

/-- Fréchet derivative of `potentialVec4 m` at any collision-free configuration $z$. -/
theorem hasFDerivAt_potentialVec4 (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z)) :
    HasFDerivAt (potentialVec4 m)
      ((Dynamics.massInnerSL m (Dynamics.newtonianGrad m (vec8EquivConfig z))).comp
        vec8EquivConfig.toContinuousLinearMap) z :=
  (Dynamics.hasFDerivAt_newtonianPotential m hq).comp z vec8EquivConfig.hasFDerivAt

/-- Closed-form coordinate gradient formula for `potentialVec4 m` at any collision-free
configuration $z$. -/
theorem gradVec_potentialVec4_apply (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z)) (idx : Fin 8) :
    gradVec (potentialVec4 m) z idx = explicitPotentialGrad4 m z idx := by
  rw [gradVec_apply, (hasFDerivAt_potentialVec4 m hq).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Dynamics.massInnerSL_apply, Dynamics.massInner_def,
    explicitPotentialGrad4_apply]
  simp_rw [Dynamics.newtonianGrad_apply, norm_vec8EquivConfig_sub, euclidean2_inner,
    Fin.sum_univ_four]
  fin_cases idx <;> simp [Finset.sum_erase_eq_sub, Fin.sum_univ_four] <;> ring

/-- Vector-level closed-form identity equating `gradVec (potentialVec4 m) z` to
`explicitPotentialGrad4 m z` away from collisions. -/
theorem gradVec_potentialVec4 (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z)) :
    gradVec (potentialVec4 m) z = explicitPotentialGrad4 m z :=
  funext (gradVec_potentialVec4_apply m hq)

private lemma fderiv_fderiv_comp_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : (Fin 8 → ℝ) →L[ℝ] E) {φ : E → ℝ} {z : Fin 8 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ (g z)) (u v : Fin 8 → ℝ) :
    fderiv ℝ (fderiv ℝ (φ ∘ g)) z u v = iteratedFDeriv ℝ 2 φ (g z) ![g u, g v] := by
  let post : (E →L[ℝ] ℝ) →L[ℝ] ((Fin 8 → ℝ) →L[ℝ] ℝ) :=
    { toFun := fun L ↦ L.comp g
      map_add' := fun L₁ L₂ ↦ by ext w; simp
      map_smul' := fun c L ↦ by ext w; simp
      cont := ContinuousLinearMap.compL ℝ (Fin 8 → ℝ) E ℝ |>.flip g |>.continuous }
  have hev : fderiv ℝ (φ ∘ g) =ᶠ[nhds z] fun y ↦ post (fderiv ℝ φ (g y)) := by
    filter_upwards [g.continuous.continuousAt.eventually (hφ.eventually (by simp))] with y hy
    exact ((hy.differentiableAt (by decide)).hasFDerivAt.comp y g.hasFDerivAt).fderiv
  have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) (g z) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun y ↦ post (fderiv ℝ φ (g y)))
      (post.comp ((fderiv ℝ (fderiv ℝ φ) (g z)).comp g)) z :=
    post.hasFDerivAt.comp z (hd2.hasFDerivAt.comp z g.hasFDerivAt)
  rw [hev.fderiv_eq, hcomp.fderiv, iteratedFDeriv_two_apply]; rfl

private lemma second_deriv_pair_term (m : Fin 4 → ℝ) {z : Fin 8 → ℝ} {a b : Fin 4}
    (hab : a < b) (hq : Dynamics.IsCollisionFree (vec8EquivConfig z)) (i j : Fin 8) :
    fderiv ℝ (fderiv ℝ (fun y ↦ (m a * m b) * ‖pairDiffCLM a b y‖ ^ (-1 : ℝ))) z
        (Pi.single i 1) (Pi.single j 1) =
      (m a * m b) *
        (3 * ⟪pairDiffCLM a b z, pairDiffCLM a b (Pi.single i 1)⟫_ℝ *
            ⟪pairDiffCLM a b z, pairDiffCLM a b (Pi.single j 1)⟫_ℝ / pairDist4 z a b ^ 5 -
          ⟪pairDiffCLM a b (Pi.single i 1), pairDiffCLM a b (Pi.single j 1)⟫_ℝ /
            pairDist4 z a b ^ 3) := by
  set φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ‖w‖ ^ (-1 : ℝ)
  have hne : pairDiffCLM a b z ≠ 0 := hq.sub_ne_zero (ne_of_lt hab)
  have hpos : 0 < ‖pairDiffCLM a b z‖ := norm_pos_iff.mpr hne
  have hφ : ContDiffAt ℝ 2 φ (pairDiffCLM a b z) :=
    (contDiffAt_norm ℝ hne).rpow_const_of_ne (norm_ne_zero_iff.mpr hne)
  have h1 := congrArg (fun M ↦ M i j) (hessianMatrix_const_mul (m a * m b) (φ ∘ pairDiffCLM a b) z)
  simp only [hessianMatrix_apply, Matrix.smul_apply, smul_eq_mul] at h1
  change fderiv ℝ (fderiv ℝ (fun y ↦ (m a * m b) * (φ ∘ pairDiffCLM a b) y)) z
    (Pi.single i 1) (Pi.single j 1) = _
  rw [h1, fderiv_fderiv_comp_clm (pairDiffCLM a b) hφ,
    TauCeti.iteratedFDeriv_two_norm_rpow_apply (-1) hne]
  have h5 : ‖pairDiffCLM a b z‖ ^ ((-1 : ℝ) - 4) = (pairDist4 z a b ^ 5)⁻¹ := by
    rw [show (-1 : ℝ) - 4 = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
      pairDiffCLM_apply, norm_vec8EquivConfig_sub]
  have h3 : ‖pairDiffCLM a b z‖ ^ ((-1 : ℝ) - 2) = (pairDist4 z a b ^ 3)⁻¹ := by
    rw [show (-1 : ℝ) - 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
      pairDiffCLM_apply, norm_vec8EquivConfig_sub]
  rw [h5, h3]; ring

@[simp] private lemma pairDist4_10 (z) : pairDist4 z 1 0 = pairDist4 z 0 1 := pairDist4_comm z 1 0
@[simp] private lemma pairDist4_20 (z) : pairDist4 z 2 0 = pairDist4 z 0 2 := pairDist4_comm z 2 0
@[simp] private lemma pairDist4_30 (z) : pairDist4 z 3 0 = pairDist4 z 0 3 := pairDist4_comm z 3 0
@[simp] private lemma pairDist4_21 (z) : pairDist4 z 2 1 = pairDist4 z 1 2 := pairDist4_comm z 2 1
@[simp] private lemma pairDist4_31 (z) : pairDist4 z 3 1 = pairDist4 z 1 3 := pairDist4_comm z 3 1
@[simp] private lemma pairDist4_32 (z) : pairDist4 z 3 2 = pairDist4 z 2 3 := pairDist4_comm z 3 2

private lemma sum_pair_hessian_eq_explicit (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) (i j : Fin 8) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
      (m p.1 * m p.2) *
        (3 * ⟪pairDiffCLM p.1 p.2 z, pairDiffCLM p.1 p.2 (Pi.single i 1)⟫_ℝ *
            ⟪pairDiffCLM p.1 p.2 z, pairDiffCLM p.1 p.2 (Pi.single j 1)⟫_ℝ /
            pairDist4 z p.1 p.2 ^ 5 -
          ⟪pairDiffCLM p.1 p.2 (Pi.single i 1), pairDiffCLM p.1 p.2 (Pi.single j 1)⟫_ℝ /
            pairDist4 z p.1 p.2 ^ 3)) =
      explicitPotentialHessian4 m z i j := by
  rw [filter_lt_fin_four]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Fin.reduceEq, and_false, false_and, or_self, not_false_eq_true, Finset.sum_singleton]
  simp_rw [euclidean2_inner, pairDiffCLM_apply]; rw [explicitPotentialHessian4_apply]
  simp_rw [Fin.sum_univ_four, potentialHessianPairTerm4_def]
  fin_cases i <;> fin_cases j
  all_goals simp
  all_goals try ring1
  all_goals ring_nf
  all_goals tauto

/-- Closed-form matrix identity equating the Fréchet Hessian `hessianMatrix (potentialVec4 m) z`
to `explicitPotentialHessian4 m z` at any collision-free configuration $z$. -/
theorem hessianMatrix_potentialVec4_eq (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z)) :
    hessianMatrix (potentialVec4 m) z = explicitPotentialHessian4 m z := by
  ext i j
  rw [hessianMatrix_apply, potentialVec4_eq_sum_rpow]
  set S := Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)
  set F : Fin 4 × Fin 4 → (Fin 8 → ℝ) → ℝ :=
    fun p y ↦ (m p.1 * m p.2) * ‖pairDiffCLM p.1 p.2 y‖ ^ (-1 : ℝ)
  have hF_c2 : ∀ p ∈ S, ContDiffAt ℝ 2 (F p) z := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : pairDiffCLM p.1 p.2 z ≠ 0 := hq.sub_ne_zero (ne_of_lt hp)
    exact contDiffAt_const.mul (((contDiffAt_norm ℝ hne).rpow_const_of_ne
      (norm_ne_zero_iff.mpr hne)).comp z (pairDiffCLM p.1 p.2).contDiff.contDiffAt)
  have hev1 : fderiv ℝ (fun y ↦ ∑ p ∈ S, F p y) =ᶠ[nhds z] fun y ↦ ∑ p ∈ S, fderiv ℝ (F p) y := by
    have hnhds : ∀ p ∈ S, ∀ᶠ y in nhds z, DifferentiableAt ℝ (F p) y := fun p hp ↦
      ((hF_c2 p hp).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by decide)
    filter_upwards [(Filter.eventually_all_finset S).mpr hnhds] with y hy
    have hs : HasFDerivAt (fun w ↦ ∑ p ∈ S, F p w) (∑ p ∈ S, fderiv ℝ (F p) y) y :=
      HasFDerivAt.sum fun p hp ↦ (hy p hp).hasFDerivAt
    exact hs.fderiv
  have hd2 : ∀ p ∈ S, DifferentiableAt ℝ (fderiv ℝ (F p)) z := fun p hp ↦
    ((hF_c2 p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs2 : HasFDerivAt (fun y ↦ ∑ p ∈ S, fderiv ℝ (F p) y)
      (∑ p ∈ S, fderiv ℝ (fderiv ℝ (F p)) z) z :=
    HasFDerivAt.sum fun p hp ↦ (hd2 p hp).hasFDerivAt
  rw [hev1.fderiv_eq, hs2.fderiv]; simp only [sum_apply]
  refine (Finset.sum_congr rfl fun p hp ↦
    second_deriv_pair_term m (Finset.mem_filter.mp hp).2 hq i j).trans ?_
  exact sum_pair_hessian_eq_explicit m z i j

/-- Symmetry of the Fréchet Hessian matrix `hessianMatrix (potentialVec4 m) z` at any
collision-free configuration $z$. -/
theorem hessianMatrix_potentialVec4_isSymm (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z)) :
    (hessianMatrix (potentialVec4 m) z).IsSymm := by
  rw [hessianMatrix_potentialVec4_eq m hq]; exact explicitPotentialHessian4_isSymm m z

/-! ### Calculus of $\sqrt{\|q\|_M^2}$, `scaledPotentialVec4`, and
`sqrtTwoInertiaPotentialVec4` -/

private lemma hasFDerivAt_massNormSq_vec8 (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    HasFDerivAt (fun y ↦ Dynamics.massNormSq m (vec8EquivConfig y))
      (∑ r : Fin 8, (2 * massVec8 m r * z r) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) r) z := by
  rw [funext (massNormSq_vec8EquivConfig_eq_sum_fin8 m)]
  have hs := HasFDerivAt.sum (u := Finset.univ)
      (A := fun r (y : Fin 8 → ℝ) ↦ massVec8 m r * y r ^ 2) fun r _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) r).hasFDerivAt (x := z)).pow 2
      ).const_mul (massVec8 m r)
  refine (hs.congr_of_eventuallyEq (.of_forall fun _ ↦ by simp [Finset.sum_apply])).congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma contDiff_massNormSq_vec8 (m : Fin 4 → ℝ) :
    ContDiff ℝ 2 (fun y ↦ Dynamics.massNormSq m (vec8EquivConfig y)) := by
  rw [funext (massNormSq_vec8EquivConfig_eq_sum_fin8 m)]
  exact ContDiff.sum fun r _ ↦ contDiff_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) r).contDiff.pow 2)

private lemma contDiffAt_sqrt_massNormSq (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) :
    ContDiffAt ℝ 2 (fun y ↦ Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig y))) z :=
  (Real.contDiffAt_sqrt hI.ne').comp z (contDiff_massNormSq_vec8 m).contDiffAt

private lemma hasFDerivAt_sqrt_massNormSq (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) :
    HasFDerivAt (fun y ↦ Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig y)))
      (∑ r : Fin 8, (massVec8 m r * z r / Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) r) z := by
  have hs : Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z)) ≠ 0 := (Real.sqrt_pos.mpr hI).ne'
  refine ((hasFDerivAt_massNormSq_vec8 m z).sqrt hI.ne').congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hs]

private lemma gradVec_sqrt_massNormSq (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) (i : Fin 8) :
    gradVec (fun y ↦ Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig y))) z i =
      massVec8 m i * z i / Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z)) := by
  rw [gradVec_apply, (hasFDerivAt_sqrt_massNormSq m hI).fderiv]; simp [Pi.single_apply]

private lemma hessianMatrix_sqrt_massNormSq (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) (i j : Fin 8) :
    hessianMatrix (fun y ↦ Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig y))) z i j =
      (if i = j then massVec8 m i else 0) / Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z)) -
        (massVec8 m i * z i) * (massVec8 m j * z j) /
          Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z)) ^ 3 := by
  let S : (Fin 8 → ℝ) → ℝ := fun y ↦ Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig y))
  have hs_ne : S z ≠ 0 := (Real.sqrt_pos.mpr hI).ne'
  have hd2 : DifferentiableAt ℝ (fderiv ℝ S) z :=
    ((contDiffAt_sqrt_massNormSq m hI).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  change hessianMatrix S z i j =
    (if i = j then massVec8 m i else 0) / S z -
      (massVec8 m i * z i) * (massVec8 m j * z j) / S z ^ 3
  rw [← fderiv_gradVec_single_apply hd2 j i]
  have hopen : IsOpen {y : Fin 8 → ℝ | 0 < Dynamics.massNormSq m (vec8EquivConfig y)} :=
    isOpen_lt continuous_const (contDiff_massNormSq_vec8 m).continuous
  have hev : (fun y ↦ gradVec S y j) =ᶠ[nhds z] fun y ↦ (massVec8 m j * y j) * (S y)⁻¹ := by
    filter_upwards [hopen.mem_nhds hI] with y hy
    rw [gradVec_sqrt_massNormSq m hy j, div_eq_mul_inv]
  have hnum : HasFDerivAt (fun y : Fin 8 → ℝ ↦ massVec8 m j * y j)
      (massVec8 m j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) j) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) j).hasFDerivAt).const_mul
      (massVec8 m j)
  have hinv : HasFDerivAt (fun y ↦ (S y)⁻¹)
      ((-(S z ^ 2)⁻¹) • ∑ r : Fin 8, (massVec8 m r * z r / S z) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) r) z :=
    (hasDerivAt_inv hs_ne).comp_hasFDerivAt z (hasFDerivAt_sqrt_massNormSq m hI)
  have hprod : HasFDerivAt (fun y ↦ (massVec8 m j * y j) * (S y)⁻¹) _ z := hnum.mul hinv
  let evj : ((Fin 8 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))
  have hcomp_j : HasFDerivAt (fun y ↦ gradVec S y j) (evj.comp (fderiv ℝ (fderiv ℝ S) z)) z :=
    (evj.hasFDerivAt.comp z hd2.hasFDerivAt).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hpi : fderiv ℝ (gradVec S) z (Pi.single i 1) j =
      fderiv ℝ (fun y ↦ gradVec S y j) z (Pi.single i 1) := by
    rw [(hasFDerivAt_gradVec_of_differentiableAt hd2).fderiv, hcomp_j.fderiv]; rfl
  rw [hpi, hev.fderiv_eq, hprod.fderiv]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one]; field_simp [hs_ne]; ring
    · simp only [hij, Ne.symm hij, ↓reduceIte, mul_zero, mul_one, add_zero]
      field_simp [hs_ne]; ring
  · intro r _ hri; simp [hri]
  · intro hi; exact absurd (Finset.mem_univ _) hi

/-- Smoothness (`ContDiffAt ℝ 2`) of `sqrtTwoInertiaPotentialVec4 m` away from collisions and
total collision. -/
theorem contDiffAt_sqrtTwoInertiaPotentialVec4 (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z))
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) :
    ContDiffAt ℝ 2 (sqrtTwoInertiaPotentialVec4 m) z := by
  rw [funext (sqrtTwoInertiaPotentialVec4_eq_sqrt_massNormSq_mul m)]
  exact (contDiffAt_sqrt_massNormSq m hI).mul (contDiffAt_potentialVec4 m hq)

/-- Differentiability of `sqrtTwoInertiaPotentialVec4 m` away from collisions and total
collision. -/
theorem differentiableAt_sqrtTwoInertiaPotentialVec4 (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z))
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) :
    DifferentiableAt ℝ (sqrtTwoInertiaPotentialVec4 m) z :=
  (contDiffAt_sqrtTwoInertiaPotentialVec4 m hq hI).differentiableAt (by decide)

/-- Differentiability of `scaledPotentialVec4 m` away from collisions and total collision. -/
theorem differentiableAt_scaledPotentialVec4 (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z))
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) :
    DifferentiableAt ℝ (scaledPotentialVec4 m) z := by
  rw [funext (scaledPotentialVec4_eq_inv_sqrt_two_mul m)]
  exact (differentiableAt_sqrtTwoInertiaPotentialVec4 m hq hI).const_mul _

/-- Closed-form coordinate gradient of `sqrtTwoInertiaPotentialVec4 m` away from collisions and
total collision. -/
theorem gradVec_sqrtTwoInertiaPotentialVec4 (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z))
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) (idx : Fin 8) :
    gradVec (sqrtTwoInertiaPotentialVec4 m) z idx =
      let s := Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z))
      (massVec8 m idx * z idx / s) * potentialVec4 m z + s * explicitPotentialGrad4 m z idx := by
  have hmul : HasFDerivAt
      (fun y ↦ Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig y)) * potentialVec4 m y) _ z :=
    (hasFDerivAt_sqrt_massNormSq m hI).mul (hasFDerivAt_potentialVec4 m hq)
  rw [gradVec_apply, funext (sqrtTwoInertiaPotentialVec4_eq_sqrt_massNormSq_mul m), hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h1 : (∑ r : Fin 8,
      (massVec8 m r * z r / Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) r) (Pi.single idx 1) =
      massVec8 m idx * z idx / Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z)) := by
    simp [Pi.single_apply]
  have h2 : ((Dynamics.massInnerSL m (Dynamics.newtonianGrad m (vec8EquivConfig z))).comp
      vec8EquivConfig.toContinuousLinearMap) (Pi.single idx 1) =
      explicitPotentialGrad4 m z idx := by
    rw [← (hasFDerivAt_potentialVec4 m hq).fderiv, ← gradVec_apply,
      gradVec_potentialVec4_apply m hq]
  rw [h1, h2]; ring

/-- Closed-form coordinate gradient of `scaledPotentialVec4 m` away from collisions and total
collision. -/
theorem gradVec_scaledPotentialVec4 (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z))
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) (idx : Fin 8) :
    gradVec (scaledPotentialVec4 m) z idx =
      (massVec8 m idx * z idx / (2 * Real.sqrt (inertiaVec4 m z))) * potentialVec4 m z +
        Real.sqrt (inertiaVec4 m z) * explicitPotentialGrad4 m z idx := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsi : Real.sqrt (inertiaVec4 m z) ≠ 0 :=
    (Real.sqrt_pos.mpr ((inertiaVec4_pos_iff m z).mpr hI)).ne'
  have hsq : Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z)) =
      Real.sqrt 2 * Real.sqrt (inertiaVec4 m z) := by
    rw [← two_mul_inertiaVec4, Real.sqrt_mul zero_le_two]
  rw [funext (scaledPotentialVec4_eq_inv_sqrt_two_mul m), gradVec_const_mul, Pi.smul_apply,
    smul_eq_mul, gradVec_sqrtTwoInertiaPotentialVec4 m hq hI idx]
  dsimp only; rw [hsq]; field_simp [hs2, hsi]
  rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt zero_le_two]; ring

/-- Equivalence between critical points of `scaledPotentialVec4 m` and critical points of
`sqrtTwoInertiaPotentialVec4 m`. -/
theorem gradVec_scaledPotentialVec4_eq_zero_iff (m : Fin 4 → ℝ) (z : Fin 8 → ℝ) :
    gradVec (scaledPotentialVec4 m) z = 0 ↔ gradVec (sqrtTwoInertiaPotentialVec4 m) z = 0 := by
  constructor <;> intro h
  · rw [funext (sqrtTwoInertiaPotentialVec4_eq_sqrt_two_mul m), gradVec_const_mul, h, smul_zero]
  · rw [funext (scaledPotentialVec4_eq_inv_sqrt_two_mul m), gradVec_const_mul, h, smul_zero]

/-- Closed-form matrix identity equating the Fréchet Hessian
`hessianMatrix (sqrtTwoInertiaPotentialVec4 m) z` to `explicitSqrtTwoInertiaHessian4 m z` away
from collisions and total collision. -/
theorem hessianMatrix_sqrtTwoInertiaPotentialVec4_eq (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z))
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) :
    hessianMatrix (sqrtTwoInertiaPotentialVec4 m) z = explicitSqrtTwoInertiaHessian4 m z := by
  ext i j
  rw [funext (sqrtTwoInertiaPotentialVec4_eq_sqrt_massNormSq_mul m),
    hessianMatrix_mul (contDiffAt_sqrt_massNormSq m hI) (contDiffAt_potentialVec4 m hq),
    hessianMatrix_sqrt_massNormSq m hI, gradVec_sqrt_massNormSq m hI,
    gradVec_sqrt_massNormSq m hI, gradVec_potentialVec4_apply m hq,
    gradVec_potentialVec4_apply m hq,
    congrArg (fun M ↦ M i j) (hessianMatrix_potentialVec4_eq m hq),
    explicitSqrtTwoInertiaHessian4_apply]

/-- Entrywise Hessian formula for `sqrtTwoInertiaPotentialVec4 m` expressed directly in terms of
`gradVec (potentialVec4 m) z` and `explicitPotentialHessian4 m z`. -/
theorem hessianMatrix_sqrtTwoInertiaPotentialVec4_apply_gradVec (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z))
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) (i j : Fin 8) :
    hessianMatrix (sqrtTwoInertiaPotentialVec4 m) z i j =
      let s := Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z))
      potentialVec4 m z *
          ((if i = j then massVec8 m i else 0) / s -
            (massVec8 m i * z i) * (massVec8 m j * z j) / s ^ 3) +
        (massVec8 m i * z i / s) * gradVec (potentialVec4 m) z j +
        (massVec8 m j * z j / s) * gradVec (potentialVec4 m) z i +
        s * explicitPotentialHessian4 m z i j := by
  rw [hessianMatrix_sqrtTwoInertiaPotentialVec4_eq m hq hI, explicitSqrtTwoInertiaHessian4_apply,
    gradVec_potentialVec4_apply m hq, gradVec_potentialVec4_apply m hq]

/-- Simplified entrywise Hessian formula for `sqrtTwoInertiaPotentialVec4 m` at any critical point
$z$ where `gradVec (sqrtTwoInertiaPotentialVec4 m) z = 0`. -/
theorem hessianMatrix_sqrtTwoInertiaPotentialVec4_of_gradVec_eq_zero (m : Fin 4 → ℝ)
    {z : Fin 8 → ℝ} (hq : Dynamics.IsCollisionFree (vec8EquivConfig z))
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z))
    (hcrit : gradVec (sqrtTwoInertiaPotentialVec4 m) z = 0) (i j : Fin 8) :
    hessianMatrix (sqrtTwoInertiaPotentialVec4 m) z i j =
      let s := Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z))
      potentialVec4 m z *
          ((if i = j then massVec8 m i else 0) / s -
            3 * (massVec8 m i * z i) * (massVec8 m j * z j) / s ^ 3) +
        s * explicitPotentialHessian4 m z i j := by
  set s := Real.sqrt (Dynamics.massNormSq m (vec8EquivConfig z))
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hI).ne'
  have hg : ∀ k : Fin 8,
      explicitPotentialGrad4 m z k = -(massVec8 m k * z k * potentialVec4 m z) / s ^ 2 := fun k ↦ by
    have hk := congrFun hcrit k
    rw [Pi.zero_apply, gradVec_sqrtTwoInertiaPotentialVec4 m hq hI k] at hk
    change (massVec8 m k * z k / s) * potentialVec4 m z + s * explicitPotentialGrad4 m z k = 0 at hk
    field_simp [hs] at hk ⊢; linarith
  rw [hessianMatrix_sqrtTwoInertiaPotentialVec4_eq m hq hI, explicitSqrtTwoInertiaHessian4_apply]
  change potentialVec4 m z *
      ((if i = j then massVec8 m i else 0) / s -
        (massVec8 m i * z i) * (massVec8 m j * z j) / s ^ 3) +
    (massVec8 m i * z i / s) * explicitPotentialGrad4 m z j +
    (massVec8 m j * z j / s) * explicitPotentialGrad4 m z i +
    s * explicitPotentialHessian4 m z i j = _
  rw [hg i, hg j]; field_simp [hs]; ring

/-- Symmetry of the Fréchet Hessian matrix `hessianMatrix (sqrtTwoInertiaPotentialVec4 m) z` away
from collisions and total collision. -/
theorem hessianMatrix_sqrtTwoInertiaPotentialVec4_isSymm (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z))
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) :
    (hessianMatrix (sqrtTwoInertiaPotentialVec4 m) z).IsSymm := by
  rw [hessianMatrix_sqrtTwoInertiaPotentialVec4_eq m hq hI]
  exact explicitSqrtTwoInertiaHessian4_isSymm m z

/-- Closed-form matrix identity for `hessianMatrix (scaledPotentialVec4 m) z`. -/
theorem hessianMatrix_scaledPotentialVec4_eq (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z))
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) :
    hessianMatrix (scaledPotentialVec4 m) z =
      (Real.sqrt 2)⁻¹ • explicitSqrtTwoInertiaHessian4 m z := by
  rw [funext (scaledPotentialVec4_eq_inv_sqrt_two_mul m), hessianMatrix_const_mul,
    hessianMatrix_sqrtTwoInertiaPotentialVec4_eq m hq hI]

/-- Symmetry of `hessianMatrix (scaledPotentialVec4 m) z` away from collisions and total
collision. -/
theorem hessianMatrix_scaledPotentialVec4_isSymm (m : Fin 4 → ℝ) {z : Fin 8 → ℝ}
    (hq : Dynamics.IsCollisionFree (vec8EquivConfig z))
    (hI : 0 < Dynamics.massNormSq m (vec8EquivConfig z)) :
    (hessianMatrix (scaledPotentialVec4 m) z).IsSymm := by
  rw [hessianMatrix_scaledPotentialVec4_eq m hq hI, Matrix.IsSymm, Matrix.transpose_smul,
    (explicitSqrtTwoInertiaHessian4_isSymm m z).eq]

/-! ### Sixteen-dimensional rotating-frame phase-space vector field and linearization -/

/-- Block-diagonal $8 \times 8$ symplectic-rotation matrix $\mathrm{diag}(J, J, J, J)$ with
$J = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ acting on each particle's planar coordinates. -/
def blockJ8 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦
    if bodyOfIdx i = bodyOfIdx j then
      if coordOfIdx i = 0 ∧ coordOfIdx j = 1 then 1
      else if coordOfIdx i = 1 ∧ coordOfIdx j = 0 then -1
      else 0
    else 0

/-- Definitional equality for `blockJ8`. -/
lemma blockJ8_def :
    blockJ8 =
      Matrix.of fun i j ↦
        if bodyOfIdx i = bodyOfIdx j then
          if coordOfIdx i = 0 ∧ coordOfIdx j = 1 then 1
          else if coordOfIdx i = 1 ∧ coordOfIdx j = 0 then -1
          else 0
        else 0 := by rfl

/-- Even-coordinate evaluation $(J_4 z)_{2 k} = z_{2 k + 1}$ of `blockJ8 *ᵥ z`. -/
@[simp, grind =]
lemma blockJ8_mulVec_even (z : Fin 8 → ℝ) (k : Fin 4) :
    (blockJ8 *ᵥ z) ⟨2 * k.1, by omega⟩ = z ⟨2 * k.1 + 1, by omega⟩ := by
  fin_cases k <;> simp [blockJ8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

/-- Odd-coordinate evaluation $(J_4 z)_{2 k + 1} = -z_{2 k}$ of `blockJ8 *ᵥ z`. -/
@[simp, grind =]
lemma blockJ8_mulVec_odd (z : Fin 8 → ℝ) (k : Fin 4) :
    (blockJ8 *ᵥ z) ⟨2 * k.1 + 1, by omega⟩ = -z ⟨2 * k.1, by omega⟩ := by
  fin_cases k <;> simp [blockJ8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

/-- Complex-structure identity $J_4^2 = -I_8$ for `blockJ8`. -/
@[simp, grind =]
theorem blockJ8_mul_blockJ8 : blockJ8 * blockJ8 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockJ8, Matrix.mul_apply, Fin.sum_univ_eight]

/-- Skew-symmetry $J_4^{\mathsf{T}} = -J_4$ of `blockJ8`. -/
@[simp, grind =]
theorem blockJ8_transpose : blockJ8ᵀ = -blockJ8 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockJ8]

/-- Diagonal $8 \times 8$ inverse-mass matrix
$\mathrm{diag}(m_1^{-1}, m_1^{-1}, m_2^{-1}, m_2^{-1}, m_3^{-1}, m_3^{-1}, m_4^{-1}, m_4^{-1})$. -/
noncomputable def invMassDiag8 (m : Fin 4 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.diagonal fun idx ↦ (massVec8 m idx)⁻¹

/-- Definitional equality for `invMassDiag8`. -/
lemma invMassDiag8_def (m : Fin 4 → ℝ) :
    invMassDiag8 m = Matrix.diagonal fun idx ↦ (massVec8 m idx)⁻¹ := by rfl

/-- Entrywise evaluation of `invMassDiag8`. -/
@[simp, grind =]
lemma invMassDiag8_apply (m : Fin 4 → ℝ) (i j : Fin 8) :
    invMassDiag8 m i j = if i = j then (massVec8 m i)⁻¹ else 0 := by
  simp [invMassDiag8_def, Matrix.diagonal_apply]

/-- Coordinatewise action of `invMassDiag8` on a vector in $\mathrm{Fin}\, 8 \to \mathbb{R}$. -/
@[simp, grind =]
lemma invMassDiag8_mulVec_apply (m : Fin 4 → ℝ) (v : Fin 8 → ℝ) (idx : Fin 8) :
    (invMassDiag8 m *ᵥ v) idx = (massVec8 m idx)⁻¹ * v idx := by
  rw [invMassDiag8_def, Matrix.mulVec_diagonal]

/-- Sixteen-dimensional first-order rotating-frame phase-space vector field on
$\mathrm{Fin}\, 16 \to \mathbb{R}$ corresponding to
$\dot{x} = v$, $\dot{v} = 2 \omega J_4 v + \omega^2 x + M^{-1} \nabla U(x)$. -/
noncomputable def rotatingPhaseField4 (m : Fin 4 → ℝ) (ω : ℝ) (xv : Fin 16 → ℝ) : Fin 16 → ℝ :=
  let x : Fin 8 → ℝ := fun k ↦ xv (Fin.castAdd 8 k)
  let v : Fin 8 → ℝ := fun k ↦ xv (Fin.natAdd 8 k)
  Fin.append v
    ((2 * ω) • (blockJ8 *ᵥ v) + (ω ^ 2) • x + invMassDiag8 m *ᵥ gradVec (potentialVec4 m) x)

/-- Definitional equality for `rotatingPhaseField4`. -/
lemma rotatingPhaseField4_def (m : Fin 4 → ℝ) (ω : ℝ) (xv : Fin 16 → ℝ) :
    rotatingPhaseField4 m ω xv =
      let x : Fin 8 → ℝ := fun k ↦ xv (Fin.castAdd 8 k)
      let v : Fin 8 → ℝ := fun k ↦ xv (Fin.natAdd 8 k)
      Fin.append v
        ((2 * ω) • (blockJ8 *ᵥ v) + (ω ^ 2) • x +
          invMassDiag8 m *ᵥ gradVec (potentialVec4 m) x) := by rfl

/-- Position-block components (first 8 coordinates) of `rotatingPhaseField4`. -/
@[simp, grind =]
lemma rotatingPhaseField4_castAdd (m : Fin 4 → ℝ) (ω : ℝ) (xv : Fin 16 → ℝ) (k : Fin 8) :
    rotatingPhaseField4 m ω xv (Fin.castAdd 8 k) = xv (Fin.natAdd 8 k) := by
  rw [rotatingPhaseField4_def]; exact Fin.append_left _ _ k

/-- Velocity-block components (last 8 coordinates) of `rotatingPhaseField4`. -/
@[grind =]
lemma rotatingPhaseField4_natAdd (m : Fin 4 → ℝ) (ω : ℝ) (xv : Fin 16 → ℝ) (k : Fin 8) :
    rotatingPhaseField4 m ω xv (Fin.natAdd 8 k) =
      2 * ω * (blockJ8 *ᵥ fun r ↦ xv (Fin.natAdd 8 r)) k +
        ω ^ 2 * xv (Fin.castAdd 8 k) +
        (massVec8 m k)⁻¹ * gradVec (potentialVec4 m) (fun r ↦ xv (Fin.castAdd 8 r)) k := by
  rw [rotatingPhaseField4_def]; dsimp only; rw [Fin.append_right]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, invMassDiag8_mulVec_apply]

/-- Evaluation of `rotatingPhaseField4` on a split phase-space state `Fin.append x v`. -/
@[simp, grind =]
lemma rotatingPhaseField4_append (m : Fin 4 → ℝ) (ω : ℝ) (x v : Fin 8 → ℝ) :
    rotatingPhaseField4 m ω (Fin.append x v) =
      Fin.append v
        ((2 * ω) • (blockJ8 *ᵥ v) + (ω ^ 2) • x +
          invMassDiag8 m *ᵥ gradVec (potentialVec4 m) x) := by
  rw [rotatingPhaseField4_def]
  have hx : (fun k : Fin 8 ↦ Fin.append x v (Fin.castAdd 8 k)) = x :=
    funext fun k ↦ Fin.append_left x v k
  have hv : (fun k : Fin 8 ↦ Fin.append x v (Fin.natAdd 8 k)) = v :=
    funext fun k ↦ Fin.append_right x v k
  dsimp only; rw [hx, hv]

/-- Linearized $16 \times 16$ rotating-frame phase-space matrix
$\begin{pmatrix} 0 & I_8 \\ \omega^2 I_8 + M^{-1} H & 2 \omega J_4 \end{pmatrix}$ indexed via
`finSumFinEquiv`. -/
noncomputable def linearizedRotatingMatrix16 (m : Fin 4 → ℝ) (ω : ℝ)
    (H : Matrix (Fin 8) (Fin 8) ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks 0 1 (ω ^ 2 • 1 + invMassDiag8 m * H) ((2 * ω) • blockJ8))

/-- Definitional equality for `linearizedRotatingMatrix16`. -/
lemma linearizedRotatingMatrix16_def (m : Fin 4 → ℝ) (ω : ℝ) (H : Matrix (Fin 8) (Fin 8) ℝ) :
    linearizedRotatingMatrix16 m ω H =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 0 1 (ω ^ 2 • 1 + invMassDiag8 m * H) ((2 * ω) • blockJ8)) := by rfl

@[simp, grind =]
lemma linearizedRotatingMatrix16_castAdd_castAdd (m : Fin 4 → ℝ) (ω : ℝ)
    (H : Matrix (Fin 8) (Fin 8) ℝ) (r s : Fin 8) :
    linearizedRotatingMatrix16 m ω H (Fin.castAdd 8 r) (Fin.castAdd 8 s) = 0 := by
  rw [linearizedRotatingMatrix16_def]
  change (Matrix.fromBlocks 0 1 (ω ^ 2 • 1 + invMassDiag8 m * H) ((2 * ω) • blockJ8))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl r)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl s))) = 0
  simp

@[grind =]
lemma linearizedRotatingMatrix16_castAdd_natAdd (m : Fin 4 → ℝ) (ω : ℝ)
    (H : Matrix (Fin 8) (Fin 8) ℝ) (r s : Fin 8) :
    linearizedRotatingMatrix16 m ω H (Fin.castAdd 8 r) (Fin.natAdd 8 s) =
      if r = s then 1 else 0 := by
  rw [linearizedRotatingMatrix16_def]
  change (Matrix.fromBlocks 0 1 (ω ^ 2 • 1 + invMassDiag8 m * H) ((2 * ω) • blockJ8))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl r)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr s))) = _
  simp [Matrix.one_apply]

@[grind =]
lemma linearizedRotatingMatrix16_natAdd_castAdd (m : Fin 4 → ℝ) (ω : ℝ)
    (H : Matrix (Fin 8) (Fin 8) ℝ) (r s : Fin 8) :
    linearizedRotatingMatrix16 m ω H (Fin.natAdd 8 r) (Fin.castAdd 8 s) =
      (if r = s then ω ^ 2 else 0) + (massVec8 m r)⁻¹ * H r s := by
  rw [linearizedRotatingMatrix16_def]
  change (Matrix.fromBlocks 0 1 (ω ^ 2 • 1 + invMassDiag8 m * H) ((2 * ω) • blockJ8))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr r)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl s))) = _
  simp [Matrix.one_apply, invMassDiag8_def]

@[grind =]
lemma linearizedRotatingMatrix16_natAdd_natAdd (m : Fin 4 → ℝ) (ω : ℝ)
    (H : Matrix (Fin 8) (Fin 8) ℝ) (r s : Fin 8) :
    linearizedRotatingMatrix16 m ω H (Fin.natAdd 8 r) (Fin.natAdd 8 s) =
      2 * ω * blockJ8 r s := by
  rw [linearizedRotatingMatrix16_def]
  change (Matrix.fromBlocks 0 1 (ω ^ 2 • 1 + invMassDiag8 m * H) ((2 * ω) • blockJ8))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr r)))
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr s))) = _
  simp

private def fstBlock16 : (Fin 16 → ℝ) →L[ℝ] (Fin 8 → ℝ) :=
  ContinuousLinearMap.pi fun r : Fin 8 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) (Fin.castAdd 8 r)

private lemma fstBlock16_append (x v : Fin 8 → ℝ) : fstBlock16 (Fin.append x v) = x := by
  ext r; exact Fin.append_left x v r

private lemma castAdd8_inj {r s : Fin 8} : Fin.castAdd 8 r = Fin.castAdd 8 s ↔ r = s := by
  simp [Fin.ext_iff]

private lemma natAdd8_inj {r s : Fin 8} : Fin.natAdd 8 r = Fin.natAdd 8 s ↔ r = s := by
  simp [Fin.ext_iff]

private lemma castAdd8_ne_natAdd8 (r s : Fin 8) : Fin.castAdd 8 r ≠ Fin.natAdd 8 s := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega

private lemma natAdd8_ne_castAdd8 (r s : Fin 8) : Fin.natAdd 8 r ≠ Fin.castAdd 8 s :=
  (castAdd8_ne_natAdd8 s r).symm

private lemma fstBlock16_single_castAdd (s : Fin 8) :
    fstBlock16 (Pi.single (Fin.castAdd 8 s) 1) = Pi.single s 1 := by
  ext r
  simp only [fstBlock16, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, castAdd8_inj]

private lemma fstBlock16_single_natAdd (s : Fin 8) :
    fstBlock16 (Pi.single (Fin.natAdd 8 s) 1) = 0 := by
  ext r
  simp only [fstBlock16, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    Pi.single_apply, castAdd8_ne_natAdd8 r s, ↓reduceIte, Pi.zero_apply]

/-- Fréchet differentiability of `rotatingPhaseField4 m ω` at any phase-space point
`Fin.append z₀ v₀` with collision-free position $z_0$. -/
theorem differentiableAt_rotatingPhaseField4 (m : Fin 4 → ℝ) (ω : ℝ) {z₀ : Fin 8 → ℝ}
    (v₀ : Fin 8 → ℝ) (hz₀ : Dynamics.IsCollisionFree (vec8EquivConfig z₀)) :
    DifferentiableAt ℝ (rotatingPhaseField4 m ω) (Fin.append z₀ v₀) := by
  rw [differentiableAt_pi]
  intro i
  refine Fin.addCases (m := 8) (n := 8) (fun r ↦ ?_) (fun r ↦ ?_) i
  · rw [funext fun xv ↦ rotatingPhaseField4_castAdd m ω xv r]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ)
      (Fin.natAdd 8 r)).differentiableAt
  · let Lvel : (Fin 16 → ℝ) →L[ℝ] ℝ :=
      (2 * ω) • (∑ k : Fin 8, blockJ8 r k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) (Fin.natAdd 8 k)) +
        (ω ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) (Fin.castAdd 8 r)
    have hd2U : DifferentiableAt ℝ (fderiv ℝ (potentialVec4 m)) z₀ :=
      ((contDiffAt_potentialVec4 m hz₀).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero
    let evr : ((Fin 8 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ))
    have hgrad : DifferentiableAt ℝ
        (fun xv : Fin 16 → ℝ ↦ gradVec (potentialVec4 m) (fstBlock16 xv) r)
        (Fin.append z₀ v₀) := by
      have h1 : DifferentiableAt ℝ (fun x ↦ gradVec (potentialVec4 m) x r) z₀ :=
        (evr.differentiableAt.comp z₀ hd2U).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
      rw [← fstBlock16_append z₀ v₀] at h1
      exact h1.comp (Fin.append z₀ v₀) fstBlock16.differentiableAt
    refine (Lvel.differentiableAt.add (hgrad.const_mul (massVec8 m r)⁻¹)).congr_of_eventuallyEq
      (.of_forall fun xv ↦ ?_)
    simp only [rotatingPhaseField4_natAdd, Lvel, Matrix.mulVec, dotProduct, Pi.add_apply,
      add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, fstBlock16]
    rfl

/-- Exact Fréchet Jacobian identity for `rotatingPhaseField4 m ω` at any collision-free rest point
`(z₀, 0)` (`Fin.append z₀ 0`, definitionally `@Fin.addCases 8 8 (fun _ ↦ ℝ) z₀ 0`), equating the
$16 \times 16$ Jacobian matrix to
`linearizedRotatingMatrix16 m ω (hessianMatrix (potentialVec4 m) z₀)`. -/
theorem fderiv_rotatingPhaseField4_eq_linearizedRotatingMatrix16 (m : Fin 4 → ℝ) (ω : ℝ)
    {z₀ : Fin 8 → ℝ} (hz₀ : Dynamics.IsCollisionFree (vec8EquivConfig z₀)) :
    (Matrix.of fun i j ↦
        fderiv ℝ (rotatingPhaseField4 m ω) (Fin.append z₀ (0 : Fin 8 → ℝ)) (Pi.single j 1) i) =
      linearizedRotatingMatrix16 m ω (hessianMatrix (potentialVec4 m) z₀) := by
  set p₀ : Fin 16 → ℝ := Fin.append z₀ (0 : Fin 8 → ℝ)
  have hdiff := differentiableAt_rotatingPhaseField4 m ω (0 : Fin 8 → ℝ) hz₀
  have hd2U : DifferentiableAt ℝ (fderiv ℝ (potentialVec4 m)) z₀ :=
    ((contDiffAt_potentialVec4 m hz₀).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hsymm : ∀ r s : Fin 8,
      hessianMatrix (potentialVec4 m) z₀ s r = hessianMatrix (potentialVec4 m) z₀ r s :=
    fun r s ↦ (hessianMatrix_potentialVec4_isSymm m hz₀).apply r s
  ext i j
  rw [Matrix.of_apply]
  have hpi : fderiv ℝ (rotatingPhaseField4 m ω) p₀ (Pi.single j 1) i =
      fderiv ℝ (fun xv ↦ rotatingPhaseField4 m ω xv i) p₀ (Pi.single j 1) := by
    rw [fderiv_pi (fun k ↦ (differentiableAt_pi.mp hdiff) k)]; rfl
  rw [hpi]
  refine Fin.addCases (m := 8) (n := 8) (fun r ↦ ?_) (fun r ↦ ?_) i
  · have heq : (fun xv ↦ rotatingPhaseField4 m ω xv (Fin.castAdd 8 r)) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) (Fin.natAdd 8 r) :=
      funext fun xv ↦ rotatingPhaseField4_castAdd m ω xv r
    rw [heq, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ)
      (Fin.natAdd 8 r)).fderiv]
    refine Fin.addCases (m := 8) (n := 8) (fun s ↦ ?_) (fun s ↦ ?_) j
    · simp only [ContinuousLinearMap.proj_apply, Pi.single_apply, natAdd8_ne_castAdd8 r s,
        ↓reduceIte, linearizedRotatingMatrix16_castAdd_castAdd]
    · simp only [ContinuousLinearMap.proj_apply, Pi.single_apply, natAdd8_inj,
        linearizedRotatingMatrix16_castAdd_natAdd]
  · let Lvel : (Fin 16 → ℝ) →L[ℝ] ℝ :=
      (2 * ω) • (∑ k : Fin 8, blockJ8 r k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) (Fin.natAdd 8 k)) +
        (ω ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 ↦ ℝ) (Fin.castAdd 8 r)
    let evr : ((Fin 8 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ))
    have hgrad_r : HasFDerivAt
        (fun xv : Fin 16 → ℝ ↦ (massVec8 m r)⁻¹ * gradVec (potentialVec4 m) (fstBlock16 xv) r)
        ((massVec8 m r)⁻¹ • ((evr.comp (fderiv ℝ (fderiv ℝ (potentialVec4 m)) z₀)).comp
          fstBlock16)) p₀ := by
      have h1 : HasFDerivAt (fun x ↦ gradVec (potentialVec4 m) x r)
          (evr.comp (fderiv ℝ (fderiv ℝ (potentialVec4 m)) z₀)) (fstBlock16 p₀) := by
        rw [fstBlock16_append]
        exact (evr.hasFDerivAt.comp z₀ hd2U.hasFDerivAt).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl)
      exact (h1.comp p₀ fstBlock16.hasFDerivAt).const_mul (massVec8 m r)⁻¹
    have hrow : HasFDerivAt (fun xv ↦ rotatingPhaseField4 m ω xv (Fin.natAdd 8 r))
        (Lvel + (massVec8 m r)⁻¹ • ((evr.comp (fderiv ℝ (fderiv ℝ (potentialVec4 m)) z₀)).comp
          fstBlock16)) p₀ := by
      refine (Lvel.hasFDerivAt.add hgrad_r).congr_of_eventuallyEq (.of_forall fun xv ↦ ?_)
      simp only [rotatingPhaseField4_natAdd, Lvel, Matrix.mulVec, dotProduct, Pi.add_apply,
        add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rfl
    rw [hrow.fderiv]
    refine Fin.addCases (m := 8) (n := 8) (fun s ↦ ?_) (fun s ↦ ?_) j
    · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Lvel, evr, sum_apply,
        ContinuousLinearMap.proj_apply, fstBlock16_single_castAdd, Pi.single_apply,
        natAdd8_ne_castAdd8 _ s, ↓reduceIte, Finset.sum_const_zero, castAdd8_inj,
        smul_eq_mul, mul_zero, zero_add, ContinuousLinearMap.apply_apply,
        linearizedRotatingMatrix16_natAdd_castAdd]
      rw [← hessianMatrix_apply, hsymm r s]
      by_cases hrs : r = s <;> simp [hrs]
    · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Lvel, evr, sum_apply,
        ContinuousLinearMap.proj_apply, fstBlock16_single_natAdd, map_zero,
        add_zero, Pi.single_apply, natAdd8_inj,
        castAdd8_ne_natAdd8 r s, ↓reduceIte, smul_eq_mul, mul_zero,
        linearizedRotatingMatrix16_natAdd_natAdd]
      rw [Finset.sum_eq_single s]
      · simp
      · intro k _ hks; simp [hks]
      · intro hs; exact absurd (Finset.mem_univ _) hs

end Papers.arxiv_2106_06346
