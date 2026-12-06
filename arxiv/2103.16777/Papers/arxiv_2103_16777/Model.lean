module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shousuke Ohmori, Yoshihiro Yamazaki, "A
   simple model for ultradiscrete Hopf bifurcation", arXiv:2103.16777 (v1),
   https://arxiv.org/abs/2103.16777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Dynamics.DifferenceEquation.Stability

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ultradiscrete Hopf Normal-Form Model, Regions, and Piecewise Matrix Structure

This module formalizes the two-dimensional ultradiscrete Hopf bifurcation normal-form dynamical
system introduced by Shousuke Ohmori and Yoshihiro Yamazaki in `arXiv:2103.16777v1`
("A simple model for ultradiscrete Hopf bifurcation"), together with its phase-plane partition,
piecewise affine and matrix representations, spectral and nilpotent invariants, and complete
fixed-point classification across all real values of the bifurcation parameter `B`.

## Main declarations

* **Planar state space and coordinate bridges**: `planeToFin2` and `planeToEuclidean`, identifying
  `ℝ × ℝ` with `Fin 2 → ℝ` and `EuclideanSpace ℝ (Fin 2)` together with `@[simp]` evaluation
  lemmas.
* **Ultradiscrete evolution operator**: `ultradiscreteHopfStep`, `ultradiscreteHopfOrbit`,
  `ultradiscreteHopfStep_def`, `ultradiscreteHopfStep_apply`, `ultradiscreteHopfOrbit_def`,
  `ultradiscreteHopfOrbit_zero`, `ultradiscreteHopfOrbit_succ`, `ultradiscreteHopfOrbit_fst_succ`,
  and `ultradiscreteHopfOrbit_snd_succ`.
* **Phase-plane regions and invariant line**: `regionI`, `regionII`, `regionII₁`, `regionII₂`, and
  `lineB`, with membership characterizations `mem_regionI_iff`, `mem_regionII_iff`,
  `mem_regionII₁_iff`, `mem_regionII₂_iff`, `mem_lineB_iff`, and partition/inclusion lemmas.
* **Piecewise affine and matrix representations**: `regionIMatrix`, `regionIIMatrix`,
  `regionIAffine`, `regionIIAffine`, `fixedPtI`, and `fixedPtII`, with piecewise agreements
  `ultradiscreteHopfStep_eq_regionIAffine` and `ultradiscreteHopfStep_eq_regionIIAffine`, and
  matrix-vector identities `planeToFin2_regionIAffine` and `planeToFin2_regionIIAffine`.
* **Spectral, spiral-source, and nilpotent invariants**: trace, determinant, characteristic roots
  `1 ± i` via `ODE.IsPlanarCharRoot` and characteristic polynomial evaluation
  `regionIMatrix_charpoly_eval_iff` / `regionIIMatrix_charpoly_eval_iff`, exact root moduli
  `norm_regionIMatrix_root_pos` and `norm_regionIMatrix_root_neg` (`√2 > 1`), invariant spiral
  scaling `regionIAffine_spiral_norm_sq` and `regionIAffine_iterate_spiral_norm_sq`, clockwise
  orientation `regionIAffine_clockwise`, discrete Lyapunov instability
  `not_isDiscreteLyapunovStable_regionIAffine`, fourth-power scaling `regionIMatrix_pow_four` and
  `regionIAffine_iterate_four`, eight-step spiral-source trajectory `regionIAffine_spiral_steps` and
  `regionIAffine_spiral_witness`, nilpotent two-step absorption `regionIIMatrix_sq` and
  `regionIIAffine_iterate_two`, and global asymptotic stability
  `isDiscreteGloballyAsymptoticallyStable_regionIIAffine`.
* **Fixed-point classification**: complete classification of fixed points of
  `ultradiscreteHopfStep B` for `B ≤ 0` (`isFixedPt_iff_of_nonpos`) and `0 < B`
  (`isFixedPt_iff_of_pos`), including exact boundary behavior at `B = 0`.

## Source correspondence

- Source preprint: Shousuke Ohmori and Yoshihiro Yamazaki, *A simple model for ultradiscrete Hopf
  bifurcation*, `arXiv:2103.16777v1` (2021), Section 2.
- Eqs. (2-1a), (2-1b), and (2-1z): `ultradiscreteHopfStep`, `ultradiscreteHopfOrbit`.
- Fig. 1(a) and Section 2: `regionI`, `regionII`, `regionII₁`, `regionII₂`, `lineB`.
- Eqs. (2-2a)–(2-2b): `regionIMatrix`, `regionIIMatrix`, `regionIAffine`, `regionIIAffine`,
  `fixedPtI`, `fixedPtII`, `ultradiscreteHopfStep_eq_regionIAffine`,
  `ultradiscreteHopfStep_eq_regionIIAffine`, `planeToFin2_regionIAffine`,
  `planeToFin2_regionIIAffine`.
- Fig. 1(b)–(c) and Section 2: matrix trace/determinant/eigenvalue invariants, four-step spiral
  expansion, eight-step spiral witness from `(1, 0)` at `B = 0`, two-step nilpotent absorption in
  Region II, and the fixed-point bifurcation between `B ≤ 0` and `B > 0`.

## Formalization Notes

- Section 2 (`20210331_arXiv.tex:388–390`): the preprint writes that for `B ≤ 0`, `fixedPtII B`
  is a fixed point whereas `fixedPtI B` is not; at `B = 0`, `fixedPtI 0 = fixedPtII 0 = (0, 0)`
  coincides with `fixedPtII 0` and is the unique fixed point (`isFixedPt_fixedPtI_iff_of_nonpos`,
  `not_isFixedPt_fixedPtI_of_neg`, `isFixedPt_iff_of_nonpos`).
-/

public section

namespace Papers.arxiv_2103_16777

/-! ### 1. Planar State Space and Coordinate Bridges -/

section CoordinateBridges

/-- Linear equivalence identifying the planar state space `ℝ × ℝ` with coordinate vectors
`Fin 2 → ℝ`. -/
@[nolint defsWithUnderscore]
def planeToFin2 : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl

/-- Evaluation of `planeToFin2` on `p : ℝ × ℝ`. -/
@[simp]
theorem planeToFin2_apply (p : ℝ × ℝ) : planeToFin2 p = ![p.1, p.2] := by rfl

/-- Evaluation of `planeToFin2.symm` on `v : Fin 2 → ℝ`. -/
@[simp]
theorem planeToFin2_symm_apply (v : Fin 2 → ℝ) : planeToFin2.symm v = (v 0, v 1) := by rfl

/-- First coordinate of `planeToFin2 p`. -/
theorem planeToFin2_apply_zero (p : ℝ × ℝ) : planeToFin2 p 0 = p.1 := by rfl

/-- Second coordinate of `planeToFin2 p`. -/
theorem planeToFin2_apply_one (p : ℝ × ℝ) : planeToFin2 p 1 = p.2 := by rfl

/-- Continuous linear equivalence identifying `ℝ × ℝ` with `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def planeToEuclidean : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.trans
    { toLinearEquiv := planeToFin2
      continuous_toFun :=
        continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
      continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) }
    (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- Evaluation of `planeToEuclidean` on `p : ℝ × ℝ` in `EuclideanSpace ℝ (Fin 2)` notation. -/
theorem planeToEuclidean_apply (p : ℝ × ℝ) : planeToEuclidean p = !₂[p.1, p.2] := by rfl

/-- First coordinate evaluation of `planeToEuclidean p`. -/
@[simp]
theorem planeToEuclidean_apply_zero (p : ℝ × ℝ) : (planeToEuclidean p) 0 = p.1 := by rfl

/-- Second coordinate evaluation of `planeToEuclidean p`. -/
@[simp]
theorem planeToEuclidean_apply_one (p : ℝ × ℝ) : (planeToEuclidean p) 1 = p.2 := by rfl

/-- Evaluation of `planeToEuclidean.symm` on `v : EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem planeToEuclidean_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeToEuclidean.symm v = (v 0, v 1) := by rfl

/-- Squared Euclidean norm of `planeToEuclidean p` in terms of planar coordinates. -/
@[simp]
theorem planeToEuclidean_norm_sq (p : ℝ × ℝ) :
    ‖planeToEuclidean p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Squared Euclidean distance between `planeToEuclidean p` and `planeToEuclidean q`. -/
@[simp]
theorem planeToEuclidean_dist_sq (p q : ℝ × ℝ) :
    dist (planeToEuclidean p) (planeToEuclidean q) ^ 2 =
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

end CoordinateBridges

/-! ### 2. Ultradiscrete Evolution Operator and Orbits -/

section EvolutionOperator

/-- One-step evolution map `F(x, y) = (y + max 0 (2 * x), B - max 0 (2 * x))` of the ultradiscrete
Hopf normal-form model with bifurcation parameter `B : ℝ`. -/
@[expose, nolint defsWithUnderscore]
def ultradiscreteHopfStep (B : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 + max 0 (2 * p.1), B - max 0 (2 * p.1))

/-- Explicit defining equation for `ultradiscreteHopfStep`. -/
theorem ultradiscreteHopfStep_def (B : ℝ) (p : ℝ × ℝ) :
    ultradiscreteHopfStep B p = (p.2 + max 0 (2 * p.1), B - max 0 (2 * p.1)) := by rfl

/-- Equational evaluation of `ultradiscreteHopfStep`. -/
@[simp, grind =]
theorem ultradiscreteHopfStep_apply (B : ℝ) (p : ℝ × ℝ) :
    ultradiscreteHopfStep B p = (p.2 + max 0 (2 * p.1), B - max 0 (2 * p.1)) := by rfl

/-- Discrete-time trajectory `n ↦ (ultradiscreteHopfStep B)^[n] p` starting from `p : ℝ × ℝ`. -/
@[expose, nolint defsWithUnderscore]
def ultradiscreteHopfOrbit (B : ℝ) (p : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  (ultradiscreteHopfStep B)^[n] p

/-- Explicit defining equation for `ultradiscreteHopfOrbit`. -/
theorem ultradiscreteHopfOrbit_def (B : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    ultradiscreteHopfOrbit B p n = (ultradiscreteHopfStep B)^[n] p := by rfl

/-- At step `0`, `ultradiscreteHopfOrbit B p 0` equals the initial state `p`. -/
@[simp]
theorem ultradiscreteHopfOrbit_zero (B : ℝ) (p : ℝ × ℝ) :
    ultradiscreteHopfOrbit B p 0 = p := by rfl

/-- Recurrence relation `x_{n+1} = F(x_n)` along `ultradiscreteHopfOrbit`. -/
theorem ultradiscreteHopfOrbit_succ (B : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    ultradiscreteHopfOrbit B p (n + 1) =
      ultradiscreteHopfStep B (ultradiscreteHopfOrbit B p n) :=
  Function.iterate_succ_apply' (ultradiscreteHopfStep B) n p

/-- First-coordinate recurrence `x_{n+1} = y_n + max 0 (2 * x_n)` along `ultradiscreteHopfOrbit`. -/
@[simp]
theorem ultradiscreteHopfOrbit_fst_succ (B : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    (ultradiscreteHopfOrbit B p (n + 1)).1 =
      (ultradiscreteHopfOrbit B p n).2 + max 0 (2 * (ultradiscreteHopfOrbit B p n).1) := by
  rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfStep_apply]

/-- Second-coordinate recurrence `y_{n+1} = B - max 0 (2 * x_n)` along `ultradiscreteHopfOrbit`. -/
@[simp]
theorem ultradiscreteHopfOrbit_snd_succ (B : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    (ultradiscreteHopfOrbit B p (n + 1)).2 =
      B - max 0 (2 * (ultradiscreteHopfOrbit B p n).1) := by
  rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfStep_apply]

end EvolutionOperator

/-! ### 3. Phase-Plane Regions and Invariant Line -/

section PhasePlaneRegions

/-- Right open half-plane `regionI = {(x, y) | 0 < x}` where the max-plus nonlinearity is active. -/
@[expose, nolint defsWithUnderscore]
def regionI : Set (ℝ × ℝ) := {p | 0 < p.1}

/-- Left closed half-plane `regionII = {(x, y) | x ≤ 0}` where `max 0 (2 * x) = 0`. -/
@[expose, nolint defsWithUnderscore]
def regionII : Set (ℝ × ℝ) := {p | p.1 ≤ 0}

/-- Third-quadrant closed subregion `regionII₁ = {(x, y) | x ≤ 0 ∧ y ≤ 0}` of `regionII`. -/
@[expose, nolint defsWithUnderscore]
def regionII₁ : Set (ℝ × ℝ) := {p | p.1 ≤ 0 ∧ p.2 ≤ 0}

/-- Second-quadrant subregion `regionII₂ = {(x, y) | x ≤ 0 ∧ 0 < y}` of `regionII`. -/
@[expose, nolint defsWithUnderscore]
def regionII₂ : Set (ℝ × ℝ) := {p | p.1 ≤ 0 ∧ 0 < p.2}

/-- Horizontal line `lineB B = {(x, y) | y = B}` receiving every step from `regionII`. -/
@[expose, nolint defsWithUnderscore]
def lineB (B : ℝ) : Set (ℝ × ℝ) := {p | p.2 = B}

/-- Membership characterization for `regionI`. -/
@[simp, grind =]
theorem mem_regionI_iff {p : ℝ × ℝ} : p ∈ regionI ↔ 0 < p.1 := by exact Iff.rfl

/-- Membership characterization for `regionII`. -/
@[simp, grind =]
theorem mem_regionII_iff {p : ℝ × ℝ} : p ∈ regionII ↔ p.1 ≤ 0 := by exact Iff.rfl

/-- Membership characterization for `regionII₁`. -/
@[simp, grind =]
theorem mem_regionII₁_iff {p : ℝ × ℝ} : p ∈ regionII₁ ↔ p.1 ≤ 0 ∧ p.2 ≤ 0 := by exact Iff.rfl

/-- Membership characterization for `regionII₂`. -/
@[simp, grind =]
theorem mem_regionII₂_iff {p : ℝ × ℝ} : p ∈ regionII₂ ↔ p.1 ≤ 0 ∧ 0 < p.2 := by exact Iff.rfl

/-- Membership characterization for `lineB`. -/
@[simp, grind =]
theorem mem_lineB_iff {B : ℝ} {p : ℝ × ℝ} : p ∈ lineB B ↔ p.2 = B := by exact Iff.rfl

/-- `regionI` and `regionII` cover the entire planar state space `ℝ × ℝ`. -/
theorem regionI_union_regionII : regionI ∪ regionII = Set.univ := by
  ext p
  simp only [Set.mem_union, mem_regionI_iff, mem_regionII_iff, Set.mem_univ, iff_true]
  exact lt_or_ge 0 p.1

/-- `regionI` and `regionII` are disjoint. -/
theorem regionI_disjoint_regionII : Disjoint regionI regionII := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  exact not_lt_of_ge (mem_regionII_iff.mp hp2) (mem_regionI_iff.mp hp1)

/-- `regionII₁` and `regionII₂` partition `regionII`. -/
theorem regionII₁_union_regionII₂ : regionII₁ ∪ regionII₂ = regionII := by
  ext p
  simp only [Set.mem_union, mem_regionII₁_iff, mem_regionII₂_iff, mem_regionII_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
  · intro h1
    rcases le_or_gt p.2 0 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

/-- `regionII₁` and `regionII₂` are disjoint. -/
theorem regionII₁_disjoint_regionII₂ : Disjoint regionII₁ regionII₂ := by
  rw [Set.disjoint_left]
  rintro p ⟨_, h1⟩ ⟨_, h2⟩
  exact not_lt_of_ge h1 h2

/-- `regionII₁` is a subset of `regionII`. -/
theorem regionII₁_subset_regionII : regionII₁ ⊆ regionII :=
  fun _ hp ↦ hp.1

/-- `regionII₂` is a subset of `regionII`. -/
theorem regionII₂_subset_regionII : regionII₂ ⊆ regionII :=
  fun _ hp ↦ hp.1

end PhasePlaneRegions

/-! ### 4. Piecewise Affine and Matrix Representations -/

section PiecewiseAffineAndMatrix

/-- Linear-part `2 × 2` matrix `[[2, 1], [-2, 0]]` governing `regionI`. -/
@[nolint defsWithUnderscore]
def regionIMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => -2
    | 1, 1 => 0

@[simp]
theorem regionIMatrix_zero_zero : regionIMatrix 0 0 = 2 := by rfl

@[simp]
theorem regionIMatrix_zero_one : regionIMatrix 0 1 = 1 := by rfl

@[simp]
theorem regionIMatrix_one_zero : regionIMatrix 1 0 = -2 := by rfl

@[simp]
theorem regionIMatrix_one_one : regionIMatrix 1 1 = 0 := by rfl

/-- Linear-part `2 × 2` nilpotent matrix `[[0, 1], [0, 0]]` governing `regionII`. -/
@[nolint defsWithUnderscore]
def regionIIMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => 0

@[simp]
theorem regionIIMatrix_zero_zero : regionIIMatrix 0 0 = 0 := by rfl

@[simp]
theorem regionIIMatrix_zero_one : regionIIMatrix 0 1 = 1 := by rfl

@[simp]
theorem regionIIMatrix_one_zero : regionIIMatrix 1 0 = 0 := by rfl

@[simp]
theorem regionIIMatrix_one_one : regionIIMatrix 1 1 = 0 := by rfl

/-- Affine evolution map `(x, y) ↦ (2 * x + y, -2 * x + B)` active on `regionI`. -/
@[nolint defsWithUnderscore]
def regionIAffine (B : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.1 + p.2, -2 * p.1 + B)

/-- Explicit defining equation for `regionIAffine`. -/
theorem regionIAffine_def (B : ℝ) (p : ℝ × ℝ) :
    regionIAffine B p = (2 * p.1 + p.2, -2 * p.1 + B) := by rfl

/-- Equational evaluation of `regionIAffine`. -/
@[simp, grind =]
theorem regionIAffine_apply (B : ℝ) (p : ℝ × ℝ) :
    regionIAffine B p = (2 * p.1 + p.2, -2 * p.1 + B) := by rfl

/-- Affine evolution map `(x, y) ↦ (y, B)` active on `regionII`. -/
@[nolint defsWithUnderscore]
def regionIIAffine (B : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, B)

/-- Explicit defining equation for `regionIIAffine`. -/
theorem regionIIAffine_def (B : ℝ) (p : ℝ × ℝ) :
    regionIIAffine B p = (p.2, B) := by rfl

/-- Equational evaluation of `regionIIAffine`. -/
@[simp, grind =]
theorem regionIIAffine_apply (B : ℝ) (p : ℝ × ℝ) :
    regionIIAffine B p = (p.2, B) := by rfl

/-- Virtual or realized fixed point `(B, -B)` of the `regionI` affine branch. -/
@[nolint defsWithUnderscore]
def fixedPtI (B : ℝ) : ℝ × ℝ :=
  (B, -B)

/-- Explicit defining equation for `fixedPtI`. -/
theorem fixedPtI_def (B : ℝ) : fixedPtI B = (B, -B) := by rfl

/-- Equational evaluation of `fixedPtI`. -/
@[simp, grind =]
theorem fixedPtI_apply (B : ℝ) : fixedPtI B = (B, -B) := by rfl

/-- Fixed point `(B, B)` of the `regionII` affine branch. -/
@[nolint defsWithUnderscore]
def fixedPtII (B : ℝ) : ℝ × ℝ :=
  (B, B)

/-- Explicit defining equation for `fixedPtII`. -/
theorem fixedPtII_def (B : ℝ) : fixedPtII B = (B, B) := by rfl

/-- Equational evaluation of `fixedPtII`. -/
@[simp, grind =]
theorem fixedPtII_apply (B : ℝ) : fixedPtII B = (B, B) := by rfl

/-- On `regionI`, `ultradiscreteHopfStep B` agrees with `regionIAffine B`. -/
theorem ultradiscreteHopfStep_eq_regionIAffine {B : ℝ} {p : ℝ × ℝ} (hp : p ∈ regionI) :
    ultradiscreteHopfStep B p = regionIAffine B p := by
  have hmax : max (0 : ℝ) (2 * p.1) = 2 * p.1 := max_eq_right (by linarith [mem_regionI_iff.mp hp])
  simp only [ultradiscreteHopfStep, regionIAffine, hmax]
  ext <;> ring

/-- On `regionII`, `ultradiscreteHopfStep B` agrees with `regionIIAffine B`. -/
theorem ultradiscreteHopfStep_eq_regionIIAffine {B : ℝ} {p : ℝ × ℝ} (hp : p ∈ regionII) :
    ultradiscreteHopfStep B p = regionIIAffine B p := by
  have hmax : max (0 : ℝ) (2 * p.1) = 0 := max_eq_left (by linarith [mem_regionII_iff.mp hp])
  simp only [ultradiscreteHopfStep, regionIIAffine, hmax]
  ext <;> ring

/-- Matrix-vector form of `regionIAffine B` under `planeToFin2`. -/
theorem planeToFin2_regionIAffine (B : ℝ) (p : ℝ × ℝ) :
    planeToFin2 (regionIAffine B p) = regionIMatrix.mulVec (planeToFin2 p) + ![0, B] := by
  ext i
  fin_cases i <;>
    simp [regionIAffine, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Matrix-vector form of `regionIIAffine B` under `planeToFin2`. -/
theorem planeToFin2_regionIIAffine (B : ℝ) (p : ℝ × ℝ) :
    planeToFin2 (regionIIAffine B p) = regionIIMatrix.mulVec (planeToFin2 p) + ![0, B] := by
  ext i
  fin_cases i <;>
    · simp [regionIIAffine, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every state mapped by `regionIIAffine B` lands on `lineB B`. -/
theorem regionIIAffine_mem_lineB (B : ℝ) (p : ℝ × ℝ) :
    regionIIAffine B p ∈ lineB B := by rfl

/-- Every state in `regionII` mapped by `ultradiscreteHopfStep B` lands on `lineB B`. -/
theorem ultradiscreteHopfStep_mem_lineB_of_mem_regionII {B : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ regionII) :
    ultradiscreteHopfStep B p ∈ lineB B := by
  rw [ultradiscreteHopfStep_eq_regionIIAffine hp]
  exact regionIIAffine_mem_lineB B p

end PiecewiseAffineAndMatrix

/-! ### 5. Spectral, Spiral-Source, and Nilpotent Invariants -/

section SpectralAndSpiralInvariants

/-- The trace of `regionIMatrix` equals `2`. -/
theorem regionIMatrix_trace : regionIMatrix.trace = 2 := by
  rw [Matrix.trace_fin_two]
  norm_num

/-- The determinant of `regionIMatrix` equals `2`. -/
theorem regionIMatrix_det : regionIMatrix.det = 2 := by
  rw [Matrix.det_fin_two]
  norm_num

/-- `1 + i` is a characteristic root of `regionIMatrix`. -/
theorem isPlanarCharRoot_regionIMatrix_pos :
    ODE.IsPlanarCharRoot 2 1 (-2) 0 (1 + Complex.I) := by
  rw [ODE.isPlanarCharRoot_iff]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `1 - i` is a characteristic root of `regionIMatrix`. -/
theorem isPlanarCharRoot_regionIMatrix_neg :
    ODE.IsPlanarCharRoot 2 1 (-2) 0 (1 - Complex.I) := by
  rw [ODE.isPlanarCharRoot_iff]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Complete classification of complex characteristic roots of `regionIMatrix`: the roots of
`(regionIMatrix.map Complex.ofReal).charpoly` are precisely `1 + i` and `1 - i`. -/
theorem regionIMatrix_charpoly_eval_iff (μ : ℂ) :
    (regionIMatrix.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = 1 + Complex.I ∨ μ = 1 - Complex.I := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  simp only [regionIMatrix_zero_zero, regionIMatrix_zero_one, regionIMatrix_one_zero,
    regionIMatrix_one_one]
  have hfac :
      μ ^ 2 - ((2 + 0 : ℝ) : ℂ) * μ + ((2 * 0 - 1 * (-2) : ℝ) : ℂ) =
        (μ - (1 + Complex.I)) * (μ - (1 - Complex.I)) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Exact modulus `‖1 + i‖ = √2` of the upper characteristic root of `regionIMatrix`. -/
theorem norm_regionIMatrix_root_pos : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
    Complex.add_im, Complex.one_im, Complex.I_im, zero_add]
  norm_num

/-- Exact modulus `‖1 - i‖ = √2` of the lower characteristic root of `regionIMatrix`. -/
theorem norm_regionIMatrix_root_neg : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero,
    Complex.sub_im, Complex.one_im, Complex.I_im, zero_sub]
  norm_num

/-- The complex characteristic roots `1 ± i` of `regionIMatrix` have modulus strictly greater
than `1` (namely `√2 > 1`), confirming spiral-source expansion. -/
theorem one_lt_norm_regionIMatrix_root :
    1 < ‖(1 : ℂ) + Complex.I‖ := by
  rw [Complex.norm_def]
  refine Real.lt_sqrt_of_sq_lt ?_
  simp [Complex.normSq_apply]

/-- Quadratic Lyapunov norm expansion `(x' - B)^2 + (x' + y')^2 = 2 * ((x - B)^2 + (x + y)^2)`
under one step of `regionIAffine B`. -/
theorem regionIAffine_spiral_norm_sq (B : ℝ) (p : ℝ × ℝ) :
    ((regionIAffine B p).1 - B) ^ 2 + ((regionIAffine B p).1 + (regionIAffine B p).2) ^ 2 =
      2 * ((p.1 - B) ^ 2 + (p.1 + p.2) ^ 2) := by
  simp only [regionIAffine]
  ring

/-- Multi-step quadratic Lyapunov norm scaling along `n` iterates of `regionIAffine B`. -/
theorem regionIAffine_iterate_spiral_norm_sq (B : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    (((regionIAffine B)^[n] p).1 - B) ^ 2 +
        (((regionIAffine B)^[n] p).1 + ((regionIAffine B)^[n] p).2) ^ 2 =
      2 ^ n * ((p.1 - B) ^ 2 + (p.1 + p.2) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', regionIAffine_spiral_norm_sq, ih]
    ring

/-- Every non-equilibrium state `p ≠ fixedPtI B` rotates strictly clockwise around `fixedPtI B`
under `regionIAffine B`, with negative signed planar cross product
`-( (p.1 - B)^2 + (p.1 + p.2)^2 ) < 0`. -/
theorem regionIAffine_clockwise (B : ℝ) {p : ℝ × ℝ} (hp : p ≠ fixedPtI B) :
    (p.1 - B) * ((regionIAffine B p).2 + B) - (p.2 + B) * ((regionIAffine B p).1 - B) =
        -((p.1 - B) ^ 2 + (p.1 + p.2) ^ 2) ∧
      (p.1 - B) * ((regionIAffine B p).2 + B) - (p.2 + B) * ((regionIAffine B p).1 - B) < 0 := by
  have hid :
      (p.1 - B) * ((regionIAffine B p).2 + B) - (p.2 + B) * ((regionIAffine B p).1 - B) =
        -((p.1 - B) ^ 2 + (p.1 + p.2) ^ 2) := by
    simp only [regionIAffine]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hpos : 0 < (p.1 - B) ^ 2 + (p.1 + p.2) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : p.1 - B = 0 := by nlinarith [sq_nonneg (p.1 - B), sq_nonneg (p.1 + p.2)]
    have h2 : p.1 + p.2 = 0 := by nlinarith [sq_nonneg (p.1 - B), sq_nonneg (p.1 + p.2)]
    apply hp
    ext <;> simp only [fixedPtI] <;> linarith
  linarith

/-- The spiral-source fixed point `fixedPtI B` is not discrete-time Lyapunov stable under
`regionIAffine B`. -/
theorem not_isDiscreteLyapunovStable_regionIAffine (B : ℝ) :
    ¬ Dynamics.IsDiscreteLyapunovStable (regionIAffine B) (fixedPtI B) := by
  rw [Dynamics.isDiscreteLyapunovStable_iff]
  intro h
  let U : Set (ℝ × ℝ) := {q | (q.1 - B) ^ 2 + (q.1 + q.2) ^ 2 < 1}
  have hU_open : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hU_mem : U ∈ nhds (fixedPtI B) :=
    hU_open.mem_nhds (by simp [U, fixedPtI])
  obtain ⟨V, hV, hUV⟩ := h U hU_mem
  have hcont : ContinuousAt (fun t : ℝ ↦ (B + t, -B)) 0 := by fun_prop
  have hpre : (fun t : ℝ ↦ (B + t, -B)) ⁻¹' V ∈ nhds (0 : ℝ) :=
    hcont.preimage_mem_nhds (by simpa [fixedPtI] using hV)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hp₀_mem : (B + t, -B) ∈ V :=
    hball (by simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos, t]; linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / t ^ 2)
  have hlt1 : (((regionIAffine B)^[N] (B + t, -B)).1 - B) ^ 2 +
      (((regionIAffine B)^[N] (B + t, -B)).1 + ((regionIAffine B)^[N] (B + t, -B)).2) ^ 2 < 1 :=
    hUV (B + t, -B) hp₀_mem N
  rw [regionIAffine_iterate_spiral_norm_sq] at hlt1
  have hquad_eq : ((B + t) - B) ^ 2 + ((B + t) + (-B)) ^ 2 = 2 * t ^ 2 := by ring
  rw [hquad_eq] at hlt1
  have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have h1_lt : 1 < (N : ℝ) * t ^ 2 := (div_lt_iff₀ ht_sq_pos).mp hN
  have hpow_ge : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  nlinarith

/-- Four steps of `regionIMatrix` scale vectors by `-4`: `regionIMatrix ^ 4 = (-4) • 1`. -/
theorem regionIMatrix_pow_four :
    regionIMatrix ^ 4 = (-4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num

/-- Four steps of `regionIAffine B` expand displacements from `fixedPtI B` by `-4`. -/
theorem regionIAffine_iterate_four (B : ℝ) (p : ℝ × ℝ) :
    (regionIAffine B)^[4] p - fixedPtI B = (-4 : ℝ) • (p - fixedPtI B) := by
  ext <;>
    · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, regionIAffine,
        fixedPtI, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

/-- Explicit eight-step clockwise spiral-source trajectory of `regionIAffine 0` from `(1, 0)`,
recording the intermediate states `(2, -2)`, `(2, -4)`, `(0, -4)`, `(-4, 0)`, `(-8, 8)`,
`(-8, 16)`, `(0, 16)`, and `(16, 0)`. -/
theorem regionIAffine_spiral_steps :
    (regionIAffine 0)^[1] (1, 0) = (2, -2) ∧
    (regionIAffine 0)^[2] (1, 0) = (2, -4) ∧
    (regionIAffine 0)^[3] (1, 0) = (0, -4) ∧
    (regionIAffine 0)^[4] (1, 0) = (-4, 0) ∧
    (regionIAffine 0)^[5] (1, 0) = (-8, 8) ∧
    (regionIAffine 0)^[6] (1, 0) = (-8, 16) ∧
    (regionIAffine 0)^[7] (1, 0) = (0, 16) ∧
    (regionIAffine 0)^[8] (1, 0) = (16, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, regionIAffine]
      norm_num

/-- Eight-step clockwise spiral-source witness `(regionIAffine 0)^[8] (1, 0) = (16, 0)`. -/
theorem regionIAffine_spiral_witness :
    (regionIAffine 0)^[8] (1, 0) = (16, 0) :=
  regionIAffine_spiral_steps.2.2.2.2.2.2.2

/-- The trace of `regionIIMatrix` equals `0`. -/
theorem regionIIMatrix_trace : regionIIMatrix.trace = 0 := by
  rw [Matrix.trace_fin_two]
  norm_num

/-- The determinant of `regionIIMatrix` equals `0`. -/
theorem regionIIMatrix_det : regionIIMatrix.det = 0 := by
  rw [Matrix.det_fin_two]
  norm_num

/-- Complete classification of complex characteristic roots of `regionIIMatrix`: `0` is the sole
eigenvalue (with algebraic multiplicity `2`). -/
theorem regionIIMatrix_charpoly_eval_iff (μ : ℂ) :
    (regionIIMatrix.map Complex.ofReal).charpoly.eval μ = 0 ↔ μ = 0 := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff]
  simp only [regionIIMatrix_zero_zero, regionIIMatrix_zero_one, regionIIMatrix_one_zero,
    regionIIMatrix_one_one, add_zero, Complex.ofReal_zero, zero_mul, sub_zero, mul_zero,
    sq_eq_zero_iff]

/-- `regionIIMatrix` is nilpotent of index `2`: `regionIIMatrix ^ 2 = 0`. -/
theorem regionIIMatrix_sq : regionIIMatrix ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two steps of `regionIIAffine B` collapse every planar state `p` onto `fixedPtII B`. -/
theorem regionIIAffine_iterate_two (B : ℝ) (p : ℝ × ℝ) :
    (regionIIAffine B)^[2] p = fixedPtII B := by rfl

/-- The fixed point `fixedPtII B = (B, B)` is discrete-time globally asymptotically stable on
`Set.univ` under `regionIIAffine B`, since every trajectory reaches `fixedPtII B` in at most two
steps. -/
theorem isDiscreteGloballyAsymptoticallyStable_regionIIAffine (B : ℝ) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (regionIIAffine B) Set.univ (fixedPtII B) := by
  rw [Dynamics.isDiscreteGloballyAsymptoticallyStableIn_iff]
  refine ⟨?_, ?_⟩
  · intro U hU
    have hcont1 : ContinuousAt (fun p : ℝ × ℝ ↦ (p.2, B)) (fixedPtII B) := by fun_prop
    have hpre1 : (fun p : ℝ × ℝ ↦ (p.2, B)) ⁻¹' U ∈ nhds (fixedPtII B) :=
      hcont1.preimage_mem_nhds (by simpa [fixedPtII] using hU)
    refine ⟨U ∩ (fun p : ℝ × ℝ ↦ (p.2, B)) ⁻¹' U, Filter.inter_mem hU hpre1, ?_⟩
    intro p _ hpV n
    rcases n with _ | _ | n
    · exact hpV.1
    · exact hpV.2
    · have hge2 : (regionIIAffine B)^[n + 2] p = fixedPtII B := by
        rw [show n + 2 = n + 2 from rfl, Function.iterate_add_apply, regionIIAffine_iterate_two]
        induction n with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hge2]
      exact mem_of_mem_nhds hU
  · intro p _
    refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    rw [add_comm, Function.iterate_add_apply, regionIIAffine_iterate_two]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- `fixedPtII B` is a fixed point of `regionIIAffine B`. -/
theorem isFixedPt_regionIIAffine (B : ℝ) :
    Function.IsFixedPt (regionIIAffine B) (fixedPtII B) := by rfl

/-- `fixedPtI B` is a fixed point of `regionIAffine B`. -/
theorem isFixedPt_regionIAffine (B : ℝ) :
    Function.IsFixedPt (regionIAffine B) (fixedPtI B) := by
  ext <;>
    · simp only [regionIAffine, fixedPtI]
      ring

end SpectralAndSpiralInvariants

/-! ### 6. Complete Fixed-Point Classification -/

section FixedPointClassification

/-- When `B ≤ 0`, `fixedPtI B = (B, -B)` lies in `regionII`. -/
theorem fixedPtI_mem_regionII_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    fixedPtI B ∈ regionII :=
  hB

/-- When `B ≤ 0`, `fixedPtII B = (B, B)` lies in `regionII`. -/
theorem fixedPtII_mem_regionII_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    fixedPtII B ∈ regionII :=
  hB

/-- When `B ≤ 0`, `fixedPtII B` is a fixed point of `ultradiscreteHopfStep B`. -/
theorem isFixedPt_fixedPtII_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    Function.IsFixedPt (ultradiscreteHopfStep B) (fixedPtII B) := by
  rw [Function.IsFixedPt,
    ultradiscreteHopfStep_eq_regionIIAffine (fixedPtII_mem_regionII_of_nonpos hB)]
  exact isFixedPt_regionIIAffine B

/-- When `B ≤ 0`, `fixedPtI B` is a fixed point of `ultradiscreteHopfStep B` if and only if
`B = 0` (where `fixedPtI 0 = fixedPtII 0 = (0, 0)`). -/
theorem isFixedPt_fixedPtI_iff_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    Function.IsFixedPt (ultradiscreteHopfStep B) (fixedPtI B) ↔ B = 0 := by
  rw [Function.IsFixedPt,
    ultradiscreteHopfStep_eq_regionIIAffine (fixedPtI_mem_regionII_of_nonpos hB)]
  simp only [regionIIAffine, fixedPtI, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, _⟩
    linarith
  · intro h0
    subst h0
    norm_num

/-- When `B < 0`, `fixedPtI B` is not a fixed point of `ultradiscreteHopfStep B`. -/
theorem not_isFixedPt_fixedPtI_of_neg {B : ℝ} (hB : B < 0) :
    ¬ Function.IsFixedPt (ultradiscreteHopfStep B) (fixedPtI B) :=
  fun h ↦ hB.ne ((isFixedPt_fixedPtI_iff_of_nonpos hB.le).mp h)

/-- Complete fixed-point classification for `B ≤ 0`: `fixedPtII B = (B, B)` is the unique fixed
point of `ultradiscreteHopfStep B`. -/
theorem isFixedPt_iff_of_nonpos {B : ℝ} (hB : B ≤ 0) {p : ℝ × ℝ} :
    Function.IsFixedPt (ultradiscreteHopfStep B) p ↔ p = fixedPtII B := by
  constructor
  · intro hp
    rcases lt_or_ge 0 p.1 with hpI | hpII
    · have hp' : regionIAffine B p = p :=
        (ultradiscreteHopfStep_eq_regionIAffine hpI).symm.trans hp
      rcases Prod.ext_iff.mp hp' with ⟨h1, h2⟩
      dsimp only [regionIAffine] at h1 h2
      exfalso
      linarith
    · have hp' : regionIIAffine B p = p :=
        (ultradiscreteHopfStep_eq_regionIIAffine hpII).symm.trans hp
      rcases Prod.ext_iff.mp hp' with ⟨h1, h2⟩
      dsimp only [regionIIAffine] at h1 h2
      ext <;> simp only [fixedPtII] <;> linarith
  · rintro rfl
    exact isFixedPt_fixedPtII_of_nonpos hB

/-- When `0 < B`, `fixedPtI B = (B, -B)` lies in `regionI`. -/
theorem fixedPtI_mem_regionI_of_pos {B : ℝ} (hB : 0 < B) :
    fixedPtI B ∈ regionI :=
  hB

/-- When `0 < B`, `fixedPtI B` is a fixed point of `ultradiscreteHopfStep B`. -/
theorem isFixedPt_fixedPtI_of_pos {B : ℝ} (hB : 0 < B) :
    Function.IsFixedPt (ultradiscreteHopfStep B) (fixedPtI B) := by
  rw [Function.IsFixedPt,
    ultradiscreteHopfStep_eq_regionIAffine (fixedPtI_mem_regionI_of_pos hB)]
  exact isFixedPt_regionIAffine B

/-- When `0 < B`, `fixedPtII B` is not a fixed point of `ultradiscreteHopfStep B`. -/
theorem not_isFixedPt_fixedPtII_of_pos {B : ℝ} (hB : 0 < B) :
    ¬ Function.IsFixedPt (ultradiscreteHopfStep B) (fixedPtII B) := by
  have hmem : fixedPtII B ∈ regionI := hB
  rw [Function.IsFixedPt, ultradiscreteHopfStep_eq_regionIAffine hmem]
  simp only [regionIAffine, fixedPtII, Prod.mk.injEq]
  rintro ⟨h1, _⟩
  linarith

/-- Complete fixed-point classification for `0 < B`: `fixedPtI B = (B, -B)` is the unique fixed
point of `ultradiscreteHopfStep B`. -/
theorem isFixedPt_iff_of_pos {B : ℝ} (hB : 0 < B) {p : ℝ × ℝ} :
    Function.IsFixedPt (ultradiscreteHopfStep B) p ↔ p = fixedPtI B := by
  constructor
  · intro hp
    rcases lt_or_ge 0 p.1 with hpI | hpII
    · have hp' : regionIAffine B p = p :=
        (ultradiscreteHopfStep_eq_regionIAffine hpI).symm.trans hp
      rcases Prod.ext_iff.mp hp' with ⟨h1, h2⟩
      dsimp only [regionIAffine] at h1 h2
      ext <;> simp only [fixedPtI] <;> linarith
    · have hp' : regionIIAffine B p = p :=
        (ultradiscreteHopfStep_eq_regionIIAffine hpII).symm.trans hp
      rcases Prod.ext_iff.mp hp' with ⟨h1, h2⟩
      dsimp only [regionIIAffine] at h1 h2
      exfalso
      linarith
  · rintro rfl
    exact isFixedPt_fixedPtI_of_pos hB

end FixedPointClassification

end Papers.arxiv_2103_16777

end
