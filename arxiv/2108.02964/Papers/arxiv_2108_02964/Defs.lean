module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Domenici, Cinzia Bernardeschi, "A
   Logic Theory Pattern for Linearized Control Systems", arXiv:2108.02964 (v1),
   https://arxiv.org/abs/2108.02964, DOI: https://doi.org/10.4204/EPTCS.338.7. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# General Definitions for Linearized Control Systems (`arXiv:2108.02964v1`)

Foundational state-space carriers, coordinate-slice and textbook partial-derivative operators on
`EuclideanSpace ℝ (Fin n)`, gradient and Jacobian continuous linear maps, planar characteristic
polynomial, discriminant, and eigenvalues, and 1-based row-major index mappings from Domenici and
Bernardeschi, *A Logic Theory Pattern for Linearized Control Systems* (`arXiv:2108.02964v1`,
EPTCS 338, 2021, pp. 46–52).

## Main declarations

* **Euclidean state vectors, coordinate slices, partial derivatives, and Jacobians**: `vect2`,
  `coordUpdate`, `coordSlice`, `partialDeriv`, `IsCoordRestriction`, `IsFirstCoordRestriction`,
  `IsSecondCoordRestriction`, `jacobianMatrix`, `IsEquilibriumPoint`.
* **Gradient and matrix continuous linear maps**: `gradCLM`, `planarGradCLM`, `matrixCLM`,
  `planarMatrixCLM`.
* **Planar characteristic polynomial, discriminant, eigenvalues, and indexing**: `charPolyEval`,
  `charDiscr`, `eigenval1`, `eigenval2`, `pvsRowMajorIdx`, `rowMajorIdx`.
* **Rigid pendulum carrier**: `RigidPendulum`, `RigidPendulum.rotInertia`,
  `RigidPendulum.dampingRatio`, `RigidPendulum.naturalFreqSq`.

## Source correspondence

- `f-ide2021pp.tex`:
  - Section 2 (``, lines 114–116): `vect2` real 2-vector constructor and coordinate
    projections.
  - Section 3 (``, lines 137–149): `RigidPendulum`, `RigidPendulum.rotInertia`.
  - Section 4 (``, lines 180–188) and Section 5 (``, lines 424–466): general
    `n`-dimensional coordinate slices, partial derivatives, Jacobian matrix, and equilibria.
  - Section 4.1 (``, lines 213–218): textbook partial derivative via single-variable
    coordinate restriction.
  - Section 4.2 (``, lines 303–315): `IsCoordRestriction`, `IsFirstCoordRestriction`
    (`xrestricts?`), `IsSecondCoordRestriction` (`yrestricts?`).
  - Section 4.3 (``, lines 358–388): `pvsRowMajorIdx`, `rowMajorIdx`, `charPolyEval`,
    `charDiscr`, `eigenval1`, `eigenval2`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) for the 1-based row-major index formula
`idx = 3*(i - 1) + j` in `JP1` (Section 4.3, lines 358–362), modeled by `pvsRowMajorIdx` alongside
the standard `2 × 2` row-major index `rowMajorIdx i j = 2 * (i - 1) + j`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_02964

open Filter Matrix Metric Polynomial Set Topology

/-! ### 1. Euclidean State Vectors, Coordinate Slices, Partial Derivatives, and Jacobians -/

/-- Constructor for a planar vector `(x, y)` in the canonical normed state space
`EuclideanSpace ℝ (Fin 2)` (corresponding to `vect2(x, y)` on `Vect2` in Section 2, ``,
lines 114–116). -/
def vect2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

theorem vect2_def (x y : ℝ) : vect2 x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp, grind =]
theorem vect2_apply_zero (x y : ℝ) : vect2 x y 0 = x := by rfl

@[simp, grind =]
theorem vect2_apply_one (x y : ℝ) : vect2 x y 1 = y := by rfl

@[simp, grind =]
theorem vect2_zero_zero : vect2 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

theorem vect2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    vect2 x₁ y₁ = vect2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
           by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem vect2_eta (p : EuclideanSpace ℝ (Fin 2)) : vect2 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

theorem continuous_vect2_left (y : ℝ) : Continuous (fun x : ℝ ↦ vect2 x y) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_id
      · exact continuous_const

theorem continuous_vect2_right (x : ℝ) : Continuous (fun y : ℝ ↦ vect2 x y) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact continuous_id

/-- Point obtained from `p : EuclideanSpace ℝ (Fin n)` by replacing its `i`-th coordinate with `t`
while keeping all other coordinates fixed (Section 4.1, ``, lines 213–218). -/
def coordUpdate {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Function.update p.ofLp i t)

theorem coordUpdate_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    coordUpdate p i t = WithLp.toLp 2 (Function.update p.ofLp i t) := by rfl

@[simp, grind =]
theorem coordUpdate_apply_self {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    coordUpdate p i t i = t := by
  change Function.update p.ofLp i t i = t
  exact Function.update_self i t p.ofLp

@[simp, grind =]
theorem coordUpdate_apply_ne {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i j : Fin n) (t : ℝ)
    (h : j ≠ i) : coordUpdate p i t j = p j := by
  change Function.update p.ofLp i t j = p j
  exact Function.update_of_ne h t p.ofLp

@[simp, grind =]
theorem coordUpdate_self {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordUpdate p i (p i) = p := by
  ext j
  by_cases h : j = i
  · subst h
    exact coordUpdate_apply_self p j (p j)
  · exact coordUpdate_apply_ne p i j (p i) h

@[simp, grind =]
theorem coordUpdate_coordUpdate_same {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (s t : ℝ) : coordUpdate (coordUpdate p i s) i t = coordUpdate p i t := by
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem coordUpdate_zero_fin2 (p : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    coordUpdate p 0 x = vect2 x (p 1) := by
  ext i
  fin_cases i <;> simp

theorem coordUpdate_one_fin2 (p : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    coordUpdate p 1 y = vect2 (p 0) y := by
  ext i
  fin_cases i <;> simp

/-- Single-variable restriction `φ : ℝ → ℝ` of `f : EuclideanSpace ℝ (Fin n) → ℝ` along the `i`-th
coordinate axis through `p` (Section 4.1, ``, lines 213–218, and Section 5,
``, lines 435–436). -/
def coordSlice {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : ℝ → ℝ :=
  fun t ↦ f (coordUpdate p i t)

theorem coordSlice_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : coordSlice f p i = fun t ↦ f (coordUpdate p i t) := by rfl

@[simp, grind =]
theorem coordSlice_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    coordSlice f p i t = f (coordUpdate p i t) := by rfl

theorem coordSlice_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordSlice f p i (p i) = f p := by
  simp [coordSlice]

theorem coordSlice_zero_fin2 (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    coordSlice f p 0 x = f (vect2 x (p 1)) := by
  rw [coordSlice_apply, coordUpdate_zero_fin2]

theorem coordSlice_one_fin2 (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    coordSlice f p 1 y = f (vect2 (p 0) y) := by
  rw [coordSlice_apply, coordUpdate_one_fin2]

/-- Textbook partial derivative `∂f / ∂xᵢ (p)` of `f : EuclideanSpace ℝ (Fin n) → ℝ` with respect to
coordinate `i` at `p`, defined as the ordinary 1D derivative `deriv (coordSlice f p i) (p i)` of the
single-variable restriction of `f` along coordinate `i` through `p` (Section 4.1, ``,
lines 213–218). -/
def partialDeriv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (coordSlice f p i) (p i)

theorem partialDeriv_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (p : EuclideanSpace ℝ (Fin n)) :
    partialDeriv f i p = deriv (coordSlice f p i) (p i) := by rfl

@[simp, grind =]
theorem partialDeriv_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (p : EuclideanSpace ℝ (Fin n)) :
    partialDeriv f i p = deriv (coordSlice f p i) (p i) := by rfl

/-- General `n`-dimensional coordinate-restriction predicate: `φ : ℝ → ℝ` is the restriction of
`f : EuclideanSpace ℝ (Fin n) → ℝ` along coordinate `i` through base point `p` (Section 4.2,
``, lines 303–315, and Section 5, ``, lines 445–451). -/
def IsCoordRestriction {n : ℕ} (φ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℝ, φ t = f (coordUpdate p i t)

theorem isCoordRestriction_def {n : ℕ} (φ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    IsCoordRestriction φ f i p = (∀ t : ℝ, φ t = f (coordUpdate p i t)) := by rfl

@[grind =]
theorem isCoordRestriction_iff {n : ℕ} {φ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {i : Fin n} {p : EuclideanSpace ℝ (Fin n)} :
    IsCoordRestriction φ f i p ↔ ∀ t : ℝ, φ t = f (coordUpdate p i t) := by exact Iff.rfl

@[simp]
theorem isCoordRestriction_coordSlice {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    IsCoordRestriction (coordSlice f p i) f i p := by
  intro _
  rfl

/-- Planar first-coordinate restriction predicate `xrestricts?(phi, f, p)` from Section 4.2
(``, line 313): `∀ x : ℝ, φ x = f (vect2 x (p 1))`. -/
def IsFirstCoordRestriction (φ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x : ℝ, φ x = f (vect2 x (p 1))

theorem isFirstCoordRestriction_def (φ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsFirstCoordRestriction φ f p = (∀ x : ℝ, φ x = f (vect2 x (p 1))) := by rfl

@[grind =]
theorem isFirstCoordRestriction_iff {φ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsFirstCoordRestriction φ f p ↔ ∀ x : ℝ, φ x = f (vect2 x (p 1)) := by exact Iff.rfl

theorem isFirstCoordRestriction_iff_isCoordRestriction {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    IsFirstCoordRestriction φ f p ↔ IsCoordRestriction φ f 0 p := by
  simp [IsFirstCoordRestriction, IsCoordRestriction, coordUpdate_zero_fin2]

/-- Planar second-coordinate restriction predicate `yrestricts?(phi, f, p)` from Section 4.2
(``, line 314): `∀ y : ℝ, φ y = f (vect2 (p 0) y)`. -/
def IsSecondCoordRestriction (φ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ y : ℝ, φ y = f (vect2 (p 0) y)

theorem isSecondCoordRestriction_def (φ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsSecondCoordRestriction φ f p = (∀ y : ℝ, φ y = f (vect2 (p 0) y)) := by rfl

@[grind =]
theorem isSecondCoordRestriction_iff {φ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    IsSecondCoordRestriction φ f p ↔ ∀ y : ℝ, φ y = f (vect2 (p 0) y) := by exact Iff.rfl

theorem isSecondCoordRestriction_iff_isCoordRestriction {φ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    IsSecondCoordRestriction φ f p ↔ IsCoordRestriction φ f 1 p := by
  simp [IsSecondCoordRestriction, IsCoordRestriction, coordUpdate_one_fin2]

/-- Jacobian matrix `J_{i, j}(p) = ∂Fᵢ / ∂xⱼ (p)` of an `n`-dimensional autonomous vector field
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at `p` (Section 4, ``,
lines 180–188, and Section 5, ``, lines 456–457). -/
def jacobianMatrix {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ partialDeriv (fun q ↦ F q i) j p

theorem jacobianMatrix_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix F p = Matrix.of (fun i j ↦ partialDeriv (fun q ↦ F q i) j p) := by rfl

@[simp, grind =]
theorem jacobianMatrix_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobianMatrix F p i j = partialDeriv (fun q ↦ F q i) j p := by rfl

/-- An equilibrium point `p₀` of an autonomous vector field
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is a point where all generating functions
vanish (`F p₀ = 0`, Section 3, ``, lines 163–164, and Section 5, ``,
line 434). -/
def IsEquilibriumPoint {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  F p₀ = 0

theorem isEquilibriumPoint_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p₀ : EuclideanSpace ℝ (Fin n)) :
    IsEquilibriumPoint F p₀ = (F p₀ = 0) := by rfl

@[grind =]
theorem isEquilibriumPoint_iff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p₀ : EuclideanSpace ℝ (Fin n)} :
    IsEquilibriumPoint F p₀ ↔ F p₀ = 0 := by exact Iff.rfl

theorem isEquilibriumPoint_fin2_iff {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₀ : EuclideanSpace ℝ (Fin 2)} :
    IsEquilibriumPoint F p₀ ↔ F p₀ 0 = 0 ∧ F p₀ 1 = 0 := by
  rw [IsEquilibriumPoint]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
           by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-! ### 2. Gradient and Matrix Continuous Linear Maps on `EuclideanSpace ℝ (Fin n)` -/

/-- General `n`-dimensional gradient continuous linear functional
`v ↦ ∑ i, g i * v i` on `EuclideanSpace ℝ (Fin n)`. -/
def gradCLM {n : ℕ} (g : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ i : Fin n, g i • EuclideanSpace.proj i

theorem gradCLM_def {n : ℕ} (g : Fin n → ℝ) :
    gradCLM g = ∑ i : Fin n, g i • EuclideanSpace.proj i := by rfl

@[simp, grind =]
theorem gradCLM_apply {n : ℕ} (g : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    gradCLM g v = ∑ i : Fin n, g i * v i := by
  simp [gradCLM]

/-- Planar gradient continuous linear functional `(x, y) ↦ a * x + b * y` on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarGradCLM (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  gradCLM ![a, b]

theorem planarGradCLM_def (a b : ℝ) :
    planarGradCLM a b = gradCLM ![a, b] := by rfl

@[simp, grind =]
theorem planarGradCLM_apply (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarGradCLM a b v = a * v 0 + b * v 1 := by
  simp [planarGradCLM, Fin.sum_univ_two]

@[grind =]
theorem planarGradCLM_vect2 (a b x y : ℝ) :
    planarGradCLM a b (vect2 x y) = a * x + b * y := by
  simp [planarGradCLM_apply]

/-- General `n`-dimensional continuous linear map on `EuclideanSpace ℝ (Fin n)` induced by an
`n × n` real matrix `J : Matrix (Fin n) (Fin n) ℝ`. -/
def matrixCLM {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (J.mulVecLin.toContinuousLinearMap.comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)

theorem matrixCLM_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    matrixCLM J =
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
        (J.mulVecLin.toContinuousLinearMap.comp
          (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap) := by rfl

@[simp, grind =]
theorem matrixCLM_apply {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    matrixCLM J v i = ∑ j : Fin n, J i j * v j := by
  simp [matrixCLM, Matrix.mulVec, dotProduct]

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 2)` induced by a `2 × 2` real matrix
`J : Matrix (Fin 2) (Fin 2) ℝ`. -/
def planarMatrixCLM (J : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  matrixCLM J

theorem planarMatrixCLM_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    planarMatrixCLM J = matrixCLM J := by rfl

@[simp, grind =]
theorem planarMatrixCLM_apply_zero (J : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : planarMatrixCLM J v 0 = J 0 0 * v 0 + J 0 1 * v 1 := by
  simp [planarMatrixCLM, Fin.sum_univ_two]

@[simp, grind =]
theorem planarMatrixCLM_apply_one (J : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : planarMatrixCLM J v 1 = J 1 0 * v 0 + J 1 1 * v 1 := by
  simp [planarMatrixCLM, Fin.sum_univ_two]

@[simp, grind =]
theorem planarMatrixCLM_vect2 (J : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    planarMatrixCLM J (vect2 x y) = vect2 (J 0 0 * x + J 0 1 * y) (J 1 0 * x + J 1 1 * y) := by
  ext i
  fin_cases i <;> simp

/-! ### 3. Planar Characteristic Polynomial, Discriminant, Eigenvalues, and Row-Major Indexing -/

/-- Planar characteristic polynomial evaluation `lam * lam - J.trace * lam + J.det` over `ℂ`
(corresponding to `charpolJP1(lam): complex = csq(lam) - trJP1*lam + detJP1` in Section 4.3,
``, lines 373–374). -/
def charPolyEval (J : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) : ℂ :=
  lam * lam - (J.trace : ℂ) * lam + (J.det : ℂ)

theorem charPolyEval_def (J : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) :
    charPolyEval J lam = lam * lam - (J.trace : ℂ) * lam + (J.det : ℂ) := by rfl

@[simp, grind =]
theorem charPolyEval_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℂ) :
    charPolyEval J lam = lam * lam - (J.trace : ℂ) * lam + (J.det : ℂ) := by rfl

/-- Discriminant `J.trace ^ 2 - 4 * J.det` of the planar characteristic quadratic
`λ² - (tr J) λ + det J` (corresponding to `discr(1, -trJP1, detJP1)` in Section 4.3, ``,
line 377). -/
def charDiscr (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  J.trace ^ 2 - 4 * J.det

theorem charDiscr_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    charDiscr J = J.trace ^ 2 - 4 * J.det := by rfl

@[simp, grind =]
theorem charDiscr_apply (J : Matrix (Fin 2) (Fin 2) ℝ) :
    charDiscr J = J.trace ^ 2 - 4 * J.det := by rfl

/-- First eigenvalue `lam1` of a `2 × 2` real matrix `J` (Section 4.3, ``,
lines 380–383):
`IF (discr >= 0) THEN (tr - √discr)/2 ELSE tr/2 - i*√(-discr)/2 ENDIF`. -/
def eigenval1 (J : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  if 0 ≤ charDiscr J then
    (((J.trace - Real.sqrt (charDiscr J)) / 2 : ℝ) : ℂ)
  else
    (J.trace : ℂ) / 2 - Complex.I * (Real.sqrt (-charDiscr J) : ℂ) / 2

theorem eigenval1_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    eigenval1 J =
      if 0 ≤ charDiscr J then
        (((J.trace - Real.sqrt (charDiscr J)) / 2 : ℝ) : ℂ)
      else
        (J.trace : ℂ) / 2 - Complex.I * (Real.sqrt (-charDiscr J) : ℂ) / 2 := by rfl

theorem eigenval1_of_nonneg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : 0 ≤ charDiscr J) :
    eigenval1 J = (((J.trace - Real.sqrt (charDiscr J)) / 2 : ℝ) : ℂ) := by
  simp only [eigenval1, h, ↓reduceIte]

theorem eigenval1_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J < 0) :
    eigenval1 J = (J.trace : ℂ) / 2 - Complex.I * (Real.sqrt (-charDiscr J) : ℂ) / 2 := by
  simp only [eigenval1, not_le.mpr h, ↓reduceIte]

/-- Second eigenvalue `lam2` of a `2 × 2` real matrix `J` (Section 4.3, ``,
lines 384–387):
`IF (discr >= 0) THEN (tr + √discr)/2 ELSE tr/2 + i*√(-discr)/2 ENDIF`. -/
def eigenval2 (J : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  if 0 ≤ charDiscr J then
    (((J.trace + Real.sqrt (charDiscr J)) / 2 : ℝ) : ℂ)
  else
    (J.trace : ℂ) / 2 + Complex.I * (Real.sqrt (-charDiscr J) : ℂ) / 2

theorem eigenval2_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    eigenval2 J =
      if 0 ≤ charDiscr J then
        (((J.trace + Real.sqrt (charDiscr J)) / 2 : ℝ) : ℂ)
      else
        (J.trace : ℂ) / 2 + Complex.I * (Real.sqrt (-charDiscr J) : ℂ) / 2 := by rfl

theorem eigenval2_of_nonneg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : 0 ≤ charDiscr J) :
    eigenval2 J = (((J.trace + Real.sqrt (charDiscr J)) / 2 : ℝ) : ℂ) := by
  simp only [eigenval2, h, ↓reduceIte]

theorem eigenval2_of_neg {J : Matrix (Fin 2) (Fin 2) ℝ} (h : charDiscr J < 0) :
    eigenval2 J = (J.trace : ℂ) / 2 + Complex.I * (Real.sqrt (-charDiscr J) : ℂ) / 2 := by
  simp only [eigenval2, not_le.mpr h, ↓reduceIte]

/-- The PVS index formula `idx = 3*(i - 1) + j` printed in the definition of `JP1` in Section 4.3
(``, line 359). -/
def pvsRowMajorIdx (i j : ℤ) : ℤ :=
  3 * (i - 1) + j

theorem pvsRowMajorIdx_def (i j : ℤ) : pvsRowMajorIdx i j = 3 * (i - 1) + j := by rfl

@[simp, grind =]
theorem pvsRowMajorIdx_apply (i j : ℤ) : pvsRowMajorIdx i j = 3 * (i - 1) + j := by rfl

/-- The standard 1-based `2 × 2` row-major linear index `2*(i - 1) + j` mapping
`(1, 1) ↦ 1`, `(1, 2) ↦ 2`, `(2, 1) ↦ 3`, `(2, 2) ↦ 4` (Section 4.3, ``,
lines 358–362). -/
def rowMajorIdx (i j : ℤ) : ℤ :=
  2 * (i - 1) + j

theorem rowMajorIdx_def (i j : ℤ) : rowMajorIdx i j = 2 * (i - 1) + j := by rfl

@[simp, grind =]
theorem rowMajorIdx_apply (i j : ℤ) : rowMajorIdx i j = 2 * (i - 1) + j := by rfl

/-! ### 4. Rigid Pendulum Carrier -/

/-- A rigid pendulum with a fixed pivot (Section 3, ``, lines 137–149, and Section 4.1,
``, lines 239–241): bob mass `M > 0`, rod length `R > 0`, pivot viscous friction
coefficient `b > 0`, and gravitational acceleration `g > 0`. -/
@[ext]
structure RigidPendulum where
  /-- Mass `M` of the pendulum bob (`posreal`). -/
  M : ℝ
  /-- Length `R` of the pendulum rod (`posreal`). -/
  R : ℝ
  /-- Coefficient `b` of viscous friction at the pivot (`posreal`). -/
  b : ℝ
  /-- Gravitational acceleration `g` (`posreal`). -/
  g : ℝ
  /-- Bob mass is strictly positive. -/
  hM : 0 < M
  /-- Rod length is strictly positive. -/
  hR : 0 < R
  /-- Viscous friction coefficient is strictly positive. -/
  hb : 0 < b
  /-- Gravitational acceleration is strictly positive. -/
  hg : 0 < g

/-- Rotational inertia `I = M * R ^ 2` of the pendulum (Section 3, ``, line 148, and
Section 4.1, ``, line 241). -/
def RigidPendulum.rotInertia (sys : RigidPendulum) : ℝ :=
  sys.M * sys.R ^ 2

theorem RigidPendulum.rotInertia_def (sys : RigidPendulum) :
    sys.rotInertia = sys.M * sys.R ^ 2 := by rfl

@[simp, grind =]
theorem RigidPendulum.rotInertia_apply (sys : RigidPendulum) :
    sys.rotInertia = sys.M * sys.R ^ 2 := by rfl

theorem RigidPendulum.rotInertia_pos (sys : RigidPendulum) : 0 < sys.rotInertia :=
  mul_pos sys.hM (sq_pos_of_pos sys.hR)

theorem RigidPendulum.rotInertia_ne_zero (sys : RigidPendulum) : sys.rotInertia ≠ 0 :=
  sys.rotInertia_pos.ne'

/-- Ratio `K = b / I` of viscous friction to rotational inertia (Section 4.4, ``,
lines 401–405). -/
def RigidPendulum.dampingRatio (sys : RigidPendulum) : ℝ :=
  sys.b / sys.rotInertia

theorem RigidPendulum.dampingRatio_def (sys : RigidPendulum) :
    sys.dampingRatio = sys.b / sys.rotInertia := by rfl

@[simp, grind =]
theorem RigidPendulum.dampingRatio_apply (sys : RigidPendulum) :
    sys.dampingRatio = sys.b / sys.rotInertia := by rfl

theorem RigidPendulum.dampingRatio_pos (sys : RigidPendulum) : 0 < sys.dampingRatio :=
  div_pos sys.hb sys.rotInertia_pos

/-- Squared undamped natural angular frequency `g / R` of the linearized pendulum at `P₁`
(Section 3, ``, line 156). -/
def RigidPendulum.naturalFreqSq (sys : RigidPendulum) : ℝ :=
  sys.g / sys.R

theorem RigidPendulum.naturalFreqSq_def (sys : RigidPendulum) :
    sys.naturalFreqSq = sys.g / sys.R := by rfl

@[simp, grind =]
theorem RigidPendulum.naturalFreqSq_apply (sys : RigidPendulum) :
    sys.naturalFreqSq = sys.g / sys.R := by rfl

theorem RigidPendulum.naturalFreqSq_pos (sys : RigidPendulum) : 0 < sys.naturalFreqSq :=
  div_pos sys.hg sys.hR

end Papers.arxiv_2108_02964

end
