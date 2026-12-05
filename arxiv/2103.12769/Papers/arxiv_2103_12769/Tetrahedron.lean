module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Bozóki, Gábor Domokos, Flórián
   Kovács, Krisztina Regős, "Mono-monostatic polyhedra with uniform point masses have at least 8
   vertices", arXiv:2103.12769, https://arxiv.org/abs/2103.12769, DOI:
   https://doi.org/10.1016/j.ijsolstr.2021.111276. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2103_12769.Algorithm
public import Papers.arxiv_2103_12769.Basic
public import Papers.arxiv_2103_12769.DualSimplex

import PaperLib.Geometry.Convex.Homothetic
import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonexistence of Mono-Unstable Tetrahedra (`(3, 0, 4)` and `(3, 3, 4)`)

Formalization of Section 4 of Bozóki, Domokos, Kovács, and Regős, *Mono-monostatic polyhedra with
uniform point masses have at least 8 vertices* (`arXiv:2103.12769`, `main.tex:518-661`):
- the six expanded 3-dimensional 4-vertex systems `(47)`–`(52)` (`TetraSystem47`–`TetraSystem52`)
  and coordinate bound `HasUnitBounds3D` (`unitbound`, `main.tex:508`),
- explicit reduction of any balanced, normalized 3D solution of `sys : ShadowingSystem 4` to the
  disjunction `TetraSystem47 ∨ ... ∨ TetraSystem52`,
- faithful elementary unsolvability proofs for systems `(47)`–`(51)`, a repaired sum-of-squares
  proof for system `(52)`, and the explicit counterexample witness
  `system52_first_coord_ineq_satisfiable` for the prose sign slip at `main.tex:658-659`,
- unsolvability of the `(3, 0, 4)` system (`no_normalized_3D_shadowingSystem_4`), nonexistence of
  mono-unstable 4-vertex 0-skeleton polytopes in `ℝ³` (`no_monoUnstable_zeroSkeleton_4`), and
  nonexistence of mono-unstable 0-skeletal and homogeneous tetrahedra in `ℝ³`
  (`no_monoUnstable_tetrahedron_zeroSkeleton`, `no_monoUnstable_tetrahedron_homogeneous`), i.e.,
  every tetrahedron has at least two nondegenerate unstable equilibria.

## Main declarations

- `TetraSystem47`, `TetraSystem48`, `TetraSystem49`, `TetraSystem50`, `TetraSystem51`,
  `TetraSystem52`, `HasUnitBounds3D`
- `tetraSystem_disjunction_of_normalized_3D`
- `not_tetraSystem47`, `not_tetraSystem48`, `not_tetraSystem49`, `not_tetraSystem50`,
  `not_tetraSystem51`, `not_tetraSystem52`
- `system52_first_coord_ineq_satisfiable`
- `no_normalized_3D_shadowingSystem_4`, `no_monoUnstable_zeroSkeleton_4`,
  `no_monoUnstable_tetrahedron_zeroSkeleton`, `no_monoUnstable_tetrahedron_homogeneous`
- `two_le_unstableEquilibriumCount_tetrahedron_zeroSkeleton`,
  `two_le_unstableEquilibriumCount_tetrahedron_homogeneous`

## Source correspondence

- Systems `(47)`–`(52)` (`main.tex:569-639`) → `TetraSystem47`–`TetraSystem52`
- Case elimination (`main.tex:641-660`) → `not_tetraSystem47`–`not_tetraSystem52`
- Lemma L521 (`main.tex:521-523`) → `no_monoUnstable_zeroSkeleton_4`,
  `no_monoUnstable_tetrahedron_zeroSkeleton`, `no_monoUnstable_tetrahedron_homogeneous`

## Formalization Notes

In `main.tex:654-660` (proof of System `(52)`), the prose appeals to `r_{2,1} r_{4,1} < 0` in
`(52)(c)`, whereas `(52)(c)` involves `r_{3,1} r_{4,1} > 0`, which can exceed `r_{4,1}^2` even under
`(52)(a)`, `(52)(d)`, and `(unitbound)` (`system52_first_coord_ineq_satisfiable`). System `(52)`
remains unsolvable via the positive-definite weighted combination
`2 * (r₂₁² + r₂₂² - r₂₁) + 3 * (r₃₁² + r₃₂² + r₃₃² - r₂₁ r₃₁ - r₂₂ r₃₂) +
(r₄₁² + r₄₂² + r₄₃² - r₃₁ r₄₁ - r₃₂ r₄₂ - r₃₃ r₄₃) > 0` (`not_tetraSystem52`).
-/

@[expose] public section

namespace Papers.arxiv_2103_12769

open scoped RealInnerProductSpace
open Convex MeasureTheory Set

/-! ### 1. The six expanded `(3, 0, 4)` coordinate systems (`47`–`52`) and `unitbound` -/

section ExpandedSystems

/-- Coordinate bound `unitbound` (`main.tex:508`) in dimension `3` for `V = 4`: every coordinate
of `r₂, r₃, r₄` has absolute value strictly less than `1`. -/
def HasUnitBounds3D (r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ) : Prop :=
  |r₂₁| < 1 ∧ |r₂₂| < 1 ∧ |r₃₁| < 1 ∧ |r₃₂| < 1 ∧ |r₃₃| < 1 ∧
    |r₄₁| < 1 ∧ |r₄₂| < 1 ∧ |r₄₃| < 1

@[simp]
theorem hasUnitBounds3D_iff {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ} :
    HasUnitBounds3D r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ↔
      |r₂₁| < 1 ∧ |r₂₂| < 1 ∧ |r₃₁| < 1 ∧ |r₃₂| < 1 ∧ |r₃₃| < 1 ∧
        |r₄₁| < 1 ∧ |r₄₂| < 1 ∧ |r₄₃| < 1 := Iff.rfl

/-- Expanded system `(47)` (`main.tex:569-579`): `parent 2 = 0`, `parent 3 = 0`. -/
def TetraSystem47 (r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ) : Prop :=
  r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧
  r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₃₁ ∧
  r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₄₁ ∧
  1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧
  r₂₂ + r₃₂ + r₄₂ = 0 ∧
  r₃₃ + r₄₃ = 0

/-- Expanded system `(48)` (`main.tex:581-591`): `parent 2 = 0`, `parent 3 = 1`. -/
def TetraSystem48 (r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ) : Prop :=
  r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧
  r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₃₁ ∧
  r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₂₁ * r₄₁ + r₂₂ * r₄₂ ∧
  1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧
  r₂₂ + r₃₂ + r₄₂ = 0 ∧
  r₃₃ + r₄₃ = 0

/-- Expanded system `(49)` (`main.tex:593-603`): `parent 2 = 0`, `parent 3 = 2`. -/
def TetraSystem49 (r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ) : Prop :=
  r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧
  r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₃₁ ∧
  r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₃₁ * r₄₁ + r₃₂ * r₄₂ + r₃₃ * r₄₃ ∧
  1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧
  r₂₂ + r₃₂ + r₄₂ = 0 ∧
  r₃₃ + r₄₃ = 0

/-- Expanded system `(50)` (`main.tex:605-615`): `parent 2 = 1`, `parent 3 = 0`. -/
def TetraSystem50 (r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ) : Prop :=
  r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧
  r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₂₁ * r₃₁ + r₂₂ * r₃₂ ∧
  r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₄₁ ∧
  1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧
  r₂₂ + r₃₂ + r₄₂ = 0 ∧
  r₃₃ + r₄₃ = 0

/-- Expanded system `(51)` (`main.tex:617-627`): `parent 2 = 1`, `parent 3 = 1`. -/
def TetraSystem51 (r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ) : Prop :=
  r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧
  r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₂₁ * r₃₁ + r₂₂ * r₃₂ ∧
  r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₂₁ * r₄₁ + r₂₂ * r₄₂ ∧
  1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧
  r₂₂ + r₃₂ + r₄₂ = 0 ∧
  r₃₃ + r₄₃ = 0

/-- Expanded system `(52)` (`main.tex:629-639`): `parent 2 = 1`, `parent 3 = 2`. -/
def TetraSystem52 (r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ) : Prop :=
  r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧
  r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₂₁ * r₃₁ + r₂₂ * r₃₂ ∧
  r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₃₁ * r₄₁ + r₃₂ * r₄₂ + r₃₃ * r₄₃ ∧
  1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧
  r₂₂ + r₃₂ + r₄₂ = 0 ∧
  r₃₃ + r₄₃ = 0

@[simp]
theorem tetraSystem47_iff {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ} :
    TetraSystem47 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ↔
      r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧ r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₃₁ ∧
      r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₄₁ ∧ 1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧
      r₂₂ + r₃₂ + r₄₂ = 0 ∧ r₃₃ + r₄₃ = 0 := Iff.rfl

@[simp]
theorem tetraSystem48_iff {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ} :
    TetraSystem48 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ↔
      r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧ r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₃₁ ∧
      r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₂₁ * r₄₁ + r₂₂ * r₄₂ ∧ 1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧
      r₂₂ + r₃₂ + r₄₂ = 0 ∧ r₃₃ + r₄₃ = 0 := Iff.rfl

@[simp]
theorem tetraSystem49_iff {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ} :
    TetraSystem49 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ↔
      r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧ r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₃₁ ∧
      r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₃₁ * r₄₁ + r₃₂ * r₄₂ + r₃₃ * r₄₃ ∧
      1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧ r₂₂ + r₃₂ + r₄₂ = 0 ∧ r₃₃ + r₄₃ = 0 := Iff.rfl

@[simp]
theorem tetraSystem50_iff {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ} :
    TetraSystem50 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ↔
      r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧ r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₂₁ * r₃₁ + r₂₂ * r₃₂ ∧
      r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₄₁ ∧ 1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧
      r₂₂ + r₃₂ + r₄₂ = 0 ∧ r₃₃ + r₄₃ = 0 := Iff.rfl

@[simp]
theorem tetraSystem51_iff {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ} :
    TetraSystem51 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ↔
      r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧ r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₂₁ * r₃₁ + r₂₂ * r₃₂ ∧
      r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₂₁ * r₄₁ + r₂₂ * r₄₂ ∧ 1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧
      r₂₂ + r₃₂ + r₄₂ = 0 ∧ r₃₃ + r₄₃ = 0 := Iff.rfl

@[simp]
theorem tetraSystem52_iff {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ} :
    TetraSystem52 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ↔
      r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁ ∧ r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 ≤ r₂₁ * r₃₁ + r₂₂ * r₃₂ ∧
      r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 ≤ r₃₁ * r₄₁ + r₃₂ * r₄₂ + r₃₃ * r₄₃ ∧
      1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧ r₂₂ + r₃₂ + r₄₂ = 0 ∧ r₃₃ + r₄₃ = 0 := Iff.rfl

private lemma inner_euclideanSpace_fin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]
  ring

private lemma inner_self_euclideanSpace_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, x⟫ = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
  rw [inner_euclideanSpace_fin3]
  ring

/-- Any balanced 3D normalized solution `(HasInitialConditions3D, IsZeroSkeletonBalanced,
SatisfiesShadowingSystem)` for any `sys : ShadowingSystem 4` satisfies one of the six explicit
coordinate systems `(47)`–`(52)`. -/
theorem tetraSystem_disjunction_of_normalized_3D (sys : ShadowingSystem 4)
    {r : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hinit : HasInitialConditions3D (by omega) r)
    (hbal : IsZeroSkeletonBalanced r)
    (hsat : SatisfiesShadowingSystem sys r) :
    let r₂₁ := (r 1).ofLp 0
    let r₂₂ := (r 1).ofLp 1
    let r₃₁ := (r 2).ofLp 0
    let r₃₂ := (r 2).ofLp 1
    let r₃₃ := (r 2).ofLp 2
    let r₄₁ := (r 3).ofLp 0
    let r₄₂ := (r 3).ofLp 1
    let r₄₃ := (r 3).ofLp 2
    TetraSystem47 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ∨
    TetraSystem48 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ∨
    TetraSystem49 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ∨
    TetraSystem50 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ∨
    TetraSystem51 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ ∨
    TetraSystem52 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ := by
  dsimp only
  obtain ⟨hr0, hr12⟩ := hinit
  have hr0_0 : (r 0).ofLp 0 = 1 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hr0
    simpa using h
  have hr0_1 : (r 0).ofLp 1 = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hr0
    simpa using h
  have hr0_2 : (r 0).ofLp 2 = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hr0
    simpa using h
  have hr1_2 : (r 1).ofLp 2 = 0 := hr12
  rw [isZeroSkeletonBalanced_iff] at hbal
  have hsum_coord (k : Fin 3) :
      (r 0).ofLp k + (r 1).ofLp k + (r 2).ofLp k + (r 3).ofLp k = 0 := by
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp k) hbal
    rw [PiLp.zero_apply] at hk
    simpa [Fin.sum_univ_four, PiLp.add_apply, add_assoc] using hk
  have hd : 1 + (r 1).ofLp 0 + (r 2).ofLp 0 + (r 3).ofLp 0 = 0 := by
    simpa [hr0_0] using hsum_coord 0
  have he : (r 1).ofLp 1 + (r 2).ofLp 1 + (r 3).ofLp 1 = 0 := by
    simpa [hr0_1] using hsum_coord 1
  have hf : (r 2).ofLp 2 + (r 3).ofLp 2 = 0 := by
    simpa [hr0_2, hr1_2] using hsum_coord 2
  rw [satisfiesShadowingSystem_iff_inner] at hsat
  have hp1_lt := sys.parent_lt 1 (by decide)
  have hp2_lt := sys.parent_lt 2 (by decide)
  have hp3_lt := sys.parent_lt 3 (by decide)
  have hp1 : sys.parent 1 = 0 := by
    rcases Fin.eq_zero_or_eq_succ (sys.parent 1) with h0 | ⟨k, hk⟩
    · exact h0
    · exfalso; rw [hk] at hp1_lt; exact absurd hp1_lt (by simp)
  have hi1 : (r 1).ofLp 0 ^ 2 + (r 1).ofLp 1 ^ 2 ≤ (r 1).ofLp 0 := by
    have h1 := hsat 1 (by decide)
    rw [hp1, inner_self_euclideanSpace_fin3, inner_euclideanSpace_fin3,
      hr0_0, hr0_1, hr0_2, hr1_2] at h1
    linarith
  have hi2_0 : sys.parent 2 = 0 →
      (r 2).ofLp 0 ^ 2 + (r 2).ofLp 1 ^ 2 + (r 2).ofLp 2 ^ 2 ≤ (r 2).ofLp 0 := fun hp2 ↦ by
    have h2 := hsat 2 (by decide)
    rw [hp2, inner_self_euclideanSpace_fin3, inner_euclideanSpace_fin3, hr0_0, hr0_1, hr0_2] at h2
    linarith
  have hi2_1 : sys.parent 2 = 1 →
      (r 2).ofLp 0 ^ 2 + (r 2).ofLp 1 ^ 2 + (r 2).ofLp 2 ^ 2 ≤
        (r 1).ofLp 0 * (r 2).ofLp 0 + (r 1).ofLp 1 * (r 2).ofLp 1 := fun hp2 ↦ by
    have h2 := hsat 2 (by decide)
    rw [hp2, inner_self_euclideanSpace_fin3, inner_euclideanSpace_fin3, hr1_2] at h2
    linarith
  have hi3_0 : sys.parent 3 = 0 →
      (r 3).ofLp 0 ^ 2 + (r 3).ofLp 1 ^ 2 + (r 3).ofLp 2 ^ 2 ≤ (r 3).ofLp 0 := fun hp3 ↦ by
    have h3 := hsat 3 (by decide)
    rw [hp3, inner_self_euclideanSpace_fin3, inner_euclideanSpace_fin3, hr0_0, hr0_1, hr0_2] at h3
    linarith
  have hi3_1 : sys.parent 3 = 1 →
      (r 3).ofLp 0 ^ 2 + (r 3).ofLp 1 ^ 2 + (r 3).ofLp 2 ^ 2 ≤
        (r 1).ofLp 0 * (r 3).ofLp 0 + (r 1).ofLp 1 * (r 3).ofLp 1 := fun hp3 ↦ by
    have h3 := hsat 3 (by decide)
    rw [hp3, inner_self_euclideanSpace_fin3, inner_euclideanSpace_fin3, hr1_2] at h3
    linarith
  have hi3_2 : sys.parent 3 = 2 →
      (r 3).ofLp 0 ^ 2 + (r 3).ofLp 1 ^ 2 + (r 3).ofLp 2 ^ 2 ≤
        (r 2).ofLp 0 * (r 3).ofLp 0 + (r 2).ofLp 1 * (r 3).ofLp 1 +
          (r 2).ofLp 2 * (r 3).ofLp 2 := fun hp3 ↦ by
    have h3 := hsat 3 (by decide)
    rw [hp3, inner_self_euclideanSpace_fin3, inner_euclideanSpace_fin3] at h3
    linarith
  have hp2_01 : sys.parent 2 = 0 ∨ sys.parent 2 = 1 := by
    have hlt := hp2_lt
    rcases h2 : sys.parent 2 with ⟨v, hv⟩
    rw [h2] at hlt
    have hv_lt : v < 2 := by simpa using hlt
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hp3_012 : sys.parent 3 = 0 ∨ sys.parent 3 = 1 ∨ sys.parent 3 = 2 := by
    have hlt := hp3_lt
    rcases h3 : sys.parent 3 with ⟨v, hv⟩
    rw [h3] at hlt
    have hv_lt : v < 3 := by simpa using hlt
    have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hp2_01 with hp2 | hp2 <;> rcases hp3_012 with hp3 | hp3 | hp3
  · exact Or.inl ⟨hi1, hi2_0 hp2, hi3_0 hp3, hd, he, hf⟩
  · exact Or.inr (Or.inl ⟨hi1, hi2_0 hp2, hi3_1 hp3, hd, he, hf⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hi1, hi2_0 hp2, hi3_2 hp3, hd, he, hf⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi1, hi2_1 hp2, hi3_0 hp3, hd, he, hf⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi1, hi2_1 hp2, hi3_1 hp3, hd, he, hf⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi1, hi2_1 hp2, hi3_2 hp3, hd, he, hf⟩))))

end ExpandedSystems

/-! ### 2. Unsolvability of Systems `(47)`–`(52)` and System `(52)` proof-slip witness -/

section Unsolvability

private lemma r₂₁_nonneg_of_ineq {r₂₁ r₂₂ : ℝ} (ha : r₂₁ ^ 2 + r₂₂ ^ 2 ≤ r₂₁) : 0 ≤ r₂₁ := by
  nlinarith [sq_nonneg r₂₁, sq_nonneg r₂₂]

private lemma r₃₁_neg_r₄₁_neg_of_balance {r₂₁ r₃₁ r₄₁ : ℝ}
    (hr21 : 0 ≤ r₂₁) (hr31_lt : |r₃₁| < 1) (hr41_lt : |r₄₁| < 1)
    (hd : 1 + r₂₁ + r₃₁ + r₄₁ = 0) : r₃₁ < 0 ∧ r₄₁ < 0 := by
  rw [abs_lt] at hr31_lt hr41_lt
  exact ⟨by linarith, by linarith⟩

/-- Unsolvability of System `(47)` (`main.tex:643-644`): `(47)(a)`, `(47)(d)`, and `unitbound` force
`r₃₁ < 0`, contradicting `(47)(b)` (`r₃₁² + r₃₂² + r₃₃² ≤ r₃₁`). -/
theorem not_tetraSystem47 {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ}
    (hb : HasUnitBounds3D r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃)
    (hs : TetraSystem47 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃) : False := by
  obtain ⟨ha, hb_ineq, _, hd, _, _⟩ := hs
  obtain ⟨hr31_neg, _⟩ :=
    r₃₁_neg_r₄₁_neg_of_balance (r₂₁_nonneg_of_ineq ha) hb.2.2.1 hb.2.2.2.2.2.1 hd
  nlinarith [sq_nonneg r₃₁, sq_nonneg r₃₂, sq_nonneg r₃₃]

/-- Unsolvability of System `(48)` (`main.tex:643-644`). -/
theorem not_tetraSystem48 {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ}
    (hb : HasUnitBounds3D r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃)
    (hs : TetraSystem48 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃) : False := by
  obtain ⟨ha, hb_ineq, _, hd, _, _⟩ := hs
  obtain ⟨hr31_neg, _⟩ :=
    r₃₁_neg_r₄₁_neg_of_balance (r₂₁_nonneg_of_ineq ha) hb.2.2.1 hb.2.2.2.2.2.1 hd
  nlinarith [sq_nonneg r₃₁, sq_nonneg r₃₂, sq_nonneg r₃₃]

/-- Unsolvability of System `(49)` (`main.tex:643-644`). -/
theorem not_tetraSystem49 {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ}
    (hb : HasUnitBounds3D r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃)
    (hs : TetraSystem49 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃) : False := by
  obtain ⟨ha, hb_ineq, _, hd, _, _⟩ := hs
  obtain ⟨hr31_neg, _⟩ :=
    r₃₁_neg_r₄₁_neg_of_balance (r₂₁_nonneg_of_ineq ha) hb.2.2.1 hb.2.2.2.2.2.1 hd
  nlinarith [sq_nonneg r₃₁, sq_nonneg r₃₂, sq_nonneg r₃₃]

/-- Unsolvability of System `(50)` (`main.tex:646-647`): `(50)(a)`, `(50)(d)`, and `unitbound` force
`r₄₁ < 0`, contradicting `(50)(c)` (`r₄₁² + r₄₂² + r₄₃² ≤ r₄₁`). -/
theorem not_tetraSystem50 {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ}
    (hb : HasUnitBounds3D r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃)
    (hs : TetraSystem50 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃) : False := by
  obtain ⟨ha, _, hc_ineq, hd, _, _⟩ := hs
  obtain ⟨_, hr41_neg⟩ :=
    r₃₁_neg_r₄₁_neg_of_balance (r₂₁_nonneg_of_ineq ha) hb.2.2.1 hb.2.2.2.2.2.1 hd
  nlinarith [sq_nonneg r₄₁, sq_nonneg r₄₂, sq_nonneg r₄₃]

/-- Unsolvability of System `(51)` (`main.tex:649-652`): `r₂₁ ≥ 0`, `r₃₁ < 0`, `r₄₁ < 0` force
`r₂₂ * r₃₂ > 0` and `r₂₂ * r₄₂ > 0` via `(51)(b)` and `(51)(c)`, so `r₂₂`, `r₃₂`, `r₄₂` share the
same strict sign, contradicting `(51)(e)` (`r₂₂ + r₃₂ + r₄₂ = 0`). -/
theorem not_tetraSystem51 {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ}
    (hb : HasUnitBounds3D r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃)
    (hs : TetraSystem51 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃) : False := by
  obtain ⟨ha, hb_ineq, hc_ineq, hd, he, _⟩ := hs
  have hr21 : 0 ≤ r₂₁ := r₂₁_nonneg_of_ineq ha
  obtain ⟨hr31_neg, hr41_neg⟩ := r₃₁_neg_r₄₁_neg_of_balance hr21 hb.2.2.1 hb.2.2.2.2.2.1 hd
  have h23 : 0 < r₂₂ * r₃₂ := by
    have hr31_sq : 0 < r₃₁ ^ 2 := sq_pos_of_neg hr31_neg
    have hprod : r₂₁ * r₃₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr21 hr31_neg.le
    nlinarith [sq_nonneg r₃₂, sq_nonneg r₃₃]
  have h24 : 0 < r₂₂ * r₄₂ := by
    have hr41_sq : 0 < r₄₁ ^ 2 := sq_pos_of_neg hr41_neg
    have hprod : r₂₁ * r₄₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr21 hr41_neg.le
    nlinarith [sq_nonneg r₄₂, sq_nonneg r₄₃]
  rcases lt_trichotomy r₂₂ 0 with hr22_neg | rfl | hr22_pos
  · have hr32_neg : r₃₂ < 0 := neg_of_mul_pos_right h23 hr22_neg.le
    have hr42_neg : r₄₂ < 0 := neg_of_mul_pos_right h24 hr22_neg.le
    linarith
  · simp at h23
  · have hr32_pos : 0 < r₃₂ := pos_of_mul_pos_right h23 hr22_pos.le
    have hr42_pos : 0 < r₄₂ := pos_of_mul_pos_right h24 hr22_pos.le
    linarith

/-- Unsolvability of System `(52)` (repaired proof without `unitbound`): after eliminating
`r₄₁, r₄₂, r₄₃` via `(52)(d)–(f)`, the positive weighted combination
`2 * (a) + 3 * (b) + (c)` equals a positive-definite diagonal sum of squares plus `11 / 20`,
giving a direct contradiction. -/
theorem not_tetraSystem52 {r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃ : ℝ}
    (hs : TetraSystem52 r₂₁ r₂₂ r₃₁ r₃₂ r₃₃ r₄₁ r₄₂ r₄₃) : False := by
  obtain ⟨ha, hb_ineq, hc_ineq, hd, he, hf⟩ := hs
  have hr41 : r₄₁ = -1 - r₂₁ - r₃₁ := by linarith
  have hr42 : r₄₂ = -r₂₂ - r₃₂ := by linarith
  have hr43 : r₄₃ = -r₃₃ := by linarith
  have hcomb :
      2 * (r₂₁ ^ 2 + r₂₂ ^ 2 - r₂₁) +
        3 * (r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 - r₂₁ * r₃₁ - r₂₂ * r₃₂) +
        (r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 - r₃₁ * r₄₁ - r₃₂ * r₄₂ - r₃₃ * r₄₃) ≤ 0 := by
    linarith
  have hid :
      2 * (r₂₁ ^ 2 + r₂₂ ^ 2 - r₂₁) +
        3 * (r₃₁ ^ 2 + r₃₂ ^ 2 + r₃₃ ^ 2 - r₂₁ * r₃₁ - r₂₂ * r₃₂) +
        (r₄₁ ^ 2 + r₄₂ ^ 2 + r₄₃ ^ 2 - r₃₁ * r₄₁ - r₃₂ * r₄₂ - r₃₃ * r₄₃) =
        5 * (r₃₁ + 3 / 10) ^ 2 + 11 / 20 + 3 * r₂₁ ^ 2 +
          3 * r₂₂ ^ 2 + 5 * r₃₂ ^ 2 + 5 * r₃₃ ^ 2 := by
    rw [hr41, hr42, hr43]
    ring
  have hpos :
      0 < 5 * (r₃₁ + 3 / 10) ^ 2 + 11 / 20 + 3 * r₂₁ ^ 2 +
        3 * r₂₂ ^ 2 + 5 * r₃₂ ^ 2 + 5 * r₃₃ ^ 2 := by
    nlinarith [sq_nonneg (r₃₁ + 3 / 10), sq_nonneg r₂₁,
      sq_nonneg r₂₂, sq_nonneg r₃₂, sq_nonneg r₃₃]
  linarith

/-- Explicit witness for the `main.tex:658-659` erratum in the prose proof of System `(52)`:
the first-coordinate conditions `|r_{i,1}| < 1`, `r₂₁ ≥ 0`, `1 + r₂₁ + r₃₁ + r₄₁ = 0`, `r₃₁ < 0`,
`r₄₁ < 0`, and `r₂₁ * r₄₁ < 0` are compatible with `0 < r₃₁ * r₄₁` and `r₄₁ ^ 2 < r₃₁ * r₄₁`. -/
theorem system52_first_coord_ineq_satisfiable :
    ∃ r₂₁ r₃₁ r₄₁ : ℝ,
      |r₂₁| < 1 ∧ |r₃₁| < 1 ∧ |r₄₁| < 1 ∧
      0 ≤ r₂₁ ∧ 1 + r₂₁ + r₃₁ + r₄₁ = 0 ∧
      r₃₁ < 0 ∧ r₄₁ < 0 ∧ r₂₁ * r₄₁ < 0 ∧
      0 < r₃₁ * r₄₁ ∧ r₄₁ ^ 2 < r₃₁ * r₄₁ := by
  refine ⟨1 / 2, -4 / 5, -7 / 10, ?_⟩
  norm_num

end Unsolvability

/-! ### 3. Main Section 4 theorems (`Lemma L521`, `(3, 0, 4)`, and `(3, 3, 4)`) -/

section MainTetrahedron

/-- No shadowing system `sys : ShadowingSystem 4` admits a normalized 3D balanced solution
satisfying `HasInitialConditions3D`, `IsZeroSkeletonBalanced`, `SatisfiesShadowingSystem`, and
`unitbound` (`main.tex:527-661`). -/
theorem no_normalized_3D_shadowingSystem_4 (sys : ShadowingSystem 4) :
    ¬ ∃ r : Fin 4 → EuclideanSpace ℝ (Fin 3),
      HasInitialConditions3D (by omega) r ∧
      IsZeroSkeletonBalanced r ∧
      SatisfiesShadowingSystem sys r ∧
      Antitone (fun i ↦ ‖r i‖) ∧
      Function.Injective r ∧
      ∀ i : Fin 4, 0 < i.val → ∀ k : Fin 3, |(r i).ofLp k| < 1 := by
  rintro ⟨r, hinit, hbal, hsat, _, _, hunit⟩
  have hb : HasUnitBounds3D ((r 1).ofLp 0) ((r 1).ofLp 1)
      ((r 2).ofLp 0) ((r 2).ofLp 1) ((r 2).ofLp 2)
      ((r 3).ofLp 0) ((r 3).ofLp 1) ((r 3).ofLp 2) :=
    ⟨hunit 1 (by decide) 0, hunit 1 (by decide) 1,
     hunit 2 (by decide) 0, hunit 2 (by decide) 1, hunit 2 (by decide) 2,
     hunit 3 (by decide) 0, hunit 3 (by decide) 1, hunit 3 (by decide) 2⟩
  rcases tetraSystem_disjunction_of_normalized_3D sys hinit hbal hsat with
    h47 | h48 | h49 | h50 | h51 | h52
  · exact not_tetraSystem47 hb h47
  · exact not_tetraSystem48 hb h48
  · exact not_tetraSystem49 hb h49
  · exact not_tetraSystem50 hb h50
  · exact not_tetraSystem51 hb h51
  · exact not_tetraSystem52 h52

/-- **The `(3, 0, 4)` problem**: no 4-vertex convex polytope in `ℝ³` is mono-unstable with respect
to its 0-skeleton centroid (`main.tex:518-530`). -/
theorem no_monoUnstable_zeroSkeleton_4 {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsPolytope P) (hcard : (P.extremePoints ℝ).ncard = 4) :
    ¬ IsMonoUnstable P (zeroSkeletonCentroid P) :=
  not_isMonoUnstable_zeroSkeleton_3D_of_forall_unsolvable (by omega)
    no_normalized_3D_shadowingSystem_4 hP hcard

private lemma simplex_zeroSkeletonCentroid_eq_centroid {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (s : Affine.Simplex ℝ E d) :
    zeroSkeletonCentroid s.closedSimplex = s.centroid := by
  classical
  have hP : IsPolytope s.closedSimplex := isPolytope_closedSimplex s
  have hfin : (s.closedSimplex.extremePoints ℝ).Finite := hP.extremePoints_finite
  have hext : s.closedSimplex.extremePoints ℝ = Set.range s.points :=
    PaperLib.Convex.extremePoints_closedSimplex s
  rw [zeroSkeletonCentroid_eq_centroid hfin]
  have hS : (hfin.toFinset : Set E) = Set.range s.points := by
    rw [hfin.coe_toFinset, hext]
  have hS_fin : hfin.toFinset = Finset.univ.image s.points := by
    apply Finset.coe_injective
    rw [hS, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hne : (Finset.univ.image s.points).Nonempty :=
    ⟨s.points 0, Finset.mem_image_of_mem s.points (Finset.mem_univ 0)⟩
  have hcard : (Finset.univ.image s.points).card = d + 1 := by
    rw [Finset.card_image_of_injective _ s.independent.injective, Finset.card_fin]
  rw [hS_fin, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hne)]
  simp only [id_eq, Finset.centroidWeights_apply, hcard, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_image (fun i _ j _ h ↦ s.independent.injective h), ← Finset.smul_sum,
    s.centroid_eq_smul_sum]

/-- **Lemma L521 (`(3, 0, 4)` tetrahedron form)**: no 3-simplex in `ℝ³` is mono-unstable with
respect to its vertex centroid `s.centroid`. -/
theorem no_monoUnstable_tetrahedron_zeroSkeleton
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    ¬ IsMonoUnstable s.closedSimplex s.centroid := by
  have hcard : (s.closedSimplex.extremePoints ℝ).ncard = 4 := by
    rw [PaperLib.Convex.extremePoints_closedSimplex s,
      Set.ncard_range_of_injective s.independent.injective, Nat.card_fin]
  rw [← simplex_zeroSkeletonCentroid_eq_centroid s]
  exact no_monoUnstable_zeroSkeleton_4 (isPolytope_closedSimplex s) hcard

/-- Every 3-simplex in `ℝ³` has at least two nondegenerate unstable equilibria with respect to its
vertex centroid `s.centroid`. -/
theorem two_le_unstableEquilibriumCount_tetrahedron_zeroSkeleton
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    2 ≤ unstableEquilibriumCount s.closedSimplex s.centroid := by
  have h1 : 1 ≤ unstableEquilibriumCount s.closedSimplex s.centroid :=
    one_le_unstableEquilibriumCount (isPolytope_closedSimplex s) s.closedSimplex_nonempty
      s.centroid
  have hne : unstableEquilibriumCount s.closedSimplex s.centroid ≠ 1 :=
    no_monoUnstable_tetrahedron_zeroSkeleton s
  omega

/-- **Lemma L521 (`(3, 3, 4)` homogeneous tetrahedron form)**: no homogeneous 3-simplex in `ℝ³`
is mono-unstable with respect to its volume centroid. -/
theorem no_monoUnstable_tetrahedron_homogeneous
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    ¬ IsMonoUnstable s.closedSimplex
      ((volume.real s.closedSimplex)⁻¹ • ∫ x in s.closedSimplex, x) := by
  rw [simplex_volumeCentroid_eq_centroid s (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))]
  exact no_monoUnstable_tetrahedron_zeroSkeleton s

/-- Every homogeneous 3-simplex in `ℝ³` has at least two nondegenerate unstable equilibria with
respect to its volume centroid. -/
theorem two_le_unstableEquilibriumCount_tetrahedron_homogeneous
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    2 ≤ unstableEquilibriumCount s.closedSimplex
      ((volume.real s.closedSimplex)⁻¹ • ∫ x in s.closedSimplex, x) := by
  rw [simplex_volumeCentroid_eq_centroid s (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))]
  exact two_le_unstableEquilibriumCount_tetrahedron_zeroSkeleton s

end MainTetrahedron

end Papers.arxiv_2103_12769
