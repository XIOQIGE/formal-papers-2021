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
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign

import PaperLib.Geometry.Convex.Homothetic
import PaperLib.Geometry.Convex.RegularPolytope
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unstable Equilibria and Vertex Shadowing of Convex Polytopes

Formalization of Sections 2.1–2.2 of Bozóki, Domokos, Kovács, and Regős, *Mono-monostatic
polyhedra with uniform point masses have at least 8 vertices* (`arXiv:2103.12769`).

Given a convex polytope `P` in a real inner product space `E` with center of mass `o`, we define:
- vertex vectors `r_i = p_i - o` (`vertexVec`),
- nondegenerate, weak, and degenerate unstable static equilibria at vertices (`def:unstable`) and
  their count `U(P)` (`unstableEquilibriumCount`),
- strict and weak vertex shadowing (`lem:1`, `cor:p_sh_inwards`, `lem:2`, trichotomy remark) and
  the vertex shadowing matrix `S(P)` (`def:shadowmatrix`),
- the exact floor-sum formula for `U(P)` (`thm:main`), proved unconditionally without genericity,
- a concrete 3-dimensional tetrahedron witness (`degenerateEquilibriumTetrahedron_witness`)
  demonstrating intended-domain non-vacuity and the boundary-case right-angle configuration where
  distinct vertex distances do not exclude a degenerate equilibrium.

## Main declarations

- `Papers.«arxiv-2103.12769».vertexVec`
- `Papers.«arxiv-2103.12769».IsUnstableEquilibrium`,
  `Papers.«arxiv-2103.12769».IsWeakUnstableEquilibrium`,
  `Papers.«arxiv-2103.12769».unstableEquilibriumCount`
- `Papers.«arxiv-2103.12769».VertexShadows`, `Papers.«arxiv-2103.12769».WeakVertexShadows`,
  `Papers.«arxiv-2103.12769».vertexShadowingMatrix`
- `Papers.«arxiv-2103.12769».unstableEquilibriumCount_eq_sum_floor`
- `Papers.«arxiv-2103.12769».degenerateEquilibriumTetrahedron_witness`

## Source correspondence

- `def:unstable` (`main.tex:217-220`) → `IsUnstableEquilibrium`, `unstableEquilibriumCount`
- `thm:main` (`main.tex:225-229`) → `unstableEquilibriumCount_eq_sum_floor`
- `lem:1`, `cor:p_sh_inwards`, `lem:2`, `def:shadowmatrix` (`main.tex:255-307`) →
  `vertexShadows_iff`, `norm_lt_of_vertexShadows`,
  `isUnstableEquilibrium_iff_forall_not_weakVertexShadows`, `vertexShadowingMatrix`

## Formalization Notes

In `main.tex:215`, the standing genericity assumption `|r_i| ≠ |r_j|` (`i ≠ j`) does not exclude
right-angled vertex pairs `(r_i - r_j) · r_i = 0`, for which vertex `p_j` lies on the support
plane orthogonal to `r_i` at `p_i` and makes `p_i` a degenerate rather than nondegenerate
unstable equilibrium. Thus `lem:1` + `lem:2` require either weak shadowing `(r_i - r_j) · r_i ≤ 0`
or the nondegeneracy condition `(r_i - r_j) · r_i ≠ 0` (`i ≠ j`), while `thm:main` holds
unconditionally. See `degenerateEquilibriumTetrahedron_witness` and
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2103_12769

open scoped RealInnerProductSpace
open Convex Set

section VertexVectors

variable {E : Type*} [AddCommGroup E]

/-- Position vector of a point `v` relative to the center of mass `o`. -/
def vertexVec (o v : E) : E := v - o

theorem vertexVec_def (o v : E) : vertexVec o v = v - o := rfl

@[simp]
theorem vertexVec_zero (v : E) : vertexVec (0 : E) v = v := sub_zero v

end VertexVectors

section UnstableEquilibria

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vertex `v` of a convex polytope `P` is a (nondegenerate) unstable static equilibrium point
with respect to center of mass `o` if `v` is an extreme point of `P` and every other point `x ∈ P`
lies strictly on the `o`-side of the support hyperplane through `v` orthogonal to `v - o`. -/
def IsUnstableEquilibrium (P : Set E) (o v : E) : Prop :=
  v ∈ P.extremePoints ℝ ∧ ∀ x ∈ P, x ≠ v → ⟪x - o, v - o⟫ < ‖v - o‖ ^ 2

theorem isUnstableEquilibrium_def (P : Set E) (o v : E) :
    IsUnstableEquilibrium P o v =
      (v ∈ P.extremePoints ℝ ∧ ∀ x ∈ P, x ≠ v → ⟪x - o, v - o⟫ < ‖v - o‖ ^ 2) := rfl

@[simp]
theorem isUnstableEquilibrium_iff {P : Set E} {o v : E} :
    IsUnstableEquilibrium P o v ↔
      v ∈ P.extremePoints ℝ ∧ ∀ x ∈ P, x ≠ v → ⟪x - o, v - o⟫ < ‖v - o‖ ^ 2 := Iff.rfl

/-- A vertex `v` of `P` is a weak (possibly degenerate) unstable static equilibrium point with
respect to `o` if the hyperplane through `v` orthogonal to `v - o` supports `P` on the `o`-side. -/
def IsWeakUnstableEquilibrium (P : Set E) (o v : E) : Prop :=
  v ∈ P.extremePoints ℝ ∧ ∀ x ∈ P, ⟪x - o, v - o⟫ ≤ ‖v - o‖ ^ 2

theorem isWeakUnstableEquilibrium_def (P : Set E) (o v : E) :
    IsWeakUnstableEquilibrium P o v =
      (v ∈ P.extremePoints ℝ ∧ ∀ x ∈ P, ⟪x - o, v - o⟫ ≤ ‖v - o‖ ^ 2) := rfl

/-- A vertex `v` of `P` is a degenerate unstable static equilibrium point with respect to `o` if
it is a weak unstable equilibrium whose support hyperplane contains another point of `P`. -/
def IsDegenerateUnstableEquilibrium (P : Set E) (o v : E) : Prop :=
  IsWeakUnstableEquilibrium P o v ∧ ¬ IsUnstableEquilibrium P o v

theorem IsUnstableEquilibrium.isWeakUnstableEquilibrium {P : Set E} {o v : E}
    (h : IsUnstableEquilibrium P o v) : IsWeakUnstableEquilibrium P o v := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  by_cases hxv : x = v
  · subst hxv; rw [real_inner_self_eq_norm_sq]
  · exact (h.2 x hx hxv).le

/-- Number `U(P)` of nondegenerate unstable static equilibrium vertices of `P` with respect to
center of mass `o`. -/
noncomputable def unstableEquilibriumCount (P : Set E) (o : E) : ℕ :=
  {v : E | IsUnstableEquilibrium P o v}.ncard

theorem unstableEquilibriumCount_def (P : Set E) (o : E) :
    unstableEquilibriumCount P o = {v : E | IsUnstableEquilibrium P o v}.ncard := rfl

/-- `U(P) ≤ V`: the number of unstable equilibria does not exceed the number of vertices. -/
theorem unstableEquilibriumCount_le_card_vertices {P : Set E} (hP : IsPolytope P) (o : E) :
    unstableEquilibriumCount P o ≤ (P.extremePoints ℝ).ncard :=
  Set.ncard_le_ncard (fun _ hv ↦ hv.1) hP.extremePoints_finite

/-- Strict vertex shadowing (`lem:1`): vertex `r_j` strictly shadows vertex `r_i` if
`⟪r_i - r_j, r_i⟫ < 0`, equivalently `‖r_i‖ ^ 2 < ⟪r_j, r_i⟫`. -/
def VertexShadows (r_i r_j : E) : Prop :=
  ⟪r_i - r_j, r_i⟫ < 0

theorem vertexShadows_def (r_i r_j : E) :
    VertexShadows r_i r_j = (⟪r_i - r_j, r_i⟫ < 0) := rfl

@[simp]
theorem vertexShadows_iff {r_i r_j : E} :
    VertexShadows r_i r_j ↔ ⟪r_i - r_j, r_i⟫ < 0 := Iff.rfl

/-- Weak vertex shadowing: vertex `r_j` weakly shadows vertex `r_i` if `⟪r_i - r_j, r_i⟫ ≤ 0`,
equivalently `‖r_i‖ ^ 2 ≤ ⟪r_j, r_i⟫`, which prohibits `r_i` from being a nondegenerate unstable
equilibrium. -/
def WeakVertexShadows (r_i r_j : E) : Prop :=
  ⟪r_i - r_j, r_i⟫ ≤ 0

theorem weakVertexShadows_def (r_i r_j : E) :
    WeakVertexShadows r_i r_j = (⟪r_i - r_j, r_i⟫ ≤ 0) := rfl

@[simp]
theorem weakVertexShadows_iff {r_i r_j : E} :
    WeakVertexShadows r_i r_j ↔ ⟪r_i - r_j, r_i⟫ ≤ 0 := Iff.rfl

theorem VertexShadows.weak {r_i r_j : E} (h : VertexShadows r_i r_j) :
    WeakVertexShadows r_i r_j := h.le

theorem vertexShadows_iff_norm_sq_lt_inner {r_i r_j : E} :
    VertexShadows r_i r_j ↔ ‖r_i‖ ^ 2 < ⟪r_j, r_i⟫ := by
  simp only [vertexShadows_iff, inner_sub_left, real_inner_self_eq_norm_sq, sub_lt_zero]

theorem weakVertexShadows_iff_norm_sq_le_inner {r_i r_j : E} :
    WeakVertexShadows r_i r_j ↔ ‖r_i‖ ^ 2 ≤ ⟪r_j, r_i⟫ := by
  simp only [weakVertexShadows_iff, inner_sub_left, real_inner_self_eq_norm_sq, sub_nonpos]

/-- Corollary `cor:p_sh_inwards` (strengthened to weak shadowing with `r_i ≠ r_j`): if `r_j` weakly
shadows `r_i` and `r_i ≠ r_j`, then `‖r_i‖ < ‖r_j‖`. -/
theorem norm_lt_of_weakVertexShadows {r_i r_j : E} (hne : r_i ≠ r_j)
    (h : WeakVertexShadows r_i r_j) : ‖r_i‖ < ‖r_j‖ := by
  have hle : ‖r_i‖ ^ 2 ≤ ⟪r_j, r_i⟫ := weakVertexShadows_iff_norm_sq_le_inner.mp h
  have hpos : 0 < ‖r_i - r_j‖ ^ 2 := by
    have hnorm : 0 < ‖r_i - r_j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  have hexp : ‖r_i - r_j‖ ^ 2 = ‖r_i‖ ^ 2 - 2 * ⟪r_j, r_i⟫ + ‖r_j‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hsq : ‖r_i‖ ^ 2 < ‖r_j‖ ^ 2 := by linarith
  nlinarith [norm_nonneg r_i, norm_nonneg r_j]

/-- Corollary `cor:p_sh_inwards`: if vertex `p_j` strictly shadows vertex `p_i`, then
`‖r_i‖ < ‖r_j‖`. -/
theorem norm_lt_of_vertexShadows {r_i r_j : E} (h : VertexShadows r_i r_j) :
    ‖r_i‖ < ‖r_j‖ := by
  have hne : r_i ≠ r_j := by
    intro heq; subst heq; simp [vertexShadows_iff] at h
  exact norm_lt_of_weakVertexShadows hne h.weak

/-- Asymmetry: two distinct vertices cannot mutually weakly shadow each other. -/
theorem not_weakVertexShadows_symm {r_i r_j : E} (hne : r_i ≠ r_j)
    (h1 : WeakVertexShadows r_i r_j) : ¬ WeakVertexShadows r_j r_i := fun h2 ↦
  (norm_lt_of_weakVertexShadows hne h1).asymm (norm_lt_of_weakVertexShadows hne.symm h2)

/-- Trichotomy remark: between any two vertices either the first shadows the second, the second
shadows the first, or neither shadows the other. -/
theorem vertexShadows_trichotomy (r_i r_j : E) :
    (VertexShadows r_i r_j ∧ ¬ VertexShadows r_j r_i) ∨
      (VertexShadows r_j r_i ∧ ¬ VertexShadows r_i r_j) ∨
      (¬ VertexShadows r_i r_j ∧ ¬ VertexShadows r_j r_i) := by
  by_cases h1 : VertexShadows r_i r_j
  · left
    exact ⟨h1, fun h2 ↦ (norm_lt_of_vertexShadows h1).asymm (norm_lt_of_vertexShadows h2)⟩
  · by_cases h2 : VertexShadows r_j r_i
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- Exact characterization of nondegenerate unstable equilibria via weak vertex shadowing
(unconditional version of Lemmas `lem:1` and `lem:2`): a vertex `v` of a convex polytope `P` is a
nondegenerate unstable equilibrium with respect to `o` if and only if no other vertex `w` of `P`
weakly shadows `v`. -/
theorem isUnstableEquilibrium_iff_forall_not_weakVertexShadows {P : Set E} (hP : IsPolytope P)
    {o v : E} (hv : v ∈ P.extremePoints ℝ) :
    IsUnstableEquilibrium P o v ↔
      ∀ w ∈ P.extremePoints ℝ, w ≠ v → ¬ WeakVertexShadows (vertexVec o v) (vertexVec o w) := by
  classical
  constructor
  · intro h w hw hwv hsh
    have hlt := h.2 w (extremePoints_subset hw) hwv
    have hle := weakVertexShadows_iff_norm_sq_le_inner.mp hsh
    rw [vertexVec_def, vertexVec_def] at hle
    linarith
  · intro h
    refine ⟨hv, fun x hx hxv ↦ ?_⟩
    have hx_hull : x ∈ convexHull ℝ (P.extremePoints ℝ) := by
      rwa [← hP.convexHull_extremePoints]
    rw [_root_.convexHull_eq] at hx_hull
    obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hx_hull
    have hterm : ∀ i ∈ t, w i * ⟪z i - o, v - o⟫ ≤ w i * ‖v - o‖ ^ 2 := by
      intro i hi
      by_cases hzv : z i = v
      · rw [hzv, real_inner_self_eq_norm_sq]
      · have hnot := h (z i) (hz i hi) hzv
        rw [weakVertexShadows_iff_norm_sq_le_inner, vertexVec_def, vertexVec_def, not_le] at hnot
        exact mul_le_mul_of_nonneg_left hnot.le (hw0 i hi)
    have hex : ∃ i ∈ t, 0 < w i ∧ z i ≠ v := by
      by_contra hall
      push Not at hall
      have hcm : t.centerMass w z = v := by
        rw [Finset.centerMass_eq_of_sum_1 t z hw1]
        have hsum : ∑ i ∈ t, w i • z i = ∑ i ∈ t, w i • v := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          by_cases hwi : w i = 0
          · simp [hwi]
          · have hpos : 0 < w i := lt_of_le_of_ne (hw0 i hi) (Ne.symm hwi)
            rw [hall i hi hpos]
        rw [hsum, ← Finset.sum_smul, hw1, one_smul]
      exact hxv hcm
    obtain ⟨i₀, hi₀t, hwi₀, hzi₀v⟩ := hex
    have hstrict : w i₀ * ⟪z i₀ - o, v - o⟫ < w i₀ * ‖v - o‖ ^ 2 := by
      have hnot := h (z i₀) (hz i₀ hi₀t) hzi₀v
      rw [weakVertexShadows_iff_norm_sq_le_inner, vertexVec_def, vertexVec_def, not_le] at hnot
      exact mul_lt_mul_of_pos_left hnot hwi₀
    have hsum_lt :
        ∑ i ∈ t, w i * ⟪z i - o, v - o⟫ < ∑ i ∈ t, w i * ‖v - o‖ ^ 2 :=
      Finset.sum_lt_sum hterm ⟨i₀, hi₀t, hstrict⟩
    have hinner :
        ⟪t.centerMass w z - o, v - o⟫ = ∑ i ∈ t, w i * ⟪z i - o, v - o⟫ := by
      rw [Finset.centerMass_eq_of_sum_1 t z hw1]
      have hsub : (∑ i ∈ t, w i • z i) - o = ∑ i ∈ t, w i • (z i - o) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
      rw [hsub, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    rw [hinner]
    calc
      ∑ i ∈ t, w i * ⟪z i - o, v - o⟫ < ∑ i ∈ t, w i * ‖v - o‖ ^ 2 := hsum_lt
      _ = (∑ i ∈ t, w i) * ‖v - o‖ ^ 2 := by rw [← Finset.sum_mul]
      _ = ‖v - o‖ ^ 2 := by rw [hw1, one_mul]

/-- Weak-equilibrium form of Lemma `lem:2`: if a vertex `v` is not strictly shadowed by any other
vertex of `P`, then `v` is a weak (possibly degenerate) unstable equilibrium of `P`. -/
theorem isWeakUnstableEquilibrium_iff_forall_not_vertexShadows {P : Set E} (hP : IsPolytope P)
    {o v : E} (hv : v ∈ P.extremePoints ℝ) :
    IsWeakUnstableEquilibrium P o v ↔
      ∀ w ∈ P.extremePoints ℝ, w ≠ v → ¬ VertexShadows (vertexVec o v) (vertexVec o w) := by
  classical
  constructor
  · intro h w hw _ hsh
    have hle := h.2 w (extremePoints_subset hw)
    have hlt := vertexShadows_iff_norm_sq_lt_inner.mp hsh
    rw [vertexVec_def, vertexVec_def] at hlt
    linarith
  · intro h
    refine ⟨hv, fun x hx ↦ ?_⟩
    have hx_hull : x ∈ convexHull ℝ (P.extremePoints ℝ) := by
      rwa [← hP.convexHull_extremePoints]
    rw [_root_.convexHull_eq] at hx_hull
    obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hx_hull
    have hterm : ∀ i ∈ t, w i * ⟪z i - o, v - o⟫ ≤ w i * ‖v - o‖ ^ 2 := by
      intro i hi
      by_cases hzv : z i = v
      · rw [hzv, real_inner_self_eq_norm_sq]
      · have hnot := h (z i) (hz i hi) hzv
        rw [vertexShadows_iff_norm_sq_lt_inner, vertexVec_def, vertexVec_def, not_lt] at hnot
        exact mul_le_mul_of_nonneg_left hnot (hw0 i hi)
    have hinner :
        ⟪t.centerMass w z - o, v - o⟫ = ∑ i ∈ t, w i * ⟪z i - o, v - o⟫ := by
      rw [Finset.centerMass_eq_of_sum_1 t z hw1]
      have hsub : (∑ i ∈ t, w i • z i) - o = ∑ i ∈ t, w i • (z i - o) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
      rw [hsub, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    rw [hinner]
    calc
      ∑ i ∈ t, w i * ⟪z i - o, v - o⟫ ≤ ∑ i ∈ t, w i * ‖v - o‖ ^ 2 := Finset.sum_le_sum hterm
      _ = (∑ i ∈ t, w i) * ‖v - o‖ ^ 2 := by rw [← Finset.sum_mul]
      _ = ‖v - o‖ ^ 2 := by rw [hw1, one_mul]

/-- Repaired strict-shadowing Lemma `lem:2`: under the nondegeneracy condition that no two distinct
vertices satisfy `⟪r_i - r_j, r_i⟫ = 0`, vertex `v` is a nondegenerate unstable equilibrium if and
only if no other vertex strictly shadows `v`. -/
theorem isUnstableEquilibrium_iff_forall_not_vertexShadows_of_nondeg {P : Set E} (hP : IsPolytope P)
    {o v : E} (hv : v ∈ P.extremePoints ℝ)
    (hnd : ∀ w ∈ P.extremePoints ℝ, w ≠ v → ⟪vertexVec o v - vertexVec o w, vertexVec o v⟫ ≠ 0) :
    IsUnstableEquilibrium P o v ↔
      ∀ w ∈ P.extremePoints ℝ, w ≠ v → ¬ VertexShadows (vertexVec o v) (vertexVec o w) := by
  rw [isUnstableEquilibrium_iff_forall_not_weakVertexShadows hP hv]
  refine ⟨fun h w hw hwv hsh ↦ h w hw hwv hsh.weak, fun h w hw hwv hsh ↦ ?_⟩
  exact h w hw hwv (lt_of_le_of_ne hsh (hnd w hw hwv))

/-- Vertex shadowing matrix `S(P)` (`def:shadowmatrix`): entry `(i, j)` is
`Real.sign ⟪r i - r j, r i⟫`. -/
noncomputable def vertexShadowingMatrix {V : ℕ} (r : Fin V → E) : Matrix (Fin V) (Fin V) ℝ :=
  Matrix.of fun i j ↦ Real.sign ⟪r i - r j, r i⟫

theorem vertexShadowingMatrix_def {V : ℕ} (r : Fin V → E) :
    vertexShadowingMatrix r = Matrix.of fun i j ↦ Real.sign ⟪r i - r j, r i⟫ := rfl

@[simp]
theorem vertexShadowingMatrix_apply {V : ℕ} (r : Fin V → E) (i j : Fin V) :
    vertexShadowingMatrix r i j = Real.sign ⟪r i - r j, r i⟫ := rfl

theorem vertexShadowingMatrix_diag {V : ℕ} (r : Fin V → E) (i : Fin V) :
    vertexShadowingMatrix r i i = 0 := by
  simp [vertexShadowingMatrix_apply]

theorem vertexShadowingMatrix_eq_neg_one_iff {V : ℕ} (r : Fin V → E) (i j : Fin V) :
    vertexShadowingMatrix r i j = -1 ↔ VertexShadows (r i) (r j) := by
  rw [vertexShadowingMatrix_apply, vertexShadows_iff]
  constructor
  · intro h
    rcases lt_trichotomy ⟪r i - r j, r i⟫ 0 with hlt | heq | hgt
    · exact hlt
    · rw [heq, Real.sign_zero] at h; norm_num at h
    · rw [Real.sign_of_pos hgt] at h; norm_num at h
  · exact Real.sign_of_neg

theorem vertexShadowingMatrix_eq_one_iff {V : ℕ} (r : Fin V → E) (i j : Fin V) :
    vertexShadowingMatrix r i j = 1 ↔ ¬ WeakVertexShadows (r i) (r j) := by
  rw [vertexShadowingMatrix_apply, weakVertexShadows_iff, not_le]
  constructor
  · intro h
    rcases lt_trichotomy ⟪r i - r j, r i⟫ 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt] at h; norm_num at h
    · rw [heq, Real.sign_zero] at h; norm_num at h
    · exact hgt
  · exact Real.sign_of_pos

end UnstableEquilibria

section FloorIndicator

/-- Floor indicator identity used in both Theorem `thm:main` and Theorem `thm:dual`: for a finite
sum of `n ≥ 2` terms `a j ∈ {-1, 0, 1}` with `a i = 0`, the floor
`⌊1/2 + (∑ j, a j) / (2 * (n - 1))⌋` equals `1` if `∀ j ≠ i, a j = 1`, and `0` otherwise. -/
theorem floor_half_add_sign_sum_eq_ite {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (a : Fin n → ℝ) (hai : a i = 0)
    (ha : ∀ j, a j = -1 ∨ a j = 0 ∨ a j = 1) :
    ⌊(1 : ℝ) / 2 + (∑ j : Fin n, a j) / (2 * ((n : ℝ) - 1))⌋ =
      if ∀ j : Fin n, j ≠ i → a j = 1 then (1 : ℤ) else 0 := by
  classical
  have hden : 0 < 2 * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsplit : ∑ j : Fin n, a j = ∑ j ∈ Finset.univ.erase i, a j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hai, zero_add]
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hcardR : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  split_ifs with hall
  · have hsum : ∑ j : Fin n, a j = (n : ℝ) - 1 := by
      rw [hsplit]
      calc
        ∑ j ∈ Finset.univ.erase i, a j = ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ hall j (Finset.ne_of_mem_erase hj)
        _ = ((Finset.univ.erase i).card : ℝ) := by simp
        _ = (n : ℝ) - 1 := hcardR
    have hval : (1 : ℝ) / 2 + (∑ j : Fin n, a j) / (2 * ((n : ℝ) - 1)) = 1 := by
      rw [hsum]
      have hne : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [hval, Int.floor_one]
  · push Not at hall
    obtain ⟨j₀, hj₀ne, hj₀⟩ := hall
    have hge_neg1 : ∀ j, (-1 : ℝ) ≤ a j := fun j ↦ by
      rcases ha j with h | h | h <;> linarith
    have hle_1 : ∀ j, a j ≤ (1 : ℝ) := fun j ↦ by
      rcases ha j with h | h | h <;> linarith
    have hj₀_le : a j₀ ≤ 0 := by
      rcases ha j₀ with h | h | h
      · linarith
      · linarith
      · exact absurd h hj₀
    have hlow : -((n : ℝ) - 1) ≤ ∑ j : Fin n, a j := by
      rw [hsplit]
      calc
        -((n : ℝ) - 1) = ∑ _j ∈ Finset.univ.erase i, (-1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardR]; ring
        _ ≤ ∑ j ∈ Finset.univ.erase i, a j :=
          Finset.sum_le_sum fun j _ ↦ hge_neg1 j
    have hhigh : ∑ j : Fin n, a j ≤ (n : ℝ) - 2 := by
      rw [hsplit]
      have hj₀mem : j₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ _⟩
      have h1 : ∑ j ∈ Finset.univ.erase i, a j =
          a j₀ + ∑ j ∈ (Finset.univ.erase i).erase j₀, a j :=
        (Finset.add_sum_erase _ _ hj₀mem).symm
      have h2 : ∑ j ∈ (Finset.univ.erase i).erase j₀, a j ≤
          ∑ _j ∈ (Finset.univ.erase i).erase j₀, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hle_1 j
      have hcard2 : (((Finset.univ.erase i).erase j₀).card : ℝ) = (n : ℝ) - 2 := by
        rw [Finset.card_erase_of_mem hj₀mem, hcard, Nat.cast_sub (by omega : 1 ≤ n - 1),
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      have h3 : ∑ _j ∈ (Finset.univ.erase i).erase j₀, (1 : ℝ) = (n : ℝ) - 2 := by
        simp [hcard2]
      linarith
    have h0 : 0 ≤ (1 : ℝ) / 2 + (∑ j : Fin n, a j) / (2 * ((n : ℝ) - 1)) := by
      have hdiv : -((1 : ℝ) / 2) ≤ (∑ j : Fin n, a j) / (2 * ((n : ℝ) - 1)) := by
        rw [le_div_iff₀ hden]; linarith
      linarith
    have hlt1 : (1 : ℝ) / 2 + (∑ j : Fin n, a j) / (2 * ((n : ℝ) - 1)) < 1 := by
      have hdiv : (∑ j : Fin n, a j) / (2 * ((n : ℝ) - 1)) < (1 : ℝ) / 2 := by
        rw [div_lt_iff₀ hden]; linarith
      linarith
    exact Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using hlt1⟩

end FloorIndicator

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem `thm:main`**: for any convex polytope `P` with `V ≥ 2` vertices enumerated by a
bijection `p : Fin V ≃ P.extremePoints ℝ` and center of mass `o`, the number `U(P)` of
nondegenerate unstable static equilibria is given by the exact floor sum over the vertex shadowing
matrix. This holds unconditionally without any genericity hypothesis. -/
theorem unstableEquilibriumCount_eq_sum_floor {P : Set E} (hP : IsPolytope P)
    {V : ℕ} (hV : 2 ≤ V) (o : E) (p : Fin V ≃ P.extremePoints ℝ) :
    (unstableEquilibriumCount P o : ℤ) =
      ∑ i : Fin V,
        ⌊(1 : ℝ) / 2 +
          (∑ j : Fin V,
            Real.sign ⟪vertexVec o (p i).1 - vertexVec o (p j).1,
              vertexVec o (p i).1⟫) / (2 * ((V : ℝ) - 1))⌋ := by
  classical
  have hterm : ∀ i : Fin V,
      ⌊(1 : ℝ) / 2 +
        (∑ j : Fin V,
          Real.sign ⟪vertexVec o (p i).1 - vertexVec o (p j).1,
            vertexVec o (p i).1⟫) / (2 * ((V : ℝ) - 1))⌋ =
        if IsUnstableEquilibrium P o (p i).1 then (1 : ℤ) else 0 := by
    intro i
    rw [floor_half_add_sign_sum_eq_ite hV i
      (fun j ↦ Real.sign ⟪vertexVec o (p i).1 - vertexVec o (p j).1, vertexVec o (p i).1⟫)
      (by simp) (fun j ↦ Real.sign_apply_eq _)]
    congr 1
    rw [propext_iff]
    rw [isUnstableEquilibrium_iff_forall_not_weakVertexShadows hP (p i).2]
    constructor
    · intro h w hw hwne hsh
      let j : Fin V := p.symm ⟨w, hw⟩
      have hjne : j ≠ i := fun heq ↦ hwne (by
        have := congrArg (fun k ↦ (p k).1) heq
        simpa [j] using this)
      have h1 : Real.sign ⟪vertexVec o (p i).1 - vertexVec o w, vertexVec o (p i).1⟫ = 1 := by
        simpa [j] using h j hjne
      have hpos : ¬ WeakVertexShadows (vertexVec o (p i).1) (vertexVec o w) := by
        rw [weakVertexShadows_iff, not_le]
        rcases lt_trichotomy ⟪vertexVec o (p i).1 - vertexVec o w, vertexVec o (p i).1⟫ 0 with
          hlt | heq | hgt
        · rw [Real.sign_of_neg hlt] at h1; norm_num at h1
        · rw [heq, Real.sign_zero] at h1; norm_num at h1
        · exact hgt
      exact hpos hsh
    · intro h j hji
      have hpne : (p j).1 ≠ (p i).1 := fun heq ↦ hji (p.injective (Subtype.ext heq))
      have hnot := h (p j).1 (p j).2 hpne
      rw [weakVertexShadows_iff, not_le] at hnot
      exact Real.sign_of_pos hnot
  simp_rw [hterm, Finset.sum_boole]
  rw [unstableEquilibriumCount_def]
  have hset : {v : E | IsUnstableEquilibrium P o v} =
      (fun i : Fin V ↦ (p i).1) '' {i : Fin V | IsUnstableEquilibrium P o (p i).1} := by
    ext v
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · intro hv
      exact ⟨p.symm ⟨v, hv.1⟩, by simpa using hv, by simp⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  have hinj : Function.Injective (fun i : Fin V ↦ (p i).1) :=
    Subtype.val_injective.comp p.injective
  rw [hset, Set.ncard_image_of_injective _ hinj]
  have hfin : ({i : Fin V | IsUnstableEquilibrium P o (p i).1}).ncard =
      (Finset.univ.filter fun i : Fin V ↦ IsUnstableEquilibrium P o (p i).1).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext i; simp
  rw [hfin]

end MainTheorem

/-! ### Concrete 3D witness and boundary-case counterexample for `README.md#formalization-notes` -/

section ConcreteWitnesses

/-- Vertices of a concrete non-degenerate 3D tetrahedron whose centroid is the origin, whose four
vertex norms are pairwise distinct (`1 < √2 < √6 < 3`), and whose first two vertices satisfy
`⟪r 0 - r 1, r 0⟫ = 0`, producing a degenerate unstable equilibrium at vertex `0`. -/
noncomputable def degenerateEquilibriumTetrahedronVerts :
    Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 0, 0]
  | 1 => WithLp.toLp 2 ![1, 1, 0]
  | 2 => WithLp.toLp 2 ![-1, 1, 2]
  | 3 => WithLp.toLp 2 ![-1, -2, -2]

/-- The convex hull of `degenerateEquilibriumTetrahedronVerts` in `ℝ³`. -/
noncomputable def degenerateEquilibriumTetrahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (Set.range degenerateEquilibriumTetrahedronVerts)

private lemma degenerateEquilibriumTetrahedron_affineIndependent :
    AffineIndependent ℝ degenerateEquilibriumTetrahedronVerts := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ k : Fin 3,
      (∑ i : {x : Fin 4 // x ≠ 0}, g i •
        (degenerateEquilibriumTetrahedronVerts i -ᵥ
          degenerateEquilibriumTetrahedronVerts 0)) k = 0 := by
    intro k; rw [hg]; rfl
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  simp only [huniv, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, Subtype.mk.injEq, Fin.reduceEq, or_self, not_false_eq_true,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vsub_eq_sub, PiLp.sub_apply,
    degenerateEquilibriumTetrahedronVerts, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  intro i
  rcases i with ⟨i, hi⟩
  fin_cases i
  · exact absurd rfl hi
  · change g ⟨1, by decide⟩ = 0; linarith
  · change g ⟨2, by decide⟩ = 0; linarith
  · change g ⟨3, by decide⟩ = 0; linarith

/-- The four vertices of `degenerateEquilibriumTetrahedron` are its exact extreme points, have
zero sum (centroid at `0 ∈ interior P`), and have pairwise distinct distances from `0`, yet vertex
`0` is strictly shadowed by no other vertex while failing to be a nondegenerate unstable
equilibrium. -/
theorem degenerateEquilibriumTetrahedron_witness :
    let v := degenerateEquilibriumTetrahedronVerts
    let P := degenerateEquilibriumTetrahedron
    IsPolytope P ∧
    P.extremePoints ℝ = Set.range v ∧
    (∑ i : Fin 4, v i) = 0 ∧
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P ∧
    (∀ i j : Fin 4, i ≠ j → ‖v i‖ ≠ ‖v j‖) ∧
    (∀ j : Fin 4, j ≠ 0 → ¬ VertexShadows (vertexVec 0 (v 0)) (vertexVec 0 (v j))) ∧
    IsWeakUnstableEquilibrium P 0 (v 0) ∧
    ¬ IsUnstableEquilibrium P 0 (v 0) := by
  classical
  dsimp only
  set v := degenerateEquilibriumTetrahedronVerts
  set P := degenerateEquilibriumTetrahedron
  have hind := degenerateEquilibriumTetrahedron_affineIndependent
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨v, hind⟩
  have hP_poly : IsPolytope P :=
    (isPolytope_and_nonempty_iff.mpr
      ⟨Finset.univ.image v, ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩, by
        simp [P, degenerateEquilibriumTetrahedron, v]⟩).1
  have hsum : ∑ i : Fin 4, v i = 0 := by
    ext k
    fin_cases k <;>
      simp [Fin.sum_univ_four, v, degenerateEquilibriumTetrahedronVerts]; norm_num
  have hext : P.extremePoints ℝ = Set.range v := by
    simpa [P, degenerateEquilibriumTetrahedron, Affine.Simplex.closedSimplex_def, s] using
      PaperLib.Convex.extremePoints_closedSimplex s
  have hfull : IsFullDimensional P := by
    rw [isFullDimensional_iff, show P = convexHull ℝ (Set.range v) from rfl,
      affineSpan_convexHull, ← AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨v 0, subset_affineSpan ℝ (Set.range v) ⟨0, rfl⟩⟩]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [direction_affineSpan, AffineIndependent.finrank_vectorSpan hind (Fintype.card_fin 4),
      finrank_euclideanSpace_fin]
  have hcent : HasCentroidAtOrigin P := by
    rw [hasCentroidAtOrigin_def]
    refine ⟨Finset.univ.image v, ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩,
      by rw [hext]; simp, ?_⟩
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _
        ⟨v 0, Finset.mem_image_of_mem v (Finset.mem_univ 0)⟩)]
    simp only [id_eq, Finset.centroidWeights_apply]
    rw [Finset.sum_image (fun a _ b _ hab ↦ hind.injective hab), ← Finset.smul_sum, hsum,
      smul_zero]
  have h0_int : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P :=
    (isPolytope_oneSidedPolar hP_poly hfull hcent).2.2.1
  have hnorm_sq : ∀ i : Fin 4, ‖v i‖ ^ 2 = ![(1 : ℝ), 2, 6, 9] i := by
    intro i
    fin_cases i <;>
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
        v, degenerateEquilibriumTetrahedronVerts, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num
  have hdist : ∀ i j : Fin 4, i ≠ j → ‖v i‖ ≠ ‖v j‖ := by
    intro i j hij heq
    have hsq : ‖v i‖ ^ 2 = ‖v j‖ ^ 2 := by rw [heq]
    rw [hnorm_sq i, hnorm_sq j] at hsq
    fin_cases i <;> fin_cases j <;> simp_all
  have hinner0 : ∀ j : Fin 4, j ≠ 0 →
      ¬ VertexShadows (vertexVec 0 (v 0)) (vertexVec 0 (v j)) := by
    intro j hj
    rw [vertexShadows_iff, vertexVec_zero, vertexVec_zero, EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases j
    · exact absurd rfl hj
    · simp only [Fin.sum_univ_three, dotProduct, PiLp.sub_apply, star_trivial,
        v, degenerateEquilibriumTetrahedronVerts, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
    · simp only [Fin.sum_univ_three, dotProduct, PiLp.sub_apply, star_trivial,
        v, degenerateEquilibriumTetrahedronVerts, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
    · simp only [Fin.sum_univ_three, dotProduct, PiLp.sub_apply, star_trivial,
        v, degenerateEquilibriumTetrahedronVerts, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  have hv0_ext : v 0 ∈ P.extremePoints ℝ := by rw [hext]; exact ⟨0, rfl⟩
  have hweak : IsWeakUnstableEquilibrium P 0 (v 0) := by
    rw [isWeakUnstableEquilibrium_iff_forall_not_vertexShadows hP_poly hv0_ext]
    intro w hw hwne
    rw [hext] at hw
    obtain ⟨j, rfl⟩ := hw
    exact hinner0 j (fun h0 ↦ hwne (congrArg v h0))
  have hnot_nondeg : ¬ IsUnstableEquilibrium P 0 (v 0) := by
    intro h
    have hv1P : v 1 ∈ P := subset_convexHull ℝ _ ⟨1, rfl⟩
    have hv1ne : v 1 ≠ v 0 := fun heq ↦ hdist 1 0 (by decide) (congrArg norm heq)
    have hlt := h.2 (v 1) hv1P hv1ne
    simp only [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, dotProduct, star_trivial, Real.norm_eq_abs, sq_abs,
      v, degenerateEquilibriumTetrahedronVerts, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hlt
    norm_num at hlt
  exact ⟨hP_poly, hext, hsum, h0_int, hdist, hinner0, hweak, hnot_nondeg⟩

end ConcreteWitnesses

end Papers.arxiv_2103_12769
