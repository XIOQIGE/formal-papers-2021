module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Tetrahedron has a
   3-vertex Quasigeodesic", arXiv:2109.07444, https://arxiv.org/abs/2109.07444. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Tetrahedron Face Angles, Curvature, and Boundary Quasigeodesics

This module formalizes the geometric definitions and preliminary lemmas for Euclidean tetrahedra
represented as `Affine.Simplex ℝ P 3`: the 12 face angles, vertex angle-defect curvature,
discrete Gauss–Bonnet identity, face failure at a vertex, the 3-vertex face-boundary
quasigeodesic condition, the strict spherical-triangle inequality for incident face angles,
and the curvature bound at a failing vertex.

## Main declarations

- `Papers.arxiv_2109_07444.faceAngle`: the interior angle of face `f` at vertex `v` (`v ≠ f`).
- `Papers.arxiv_2109_07444.faceAngle_add_faceAngle_add_faceAngle_eq_pi`: sum of the three angles
  of a triangular face equals `π`.
- `Papers.arxiv_2109_07444.faceAngle_lt_faceAngle_add_faceAngle`: strict triangle inequality among
  the three face angles incident to a vertex of a nondegenerate tetrahedron.
- `Papers.arxiv_2109_07444.vertexCurvature`: angle defect `2π - ∑_{f ≠ v} α(v, f)` at vertex `v`.
- `Papers.arxiv_2109_07444.sum_vertexCurvature_eq_four_pi`: discrete Gauss–Bonnet total curvature
  `∑_v ω(v) = 4π` on a tetrahedron.
- `Papers.arxiv_2109_07444.exteriorAngle`: sum of the two incident face angles at `v` outside
  face `f`.
- `Papers.arxiv_2109_07444.FaceFailsAt`: predicate that face `f` fails at vertex `v`
  (`exteriorAngle T f v > π`).
- `Papers.arxiv_2109_07444.IsFaceBoundaryQuasigeodesic`: predicate that the boundary `∂F` of face
  `f` is a simple closed 3-vertex quasigeodesic on the tetrahedron surface.
- `Papers.arxiv_2109_07444.vertexCurvature_lt_pi_of_faceFailsAt`: if face `f` fails at `v`, then
  `vertexCurvature T v < π`.

## Source correspondence

- Compiled source `Q3.tex` (`arXiv:2109.07444v2`), Sections 1–3:
  face-angle notation, vertex curvature (Section 2), Lemma 1, face failure
  at a vertex, and Lemma 2.
-/

public section

namespace Papers.arxiv_2109_07444

open EuclideanGeometry

section

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- For distinct `v, f : Fin 4`, the ordered pair of remaining indices in `Fin 4`. -/
def otherTwoIndices (v f : Fin 4) : Fin 4 × Fin 4 :=
  let s : Finset (Fin 4) := (Finset.univ.erase v).erase f
  if h : s.card = 2 then
    let e := s.orderEmbOfFin h
    (e 0, e 1)
  else
    (0, 0)

private lemma card_erase_erase_fin4 {v f : Fin 4} (hvf : v ≠ f) :
    ((Finset.univ.erase v).erase f).card = 2 := by
  have hf : f ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvf.symm, Finset.mem_univ f⟩
  rw [Finset.card_erase_of_mem hf, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

private lemma otherTwoIndices_spec {v f : Fin 4} (hvf : v ≠ f) :
    let p := otherTwoIndices v f
    p.1 ≠ v ∧ p.1 ≠ f ∧ p.2 ≠ v ∧ p.2 ≠ f ∧ p.1 ≠ p.2 := by
  have hcard : ((Finset.univ.erase v).erase f).card = 2 := card_erase_erase_fin4 hvf
  dsimp only [otherTwoIndices]
  split_ifs
  set e := ((Finset.univ.erase v).erase f).orderEmbOfFin hcard
  have h0 : e 0 ∈ (Finset.univ.erase v).erase f := Finset.orderEmbOfFin_mem _ hcard 0
  have h1 : e 1 ∈ (Finset.univ.erase v).erase f := Finset.orderEmbOfFin_mem _ hcard 1
  simp only [Finset.mem_erase] at h0 h1
  refine ⟨h0.2.1, h0.1, h1.2.1, h1.1, ?_⟩
  intro heq
  have : (0 : Fin 2) = 1 := e.injective heq
  exact absurd this (by decide)

private lemma pair_eq_or_swap {v f u w : Fin 4} (hvf : v ≠ f) (huv : u ≠ v) (huf : u ≠ f)
    (hwv : w ≠ v) (hwf : w ≠ f) (huw : u ≠ w) :
    (otherTwoIndices v f = (u, w)) ∨ (otherTwoIndices v f = (w, u)) := by
  obtain ⟨hp1v, hp1f, hp2v, hp2f, hp12⟩ := otherTwoIndices_spec hvf
  set p := otherTwoIndices v f
  have hmem : ∀ x : Fin 4, x ≠ v → x ≠ f → x = u ∨ x = w := by
    intro x hxv hxf
    fin_cases v <;> fin_cases f <;> fin_cases u <;> fin_cases w <;> fin_cases x <;>
      simp_all
  rcases hmem p.1 hp1v hp1f with h1 | h1 <;> rcases hmem p.2 hp2v hp2f with h2 | h2
  · exact absurd (h1.trans h2.symm) hp12
  · left; exact Prod.ext h1 h2
  · right; exact Prod.ext h1 h2
  · exact absurd (h1.trans h2.symm) hp12

/-- The interior face angle of tetrahedron `T` at vertex `v` in the face opposite `f` (`v ≠ f`),
measured in radians (`0` when `v = f`). -/
noncomputable def faceAngle (T : Affine.Simplex ℝ P 3) (v f : Fin 4) : ℝ :=
  if v = f then 0
  else
    let p := otherTwoIndices v f
    ∠ (T.points p.1) (T.points v) (T.points p.2)

@[simp]
theorem faceAngle_self (T : Affine.Simplex ℝ P 3) (v : Fin 4) :
    faceAngle T v v = 0 := by
  simp [faceAngle]

/-- Explicit angle formula for `faceAngle T v f` when `{v, f, u, w} = Fin 4` are mutually
distinct. -/
theorem faceAngle_eq_angle (T : Affine.Simplex ℝ P 3) {v f u w : Fin 4}
    (hvf : v ≠ f) (huv : u ≠ v) (huf : u ≠ f) (hwv : w ≠ v) (hwf : w ≠ f) (huw : u ≠ w) :
    faceAngle T v f = ∠ (T.points u) (T.points v) (T.points w) := by
  rw [faceAngle, ite_eq_right (fun h ↦ absurd h hvf)]
  rcases pair_eq_or_swap hvf huv huf hwv hwf huw with hp | hp
  · simp [hp]
  · simp [hp, angle_comm]

/-- `faceAngle` is invariant under affine isometries. -/
theorem faceAngle_map {V₂ : Type*} {P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [MetricSpace P₂] [NormedAddTorsor V₂ P₂] (T : Affine.Simplex ℝ P 3)
    (φ : P →ᵃⁱ[ℝ] P₂) (v f : Fin 4) :
    faceAngle (T.map φ.toAffineMap φ.injective) v f = faceAngle T v f := by
  by_cases hvf : v = f
  · subst hvf; simp
  · obtain ⟨hp1v, hp1f, hp2v, hp2f, hp12⟩ := otherTwoIndices_spec hvf
    rw [faceAngle_eq_angle _ hvf hp1v hp1f hp2v hp2f hp12,
      faceAngle_eq_angle _ hvf hp1v hp1f hp2v hp2f hp12]
    simp [Affine.Simplex.map_points, AffineIsometry.angle_map]

/-- Reindexing the vertices of `T` by a permutation `e : Fin 4 ≃ Fin 4` permutes `faceAngle`. -/
theorem faceAngle_reindex (T : Affine.Simplex ℝ P 3) (e : Fin 4 ≃ Fin 4) (v f : Fin 4) :
    faceAngle (T.reindex e) v f = faceAngle T (e.symm v) (e.symm f) := by
  by_cases hvf : v = f
  · subst hvf; simp
  · have hvf' : e.symm v ≠ e.symm f := e.symm.injective.ne hvf
    obtain ⟨hp1v, hp1f, hp2v, hp2f, hp12⟩ := otherTwoIndices_spec hvf
    rw [faceAngle_eq_angle _ hvf hp1v hp1f hp2v hp2f hp12,
      faceAngle_eq_angle _ hvf' (e.symm.injective.ne hp1v) (e.symm.injective.ne hp1f)
        (e.symm.injective.ne hp2v) (e.symm.injective.ne hp2f) (e.symm.injective.ne hp12)]
    simp [Affine.Simplex.reindex_points]

private lemma not_collinear_three_points (T : Affine.Simplex ℝ P 3) {u v w : Fin 4}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    ¬ Collinear ℝ ({T.points u, T.points v, T.points w} : Set P) := by
  have hind : AffineIndependent ℝ ![T.points u, T.points v, T.points w] := by
    have hcomp : AffineIndependent ℝ (T.points ∘ ![u, v, w]) := by
      refine T.independent.comp_embedding ⟨![u, v, w], ?_⟩
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [huv.symm, hvw.symm, huw.symm]
    convert hcomp using 1
    ext i
    fin_cases i <;> rfl
  rw [affineIndependent_iff_not_collinear_set] at hind
  exact hind

/-- Every face angle at a vertex of a face (`v ≠ f`) of a nondegenerate tetrahedron is strictly
positive. -/
theorem faceAngle_pos (T : Affine.Simplex ℝ P 3) {v f : Fin 4} (hvf : v ≠ f) :
    0 < faceAngle T v f := by
  obtain ⟨hp1v, hp1f, hp2v, hp2f, hp12⟩ := otherTwoIndices_spec hvf
  rw [faceAngle_eq_angle T hvf hp1v hp1f hp2v hp2f hp12]
  exact angle_pos_of_not_collinear (not_collinear_three_points T hp1v hp2v.symm hp12)

/-- Every face angle at a vertex of a face (`v ≠ f`) of a nondegenerate tetrahedron is strictly
less than `π`. -/
theorem faceAngle_lt_pi (T : Affine.Simplex ℝ P 3) {v f : Fin 4} (hvf : v ≠ f) :
    faceAngle T v f < Real.pi := by
  obtain ⟨hp1v, hp1f, hp2v, hp2f, hp12⟩ := otherTwoIndices_spec hvf
  rw [faceAngle_eq_angle T hvf hp1v hp1f hp2v hp2f hp12]
  exact angle_lt_pi_of_not_collinear (not_collinear_three_points T hp1v hp2v.symm hp12)

/-- The three interior angles of a triangular face `f` (`{v₁, v₂, v₃} = {v | v ≠ f}`) sum to
`π`. -/
theorem faceAngle_add_faceAngle_add_faceAngle_eq_pi (T : Affine.Simplex ℝ P 3)
    {f v₁ v₂ v₃ : Fin 4} (h1f : v₁ ≠ f) (h2f : v₂ ≠ f) (h3f : v₃ ≠ f)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    faceAngle T v₁ f + faceAngle T v₂ f + faceAngle T v₃ f = Real.pi := by
  rw [faceAngle_eq_angle T h1f h21 h2f h31 h3f h23,
    faceAngle_eq_angle T h2f h32 h3f h12 h1f h13.symm,
    faceAngle_eq_angle T h3f h13 h1f h23 h2f h12]
  have hp : T.points v₂ ≠ T.points v₁ := T.independent.injective.ne h12.symm
  have h := angle_add_angle_add_angle_eq_pi (T.points v₃) hp
  linarith [angle_comm (T.points v₂) (T.points v₁) (T.points v₃),
    angle_comm (T.points v₃) (T.points v₂) (T.points v₁),
    angle_comm (T.points v₁) (T.points v₃) (T.points v₂)]
where
  h21 := h12.symm
  h31 := h13.symm
  h32 := h23.symm

/-- Finset-sum form of the angle sum `∑_{v ≠ f} faceAngle T v f = π` for each face `f`. -/
theorem sum_faceAngle_face (T : Affine.Simplex ℝ P 3) (f : Fin 4) :
    ∑ v ∈ Finset.univ.erase f, faceAngle T v f = Real.pi := by
  fin_cases f
  · change ∑ v ∈ Finset.univ.erase (0 : Fin 4), faceAngle T v 0 = Real.pi
    have hset : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ← add_assoc]
    exact faceAngle_add_faceAngle_add_faceAngle_eq_pi T
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change ∑ v ∈ Finset.univ.erase (1 : Fin 4), faceAngle T v 1 = Real.pi
    have hset : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ← add_assoc]
    exact faceAngle_add_faceAngle_add_faceAngle_eq_pi T
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change ∑ v ∈ Finset.univ.erase (2 : Fin 4), faceAngle T v 2 = Real.pi
    have hset : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ← add_assoc]
    exact faceAngle_add_faceAngle_add_faceAngle_eq_pi T
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change ∑ v ∈ Finset.univ.erase (3 : Fin 4), faceAngle T v 3 = Real.pi
    have hset : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ← add_assoc]
    exact faceAngle_add_faceAngle_add_faceAngle_eq_pi T
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Strict spherical triangle inequality at a vertex**: for mutually distinct `v, f₁, f₂, f₃`,
the three face angles incident to vertex `v` satisfy `α(v, f₁) < α(v, f₂) + α(v, f₃)`. -/
theorem faceAngle_lt_faceAngle_add_faceAngle (T : Affine.Simplex ℝ P 3)
    {v f₁ f₂ f₃ : Fin 4} (hvf₁ : v ≠ f₁) (hvf₂ : v ≠ f₂) (hvf₃ : v ≠ f₃)
    (h12 : f₁ ≠ f₂) (h13 : f₁ ≠ f₃) (h23 : f₂ ≠ f₃) :
    faceAngle T v f₁ < faceAngle T v f₂ + faceAngle T v f₃ := by
  rw [faceAngle_eq_angle T hvf₁ hvf₂.symm h12.symm hvf₃.symm h13.symm h23,
    faceAngle_eq_angle T hvf₂ hvf₁.symm h12 hvf₃.symm h23.symm h13,
    faceAngle_eq_angle T hvf₃ hvf₁.symm h13 hvf₂.symm h23 h12,
    angle_comm (T.points f₁) (T.points v) (T.points f₂),
    add_comm]
  have hle : ∠ (T.points f₂) (T.points v) (T.points f₃) ≤
      ∠ (T.points f₂) (T.points v) (T.points f₁) +
      ∠ (T.points f₁) (T.points v) (T.points f₃) :=
    angle_le_angle_add_angle (T.points v) (T.points f₂) (T.points f₁) (T.points f₃)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hy : T.points f₁ -ᵥ T.points v ≠ 0 :=
    vsub_ne_zero.mpr (T.independent.injective.ne hvf₁.symm)
  simp only [EuclideanGeometry.angle] at heq
  rw [InnerProductGeometry.angle_eq_angle_add_angle_iff hy] at heq
  rcases heq with hpi | hspan
  · have hpi' : ∠ (T.points f₂) (T.points v) (T.points f₃) = Real.pi := hpi
    exact angle_ne_pi_of_not_collinear
      (not_collinear_three_points T hvf₂.symm hvf₃ h23) hpi'
  · rw [Submodule.mem_span_pair] at hspan
    rcases hspan with ⟨a, b, hab⟩
    have hpt : T.points f₁ =
        ((a : ℝ) • (T.points f₂ -ᵥ T.points v) +
        (b : ℝ) • (T.points f₃ -ᵥ T.points v)) +ᵥ T.points v := by
      simp only [NNReal.smul_def] at hab
      rw [hab, vsub_vadd]
    have hmem_span : T.points f₁ ∈ affineSpan ℝ (Set.range (T.faceOpposite f₁).points) := by
      rw [Affine.Simplex.range_faceOpposite_points]
      have hv_mem : T.points v ∈ affineSpan ℝ (T.points '' {f₁}ᶜ) :=
        subset_affineSpan ℝ _ ⟨v, hvf₁, rfl⟩
      have hf2_mem : T.points f₂ ∈ affineSpan ℝ (T.points '' {f₁}ᶜ) :=
        subset_affineSpan ℝ _ ⟨f₂, h12.symm, rfl⟩
      have hf3_mem : T.points f₃ ∈ affineSpan ℝ (T.points '' {f₁}ᶜ) :=
        subset_affineSpan ℝ _ ⟨f₃, h13.symm, rfl⟩
      rw [hpt]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (add_mem (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hf2_mem hv_mem))
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hf3_mem hv_mem)))
        hv_mem
    exact Affine.Simplex.points_notMem_affineSpan_faceOpposite T f₁ hmem_span

/-- **Weak triangle inequality at a vertex for arbitrary (possibly flat/degenerate) 4-tuples**:
for any 4 points `p : Fin 4 → P`, `∠ (p f₂) (p v) (p f₃) ≤ ∠ (p f₂) (p v) (p f₁) +
∠ (p f₁) (p v) (p f₃)`. -/
theorem angle_le_angle_add_angle_of_points (p : Fin 4 → P) (v f₁ f₂ f₃ : Fin 4) :
    ∠ (p f₂) (p v) (p f₃) ≤ ∠ (p f₂) (p v) (p f₁) + ∠ (p f₁) (p v) (p f₃) :=
  angle_le_angle_add_angle (p v) (p f₂) (p f₁) (p f₃)

/-- Vertex curvature (angle defect) `ω(v) = 2π - ∑_{f ≠ v} α(v, f)` at vertex `v` of `T`. -/
noncomputable def vertexCurvature (T : Affine.Simplex ℝ P 3) (v : Fin 4) : ℝ :=
  2 * Real.pi - ∑ f ∈ Finset.univ.erase v, faceAngle T v f

theorem vertexCurvature_def (T : Affine.Simplex ℝ P 3) (v : Fin 4) :
    vertexCurvature T v = 2 * Real.pi - ∑ f ∈ Finset.univ.erase v, faceAngle T v f := by
  rw [vertexCurvature]

/-- Explicit 3-term formula for `vertexCurvature T v` when `{v, f₁, f₂, f₃} = Fin 4`. -/
theorem vertexCurvature_eq (T : Affine.Simplex ℝ P 3) {v f₁ f₂ f₃ : Fin 4}
    (hvf₁ : v ≠ f₁) (hvf₂ : v ≠ f₂) (hvf₃ : v ≠ f₃)
    (h12 : f₁ ≠ f₂) (h13 : f₁ ≠ f₃) (h23 : f₂ ≠ f₃) :
    vertexCurvature T v =
      2 * Real.pi - (faceAngle T v f₁ + faceAngle T v f₂ + faceAngle T v f₃) := by
  have hset : Finset.univ.erase v = {f₁, f₂, f₃} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases v <;> fin_cases f₁ <;> fin_cases f₂ <;> fin_cases f₃ <;> fin_cases x <;>
      simp_all
  have hnotmem : f₁ ∉ ({f₂, f₃} : Finset (Fin 4)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13⟩
  rw [vertexCurvature_def, hset, Finset.sum_insert hnotmem,
    Finset.sum_insert (Finset.notMem_singleton.mpr h23), Finset.sum_singleton, ← add_assoc]

/-- **Discrete Gauss–Bonnet theorem for a tetrahedron**: the sum of the four vertex curvatures
equals `4π`. -/
theorem sum_vertexCurvature_eq_four_pi (T : Affine.Simplex ℝ P 3) :
    ∑ v : Fin 4, vertexCurvature T v = 4 * Real.pi := by
  simp only [vertexCurvature_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hswap :
      ∑ v : Fin 4, ∑ f ∈ Finset.univ.erase v, faceAngle T v f =
      ∑ f : Fin 4, ∑ v ∈ Finset.univ.erase f, faceAngle T v f := by
    have h1 : ∀ v : Fin 4, ∑ f ∈ Finset.univ.erase v, faceAngle T v f =
        ∑ f : Fin 4, faceAngle T v f := fun v ↦ by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ v), faceAngle_self, sub_zero]
    have h2 : ∀ f : Fin 4, ∑ v ∈ Finset.univ.erase f, faceAngle T v f =
        ∑ v : Fin 4, faceAngle T v f := fun f ↦ by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ f), faceAngle_self, sub_zero]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [hswap]
  simp only [sum_faceAngle_face, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The exterior angle of face `f` at vertex `v` (`v ≠ f`), defined as the sum of the two
incident face angles at `v` not belonging to face `f`. -/
noncomputable def exteriorAngle (T : Affine.Simplex ℝ P 3) (f v : Fin 4) : ℝ :=
  ∑ g ∈ (Finset.univ.erase v).erase f, faceAngle T v g

theorem exteriorAngle_def (T : Affine.Simplex ℝ P 3) (f v : Fin 4) :
    exteriorAngle T f v = ∑ g ∈ (Finset.univ.erase v).erase f, faceAngle T v g := by
  rw [exteriorAngle]

/-- Explicit 2-term formula for `exteriorAngle T f v` when `{v, f, g₁, g₂} = Fin 4`. -/
theorem exteriorAngle_eq (T : Affine.Simplex ℝ P 3) {v f g₁ g₂ : Fin 4}
    (hvf : v ≠ f) (hvg₁ : v ≠ g₁) (hvg₂ : v ≠ g₂)
    (hfg₁ : f ≠ g₁) (hfg₂ : f ≠ g₂) (hg₁₂ : g₁ ≠ g₂) :
    exteriorAngle T f v = faceAngle T v g₁ + faceAngle T v g₂ := by
  have hset : (Finset.univ.erase v).erase f = {g₁, g₂} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases v <;> fin_cases f <;> fin_cases g₁ <;> fin_cases g₂ <;> fin_cases x <;>
      simp_all
  rw [exteriorAngle_def, hset, Finset.sum_insert (Finset.notMem_singleton.mpr hg₁₂),
    Finset.sum_singleton]

/-- Face `f` *fails at vertex `v`* if `v` is a vertex of face `f` (`v ≠ f`) and the two face
angles incident to `v` outside face `f` sum to strictly more than `π`. -/
def FaceFailsAt (T : Affine.Simplex ℝ P 3) (f v : Fin 4) : Prop :=
  v ≠ f ∧ Real.pi < exteriorAngle T f v

@[simp]
theorem faceFailsAt_iff (T : Affine.Simplex ℝ P 3) (f v : Fin 4) :
    FaceFailsAt T f v ↔ v ≠ f ∧ Real.pi < exteriorAngle T f v :=
  Iff.rfl

/-- The boundary `∂F` of face `f` is a simple closed 3-vertex quasigeodesic on the polyhedral
surface of `T`: along the three edges of `f`, both left and right surface angles equal `π ≤ π`,
and at each of the three vertices `v ≠ f` of `f`, both the interior face angle
`faceAngle T v f ≤ π` and the exterior side angle `exteriorAngle T f v ≤ π` hold. -/
def IsFaceBoundaryQuasigeodesic (T : Affine.Simplex ℝ P 3) (f : Fin 4) : Prop :=
  ∀ v : Fin 4, v ≠ f → faceAngle T v f ≤ Real.pi ∧ exteriorAngle T f v ≤ Real.pi

/-- Equivalence between the two-sided quasigeodesic condition on `∂F` and the exterior-angle
bound `exteriorAngle T f v ≤ π` at every vertex `v ≠ f`. -/
theorem isFaceBoundaryQuasigeodesic_iff_forall_exteriorAngle_le_pi
    (T : Affine.Simplex ℝ P 3) (f : Fin 4) :
    IsFaceBoundaryQuasigeodesic T f ↔ ∀ v : Fin 4, v ≠ f → exteriorAngle T f v ≤ Real.pi := by
  refine ⟨fun h v hv ↦ (h v hv).2, fun h v hv ↦ ⟨le_of_lt (faceAngle_lt_pi T hv), h v hv⟩⟩

/-- Equivalence between `∂F` being a 3-vertex quasigeodesic and no vertex `v` of `f` failing. -/
theorem isFaceBoundaryQuasigeodesic_iff_not_exists_faceFailsAt
    (T : Affine.Simplex ℝ P 3) (f : Fin 4) :
    IsFaceBoundaryQuasigeodesic T f ↔ ¬ ∃ v : Fin 4, FaceFailsAt T f v := by
  rw [isFaceBoundaryQuasigeodesic_iff_forall_exteriorAngle_le_pi]
  simp [FaceFailsAt]

/-- **Curvature bound at a failing vertex**: if face `f` fails at vertex `v`, then the vertex
curvature at `v` satisfies `vertexCurvature T v < π`. -/
theorem vertexCurvature_lt_pi_of_faceFailsAt (T : Affine.Simplex ℝ P 3) {f v : Fin 4}
    (hfail : FaceFailsAt T f v) :
    vertexCurvature T v < Real.pi := by
  obtain ⟨hvf, hext⟩ := hfail
  have hmem : f ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvf.symm, Finset.mem_univ f⟩
  have hsplit : ∑ g ∈ Finset.univ.erase v, faceAngle T v g =
      faceAngle T v f + exteriorAngle T f v := by
    rw [exteriorAngle_def, ← Finset.add_sum_erase _ _ hmem]
  have hpos : 0 < faceAngle T v f := faceAngle_pos T hvf
  rw [vertexCurvature_def, hsplit]
  linarith

end

end Papers.arxiv_2109_07444

end
