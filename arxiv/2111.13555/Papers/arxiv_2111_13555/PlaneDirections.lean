module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oksana Firman and Joachim Spoerhase, "Hypergraph Representation via Axis-Aligned Point-Subspace
Cover", arXiv:2111.13555 (v4), https://arxiv.org/abs/2111.13555 (DOI: 10.46298/dmtcs.11676).
Original paper copyright (c) 2021 Oksana Firman and Joachim Spoerhase, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.Hypergraph.BergePath
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Plane Many-Directions Representations

Formalization of Section 4.2 ("Plane Many-Directions Representations") of Oksana Firman and
Joachim Spoerhase, *Hypergraph Representation via Axis-Aligned Point-Subspace Cover*,
`arXiv:2111.13555v4` (`dmtcs-poin-line-covering.tex`). Covers planar `k`-directions point-line
cover hypergraphs over
`AffineSubspace ℝ (Fin 2 → ℝ)`, almost-sure faithful planar embedding of axis-aligned instances in
`ℝ^d` under random `[0, 1]^{2 × d}` matrices, and direction sensitivity on `4` points and `6`
directions.

## Main declarations

- **Planar `k`-directions hypergraphs**: `dirOfVec`, `mk'_eq_mk'_iff`, `dirOfVec_eq_iff`,
  `sub_mem_dirOfVec_iff`, `finrank_dirOfVec`, `planeDirEdge`, `planeDirHypergraph`,
  `planeDirPart`, `planeDirEdge_injective`, `planeDirHypergraph_size`.
- **Random matrix projection (`ℝ^d` to `ℝ^2`)**: `coordLineDir`, `coordLineEdge`,
  `coordLineHypergraph`, `coordLinePart`, `unitCubeMatrixMeasure`,
  `isProbabilityMeasure_unitCubeMatrixMeasure`, `unitCubeMatrixMeasure_mulVec_eq_zero`,
  `unitCubeMatrixMeasure_det_mulVec_eq_zero`, `ae_injective_mulVec_of_finset`,
  `ae_distinct_basis_directions`, `ae_axis_line_projection_preserves_incidence`,
  `unitCubeMatrixMeasure_ae_plane_representation`, `exists_unitCubeMatrix_plane_representation`.
- **Direction sensitivity (`4` points, `6` directions)**: `k4GoodVecs`, `k4GoodDirs`, `k4BadVecs`,
  `k4BadDirs`, `k4GoodDirs_injective`, `k4BadDirs_injective`, `k4GoodPoints`, `k4GoodPoints_card`,
  `k4Good_every_pair_collinear`, `k4Good_part_ncard`, `not_exists_partite_iso_k4BadDirs`.

## Source correspondence

- `dmtcs-poin-line-covering.tex` (Section 4.2, "Plane Many-Directions Representations"):
  - Random `[0, 1]^{2 × d}` projection: `unitCubeMatrixMeasure_ae_plane_representation`,
    `exists_unitCubeMatrix_plane_representation`.
  - Direction sensitivity (`\label{fig:k4}`): `k4GoodPoints`, `k4Good_every_pair_collinear`,
    `not_exists_partite_iso_k4BadDirs`.
-/

@[expose] public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2111_13555

section PlaneDirectionHypergraphs

/-- The 1-dimensional linear subspace (or `⊥` when `v = 0`) of `ℝ^2` spanned by `v`. -/
def dirOfVec (v : Fin 2 → ℝ) : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {v}
lemma dirOfVec_def (v : Fin 2 → ℝ) : dirOfVec v = Submodule.span ℝ {v} := rfl

/-- Negating a direction vector preserves its generated subspace. -/
@[simp] theorem dirOfVec_neg (v : Fin 2 → ℝ) : dirOfVec (-v) = dirOfVec v := by
  ext w; simp only [dirOfVec_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨-c, by simpa [neg_smul] using hc⟩, fun ⟨c, hc⟩ ↦ ⟨-c, by simpa using hc⟩⟩

/-- Membership of a vector in `dirOfVec v` (`v ≠ 0`) characterized by vanishing 2D determinant. -/
theorem mem_dirOfVec_iff {v w : Fin 2 → ℝ} (hv : v ≠ 0) :
    w ∈ dirOfVec v ↔ w 0 * v 1 - w 1 * v 0 = 0 := by
  rw [dirOfVec_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp only [Pi.smul_apply, smul_eq_mul]; ring, fun hdet ↦ ?_⟩
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext fun i ↦ by fin_cases i <;> simp [h])
  rcases hv' with hv0 | hv1
  · refine ⟨w 0 / v 0, funext (Fin.forall_fin_two.mpr ⟨by simp [hv0], ?_⟩)⟩
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hv0]; linarith
  · refine ⟨w 1 / v 1, funext (Fin.forall_fin_two.mpr ⟨?_, by simp [hv1]⟩)⟩
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hv1]; linarith

/-- Two nonzero direction vectors generate the same subspace iff their 2D cross product vanishes. -/
theorem dirOfVec_eq_iff {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    dirOfVec u = dirOfVec v ↔ u 0 * v 1 - u 1 * v 0 = 0 :=
  ⟨fun h ↦ (mem_dirOfVec_iff hv).mp (h ▸ Submodule.subset_span (Set.mem_singleton u)),
    fun hdet ↦ le_antisymm
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((mem_dirOfVec_iff hv).mpr hdet)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ((mem_dirOfVec_iff hu).mpr (by linarith))))⟩

/-- Characterization of `q - p ∈ dirOfVec v` for a nonzero vector `v : Fin 2 → ℝ`. -/
theorem sub_mem_dirOfVec_iff {v : Fin 2 → ℝ} (hv : v ≠ 0) (p q : Fin 2 → ℝ) :
    q - p ∈ dirOfVec v ↔ (q 0 - p 0) * v 1 - (q 1 - p 1) * v 0 = 0 := by
  simpa using mem_dirOfVec_iff (w := q - p) hv
/-- Every nonzero vector in `ℝ^2` generates a 1-dimensional subspace. -/
theorem finrank_dirOfVec {v : Fin 2 → ℝ} (hv : v ≠ 0) : Module.finrank ℝ (dirOfVec v) = 1 :=
  finrank_span_singleton hv

/-- Two affine subspaces constructed via `AffineSubspace.mk'` coincide iff they have the same
direction and the difference of their base points lies in that direction. -/
theorem mk'_eq_mk'_iff {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (p q : V) (D₁ D₂ : Submodule R V) :
    AffineSubspace.mk' p D₁ = AffineSubspace.mk' q D₂ ↔ D₁ = D₂ ∧ q - p ∈ D₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨hD, hq⟩ ↦ ?_⟩
  · have hq : q ∈ AffineSubspace.mk' p D₁ := h ▸ AffineSubspace.self_mem_mk' q D₂
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hq
    exact ⟨by simpa using congrArg AffineSubspace.direction h, hq⟩
  · subst hD; have hq' : q ∈ AffineSubspace.mk' p D₁ := by rwa [AffineSubspace.mem_mk', vsub_eq_sub]
    simpa using (AffineSubspace.mk'_eq hq').symm

/-- The hyperedge of `k` lines through `p : Fin 2 → ℝ` in directions `dirs`. -/
def planeDirEdge {k : ℕ} (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)) (p : Fin 2 → ℝ) :
    Set (AffineSubspace ℝ (Fin 2 → ℝ)) := Set.range fun i : Fin k ↦ AffineSubspace.mk' p (dirs i)
lemma planeDirEdge_def {k : ℕ} (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)) (p : Fin 2 → ℝ) :
    planeDirEdge dirs p = Set.range fun i : Fin k ↦ AffineSubspace.mk' p (dirs i) := rfl
@[simp, grind =] theorem mem_planeDirEdge_iff {k : ℕ} (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ))
    (p : Fin 2 → ℝ) (L : AffineSubspace ℝ (Fin 2 → ℝ)) :
    L ∈ planeDirEdge dirs p ↔ ∃ i : Fin k, L = AffineSubspace.mk' p (dirs i) := by
  simp [planeDirEdge_def, eq_comm]
/-- The planar `k`-directions point-line cover hypergraph associated to `P : Finset (Fin 2 → ℝ)`
and `k` directions `dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)`. -/
def planeDirHypergraph {k : ℕ} (P : Finset (Fin 2 → ℝ))
    (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)) : Hypergraph (AffineSubspace ℝ (Fin 2 → ℝ)) where
  vertexSet := ⋃ p ∈ (P : Set (Fin 2 → ℝ)), planeDirEdge dirs p
  edgeSet := (planeDirEdge dirs) '' (P : Set (Fin 2 → ℝ))
  subset_vertexSet_of_mem_edgeSet' := by rintro _ ⟨_, hp, rfl⟩ _ hL; exact Set.mem_biUnion hp hL
@[simp] theorem planeDirHypergraph_vertexSet {k : ℕ} (P : Finset (Fin 2 → ℝ))
    (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)) :
    V(planeDirHypergraph P dirs) = ⋃ p ∈ (P : Set (Fin 2 → ℝ)), planeDirEdge dirs p := rfl
@[simp] theorem planeDirHypergraph_edgeSet {k : ℕ} (P : Finset (Fin 2 → ℝ))
    (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)) :
    E(planeDirHypergraph P dirs) = (planeDirEdge dirs) '' (P : Set (Fin 2 → ℝ)) := rfl
/-- The `i`-th direction part of `planeDirHypergraph P dirs`. -/
def planeDirPart {k : ℕ} (P : Finset (Fin 2 → ℝ)) (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ))
    (i : Fin k) : Set (AffineSubspace ℝ (Fin 2 → ℝ)) :=
  {L | ∃ p ∈ P, L = AffineSubspace.mk' p (dirs i)}
lemma planeDirPart_def {k : ℕ} (P : Finset (Fin 2 → ℝ))
    (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)) (i : Fin k) :
    planeDirPart P dirs i = {L | ∃ p ∈ P, L = AffineSubspace.mk' p (dirs i)} := rfl
@[simp, grind =] theorem mem_planeDirPart_iff {k : ℕ} (P : Finset (Fin 2 → ℝ))
    (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)) (i : Fin k) (L : AffineSubspace ℝ (Fin 2 → ℝ)) :
    L ∈ planeDirPart P dirs i ↔ ∃ p ∈ P, L = AffineSubspace.mk' p (dirs i) := Iff.rfl

/-- The direction parts cover the vertex set of `planeDirHypergraph P dirs`. -/
theorem iUnion_planeDirPart {k : ℕ} (P : Finset (Fin 2 → ℝ))
    (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)) :
    (⋃ i : Fin k, planeDirPart P dirs i) = V(planeDirHypergraph P dirs) := by
  ext L; simp only [Set.mem_iUnion, mem_planeDirPart_iff, planeDirHypergraph_vertexSet,
    Finset.mem_coe, mem_planeDirEdge_iff]
  exact ⟨fun ⟨i, p, hp, hL⟩ ↦ ⟨p, hp, i, hL⟩, fun ⟨p, hp, i, hL⟩ ↦ ⟨i, p, hp, hL⟩⟩
/-- When `dirs` is injective, the direction parts `planeDirPart P dirs i` are pairwise disjoint. -/
theorem pairwise_disjoint_planeDirPart {k : ℕ} (P : Finset (Fin 2 → ℝ))
    {dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)} (h_inj : Function.Injective dirs) :
    Pairwise (Function.onFun Disjoint (planeDirPart P dirs)) := fun i j hij ↦ by
  rw [Function.onFun, Set.disjoint_left]; rintro L ⟨p, -, rfl⟩ ⟨q, -, hL⟩
  exact hij (h_inj ((mk'_eq_mk'_iff p q (dirs i) (dirs j)).mp hL).1)
private lemma eq_zero_of_mem_inf_finrank_one {R V : Type*} [DivisionRing R] [AddCommGroup V]
    [Module R V] {D₁ D₂ : Submodule R V} (h1 : Module.finrank R D₁ = 1)
    (h2 : Module.finrank R D₂ = 1) (hne : D₁ ≠ D₂) {w : V} (hw1 : w ∈ D₁) (hw2 : w ∈ D₂) :
    w = 0 := by
  by_contra hw0
  exact hne ((eq_span_singleton_of_mem_of_finrank_eq_one h1 hw1 hw0).trans
    (eq_span_singleton_of_mem_of_finrank_eq_one h2 hw2 hw0).symm)
/-- When `2 ≤ k` and `dirs` injects into 1-dimensional subspaces of `ℝ^2`, distinct points have
distinct hyperedges `planeDirEdge dirs p`. -/
theorem planeDirEdge_injective {k : ℕ} (hk : 2 ≤ k)
    {dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)} (h_inj : Function.Injective dirs)
    (h_dim : ∀ i, Module.finrank ℝ (dirs i) = 1) : Function.Injective (planeDirEdge dirs) := by
  intro p q hpq
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨j₀, hj₀⟩ := (mem_planeDirEdge_iff dirs q _).mp
    (hpq ▸ (mem_planeDirEdge_iff dirs p _).mpr ⟨i₀, rfl⟩)
  obtain ⟨j₁, hj₁⟩ := (mem_planeDirEdge_iff dirs q _).mp
    (hpq ▸ (mem_planeDirEdge_iff dirs p _).mpr ⟨i₁, rfl⟩)
  exact (sub_eq_zero.mp (eq_zero_of_mem_inf_finrank_one (h_dim i₀) (h_dim i₁)
    (fun h ↦ hi_ne (h_inj h)) ((mk'_eq_mk'_iff p q (dirs i₀) (dirs j₀)).mp hj₀).2
    ((mk'_eq_mk'_iff p q (dirs i₁) (dirs j₁)).mp hj₁).2)).symm
/-- When `2 ≤ k`, `Function.Injective dirs`, and every `dirs i` is 1-dimensional,
`planeDirHypergraph P dirs` has size `P.card`. -/
theorem planeDirHypergraph_size {k : ℕ} (hk : 2 ≤ k) (P : Finset (Fin 2 → ℝ))
    {dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)} (h_inj : Function.Injective dirs)
    (h_dim : ∀ i, Module.finrank ℝ (dirs i) = 1) : (planeDirHypergraph P dirs).size = P.card := by
  rw [Hypergraph.size_def, planeDirHypergraph_edgeSet,
    Set.ncard_image_of_injective _ (planeDirEdge_injective hk h_inj h_dim), Set.ncard_coe_finset]
end PlaneDirectionHypergraphs

section RandomMatrixProjection

/-- The 1-dimensional coordinate-axis subspace of `ℝ^d` spanned by `Pi.single i 1`. -/
def coordLineDir (d : ℕ) (i : Fin d) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ {Pi.single i (1 : ℝ)}
lemma coordLineDir_def (d : ℕ) (i : Fin d) :
    coordLineDir d i = Submodule.span ℝ {Pi.single i (1 : ℝ)} := rfl
/-- Distinct coordinate indices give distinct 1-dimensional subspaces in `ℝ^d`. -/
theorem coordLineDir_injective (d : ℕ) : Function.Injective (coordLineDir d) := by
  intro i j hij; by_contra hne
  have hmem : Pi.single i (1 : ℝ) ∈ coordLineDir d j :=
    hij ▸ Submodule.subset_span (Set.mem_singleton _)
  rw [coordLineDir_def, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem; have hval := congr_fun hc i; simp [hne] at hval

/-- Characterization of `q - p ∈ coordLineDir d i`: all coordinates other than `i` agree. -/
theorem sub_mem_coordLineDir_iff {d : ℕ} (i : Fin d) (p q : Fin d → ℝ) :
    q - p ∈ coordLineDir d i ↔ ∀ j : Fin d, j ≠ i → q j = p j := by
  rw [coordLineDir_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ j hj ↦ ?_, fun h ↦ ⟨q i - p i, funext fun j ↦ by
      by_cases hj : j = i <;> simp [hj, h _]⟩⟩
  have hval := congr_fun hc j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, hj, ↓reduceIte, mul_zero,
    Pi.sub_apply] at hval
  exact sub_eq_zero.mp hval.symm

/-- The hyperedge of `d` axis-parallel lines passing through `p : Fin d → ℝ`. -/
def coordLineEdge {d : ℕ} (p : Fin d → ℝ) : Set (AffineSubspace ℝ (Fin d → ℝ)) :=
  Set.range fun i : Fin d ↦ AffineSubspace.mk' p (coordLineDir d i)
@[simp, grind =] theorem mem_coordLineEdge_iff {d : ℕ} (p : Fin d → ℝ)
    (L : AffineSubspace ℝ (Fin d → ℝ)) :
    L ∈ coordLineEdge p ↔ ∃ i : Fin d, L = AffineSubspace.mk' p (coordLineDir d i) := by
  simp [coordLineEdge, eq_comm]
/-- The axis-aligned point-line cover hypergraph associated to `P : Finset (Fin d → ℝ)`. -/
def coordLineHypergraph {d : ℕ} (P : Finset (Fin d → ℝ)) :
    Hypergraph (AffineSubspace ℝ (Fin d → ℝ)) where
  vertexSet := ⋃ p ∈ (P : Set (Fin d → ℝ)), coordLineEdge p
  edgeSet := coordLineEdge '' (P : Set (Fin d → ℝ))
  subset_vertexSet_of_mem_edgeSet' := by rintro _ ⟨_, hp, rfl⟩ _ hL; exact Set.mem_biUnion hp hL
@[simp] theorem coordLineHypergraph_vertexSet {d : ℕ} (P : Finset (Fin d → ℝ)) :
    V(coordLineHypergraph P) = ⋃ p ∈ (P : Set (Fin d → ℝ)), coordLineEdge p := rfl
@[simp] theorem coordLineHypergraph_edgeSet {d : ℕ} (P : Finset (Fin d → ℝ)) :
    E(coordLineHypergraph P) = coordLineEdge '' (P : Set (Fin d → ℝ)) := rfl
/-- The `i`-th coordinate-direction part of `coordLineHypergraph P`. -/
def coordLinePart {d : ℕ} (P : Finset (Fin d → ℝ)) (i : Fin d) :
    Set (AffineSubspace ℝ (Fin d → ℝ)) :=
  {L | ∃ p ∈ P, L = AffineSubspace.mk' p (coordLineDir d i)}
@[simp, grind =] theorem mem_coordLinePart_iff {d : ℕ} (P : Finset (Fin d → ℝ)) (i : Fin d)
    (L : AffineSubspace ℝ (Fin d → ℝ)) :
    L ∈ coordLinePart P i ↔ ∃ p ∈ P, L = AffineSubspace.mk' p (coordLineDir d i) := Iff.rfl

/-- The uniform probability measure on `[0, 1]^{2 × d} ⊆ Matrix (Fin 2) (Fin d) ℝ`. -/
noncomputable def unitCubeMatrixMeasure (d : ℕ) :
    MeasureTheory.Measure (Matrix (Fin 2) (Fin d) ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin 2 ↦
    MeasureTheory.Measure.pi fun _ : Fin d ↦ MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
/-- `unitCubeMatrixMeasure d` is a probability measure on `Matrix (Fin 2) (Fin d) ℝ`. -/
theorem isProbabilityMeasure_unitCubeMatrixMeasure (d : ℕ) :
    MeasureTheory.IsProbabilityMeasure (unitCubeMatrixMeasure d) := by
  have : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [MeasureTheory.Measure.restrict_apply, Real.volume_Icc]⟩
  exact MeasureTheory.Measure.pi.instIsProbabilityMeasure _
private lemma unitCubeMatrixMeasure_eq_restrict (d : ℕ) :
    unitCubeMatrixMeasure d =
      (MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → Fin d → ℝ)).restrict
        (Set.univ.pi fun _ : Fin 2 ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
  have hrow : (MeasureTheory.Measure.pi fun _ : Fin d ↦
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) =
      (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)).restrict
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    rw [MeasureTheory.volume_pi, ← MeasureTheory.Measure.restrict_pi_pi]
  have h1 : unitCubeMatrixMeasure d = MeasureTheory.Measure.pi fun _ : Fin 2 ↦
      (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)).restrict
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    simp only [unitCubeMatrixMeasure, hrow]; rfl
  rw [h1, ← MeasureTheory.Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]
private lemma unitCubeMatrixMeasure_le_volume (d : ℕ) (s : Set (Matrix (Fin 2) (Fin d) ℝ)) :
    unitCubeMatrixMeasure d s ≤
      (MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → Fin d → ℝ)) s := by
  rw [unitCubeMatrixMeasure_eq_restrict]; exact MeasureTheory.Measure.restrict_le_self s
/-- Almost surely under `unitCubeMatrixMeasure d`, every entry of `M` lies in `[0, 1]`. -/
theorem unitCubeMatrixMeasure_ae_mem_unitCube (d : ℕ) :
    ∀ᵐ M ∂unitCubeMatrixMeasure d, ∀ (i : Fin 2) (j : Fin d), M i j ∈ Set.Icc (0 : ℝ) 1 := by
  let cube : Set (Fin 2 → Fin d → ℝ) :=
    Set.univ.pi fun _ : Fin 2 ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  have hae := MeasureTheory.ae_restrict_mem
    (μ := (MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → Fin d → ℝ)))
    (s := cube) (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  rw [← unitCubeMatrixMeasure_eq_restrict] at hae
  filter_upwards [hae] with M hM i j using (hM i (Set.mem_univ i)) j (Set.mem_univ j)

private lemma volume_dotProduct_eq_zero {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)) {r | r ⬝ᵥ v = 0} = 0 := by
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun r ↦ r ⬝ᵥ v, map_add' := fun r₁ r₂ ↦ add_dotProduct r₁ r₂ v,
      map_smul' := fun c r ↦ by simp [smul_dotProduct] }
  obtain ⟨j, hj⟩ : ∃ j : Fin d, v j ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  have hker : LinearMap.ker φ ≠ ⊤ := fun htop ↦ by
    have hmem : Pi.single j (1 : ℝ) ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmem
    exact hj hmem
  exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker φ) hker

/-- For any nonzero vector `v : Fin d → ℝ`, the set `{M | M.mulVec v = 0}` has measure `0` under
`unitCubeMatrixMeasure d`. -/
theorem unitCubeMatrixMeasure_mulVec_eq_zero {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) :
    unitCubeMatrixMeasure d {M | M.mulVec v = 0} = 0 := by
  let S : Set (Fin d → ℝ) := {r | r ⬝ᵥ v = 0}
  have hS_meas : MeasurableSet S := (isClosed_singleton.preimage
    (by simp only [dotProduct]; fun_prop : Continuous fun r : Fin d → ℝ ↦ r ⬝ᵥ v)).measurableSet
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Fin d → ℝ)
  have hmp := MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ Fin d → ℝ)
  rw [MeasureTheory.Measure.volume_eq_prod] at hmp
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → Fin d → ℝ))
      (e ⁻¹' (S ×ˢ Set.univ)) = 0 := by
    rw [hmp.measure_preimage (hS_meas.prod MeasurableSet.univ).nullMeasurableSet,
      MeasureTheory.Measure.prod_prod, volume_dotProduct_eq_zero hv, zero_mul]
  have hsub : {M : Matrix (Fin 2) (Fin d) ℝ | M.mulVec v = 0} ⊆ e ⁻¹' (S ×ˢ Set.univ) :=
    fun M hM ↦ ⟨by change M 0 ⬝ᵥ v = 0; exact congr_fun hM 0, trivial⟩
  exact le_antisymm
    ((unitCubeMatrixMeasure_le_volume d _).trans ((MeasureTheory.measure_mono hsub).trans hvol.le))
    (by positivity)

/-- For any two linearly independent vectors `v, w : Fin d → ℝ`, the set of matrices `M` where
`M *ᵥ v` and `M *ᵥ w` are collinear has measure `0` under `unitCubeMatrixMeasure d`. -/
theorem unitCubeMatrixMeasure_det_mulVec_eq_zero {d : ℕ} {v w : Fin d → ℝ}
    (hvw : LinearIndependent ℝ ![v, w]) :
    unitCubeMatrixMeasure d
      {M | (M.mulVec v) 0 * (M.mulVec w) 1 - (M.mulVec v) 1 * (M.mulVec w) 0 = 0} = 0 := by
  have hv : v ≠ 0 := by simpa using hvw.ne_zero (0 : Fin 2)
  let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
    {p | (p.1 ⬝ᵥ v) * (p.2 ⬝ᵥ w) - (p.2 ⬝ᵥ v) * (p.1 ⬝ᵥ w) = 0}
  have hS_meas : MeasurableSet S := (isClosed_singleton.preimage
    (by simp only [dotProduct]; fun_prop : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (p.1 ⬝ᵥ v) * (p.2 ⬝ᵥ w) - (p.2 ⬝ᵥ v) * (p.1 ⬝ᵥ w))).measurableSet
  have hae_slice : (fun r₀ : Fin d → ℝ ↦
      (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)) (Prod.mk r₀ ⁻¹' S)) =ᵐ[
        MeasureTheory.volume] 0 := by
    have hae_r0 : ∀ᵐ r₀ : Fin d → ℝ ∂MeasureTheory.volume, r₀ ⬝ᵥ v ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simpa using volume_dotProduct_eq_zero hv
    filter_upwards [hae_r0] with r₀ hr₀
    have hvec_ne : (r₀ ⬝ᵥ v) • w - (r₀ ⬝ᵥ w) • v ≠ 0 := fun hzero ↦
      hr₀ ((Fintype.linearIndependent_iff.mp hvw) ![-(r₀ ⬝ᵥ w), r₀ ⬝ᵥ v]
        (by simpa [Fin.sum_univ_two] using (by rw [← hzero, neg_smul, sub_eq_add_neg, add_comm] :
          (-(r₀ ⬝ᵥ w)) • v + (r₀ ⬝ᵥ v) • w = 0)) 1)
    have heq : Prod.mk r₀ ⁻¹' S =
        {r₁ : Fin d → ℝ | r₁ ⬝ᵥ ((r₀ ⬝ᵥ v) • w - (r₀ ⬝ᵥ w) • v) = 0} := by
      ext r₁; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]; ring_nf
    simp only [Pi.zero_apply]; rw [heq]; exact volume_dotProduct_eq_zero hvec_ne
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Fin d → ℝ)
  have hmp := MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ Fin d → ℝ)
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure (Fin 2 → Fin d → ℝ)) (e ⁻¹' S) = 0 := by
    rw [MeasureTheory.Measure.volume_eq_prod] at hmp
    rw [hmp.measure_preimage hS_meas.nullMeasurableSet,
      (MeasureTheory.Measure.measure_prod_null hS_meas).mpr hae_slice]
  have hsub : {M : Matrix (Fin 2) (Fin d) ℝ |
      (M.mulVec v) 0 * (M.mulVec w) 1 - (M.mulVec v) 1 * (M.mulVec w) 0 = 0} = e ⁻¹' S := by
    ext M; simp only [Set.mem_ofPred_eq, e, MeasurableEquiv.piFinTwo_apply, S, Matrix.mulVec,
      dotProduct]; rfl
  rw [hsub]; exact le_antisymm ((unitCubeMatrixMeasure_le_volume d _).trans hvol.le) (by positivity)

private lemma ae_mulVec_ne_zero {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) :
    ∀ᵐ M ∂unitCubeMatrixMeasure d, M.mulVec v ≠ 0 := by
  rw [MeasureTheory.ae_iff]; simpa using unitCubeMatrixMeasure_mulVec_eq_zero hv
private lemma ae_det_mulVec_ne_zero {d : ℕ} {v w : Fin d → ℝ} (hvw : LinearIndependent ℝ ![v, w]) :
    ∀ᵐ M ∂unitCubeMatrixMeasure d,
      (M.mulVec v) 0 * (M.mulVec w) 1 - (M.mulVec v) 1 * (M.mulVec w) 0 ≠ 0 := by
  rw [MeasureTheory.ae_iff]; simpa using unitCubeMatrixMeasure_det_mulVec_eq_zero hvw
/-- Almost surely under `unitCubeMatrixMeasure d`, `M.mulVec` is injective on any finite set
`P : Finset (Fin d → ℝ)` and preserves its cardinality. -/
theorem ae_injective_mulVec_of_finset {d : ℕ} (P : Finset (Fin d → ℝ)) :
    ∀ᵐ M ∂unitCubeMatrixMeasure d,
      Set.InjOn M.mulVec (P : Set (Fin d → ℝ)) ∧ (P.image M.mulVec).card = P.card := by
  have hae_pair : ∀ p ∈ P, ∀ q ∈ P,
      ∀ᵐ M ∂unitCubeMatrixMeasure d, p ≠ q → M.mulVec p ≠ M.mulVec q := fun p _ q _ ↦ by
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hpq).elim
    · filter_upwards [ae_mulVec_ne_zero (sub_ne_zero.mpr (Ne.symm hpq))] with M hM _ heq
      exact hM (by rw [Matrix.mulVec_sub, heq, sub_self])
  filter_upwards [(Filter.eventually_all_finset P).mpr fun p hp ↦
      (Filter.eventually_all_finset P).mpr fun q hq ↦ hae_pair p hp q hq] with M hM
  have hinj : Set.InjOn M.mulVec (P : Set (Fin d → ℝ)) := fun p hp q hq heq ↦ by
    by_contra hpq; exact hM p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hpq heq
  exact ⟨hinj, Finset.card_image_of_injOn hinj⟩
private lemma linearIndependent_single_pair {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    LinearIndependent ℝ ![(Pi.single i (1 : ℝ) : Fin d → ℝ), Pi.single j (1 : ℝ)] := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  fin_cases k <;> [simpa [hij, hij.symm] using congr_fun hc i;
    simpa [hij, hij.symm] using congr_fun hc j]
private lemma linearIndependent_diff_single {d : ℕ} {i j : Fin d} (hij : j ≠ i)
    {v : Fin d → ℝ} (hvj : v j ≠ 0) :
    LinearIndependent ℝ ![v, (Pi.single i (1 : ℝ) : Fin d → ℝ)] := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hcj : c 0 = 0 := by simpa [Fin.sum_univ_two, hij, hvj] using congr_fun hc j
  have hci : c 1 = 0 := by simpa [Fin.sum_univ_two, hcj] using congr_fun hc i
  fin_cases k <;> assumption
/-- Almost surely under `unitCubeMatrixMeasure d`, `M` maps the `d` standard coordinate vectors to
nonzero vectors spanning `d` pairwise distinct 1-dimensional directions in `ℝ^2`. -/
theorem ae_distinct_basis_directions (d : ℕ) :
    ∀ᵐ M ∂unitCubeMatrixMeasure d,
      (∀ i : Fin d, M.mulVec (Pi.single i 1) ≠ 0) ∧
        Function.Injective (fun i : Fin d ↦ dirOfVec (M.mulVec (Pi.single i 1))) := by
  have hae_det : ∀ i j : Fin d, ∀ᵐ M ∂unitCubeMatrixMeasure d, i ≠ j →
      (M.mulVec (Pi.single i 1)) 0 * (M.mulVec (Pi.single j 1)) 1 -
        (M.mulVec (Pi.single i 1)) 1 * (M.mulVec (Pi.single j 1)) 0 ≠ 0 := fun i j ↦ by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hij).elim
    · filter_upwards [ae_det_mulVec_ne_zero (linearIndependent_single_pair hij)] with M hM _
        using hM
  filter_upwards [MeasureTheory.ae_all_iff.mpr fun i : Fin d ↦
      ae_mulVec_ne_zero (v := Pi.single i 1) (fun h ↦ by simpa using congr_fun h i),
    MeasureTheory.ae_all_iff.mpr fun i ↦ MeasureTheory.ae_all_iff.mpr (hae_det i)] with M hne hdet
  exact ⟨hne, fun i j heq ↦ by
    by_contra hij; exact hdet i j hij ((dirOfVec_eq_iff (hne i) (hne j)).mp heq)⟩
/-- Almost surely under `unitCubeMatrixMeasure d`, for all points `p, q ∈ P` and coordinate `i`,
the projected difference `M *ᵥ q - M *ᵥ p` lies in `dirOfVec (M *ᵥ e_i)` iff `p` and `q` share
all coordinates other than `i`. -/
theorem ae_axis_line_projection_preserves_incidence {d : ℕ} (P : Finset (Fin d → ℝ)) :
    ∀ᵐ M ∂unitCubeMatrixMeasure d,
      ∀ p ∈ P, ∀ q ∈ P, ∀ i : Fin d,
        M.mulVec q - M.mulVec p ∈ dirOfVec (M.mulVec (Pi.single i 1)) ↔
          ∀ j : Fin d, j ≠ i → q j = p j := by
  have hae_triple : ∀ p ∈ P, ∀ q ∈ P, ∀ i : Fin d, ∀ᵐ M ∂unitCubeMatrixMeasure d,
      ¬ (∀ j : Fin d, j ≠ i → q j = p j) →
        (M.mulVec (q - p)) 0 * (M.mulVec (Pi.single i 1)) 1 -
          (M.mulVec (q - p)) 1 * (M.mulVec (Pi.single i 1)) 0 ≠ 0 := fun p _ q _ i ↦ by
    by_cases hcoord : ∀ j : Fin d, j ≠ i → q j = p j
    · exact Filter.Eventually.of_forall fun _ hnot ↦ (hnot hcoord).elim
    · obtain ⟨j, hj, hne⟩ : ∃ j : Fin d, j ≠ i ∧ (q - p) j ≠ 0 := by
        push Not at hcoord; obtain ⟨j, hj, hne⟩ := hcoord; exact ⟨j, hj, sub_ne_zero.mpr hne⟩
      filter_upwards [ae_det_mulVec_ne_zero (linearIndependent_diff_single hj hne)] with M hM _
        using hM
  filter_upwards [ae_distinct_basis_directions d,
    (Filter.eventually_all_finset P).mpr fun p hp ↦ (Filter.eventually_all_finset P).mpr fun q hq ↦
      MeasureTheory.ae_all_iff.mpr fun i ↦ hae_triple p hp q hq i] with M ⟨hne, _⟩ hdet p hp q hq i
  refine ⟨fun hmem ↦ by
      by_contra hnot; exact hdet p hp q hq i hnot
        ((mem_dirOfVec_iff (hne i)).mp (by simpa [Matrix.mulVec_sub] using hmem)),
    fun hcoord ↦ ?_⟩
  have hqp : q - p = (q i - p i) • Pi.single i (1 : ℝ) := funext fun j ↦ by
    by_cases hj : j = i <;> simp [hj, hcoord _]
  rw [← Matrix.mulVec_sub, hqp, Matrix.mulVec_smul, dirOfVec_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma iso_of_plane_projection {d : ℕ} (P : Finset (Fin d → ℝ))
    (M : Matrix (Fin 2) (Fin d) ℝ)
    (h_basis_inj : Function.Injective (fun i : Fin d ↦ dirOfVec (M.mulVec (Pi.single i 1))))
    (h_inc : ∀ p ∈ P, ∀ q ∈ P, ∀ i : Fin d,
      M.mulVec q - M.mulVec p ∈ dirOfVec (M.mulVec (Pi.single i 1)) ↔
        ∀ j : Fin d, j ≠ i → q j = p j) :
    ∃ φ : (coordLineHypergraph P).Iso
      (planeDirHypergraph (P.image M.mulVec) (fun i ↦ dirOfVec (M.mulVec (Pi.single i 1)))),
      ∀ i : Fin d,
        Hypergraph.mapSet φ.toEquiv (coordLinePart P i) =
          planeDirPart (P.image M.mulVec) (fun i ↦ dirOfVec (M.mulVec (Pi.single i 1))) i := by
  classical
  let dirs := fun i : Fin d ↦ dirOfVec (M.mulVec (Pi.single i 1))
  let H₁ := coordLineHypergraph P; let H₂ := planeDirHypergraph (P.image M.mulVec) dirs
  have hline_iff : ∀ p ∈ P, ∀ q ∈ P, ∀ i j : Fin d,
      (AffineSubspace.mk' p (coordLineDir d i) = AffineSubspace.mk' q (coordLineDir d j) ↔
        AffineSubspace.mk' (M.mulVec p) (dirs i) = AffineSubspace.mk' (M.mulVec q) (dirs j)) := by
    intro p hp q hq i j; rw [mk'_eq_mk'_iff, mk'_eq_mk'_iff]
    exact ⟨fun ⟨hd, hs⟩ ↦ ⟨congrArg dirs (coordLineDir_injective d hd),
        (h_inc p hp q hq i).mpr ((sub_mem_coordLineDir_iff i p q).mp hs)⟩,
      fun ⟨hd, hs⟩ ↦ ⟨congrArg (coordLineDir d) (h_basis_inj hd),
        (sub_mem_coordLineDir_iff i p q).mpr ((h_inc p hp q hq i).mp hs)⟩⟩
  have hV1 : ∀ L, L ∈ V(H₁) ↔ ∃ p ∈ P, ∃ i : Fin d, L = AffineSubspace.mk' p (coordLineDir d i) :=
    fun L ↦ by simp [H₁]
  have hV2 : ∀ L, L ∈ V(H₂) ↔
      ∃ p ∈ P, ∃ i : Fin d, L = AffineSubspace.mk' (M.mulVec p) (dirs i) := fun L ↦ by
    simp only [H₂, planeDirHypergraph_vertexSet, Set.mem_iUnion₂, Finset.mem_coe, Finset.mem_image,
      mem_planeDirEdge_iff]
    exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, i, hi⟩ ↦ ⟨p, hp, i, hi⟩,
      fun ⟨p, hp, i, hi⟩ ↦ ⟨M.mulVec p, ⟨p, hp, rfl⟩, i, hi⟩⟩
  choose p₁ hp₁ i₁ hL₁ using fun L : V(H₁) ↦ (hV1 L.1).mp L.2
  choose p₂ hp₂ i₂ hL₂ using fun L : V(H₂) ↦ (hV2 L.1).mp L.2
  let f : V(H₁) → V(H₂) := fun L ↦ ⟨_, (hV2 _).mpr ⟨p₁ L, hp₁ L, i₁ L, rfl⟩⟩
  let g : V(H₂) → V(H₁) := fun L ↦ ⟨_, (hV1 _).mpr ⟨p₂ L, hp₂ L, i₂ L, rfl⟩⟩
  let e : V(H₁) ≃ V(H₂) := ⟨f, g, fun L ↦ Subtype.ext (by
      rw [hL₁ L]; exact (hline_iff _ (hp₂ (f L)) _ (hp₁ L) _ (i₁ L)).mpr (hL₂ (f L)).symm),
    fun L ↦ Subtype.ext (by
      rw [hL₂ L]; exact (hline_iff _ (hp₁ (g L)) _ (hp₂ L) _ (i₂ L)).mp (hL₁ (g L)).symm)⟩
  have he_apply : ∀ (p : Fin d → ℝ) (hp : p ∈ P) (i : Fin d),
      (e ⟨AffineSubspace.mk' p (coordLineDir d i), (hV1 _).mpr ⟨p, hp, i, rfl⟩⟩).1 =
        AffineSubspace.mk' (M.mulVec p) (dirs i) := fun p hp i ↦
    (hline_iff _ (hp₁ _) p hp _ i).mp (hL₁ _).symm
  have hmap_edge : ∀ p ∈ P,
      Hypergraph.mapSet e (coordLineEdge p) = planeDirEdge dirs (M.mulVec p) := fun p hp ↦ by
    ext L'; simp only [Hypergraph.mem_mapSet_iff, mem_coordLineEdge_iff, mem_planeDirEdge_iff]
    refine ⟨by rintro ⟨L, ⟨i, hLi⟩, rfl⟩; exact ⟨i, (Subtype.ext hLi :
        L = ⟨_, (hV1 _).mpr ⟨p, hp, i, rfl⟩⟩) ▸ he_apply p hp i⟩,
      by rintro ⟨i, rfl⟩; exact ⟨⟨_, (hV1 _).mpr ⟨p, hp, i, rfl⟩⟩, ⟨i, rfl⟩, he_apply p hp i⟩⟩
  refine ⟨⟨e, ?_⟩, fun i ↦ ?_⟩
  · ext E'; simp only [Set.mem_image, coordLineHypergraph_edgeSet, planeDirHypergraph_edgeSet,
      Finset.mem_coe, Finset.mem_image]
    refine ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨M.mulVec p, ⟨p, hp, rfl⟩,
        (hmap_edge p hp).symm⟩,
      by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨coordLineEdge p, ⟨p, hp, rfl⟩, hmap_edge p hp⟩⟩
  · ext L'; simp only [Hypergraph.mem_mapSet_iff, mem_coordLinePart_iff, mem_planeDirPart_iff,
      Finset.mem_image]
    refine ⟨by rintro ⟨L, ⟨p, hp, hLp⟩, rfl⟩; exact ⟨M.mulVec p, ⟨p, hp, rfl⟩,
        (Subtype.ext hLp : L = ⟨_, (hV1 _).mpr ⟨p, hp, i, rfl⟩⟩) ▸ he_apply p hp i⟩,
      by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨⟨_, (hV1 _).mpr ⟨p, hp, i, rfl⟩⟩,
        ⟨p, hp, rfl⟩, he_apply p hp i⟩⟩

/-- **Random planar projection theorem (almost-sure form).** With probability `1` under
`unitCubeMatrixMeasure d`, a random matrix `M ∈ [0, 1]^{2 × d}` embeds `coordLineHypergraph P`
faithfully into the plane using `d` distinct directions. -/
theorem unitCubeMatrixMeasure_ae_plane_representation {d : ℕ} (P : Finset (Fin d → ℝ)) :
    ∀ᵐ M ∂unitCubeMatrixMeasure d,
      (∀ (a : Fin 2) (b : Fin d), M a b ∈ Set.Icc (0 : ℝ) 1) ∧
        Set.InjOn M.mulVec (P : Set (Fin d → ℝ)) ∧ (P.image M.mulVec).card = P.card ∧
        (∀ i : Fin d, M.mulVec (Pi.single i 1) ≠ 0) ∧
        Function.Injective (fun i : Fin d ↦ dirOfVec (M.mulVec (Pi.single i 1))) ∧
        (∀ p ∈ P, ∀ q ∈ P, ∀ i : Fin d,
          M.mulVec q - M.mulVec p ∈ dirOfVec (M.mulVec (Pi.single i 1)) ↔
            ∀ j : Fin d, j ≠ i → q j = p j) ∧
        ∃ φ : (coordLineHypergraph P).Iso (planeDirHypergraph (P.image M.mulVec)
            (fun i : Fin d ↦ dirOfVec (M.mulVec (Pi.single i 1)))),
          ∀ i : Fin d, Hypergraph.mapSet φ.toEquiv (coordLinePart P i) =
            planeDirPart (P.image M.mulVec)
              (fun i : Fin d ↦ dirOfVec (M.mulVec (Pi.single i 1))) i := by
  filter_upwards [unitCubeMatrixMeasure_ae_mem_unitCube d, ae_injective_mulVec_of_finset P,
    ae_distinct_basis_directions d, ae_axis_line_projection_preserves_incidence P]
    with M hcube ⟨hinj, hcard⟩ ⟨hne, hdir_inj⟩ hinc
  exact ⟨hcube, hinj, hcard, hne, hdir_inj, hinc, iso_of_plane_projection P M hdir_inj hinc⟩

/-- **Random planar projection theorem (existence form).** For any finite point set
`P : Finset (Fin d → ℝ)`, there exists `M ∈ [0, 1]^{2 × d}` realizing a faithful planar
`d`-directions representation of `coordLineHypergraph P`. -/
theorem exists_unitCubeMatrix_plane_representation {d : ℕ} (P : Finset (Fin d → ℝ)) :
    ∃ M : Matrix (Fin 2) (Fin d) ℝ,
      (∀ (a : Fin 2) (b : Fin d), M a b ∈ Set.Icc (0 : ℝ) 1) ∧
        Set.InjOn M.mulVec (P : Set (Fin d → ℝ)) ∧ (P.image M.mulVec).card = P.card ∧
        (∀ i : Fin d, M.mulVec (Pi.single i 1) ≠ 0) ∧
        Function.Injective (fun i : Fin d ↦ dirOfVec (M.mulVec (Pi.single i 1))) ∧
        (∀ p ∈ P, ∀ q ∈ P, ∀ i : Fin d,
          M.mulVec q - M.mulVec p ∈ dirOfVec (M.mulVec (Pi.single i 1)) ↔
            ∀ j : Fin d, j ≠ i → q j = p j) ∧
        ∃ φ : (coordLineHypergraph P).Iso (planeDirHypergraph (P.image M.mulVec)
            (fun i : Fin d ↦ dirOfVec (M.mulVec (Pi.single i 1)))),
          ∀ i : Fin d, Hypergraph.mapSet φ.toEquiv (coordLinePart P i) =
            planeDirPart (P.image M.mulVec)
              (fun i : Fin d ↦ dirOfVec (M.mulVec (Pi.single i 1))) i := by
  have : MeasureTheory.IsProbabilityMeasure (unitCubeMatrixMeasure d) :=
    isProbabilityMeasure_unitCubeMatrixMeasure d
  exact (unitCubeMatrixMeasure_ae_plane_representation P).exists
end RandomMatrixProjection

section DirectionSensitivity

/-- Direction vectors (vertical, horizontal, slopes `2, -2, 1/2, -1/2`) for the witness. -/
def k4GoodVecs : Fin 6 → Fin 2 → ℝ
  | 0 => ![0, 1] | 1 => ![1, 0] | 2 => ![1, 2] | 3 => ![1, -2] | 4 => ![2, 1] | 5 => ![2, -1]
/-- The `6` 1-dimensional subspaces generated by `k4GoodVecs`. -/
def k4GoodDirs : Fin 6 → Submodule ℝ (Fin 2 → ℝ) := fun i ↦ dirOfVec (k4GoodVecs i)
/-- Alternative direction vectors (vertical, horizontal, slopes `2, -2, 1/2, 1/3`). -/
def k4BadVecs : Fin 6 → Fin 2 → ℝ
  | 0 => ![0, 1] | 1 => ![1, 0] | 2 => ![1, 2] | 3 => ![1, -2] | 4 => ![2, 1] | 5 => ![3, 1]
/-- The `6` 1-dimensional subspaces generated by `k4BadVecs`. -/
def k4BadDirs : Fin 6 → Submodule ℝ (Fin 2 → ℝ) := fun i ↦ dirOfVec (k4BadVecs i)
/-- Every vector in `k4GoodVecs` is nonzero. -/
theorem k4GoodVecs_ne_zero (i : Fin 6) : k4GoodVecs i ≠ 0 := fun h ↦ by
  have h01 : (k4GoodVecs i 0, k4GoodVecs i 1) = (0, 0) := Prod.ext (congr_fun h 0) (congr_fun h 1)
  fin_cases i <;> norm_num [k4GoodVecs] at h01
/-- Every vector in `k4BadVecs` is nonzero. -/
theorem k4BadVecs_ne_zero (i : Fin 6) : k4BadVecs i ≠ 0 := fun h ↦ by
  have h01 : (k4BadVecs i 0, k4BadVecs i 1) = (0, 0) := Prod.ext (congr_fun h 0) (congr_fun h 1)
  fin_cases i <;> norm_num [k4BadVecs] at h01
/-- The `6` directions `k4GoodDirs` are pairwise distinct. -/
theorem k4GoodDirs_injective : Function.Injective k4GoodDirs := fun i j hij ↦ by
  rw [k4GoodDirs, k4GoodDirs, dirOfVec_eq_iff (k4GoodVecs_ne_zero i) (k4GoodVecs_ne_zero j)] at hij
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [k4GoodVecs] at hij)
/-- The `6` directions `k4BadDirs` are pairwise distinct. -/
theorem k4BadDirs_injective : Function.Injective k4BadDirs := fun i j hij ↦ by
  rw [k4BadDirs, k4BadDirs, dirOfVec_eq_iff (k4BadVecs_ne_zero i) (k4BadVecs_ne_zero j)] at hij
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [k4BadVecs] at hij)
/-- The `4`-point witness configuration `(0, 0), (0, 3), (2, 4), (-2, 4)`. -/
noncomputable def k4GoodPoints : Finset (Fin 2 → ℝ) := {![0, 0], ![0, 3], ![2, 4], ![-2, 4]}
private def k4Pt : Fin 4 → Fin 2 → ℝ
  | 0 => ![0, 0] | 1 => ![0, 3] | 2 => ![2, 4] | 3 => ![-2, 4]
private def k4PtInt : Fin 4 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (0, 3) | ⟨2, _⟩ => (2, 4) | ⟨3, _⟩ => (-2, 4)
private def k4GoodVInt : Fin 6 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (1, 0) | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (1, -2) | ⟨4, _⟩ => (2, 1) | ⟨5, _⟩ => (2, -1)
private def k4PairDir : Fin 4 → Fin 4 → Fin 6
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ => 3
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => 4 | _, _ => 5
private def k4PairLR : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1) | ⟨1, _⟩ => (2, 3) | ⟨2, _⟩ => (0, 2)
  | ⟨3, _⟩ => (0, 3) | ⟨4, _⟩ => (1, 2) | ⟨5, _⟩ => (1, 3)
private lemma mem_fin4 (a : Fin 4) : a ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases a <;> simp
private lemma mem_fin6 (i : Fin 6) : i ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by
  fin_cases i <;> simp
private lemma k4Pt_eq_cast (a : Fin 4) :
    k4Pt a 0 = ((k4PtInt a).1 : ℝ) ∧ k4Pt a 1 = ((k4PtInt a).2 : ℝ) := by
  fin_cases a <;> constructor <;> norm_num [k4Pt, k4PtInt]
private lemma k4GoodVecs_eq_cast (i : Fin 6) :
    k4GoodVecs i 0 = ((k4GoodVInt i).1 : ℝ) ∧ k4GoodVecs i 1 = ((k4GoodVInt i).2 : ℝ) := by
  fin_cases i <;> constructor <;> norm_num [k4GoodVecs, k4GoodVInt]
private lemma k4Pt_injective : Function.Injective k4Pt := fun a b hab ↦ by
  have h01 : (k4Pt a 0, k4Pt a 1) = (k4Pt b 0, k4Pt b 1) :=
    Prod.ext (congr_fun hab 0) (congr_fun hab 1)
  fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [k4Pt] at h01)
private lemma k4GoodPoints_eq_image : k4GoodPoints = Finset.univ.image k4Pt := by
  ext x; simp only [k4GoodPoints, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.isValue]; simp [k4Pt, eq_comm]
/-- `k4GoodPoints` has cardinality `4`. -/
theorem k4GoodPoints_card : k4GoodPoints.card = 4 := by
  rw [k4GoodPoints_eq_image, Finset.card_image_of_injective _ k4Pt_injective, Finset.card_fin]
private def k4PairDetCheck : Bool :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun i ↦
    ([0, 1, 2, 3] : List (Fin 4)).all fun a ↦ ([0, 1, 2, 3] : List (Fin 4)).all fun b ↦
      if a == b then true else
        ((((k4PtInt b).1 - (k4PtInt a).1) * (k4GoodVInt i).2 -
          ((k4PtInt b).2 - (k4PtInt a).2) * (k4GoodVInt i).1 == 0) == (i == k4PairDir a b))
private def k4PairUniqCheck : Bool :=
  ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun i ↦
    ((k4PairLR i).1 != (k4PairLR i).2) && (k4PairDir (k4PairLR i).1 (k4PairLR i).2 == i) &&
    ([0, 1, 2, 3] : List (Fin 4)).all fun c ↦ ([0, 1, 2, 3] : List (Fin 4)).all fun d ↦
      if c == d || k4PairDir c d != i then true else
        (c == (k4PairLR i).1 && d == (k4PairLR i).2) ||
          (c == (k4PairLR i).2 && d == (k4PairLR i).1)
private def k4CollinearCheck : Bool :=
  ([0, 1, 2, 3] : List (Fin 4)).all fun a ↦ ([0, 1, 2, 3] : List (Fin 4)).all fun b ↦
    ([0, 1, 2, 3] : List (Fin 4)).all fun c ↦
      if a == b || a == c || b == c then true else
        ((k4PtInt c).1 - (k4PtInt a).1) * ((k4PtInt b).2 - (k4PtInt a).2) -
          ((k4PtInt c).2 - (k4PtInt a).2) * ((k4PtInt b).1 - (k4PtInt a).1) != 0
private lemma k4Checks_eq_true :
    k4PairDetCheck = true ∧ k4PairUniqCheck = true ∧ k4CollinearCheck = true :=
  ⟨by decide, by decide, by decide⟩

private lemma k4Pt_sub_mem_k4GoodDirs_iff {a b : Fin 4} (hab : a ≠ b) (i : Fin 6) :
    k4Pt b - k4Pt a ∈ k4GoodDirs i ↔ i = k4PairDir a b := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp k4Checks_eq_true.1 i (mem_fin6 i)) a (mem_fin4 a)) b (mem_fin4 b)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) hab] at hc
  rw [k4GoodDirs, sub_mem_dirOfVec_iff (k4GoodVecs_ne_zero i),
    show (k4Pt b 0 - k4Pt a 0) * k4GoodVecs i 1 - (k4Pt b 1 - k4Pt a 1) * k4GoodVecs i 0 =
      ((((k4PtInt b).1 - (k4PtInt a).1) * (k4GoodVInt i).2 -
        ((k4PtInt b).2 - (k4PtInt a).2) * (k4GoodVInt i).1 : ℤ) : ℝ) by
      rw [(k4Pt_eq_cast b).1, (k4Pt_eq_cast b).2, (k4Pt_eq_cast a).1, (k4Pt_eq_cast a).2,
        (k4GoodVecs_eq_cast i).1, (k4GoodVecs_eq_cast i).2]; push_cast; ring, Int.cast_eq_zero]
  simpa [beq_iff_eq] using hc
private lemma k4PairLR_spec (i : Fin 6) :
    (k4PairLR i).1 ≠ (k4PairLR i).2 ∧ k4PairDir (k4PairLR i).1 (k4PairLR i).2 = i ∧
      ∀ c d : Fin 4, c ≠ d → k4PairDir c d = i →
        (c = (k4PairLR i).1 ∧ d = (k4PairLR i).2) ∨ (c = (k4PairLR i).2 ∧ d = (k4PairLR i).1) := by
  have hu := List.all_eq_true.mp k4Checks_eq_true.2.1 i (mem_fin6 i)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hu
  refine ⟨hu.1.1, hu.1.2, fun c d hcd hpcd ↦ ?_⟩
  have hcd_b := List.all_eq_true.mp (List.all_eq_true.mp hu.2 c (mem_fin4 c)) d (mem_fin4 d)
  rw [ite_eq_right_iff.mpr fun h ↦ by simp [hcd, hpcd] at h] at hcd_b
  simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hcd_b

/-- Every pair of distinct points of `k4GoodPoints` determines a unique direction in `k4GoodDirs`,
and every direction `i : Fin 6` is realized by a unique unordered pair of points of `k4GoodPoints`
with no `3` points collinear. -/
theorem k4Good_every_pair_collinear :
    (∀ p ∈ k4GoodPoints, ∀ q ∈ k4GoodPoints, p ≠ q → ∃! i : Fin 6, q - p ∈ k4GoodDirs i) ∧
      (∀ i : Fin 6, ∃ p ∈ k4GoodPoints, ∃ q ∈ k4GoodPoints,
        p ≠ q ∧ q - p ∈ k4GoodDirs i ∧
        ∀ r ∈ k4GoodPoints, ∀ s ∈ k4GoodPoints, r ≠ s → s - r ∈ k4GoodDirs i →
          (r = p ∧ s = q) ∨ (r = q ∧ s = p)) ∧
      (∀ p ∈ k4GoodPoints, ∀ q ∈ k4GoodPoints, ∀ r ∈ k4GoodPoints,
        p ≠ q → p ≠ r → q ≠ r → ∀ D : Submodule ℝ (Fin 2 → ℝ),
          Module.finrank ℝ D = 1 → ¬ (q - p ∈ D ∧ r - p ∈ D)) := by
  have hmem_k4Pt : ∀ p ∈ k4GoodPoints, ∃ a : Fin 4, k4Pt a = p := fun p hp ↦ by
    rw [k4GoodPoints_eq_image, Finset.mem_image] at hp; obtain ⟨a, -, rfl⟩ := hp; exact ⟨a, rfl⟩
  have hk4Pt_mem : ∀ a : Fin 4, k4Pt a ∈ k4GoodPoints := fun a ↦ by
    rw [k4GoodPoints_eq_image]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  refine ⟨fun p hp q hq hpq ↦ ?_, fun i ↦ ?_, fun p hp q hq r hr hpq hpr hqr D hD ⟨hqp, hrp⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hmem_k4Pt p hp; obtain ⟨b, rfl⟩ := hmem_k4Pt q hq
    have hab : a ≠ b := fun h ↦ hpq (congrArg k4Pt h)
    exact ⟨k4PairDir a b, (k4Pt_sub_mem_k4GoodDirs_iff hab _).mpr rfl,
      fun j hj ↦ (k4Pt_sub_mem_k4GoodDirs_iff hab j).mp hj⟩
  · obtain ⟨hlr, hdir, huniq⟩ := k4PairLR_spec i
    refine ⟨k4Pt (k4PairLR i).1, hk4Pt_mem _, k4Pt (k4PairLR i).2, hk4Pt_mem _,
      k4Pt_injective.ne hlr, (k4Pt_sub_mem_k4GoodDirs_iff hlr i).mpr hdir.symm, fun r hr s hs hrs
        hsmem ↦ ?_⟩
    obtain ⟨c, rfl⟩ := hmem_k4Pt r hr; obtain ⟨d, rfl⟩ := hmem_k4Pt s hs
    have hcd : c ≠ d := fun h ↦ hrs (congrArg k4Pt h)
    rcases huniq c d hcd ((k4Pt_sub_mem_k4GoodDirs_iff hcd i).mp hsmem).symm
      with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · obtain ⟨a, rfl⟩ := hmem_k4Pt p hp; obtain ⟨b, rfl⟩ := hmem_k4Pt q hq
    obtain ⟨c, rfl⟩ := hmem_k4Pt r hr
    have hcol := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp k4Checks_eq_true.2.2 a (mem_fin4 a)) b (mem_fin4 b)) c (mem_fin4 c)
    have hne3 : a ≠ b ∧ a ≠ c ∧ b ≠ c :=
      ⟨fun h ↦ hpq (congrArg k4Pt h), fun h ↦ hpr (congrArg k4Pt h), fun h ↦ hqr (congrArg k4Pt h)⟩
    rw [ite_eq_right_iff.mpr fun h ↦ by simp [hne3.1, hne3.2.1, hne3.2.2] at h] at hcol
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hD hqp (sub_ne_zero.mpr hpq.symm),
      ← dirOfVec_def, sub_mem_dirOfVec_iff (sub_ne_zero.mpr hpq.symm)] at hrp
    apply (by simpa [bne_iff_ne] using hcol :
      ((k4PtInt c).1 - (k4PtInt a).1) * ((k4PtInt b).2 - (k4PtInt a).2) -
        ((k4PtInt c).2 - (k4PtInt a).2) * ((k4PtInt b).1 - (k4PtInt a).1) ≠ 0)
    apply Int.cast_injective (α := ℝ); push_cast
    rw [← (k4Pt_eq_cast a).1, ← (k4Pt_eq_cast a).2, ← (k4Pt_eq_cast b).1,
      ← (k4Pt_eq_cast b).2, ← (k4Pt_eq_cast c).1, ← (k4Pt_eq_cast c).2]
    simpa [Pi.sub_apply] using hrp
/-- Each of the `6` direction parts `planeDirPart k4GoodPoints k4GoodDirs i` has cardinality `3`. -/
theorem k4Good_part_ncard (i : Fin 6) : (planeDirPart k4GoodPoints k4GoodDirs i).ncard = 3 := by
  obtain ⟨hlr, hdir, huniq⟩ := k4PairLR_spec i
  let S : Finset (Fin 4) := Finset.univ.erase (k4PairLR i).2
  let f : Fin 4 → AffineSubspace ℝ (Fin 2 → ℝ) := fun a ↦ AffineSubspace.mk' (k4Pt a) (k4GoodDirs i)
  have himg : planeDirPart k4GoodPoints k4GoodDirs i = f '' (S : Set (Fin 4)) := by
    ext L; simp only [mem_planeDirPart_iff, k4GoodPoints_eq_image, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_image, Finset.mem_coe, Finset.mem_erase, S, f]
    refine ⟨?_, fun ⟨a, _, h⟩ ↦ ⟨k4Pt a, ⟨a, rfl⟩, h.symm⟩⟩
    rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    by_cases ha : a = (k4PairLR i).2
    · exact ⟨(k4PairLR i).1, ⟨hlr, trivial⟩, ha ▸ (mk'_eq_mk'_iff _ _ _ _).mpr
        ⟨rfl, (k4Pt_sub_mem_k4GoodDirs_iff hlr i).mpr hdir.symm⟩⟩
    · exact ⟨a, ⟨ha, trivial⟩, rfl⟩
  have hinj : Set.InjOn f (S : Set (Fin 4)) := fun a ha b hb hEq ↦ by
    by_contra hab
    rcases huniq a b hab ((k4Pt_sub_mem_k4GoodDirs_iff hab i).mp
      ((mk'_eq_mk'_iff _ _ _ _).mp hEq).2).symm with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact (Finset.mem_erase.mp hb).1 rfl
    · exact (Finset.mem_erase.mp ha).1 rfl
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin]

private def k4BadX : Fin 6 → ℤ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 3
private def k4BadY : Fin 6 → ℤ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => -2 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 1
private def det2BadInt (i j : Fin 6) : ℤ := k4BadX i * k4BadY j - k4BadY i * k4BadX j
private def checkNoCrossRatio (c02 c03 c12 c13 c23 : Fin 6) : Bool :=
  det2BadInt 0 c13 * det2BadInt c03 c23 * det2BadInt c02 c12 !=
    det2BadInt 0 c12 * det2BadInt c02 c23 * det2BadInt c03 c13
private def badCrossRatioCheck : Bool :=
  ([1, 2, 3, 4, 5] : List (Fin 6)).all fun c02 ↦
    ([1, 2, 3, 4, 5] : List (Fin 6)).all fun c03 ↦ if c03 == c02 then true else
      ([1, 2, 3, 4, 5] : List (Fin 6)).all fun c12 ↦
        if c12 == c02 || c12 == c03 then true else
        ([1, 2, 3, 4, 5] : List (Fin 6)).all fun c13 ↦
          if c13 == c02 || c13 == c03 || c13 == c12 then true else
          ([1, 2, 3, 4, 5] : List (Fin 6)).all fun c23 ↦
            if c23 == c02 || c23 == c03 || c23 == c12 || c23 == c13 then true else
              checkNoCrossRatio c02 c03 c12 c13 c23
private lemma badCrossRatioCheck_eq_true : badCrossRatioCheck = true := by decide
private lemma k4BadVecs_eq_cast (i : Fin 6) :
    k4BadVecs i 0 = ((k4BadX i : ℤ) : ℝ) ∧ k4BadVecs i 1 = ((k4BadY i : ℤ) : ℝ) := by
  fin_cases i <;> constructor <;> norm_num [k4BadVecs, k4BadX, k4BadY]

private lemma cross_ratio_ne_of_perm {d : Fin 4 → Fin 4 → Fin 6} (hd01 : d 0 1 = 0)
    (hne : ∀ u₁ v₁ u₂ v₂ : Fin 4, u₁ < v₁ → u₂ < v₂ → (u₁ ≠ u₂ ∨ v₁ ≠ v₂) → d u₁ v₁ ≠ d u₂ v₂) :
    checkNoCrossRatio (d 0 2) (d 0 3) (d 1 2) (d 1 3) (d 2 3) = true := by
  have hm : ∀ {a b : Fin 4}, a < b → (a ≠ 0 ∨ b ≠ 1) → d a b ∈ ([1, 2, 3, 4, 5] : List (Fin 6)) :=
    fun {a b} hab hne0 ↦ by
      have h0 : d a b ≠ 0 := hd01 ▸ hne a b 0 1 hab (by decide) hne0
      generalize d a b = x at h0; fin_cases x <;> simp_all
  have h1 := List.all_eq_true.mp badCrossRatioCheck_eq_true (d 0 2)
    (hm (by decide) (Or.inr (by decide)))
  have h2 := List.all_eq_true.mp h1 (d 0 3) (hm (by decide) (Or.inr (by decide)))
  rw [ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h)
    (hne 0 3 0 2 (by decide) (by decide) (Or.inr (by decide)))] at h2
  have h3 := List.all_eq_true.mp h2 (d 1 2) (hm (by decide) (Or.inl (by decide)))
  rw [ite_eq_right_iff.mpr fun h ↦ by
    simp [hne 1 2 0 2 (by decide) (by decide) (Or.inl (by decide)),
      hne 1 2 0 3 (by decide) (by decide) (Or.inl (by decide))] at h] at h3
  have h4 := List.all_eq_true.mp h3 (d 1 3) (hm (by decide) (Or.inl (by decide)))
  rw [ite_eq_right_iff.mpr fun h ↦ by
    simp [hne 1 3 0 2 (by decide) (by decide) (Or.inl (by decide)),
      hne 1 3 0 3 (by decide) (by decide) (Or.inl (by decide)),
      hne 1 3 1 2 (by decide) (by decide) (Or.inr (by decide))] at h] at h4
  have h5 := List.all_eq_true.mp h4 (d 2 3) (hm (by decide) (Or.inl (by decide)))
  rw [ite_eq_right_iff.mpr fun h ↦ by
    simp [hne 2 3 0 2 (by decide) (by decide) (Or.inl (by decide)),
      hne 2 3 0 3 (by decide) (by decide) (Or.inl (by decide)),
      hne 2 3 1 2 (by decide) (by decide) (Or.inl (by decide)),
      hne 2 3 1 3 (by decide) (by decide) (Or.inl (by decide))] at h] at h5
  exact h5

private def det2R (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma cross_ratio_eq_of_realization {p : Fin 4 → Fin 2 → ℝ} (hp : Function.Injective p)
    {c : Fin 4 → Fin 4 → Fin 6} (hmem : ∀ a b : Fin 4, a < b → p b - p a ∈ k4BadDirs (c a b)) :
    det2R (k4BadVecs (c 0 1)) (k4BadVecs (c 1 3)) * det2R (k4BadVecs (c 0 3)) (k4BadVecs (c 2 3)) *
        det2R (k4BadVecs (c 0 2)) (k4BadVecs (c 1 2)) =
      det2R (k4BadVecs (c 0 1)) (k4BadVecs (c 1 2)) *
        det2R (k4BadVecs (c 0 2)) (k4BadVecs (c 2 3)) *
        det2R (k4BadVecs (c 0 3)) (k4BadVecs (c 1 3)) := by
  let v := fun a b ↦ k4BadVecs (c a b)
  have hspan : ∀ a b : Fin 4, a < b → ∃ t : ℝ, t ≠ 0 ∧ p b - p a = t • v a b := fun a b hab ↦ by
    have hm := hmem a b hab; rw [k4BadDirs, dirOfVec_def, Submodule.mem_span_singleton] at hm
    obtain ⟨t, ht⟩ := hm; refine ⟨t, fun ht0 ↦ ?_, ht.symm⟩
    rw [ht0, zero_smul] at ht; exact hab.ne (hp (sub_eq_zero.mp ht.symm).symm)
  obtain ⟨t01, ht01, hp01⟩ := hspan 0 1 (by decide)
  obtain ⟨t02, ht02, hp02⟩ := hspan 0 2 (by decide)
  obtain ⟨t03, ht03, hp03⟩ := hspan 0 3 (by decide)
  have hrel : ∀ {a b : Fin 4} {ta tb : ℝ}, a < b → p a - p 0 = ta • v 0 a →
      p b - p 0 = tb • v 0 b → tb * det2R (v 0 b) (v a b) = ta * det2R (v 0 a) (v a b) :=
    fun {a b ta tb} hab ha hb ↦ by
      have h := (mem_dirOfVec_iff (k4BadVecs_ne_zero (c a b))).mp (by
        have hm := hmem a b hab
        rwa [show p b - p a = tb • v 0 b - ta • v 0 a by rw [← hb, ← ha]; abel] at hm)
      simp only [det2R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢; linarith
  have heq12 := hrel (by decide : (1 : Fin 4) < 2) hp01 hp02
  have heq13 := (hrel (by decide : (1 : Fin 4) < 3) hp01 hp03).symm
  have heq23 := hrel (by decide : (2 : Fin 4) < 3) hp02 hp03
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht01 ht02) ht03)
  calc (t01 * t02 * t03) * (det2R (v 0 1) (v 1 3) * det2R (v 0 3) (v 2 3) * det2R (v 0 2) (v 1 2))
      = (t01 * det2R (v 0 1) (v 1 3)) * (t03 * det2R (v 0 3) (v 2 3)) *
          (t02 * det2R (v 0 2) (v 1 2)) := by ring
    _ = (t03 * det2R (v 0 3) (v 1 3)) * (t02 * det2R (v 0 2) (v 2 3)) *
          (t01 * det2R (v 0 1) (v 1 2)) := by rw [heq13, heq23, heq12]
    _ = (t01 * t02 * t03) * (det2R (v 0 1) (v 1 2) * det2R (v 0 2) (v 2 3) *
          det2R (v 0 3) (v 1 3)) := by ring

private lemma not_exists_k4BadDirs_realization :
    ¬ ∃ (p : Fin 4 → Fin 2 → ℝ) (c : Fin 4 → Fin 4 → Fin 6),
      Function.Injective p ∧ (∀ a b : Fin 4, a < b → p b - p a ∈ k4BadDirs (c a b)) ∧
        (∀ a₁ b₁ a₂ b₂ : Fin 4, a₁ < b₁ → a₂ < b₂ → c a₁ b₁ = c a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) := by
  rintro ⟨p, c, hp_inj, hc_mem, hc_inj⟩
  have hbij : ∃ a₀ b₀ : Fin 4, a₀ < b₀ ∧ c a₀ b₀ = 0 := by
    let f : {e : Fin 4 × Fin 4 // e.1 < e.2} → Fin 6 := fun e ↦ c e.1.1 e.1.2
    have hf : Function.Injective f := fun ⟨⟨_, _⟩, h1⟩ ⟨⟨_, _⟩, h2⟩ heq ↦ by
      obtain ⟨rfl, rfl⟩ := hc_inj _ _ _ _ h1 h2 heq; rfl
    obtain ⟨⟨⟨a₀, b₀⟩, hab₀⟩, hfa⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf, by decide⟩).2 0
    exact ⟨a₀, b₀, hab₀, hfa⟩
  obtain ⟨a₀, b₀, hab₀, hc0⟩ := hbij
  let τ : Equiv.Perm (Fin 4) :=
    (Equiv.swap (1 : Fin 4) ((Equiv.swap 0 a₀).symm b₀)).trans (Equiv.swap 0 a₀)
  have hτ0 : τ 0 = a₀ := by
    have hne : (Equiv.swap (0 : Fin 4) a₀).symm b₀ ≠ 0 := fun h ↦
      hab₀.ne (by simpa using (congrArg (Equiv.swap (0 : Fin 4) a₀) h).symm)
    simp only [τ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne.symm, Equiv.swap_apply_left]
  have hτ1 : τ 1 = b₀ := by simp [τ]
  let d : Fin 4 → Fin 4 → Fin 6 := fun u v ↦ if τ u < τ v then c (τ u) (τ v) else c (τ v) (τ u)
  have hd_mem : ∀ u v : Fin 4, u < v → (p ∘ τ) v - (p ∘ τ) u ∈ k4BadDirs (d u v) := fun u v huv ↦ by
    by_cases hlt : τ u < τ v
    · simpa [d, hlt] using hc_mem (τ u) (τ v) hlt
    · simpa [d, hlt] using Submodule.neg_mem (k4BadDirs (c (τ v) (τ u)))
        (hc_mem (τ v) (τ u) (lt_of_le_of_ne (not_lt.mp hlt) (τ.injective.ne huv.ne).symm))
  have hd_inj : ∀ u₁ v₁ u₂ v₂ : Fin 4, u₁ < v₁ → u₂ < v₂ → d u₁ v₁ = d u₂ v₂ →
      u₁ = u₂ ∧ v₁ = v₂ := fun u₁ v₁ u₂ v₂ h1 h2 heq ↦ by
    by_cases hl1 : τ u₁ < τ v₁ <;> by_cases hl2 : τ u₂ < τ v₂ <;>
      simp only [d, hl1, hl2, ↓reduceIte] at heq
    · obtain ⟨hu, hv⟩ := hc_inj _ _ _ _ hl1 hl2 heq; exact ⟨τ.injective hu, τ.injective hv⟩
    · obtain ⟨hu, hv⟩ := hc_inj _ _ _ _ hl1
        (lt_of_le_of_ne (not_lt.mp hl2) (τ.injective.ne h2.ne).symm) heq
      have hc : u₁ = v₂ ∧ v₁ = u₂ := ⟨τ.injective hu, τ.injective hv⟩; omega
    · obtain ⟨hu, hv⟩ := hc_inj _ _ _ _
        (lt_of_le_of_ne (not_lt.mp hl1) (τ.injective.ne h1.ne).symm) hl2 heq
      have hc : v₁ = u₂ ∧ u₁ = v₂ := ⟨τ.injective hu, τ.injective hv⟩; omega
    · obtain ⟨hu, hv⟩ := hc_inj _ _ _ _
        (lt_of_le_of_ne (not_lt.mp hl1) (τ.injective.ne h1.ne).symm)
        (lt_of_le_of_ne (not_lt.mp hl2) (τ.injective.ne h2.ne).symm) heq
      exact ⟨τ.injective hv, τ.injective hu⟩
  have hd01 : d 0 1 = 0 := by simp [d, hτ0, hτ1, hab₀, hc0]
  have hbool := cross_ratio_ne_of_perm hd01 fun u₁ v₁ u₂ v₂ h1 h2 hne heq ↦ by
    obtain ⟨rfl, rfl⟩ := hd_inj u₁ v₁ u₂ v₂ h1 h2 heq; exact hne.elim (· rfl) (· rfl)
  have hid_R := cross_ratio_eq_of_realization (hp_inj.comp τ.injective) hd_mem; rw [hd01] at hid_R
  have hid_Z : det2BadInt 0 (d 1 3) * det2BadInt (d 0 3) (d 2 3) * det2BadInt (d 0 2) (d 1 2) =
      det2BadInt 0 (d 1 2) * det2BadInt (d 0 2) (d 2 3) * det2BadInt (d 0 3) (d 1 3) := by
    have hdet2 : ∀ i j : Fin 6, det2R (k4BadVecs i) (k4BadVecs j) = ((det2BadInt i j : ℤ) : ℝ) :=
      fun i j ↦ by simp only [det2R, det2BadInt, (k4BadVecs_eq_cast i).1, (k4BadVecs_eq_cast i).2,
        (k4BadVecs_eq_cast j).1, (k4BadVecs_eq_cast j).2]; push_cast; ring
    apply Int.cast_injective (α := ℝ); push_cast; simpa [hdet2] using hid_R
  simp only [checkNoCrossRatio, bne_iff_ne, ne_eq] at hbool; exact hbool hid_Z

/-- **Direction-sensitivity impossibility theorem.** There is no finite point set
`P' : Finset (Fin 2 → ℝ)` and partition-preserving hypergraph isomorphism (allowing any
permutation `σ : Equiv.Perm (Fin 6)` of the `6` direction parts) between
`planeDirHypergraph k4GoodPoints k4GoodDirs` and `planeDirHypergraph P' k4BadDirs`. -/
theorem not_exists_partite_iso_k4BadDirs :
    ¬ ∃ (P' : Finset (Fin 2 → ℝ)) (σ : Equiv.Perm (Fin 6))
      (φ : (planeDirHypergraph k4GoodPoints k4GoodDirs).Iso
        (planeDirHypergraph P' k4BadDirs)),
      ∀ i : Fin 6, Hypergraph.mapSet φ.toEquiv (planeDirPart k4GoodPoints k4GoodDirs i) =
        planeDirPart P' k4BadDirs (σ i) := by
  rintro ⟨P', σ, φ, hpart⟩
  let H₁ := planeDirHypergraph k4GoodPoints k4GoodDirs; let H₂ := planeDirHypergraph P' k4BadDirs
  have hP'_card : P'.card = 4 := by
    rw [← planeDirHypergraph_size (by decide) P' k4BadDirs_injective
        fun i ↦ finrank_dirOfVec (k4BadVecs_ne_zero i), ← φ.size_eq,
      planeDirHypergraph_size (by decide) k4GoodPoints k4GoodDirs_injective
        fun i ↦ finrank_dirOfVec (k4GoodVecs_ne_zero i), k4GoodPoints_card]
  let eP : Fin 4 ≃ P' := (Fintype.equivFinOfCardEq (by simp [hP'_card])).symm
  let p : Fin 4 → Fin 2 → ℝ := fun a ↦ (eP a).1
  have hp_inj : Function.Injective p := fun a b hab ↦ eP.injective (Subtype.ext hab)
  have hp_surj : ∀ x ∈ P', ∃ a : Fin 4, p a = x := fun x hx ↦
    ⟨eP.symm ⟨x, hx⟩, congrArg Subtype.val (eP.apply_symm_apply ⟨x, hx⟩)⟩
  have hj_pair : ∀ j : Fin 6, ∃ a b : Fin 4, a < b ∧ p b - p a ∈ k4BadDirs j := fun j ↦ by
    let i := σ.symm j
    obtain ⟨x₁, hx₁, x₂, hx₂, hx_ne, hx_mem, _⟩ := k4Good_every_pair_collinear.2.1 i
    let L₁ := AffineSubspace.mk' x₁ (k4GoodDirs i)
    have hL₁_e1 : L₁ ∈ planeDirEdge k4GoodDirs x₁ := (mem_planeDirEdge_iff _ _ _).mpr ⟨i, rfl⟩
    have hL₁_e2 : L₁ ∈ planeDirEdge k4GoodDirs x₂ :=
      (mem_planeDirEdge_iff _ _ _).mpr ⟨i, (mk'_eq_mk'_iff _ _ _ _).mpr ⟨rfl, hx_mem⟩⟩
    have he1 : planeDirEdge k4GoodDirs x₁ ∈ E(H₁) := ⟨x₁, hx₁, rfl⟩
    have he2 : planeDirEdge k4GoodDirs x₂ ∈ E(H₁) := ⟨x₂, hx₂, rfl⟩
    have hL₁_V : L₁ ∈ V(H₁) := H₁.mem_vertexSet_of_mem_edgeSet he1 hL₁_e1
    have hL₁'_part : (φ.toEquiv ⟨L₁, hL₁_V⟩).1 ∈ planeDirPart P' k4BadDirs j := by
      have hm : (φ.toEquiv ⟨L₁, hL₁_V⟩).1 ∈
          Hypergraph.mapSet φ.toEquiv (planeDirPart k4GoodPoints k4GoodDirs i) :=
        (Hypergraph.mem_mapSet_iff φ.toEquiv).mpr ⟨⟨L₁, hL₁_V⟩, ⟨x₁, hx₁, rfl⟩, rfl⟩
      rwa [hpart i, Equiv.apply_symm_apply] at hm
    obtain ⟨y₁, hy₁, hy₁_eq⟩ := (φ.map_edgeSet ▸ Set.mem_image_of_mem _ he1 :
      Hypergraph.mapSet φ.toEquiv (planeDirEdge k4GoodDirs x₁) ∈ E(H₂))
    obtain ⟨y₂, hy₂, hy₂_eq⟩ := (φ.map_edgeSet ▸ Set.mem_image_of_mem _ he2 :
      Hypergraph.mapSet φ.toEquiv (planeDirEdge k4GoodDirs x₂) ∈ E(H₂))
    obtain ⟨a, rfl⟩ := hp_surj y₁ hy₁; obtain ⟨b, rfl⟩ := hp_surj y₂ hy₂
    have hab_ne : a ≠ b := by
      rintro rfl; have hb := congrArg (Hypergraph.mapSet φ.toEquiv.symm) (hy₁_eq.symm.trans hy₂_eq)
      rw [Hypergraph.mapSet_symm_mapSet φ.toEquiv (H₁.subset_vertexSet_of_mem_edgeSet he1),
        Hypergraph.mapSet_symm_mapSet φ.toEquiv (H₁.subset_vertexSet_of_mem_edgeSet he2)] at hb
      exact (planeDirEdge_injective (by decide) k4GoodDirs_injective
        fun r ↦ finrank_dirOfVec (k4GoodVecs_ne_zero r)).ne hx_ne hb
    obtain ⟨q₀, _, hLq⟩ := (mem_planeDirPart_iff P' k4BadDirs j _).mp hL₁'_part
    obtain ⟨j₁, hj₁⟩ := (mem_planeDirEdge_iff k4BadDirs (p a) _).mp
      (hy₁_eq ▸ (Hypergraph.val_mem_mapSet_iff φ.toEquiv ⟨L₁, hL₁_V⟩).mpr hL₁_e1)
    obtain ⟨j₂, hj₂⟩ := (mem_planeDirEdge_iff k4BadDirs (p b) _).mp
      (hy₂_eq ▸ (Hypergraph.val_mem_mapSet_iff φ.toEquiv ⟨L₁, hL₁_V⟩).mpr hL₁_e2)
    rw [k4BadDirs_injective ((mk'_eq_mk'_iff _ q₀ _ _).mp (hj₁.symm.trans hLq)).1] at hj₁
    rw [k4BadDirs_injective ((mk'_eq_mk'_iff _ q₀ _ _).mp (hj₂.symm.trans hLq)).1] at hj₂
    have hdiff := ((mk'_eq_mk'_iff (p a) (p b) _ _).mp (hj₁.symm.trans hj₂)).2
    exact (lt_or_gt_of_ne hab_ne).elim (fun h ↦ ⟨a, b, h, hdiff⟩)
      fun h ↦ ⟨b, a, h, by simpa using Submodule.neg_mem (k4BadDirs j) hdiff⟩
  choose f_a f_b hf_ab hf_mem using hj_pair
  let Pairs := {e : Fin 4 × Fin 4 // e.1 < e.2}
  let g : Fin 6 → Pairs := fun j ↦ ⟨(f_a j, f_b j), hf_ab j⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ heq ↦ by
    have hfa : f_a j₁ = f_a j₂ := congrArg (fun x : Pairs ↦ x.1.1) heq
    have hfb : f_b j₁ = f_b j₂ := congrArg (fun x : Pairs ↦ x.1.2) heq
    by_contra hj_ne
    exact sub_ne_zero.mpr (hp_inj.ne (hf_ab j₁).ne') (eq_zero_of_mem_inf_finrank_one
      (finrank_dirOfVec (k4BadVecs_ne_zero j₁)) (finrank_dirOfVec (k4BadVecs_ne_zero j₂))
      (fun h ↦ hj_ne (k4BadDirs_injective h)) (hf_mem j₁) (hfa ▸ hfb ▸ hf_mem j₂))
  let gEquiv : Fin 6 ≃ Pairs :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by decide⟩)
  let c : Fin 4 → Fin 4 → Fin 6 := fun a b ↦ if h : a < b then gEquiv.symm ⟨(a, b), h⟩ else 0
  apply not_exists_k4BadDirs_realization
  refine ⟨p, c, hp_inj, fun a b hab ↦ ?_, fun a₁ b₁ a₂ b₂ h1 h2 heq ↦ ?_⟩
  · simp only [c, dite_eq_left hab]; let j := gEquiv.symm ⟨(a, b), hab⟩
    have hj : g j = ⟨(a, b), hab⟩ := gEquiv.apply_symm_apply ⟨(a, b), hab⟩
    have hfa : f_a j = a := congrArg (fun x : Pairs ↦ x.1.1) hj
    have hfb : f_b j = b := congrArg (fun x : Pairs ↦ x.1.2) hj
    simpa [j, hfa, hfb] using hf_mem j
  · simp only [c, dite_eq_left h1, dite_eq_left h2] at heq
    have heq' := gEquiv.symm.injective heq
    exact ⟨congrArg (fun x : Pairs ↦ x.1.1) heq', congrArg (fun x : Pairs ↦ x.1.2) heq'⟩

end DirectionSensitivity

end Papers.arxiv_2111_13555
