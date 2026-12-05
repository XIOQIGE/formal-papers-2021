module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh HajiAkhondi-Meybodi, Arash
   Mohammadi, Jamshid Abouei, Ming Hou, Konstantinos N. Plataniotis, "Joint Transmission Scheme
   and Coded Content Placement in Cluster-centric UAV-aided Cellular Networks", arXiv:2101.11787
   (updated 2021-07-15), https://arxiv.org/abs/2101.11787. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inter-Cluster Coded Segment Placement on Hexagonal Lattices and 2-D UAV Deployment

Formalizes under standard Lean axioms the spatial clustering and placement geometry of
Zohreh HajiAkhondi-Meybodi, Arash Mohammadi, Jamshid Abouei, Ming Hou, and
Konstantinos N. Plataniotis, *"Joint Transmission Scheme and Coded Content Placement in
Cluster-centric UAV-aided Cellular Networks"* (`arXiv:2101.11787`, `Parastoo_IoT_vf.tex`,
Subsections III-B and III-D):

1. **Single inter-cluster orthogonal segment placement**: unit-binary segment indicator rows,
   pairwise row-orthogonal FAP placement matrices, characterization via injective segment
   assignments, feasibility iff $N_b \le N_s$ (for $N_a > 0$), canonical placement construction,
   and bijective full segment coverage across an inter-cluster when $N_b = N_s$.
2. **Multiple inter-clusters on the hexagonal cellular lattice**: Euclidean embedding of axial
   hexagonal coordinates $\mathbb{Z} \times \mathbb{Z} \to \mathbb{R}^2$, the order-$6$
   counter-clockwise $60^\circ$ lattice rotation preserving Euclidean norm with inner-product
   cosine $1/2$, the cellular reuse factor $N = w^2 + w z + z^2$ as both squared shift norm and
   sublattice generator determinant, the $7$-cell hexagonal inter-cluster, and the exact
   $7$-color $(w, z) = (2, 1)$ periodic reuse tiling for $N_s = 7$.
3. **2-D deployment of UAVs in intra-clusters**: unsquared Euclidean distance objective, cluster
   centroid (arithmetic mean) identity, strict nearest-UAV Voronoi cell uniqueness and agreement
   with canonical tie-breaking Voronoi assignment, simultaneous Voronoi assignment optimality for
   both unsquared and squared $K$-means objectives, unique squared-distance centroid optimality,
   monotone Lloyd alternating-minimization descent, unconditional finite-step termination, the
   Cauchy–Schwarz bridge between unsquared and squared objectives, and an explicit non-collinear
   three-user witness separating the unsquared Fermat–Weber objective from the cluster mean.

## Main declarations

- `Papers.arxiv_2101_11787.IsUnitBinaryRow`,
  `Papers.arxiv_2101_11787.isUnitBinaryRow_iff_existsUnique`,
  `Papers.arxiv_2101_11787.isUnitBinaryRow_iff_exists_single`: unit-binary segment row predicate
  and standard-basis characterizations.
- `Papers.arxiv_2101_11787.IsOrthogonalSegmentPlacement`,
  `Papers.arxiv_2101_11787.isOrthogonalSegmentPlacement_iff_injective`,
  `Papers.arxiv_2101_11787.exists_orthogonalSegmentPlacement_iff`,
  `Papers.arxiv_2101_11787.canonicalClusterPlacement`,
  `Papers.arxiv_2101_11787.existsUnique_fap_storing_segment`,
  `Papers.arxiv_2101_11787.sum_orthogonalSegmentPlacement_eq_one`: inter-cluster orthogonal
  segment placement matrices, feasibility bound, canonical placement, and full coverage at
  $N_b = N_s$.
- `Papers.arxiv_2101_11787.hexLatticeEmbed`, `Papers.arxiv_2101_11787.hexRot60`,
  `Papers.arxiv_2101_11787.hexRot60AddEquiv`, `Papers.arxiv_2101_11787.hexReuseFactor`,
  `Papers.arxiv_2101_11787.hexReuseMatrix`, `Papers.arxiv_2101_11787.hexReuseShift`,
  `Papers.arxiv_2101_11787.hexUnitDir`, `Papers.arxiv_2101_11787.hexSevenCellCluster`:
  hexagonal cellular lattice geometry, $60^\circ$ rotation, reuse norm/determinant identities, and
  $7$-cell hexagonal cluster.
- `Papers.arxiv_2101_11787.hexColor7`, `Papers.arxiv_2101_11787.hexTiledPlacement7`,
  `Papers.arxiv_2101_11787.hexColor7_hexReuseShift`,
  `Papers.arxiv_2101_11787.hexTiledPlacement7_hexReuseShift`,
  `Papers.arxiv_2101_11787.image_hexColor7_hexSevenCellCluster`,
  `Papers.arxiv_2101_11787.dotProduct_hexTiledPlacement7_eq_zero`,
  `Papers.arxiv_2101_11787.sum_hexTiledPlacement7_hexSevenCellCluster`,
  `Papers.arxiv_2101_11787.not_isOrthogonalSegmentPlacement_of_const_index`: exact $(2, 1)$
  shift-invariant $7$-cell hexagonal tiling and impossibility of a constant scalar reuse index.
- `Papers.arxiv_2101_11787.uavUnsquaredDistObj`, `Papers.arxiv_2101_11787.uavClusterCentroid`,
  `Papers.arxiv_2101_11787.IsStrictNearestCenter`,
  `Papers.arxiv_2101_11787.uavUnsquaredDistObj_voronoi_le`,
  `Papers.arxiv_2101_11787.voronoiCluster_le_both_objectives`,
  `Papers.arxiv_2101_11787.partitionWCSS_uavLloydStep_le`,
  `Papers.arxiv_2101_11787.not_strictAnti_partitionWCSS_uavClusterCentroid`,
  `Papers.arxiv_2101_11787.exists_isGenCVTStopped_iterate_uav`,
  `Papers.arxiv_2101_11787.uavUnsquaredDistObj_le_sqrt_card_mul_partitionWCSS`,
  `Papers.arxiv_2101_11787.exists_unsquaredDist_lt_uavClusterCentroid`: 2-D UAV intra-cluster
  deployment, Voronoi and centroid optimality, Lloyd descent, finite termination, Cauchy–Schwarz
  bound, and unsquared-vs-squared centroid separation.

## Source correspondence

- `Parastoo_IoT_vf.tex`, Subsection III-B (lines 282–313), Fig. 2, and Algorithm 1
  (lines 414–415):
  - Eq. (18): `IsUnitBinaryRow`, `IsOrthogonalSegmentPlacement`,
    `IsOrthogonalSegmentPlacement.mul_transpose_diag_eq_zero`,
    `isOrthogonalSegmentPlacement_iff_injective`, `exists_orthogonalSegmentPlacement_iff`,
    `canonicalClusterPlacement`, `existsUnique_fap_storing_segment`,
    `sum_orthogonalSegmentPlacement_eq_one`.
  - Eq. (19) and Fig. 2: `hexLatticeEmbed`, `hexRot60`, `hexReuseFactor`,
    `norm_sq_hexLatticeEmbed`, `det_hexReuseMatrix`, `hexReuseShift`, `hexUnitDir`,
    `hexSevenCellCluster`, `hexReuseFactor_two_one`, `hexColor7`, `hexTiledPlacement7`,
    `hexTiledPlacement7_hexReuseShift`, `image_hexColor7_hexSevenCellCluster`,
    `dotProduct_hexTiledPlacement7_eq_zero`, `sum_hexTiledPlacement7_hexSevenCellCluster`.
- `Parastoo_IoT_vf.tex`, Subsection III-D (lines 442–463) and Section IV Fig. 4:
  - Eq. (29): `uavUnsquaredDistObj`, `uavUnsquaredDistObj_voronoi_le`,
    `uavUnsquaredDistObj_le_sqrt_card_mul_partitionWCSS`.
  - Eq. (30): `uavClusterCentroid`, `uavClusterCentroid_eq_mean`,
    `clusterWCSS_uavClusterCentroid_le`, `clusterWCSS_eq_uavClusterCentroid_iff`,
    `partitionWCSS_uavLloydStep_le`, `not_strictAnti_partitionWCSS_uavClusterCentroid`,
    `exists_isGenCVTStopped_iterate_uav`.
  - Eq. (31): `IsStrictNearestCenter`, `IsStrictNearestCenter.unique`,
    `genVoronoiAssign_eq_of_isStrictNearestCenter`, `voronoiCluster_le_both_objectives`.

## Formalization notes

1. **Scalar reuse index notation in Eq. (19) (Subsection III-B)**:
   Eq. (19) writes $\bm{Z}^{(f_k)} = \bm{Z}^{(f_i)}$ if $k = w^2 + w z + z^2$. Read literally as
   a single fixed FAP index $k$ independent of $i$, this would force every FAP $f_i$ in an
   inter-cluster to share the same matrix $\bm{Z}^{(f_k)}$, which is incompatible with the
   row-orthogonality condition Eq. (18) whenever $N_b \ge 2$ and $N_a \ge 1$
   (`not_isOrthogonalSegmentPlacement_of_const_index`). As explained in the prose immediately
   following Eq. (19) and illustrated in Fig. 2, $N = w^2 + w z + z^2$ (`hexReuseFactor`) is the
   cellular cluster reuse size, while the co-content cell associated with cell $p$ is obtained by
   moving $w$ steps along a lattice direction and $z$ steps after a $60^\circ$ counter-clockwise
   rotation (`hexReuseShift`), proved periodic and intra-cluster orthogonal at $(w, z) = (2, 1)$,
   $N_s = 7$ in `hexTiledPlacement7_hexReuseShift` and `dotProduct_hexTiledPlacement7_eq_zero`.
2. **Unsquared Euclidean distance in Eq. (29) vs. the squared $K$-means mean update Eq. (30) and
   Voronoi tie-breaking in Eq. (31) (Subsection III-D)**:
   Eq. (29) writes the intra-cluster sum of *unsquared* Euclidean norms
   $\sum_{k=1}^{N_u} \sum_{j=1}^{N_g^k} \|\bm{l}_j(t) - \bm{l}_k(t)\|$ (`uavUnsquaredDistObj`),
   whereas Eq. (30) updates each UAV location to the arithmetic mean (`uavClusterCentroid`) and
   invokes the $K$-means algorithm of Kanungo et al. The arithmetic mean uniquely minimizes the
   within-cluster sum of *squared* Euclidean distances (`clusterWCSS_eq_uavClusterCentroid_iff`),
   whereas minimizing unsquared Euclidean distances is the Fermat–Weber (geometric median)
   problem: `exists_unsquaredDist_lt_uavClusterCentroid` constructs three pairwise distinct,
   affinely independent (non-collinear) ground user positions in $\mathbb{R}^2$ for which
   updating $(0, 0)$ to the cluster mean Eq. (30) strictly increases Eq. (29) while strictly
   decreasing squared WCSS. Furthermore, Eq. (31)'s strict inequality leaves equidistant ties
   unassigned; deterministic tie-breaking via `genVoronoiAssign` resolves boundary ties while
   agreeing with `IsStrictNearestCenter` on strict cells and minimizing *both* objectives
   simultaneously (`voronoiCluster_le_both_objectives`).
-/

public section

noncomputable section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2101_11787

/-! ### Section 1: Single Inter-Cluster Orthogonal Segment Placement -/

section OrthogonalSegmentPlacement

/-- Predicate asserting that a segment-indicator row `v : Fin N_s → ℝ` has binary $\{0, 1\}$
entries summing to $1$, so that exactly one segment is stored. -/
def IsUnitBinaryRow {N_s : ℕ} (v : Fin N_s → ℝ) : Prop :=
  (∀ s, v s = 0 ∨ v s = 1) ∧ ∑ s, v s = 1

lemma isUnitBinaryRow_def {N_s : ℕ} (v : Fin N_s → ℝ) :
    IsUnitBinaryRow v = ((∀ s, v s = 0 ∨ v s = 1) ∧ ∑ s, v s = 1) := by rfl

@[simp, grind =]
lemma isUnitBinaryRow_iff {N_s : ℕ} (v : Fin N_s → ℝ) :
    IsUnitBinaryRow v ↔ (∀ s, v s = 0 ∨ v s = 1) ∧ ∑ s, v s = 1 := by rfl

/-- Every entry of a unit-binary row lies in $[0, 1]$. -/
theorem IsUnitBinaryRow.bounds {N_s : ℕ} {v : Fin N_s → ℝ} (hv : IsUnitBinaryRow v)
    (s : Fin N_s) : 0 ≤ v s ∧ v s ≤ 1 := by
  rcases hv.1 s with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Existence of a unit-binary row forces a positive number of segments `0 < N_s`. -/
theorem IsUnitBinaryRow.pos_segments {N_s : ℕ} {v : Fin N_s → ℝ} (hv : IsUnitBinaryRow v) :
    0 < N_s := by
  by_contra h
  have hzero : N_s = 0 := Nat.eq_zero_of_not_pos h
  subst hzero
  have hsum := hv.2
  simp at hsum

/-- A vector `v : Fin N_s → ℝ` is a unit-binary row if and only if there exists a unique segment
index `s` with `v s = 1` and all other entries vanish. -/
theorem isUnitBinaryRow_iff_existsUnique {N_s : ℕ} {v : Fin N_s → ℝ} :
    IsUnitBinaryRow v ↔ ∃! s : Fin N_s, v s = 1 ∧ ∀ s' ≠ s, v s' = 0 := by
  constructor
  · rintro ⟨h01, hsum⟩
    have hex : ∃ s : Fin N_s, v s ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ s : Fin N_s, v s = 0 := Finset.sum_eq_zero fun s _ ↦ hall s
      linarith
    obtain ⟨s, hsne⟩ := hex
    have hs1 : v s = 1 := (h01 s).resolve_left hsne
    have herase : ∑ s' ∈ Finset.univ.erase s, v s' = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ v (Finset.mem_univ s)
      linarith
    have hnn : ∀ s' ∈ Finset.univ.erase s, 0 ≤ v s' := fun s' _ ↦ by
      rcases h01 s' with h0 | h1 <;> linarith
    have hall0 : ∀ s', s' ≠ s → v s' = 0 := fun s' hs' ↦
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp herase s'
        (Finset.mem_erase.mpr ⟨hs', Finset.mem_univ s'⟩)
    refine ⟨s, ⟨hs1, hall0⟩, ?_⟩
    rintro t ⟨ht1, _⟩
    by_contra hts
    have ht0 := hall0 t hts
    linarith
  · rintro ⟨s, ⟨hs1, hall0⟩, _⟩
    refine ⟨fun s' ↦ ?_, ?_⟩
    · by_cases h : s' = s
      · right; rw [h, hs1]
      · left; exact hall0 s' h
    · rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ s), hs1]
      have h0 : ∑ s' ∈ Finset.univ.erase s, v s' = 0 :=
        Finset.sum_eq_zero fun s' hs' ↦ hall0 s' (Finset.mem_erase.mp hs').1
      linarith

/-- A vector `v : Fin N_s → ℝ` is a unit-binary row if and only if it is a standard basis vector
`Pi.single s 1` for some segment index `s : Fin N_s`. -/
theorem isUnitBinaryRow_iff_exists_single {N_s : ℕ} {v : Fin N_s → ℝ} :
    IsUnitBinaryRow v ↔ ∃ s : Fin N_s, v = Pi.single s 1 := by
  rw [isUnitBinaryRow_iff_existsUnique]
  constructor
  · rintro ⟨s, ⟨hs1, hall0⟩, _⟩
    refine ⟨s, funext fun s' ↦ ?_⟩
    by_cases h : s' = s
    · subst h; simp [hs1]
    · simp [Pi.single_eq_of_ne h, hall0 s' h]
  · rintro ⟨s, rfl⟩
    refine ⟨s, ⟨Pi.single_eq_same s 1, fun s' hs' ↦ Pi.single_eq_of_ne hs' 1⟩, ?_⟩
    rintro t ⟨ht1, _⟩
    by_contra hts
    have ht0 : (Pi.single s (1 : ℝ) : Fin N_s → ℝ) t = 0 := Pi.single_eq_of_ne hts 1
    linarith

private lemma dotProduct_pi_single_one {N_s : ℕ} (s₁ s₂ : Fin N_s) :
    dotProduct (Pi.single s₁ (1 : ℝ)) (Pi.single s₂ (1 : ℝ)) = if s₁ = s₂ then 1 else 0 := by
  simp only [dotProduct, Pi.single_apply]
  by_cases h : s₁ = s₂
  · subst h
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [Finset.sum_eq_single s₁]
    · simp
    · intro b _ hb; simp [hb]
    · intro habs; exact absurd (Finset.mem_univ s₁) habs
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs₁ : s = s₁
    · subst hs₁; simp [h]
    · simp [hs₁]

/-- Predicate asserting that `Z : Fin N_b → Matrix (Fin N_a) (Fin N_s) ℝ` assigns to each FAP
`i : Fin N_b` and each mediocre file `l : Fin N_a` a unit-binary segment row such that distinct
FAPs in the inter-cluster have orthogonal rows for every file. -/
def IsOrthogonalSegmentPlacement {N_b N_a N_s : ℕ}
    (Z : Fin N_b → Matrix (Fin N_a) (Fin N_s) ℝ) : Prop :=
  (∀ i l, IsUnitBinaryRow (Z i l)) ∧
    ∀ i j, i ≠ j → ∀ l, dotProduct (Z i l) (Z j l) = 0

lemma isOrthogonalSegmentPlacement_def {N_b N_a N_s : ℕ}
    (Z : Fin N_b → Matrix (Fin N_a) (Fin N_s) ℝ) :
    IsOrthogonalSegmentPlacement Z =
      ((∀ i l, IsUnitBinaryRow (Z i l)) ∧
        ∀ i j, i ≠ j → ∀ l, dotProduct (Z i l) (Z j l) = 0) := by rfl

@[simp, grind =]
lemma isOrthogonalSegmentPlacement_iff {N_b N_a N_s : ℕ}
    (Z : Fin N_b → Matrix (Fin N_a) (Fin N_s) ℝ) :
    IsOrthogonalSegmentPlacement Z ↔
      (∀ i l, IsUnitBinaryRow (Z i l)) ∧
        ∀ i j, i ≠ j → ∀ l, dotProduct (Z i l) (Z j l) = 0 := by rfl

/-- Under `IsOrthogonalSegmentPlacement Z`, the `(l, l)` diagonal entry of `Z i * (Z j)ᵀ` vanishes
for every pair of distinct FAPs `i ≠ j` and every mediocre file `l`. -/
theorem IsOrthogonalSegmentPlacement.mul_transpose_diag_eq_zero {N_b N_a N_s : ℕ}
    {Z : Fin N_b → Matrix (Fin N_a) (Fin N_s) ℝ} (hZ : IsOrthogonalSegmentPlacement Z)
    {i j : Fin N_b} (hij : i ≠ j) (l : Fin N_a) :
    (Z i * (Z j)ᵀ) l l = 0 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using hZ.2 i j hij l

/-- Equivalence between row-wise `dotProduct` orthogonality and vanishing diagonal entries of
`Z i * (Z j)ᵀ` for unit-binary placement matrices. -/
theorem isOrthogonalSegmentPlacement_iff_mul_transpose_diag {N_b N_a N_s : ℕ}
    {Z : Fin N_b → Matrix (Fin N_a) (Fin N_s) ℝ} :
    IsOrthogonalSegmentPlacement Z ↔
      (∀ i l, IsUnitBinaryRow (Z i l)) ∧
        ∀ i j, i ≠ j → ∀ l, (Z i * (Z j)ᵀ) l l = 0 := by
  simp only [isOrthogonalSegmentPlacement_iff, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]

/-- Characterization of `IsOrthogonalSegmentPlacement`: a family `Z` of placement matrices is
orthogonal if and only if each file `l` has an injective segment-selection map
`σ l : Fin N_b → Fin N_s` with `Z i l = Pi.single (σ l i) 1`. -/
theorem isOrthogonalSegmentPlacement_iff_injective {N_b N_a N_s : ℕ}
    {Z : Fin N_b → Matrix (Fin N_a) (Fin N_s) ℝ} :
    IsOrthogonalSegmentPlacement Z ↔
      ∃ σ : Fin N_a → Fin N_b → Fin N_s,
        (∀ l, Function.Injective (σ l)) ∧ ∀ i l, Z i l = Pi.single (σ l i) 1 := by
  constructor
  · rintro ⟨hunit, horth⟩
    have hex : ∀ l i, ∃ s : Fin N_s, Z i l = Pi.single s 1 := fun l i ↦
      isUnitBinaryRow_iff_exists_single.mp (hunit i l)
    choose σ hσ using hex
    refine ⟨σ, fun l i j hij ↦ ?_, fun i l ↦ hσ l i⟩
    by_contra hne
    have h0 := horth i j hne l
    rw [hσ l i, hσ l j, dotProduct_pi_single_one, hij] at h0
    norm_num at h0
  · rintro ⟨σ, hinj, hsingle⟩
    refine ⟨fun i l ↦ isUnitBinaryRow_iff_exists_single.mpr ⟨σ l i, hsingle i l⟩,
      fun i j hne l ↦ ?_⟩
    rw [hsingle i l, hsingle j l, dotProduct_pi_single_one]
    have hσne : σ l i ≠ σ l j := fun heq ↦ hne (hinj l heq)
    simp [hσne]

/-- Canonical orthogonal segment placement for an inter-cluster of `N_s` FAPs, assigning segment
`i` of every mediocre content `l` to FAP `i`. -/
def canonicalClusterPlacement (N_a N_s : ℕ) : Fin N_s → Matrix (Fin N_a) (Fin N_s) ℝ :=
  fun i ↦ Matrix.of fun _ s ↦ if s = i then 1 else 0

lemma canonicalClusterPlacement_def (N_a N_s : ℕ) :
    canonicalClusterPlacement N_a N_s =
      fun i ↦ Matrix.of fun _ s ↦ if s = i then 1 else 0 := by rfl

@[simp, grind =]
lemma canonicalClusterPlacement_apply (N_a N_s : ℕ) (i : Fin N_s) (l : Fin N_a) (s : Fin N_s) :
    canonicalClusterPlacement N_a N_s i l s = if s = i then 1 else 0 := by rfl

/-- The canonical placement `canonicalClusterPlacement N_a N_s` satisfies
`IsOrthogonalSegmentPlacement` for all `N_a` and `N_s`. -/
theorem isOrthogonalSegmentPlacement_canonicalClusterPlacement (N_a N_s : ℕ) :
    IsOrthogonalSegmentPlacement (canonicalClusterPlacement N_a N_s) := by
  rw [isOrthogonalSegmentPlacement_iff_injective]
  refine ⟨fun _ i ↦ i, fun _ ↦ Function.injective_id, fun i l ↦ ?_⟩
  ext s
  simp [canonicalClusterPlacement_apply, Pi.single_apply]

/-- When there is at least one mediocre file (`0 < N_a`), an orthogonal inter-cluster segment
placement for `N_b` FAPs over `N_s` segments exists if and only if `N_b ≤ N_s`. -/
theorem exists_orthogonalSegmentPlacement_iff {N_b N_a N_s : ℕ} (hNa : 0 < N_a) :
    (∃ Z : Fin N_b → Matrix (Fin N_a) (Fin N_s) ℝ, IsOrthogonalSegmentPlacement Z) ↔
      N_b ≤ N_s := by
  constructor
  · rintro ⟨Z, hZ⟩
    obtain ⟨σ, hinj, _⟩ := isOrthogonalSegmentPlacement_iff_injective.mp hZ
    have hcard := Fintype.card_le_of_injective (σ ⟨0, hNa⟩) (hinj ⟨0, hNa⟩)
    simpa only [Fintype.card_fin] using hcard
  · intro hle
    refine ⟨fun i ↦ Matrix.of fun _ ↦ Pi.single (Fin.castLE hle i) 1, ?_⟩
    rw [isOrthogonalSegmentPlacement_iff_injective]
    exact ⟨fun _ ↦ Fin.castLE hle, fun _ ↦ Fin.castLE_injective hle, fun _ _ ↦ rfl⟩

/-- **Full inter-cluster segment coverage (`N_b = N_s`)**: under any orthogonal segment placement
across `N_s` FAPs, every segment `s` of every mediocre file `l` is stored by a unique FAP in the
inter-cluster. -/
theorem existsUnique_fap_storing_segment {N_a N_s : ℕ}
    {Z : Fin N_s → Matrix (Fin N_a) (Fin N_s) ℝ} (hZ : IsOrthogonalSegmentPlacement Z)
    (l : Fin N_a) (s : Fin N_s) :
    ∃! i : Fin N_s, Z i l s = 1 := by
  obtain ⟨σ, hinj, hsingle⟩ := isOrthogonalSegmentPlacement_iff_injective.mp hZ
  have hbij : Function.Bijective (σ l) := Finite.injective_iff_bijective.mp (hinj l)
  obtain ⟨i, hi, huniq⟩ := hbij.existsUnique s
  refine ⟨i, ?_, fun j hj ↦ huniq j ?_⟩
  · dsimp only
    rw [congrFun (hsingle i l) s, hi, Pi.single_eq_same]
  · dsimp only at hj ⊢
    rw [congrFun (hsingle j l) s] at hj
    by_contra hne
    have h0 : (Pi.single (σ l j) (1 : ℝ) : Fin N_s → ℝ) s = 0 :=
      Pi.single_eq_of_ne (Ne.symm hne) 1
    linarith

/-- **Inter-cluster partition of unity (`N_b = N_s`)**: under any orthogonal segment placement
across `N_s` FAPs, summing the `(l, s)` indicator across all FAPs in the inter-cluster yields $1$
for every mediocre file `l` and segment `s`. -/
theorem sum_orthogonalSegmentPlacement_eq_one {N_a N_s : ℕ}
    {Z : Fin N_s → Matrix (Fin N_a) (Fin N_s) ℝ} (hZ : IsOrthogonalSegmentPlacement Z)
    (l : Fin N_a) (s : Fin N_s) :
    ∑ i : Fin N_s, Z i l s = 1 := by
  obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_fap_storing_segment hZ l s
  rw [Finset.sum_eq_single i₀]
  · exact hi₀
  · intro i _ hne
    rcases (hZ.1 i l).1 s with h0 | h1
    · exact h0
    · exact absurd (huniq i h1) hne
  · intro habs; exact absurd (Finset.mem_univ i₀) habs

/-- If `2 ≤ N_b` and `0 < N_a`, no family `Z : Fin N_b → Matrix (Fin N_a) (Fin N_s) ℝ` can
simultaneously satisfy `IsOrthogonalSegmentPlacement Z` and equate all `Z i` to a single constant
index `Z k`. -/
theorem not_isOrthogonalSegmentPlacement_of_const_index {N_b N_a N_s : ℕ}
    (hNb : 2 ≤ N_b) (hNa : 0 < N_a) (Z : Fin N_b → Matrix (Fin N_a) (Fin N_s) ℝ) :
    ¬ (IsOrthogonalSegmentPlacement Z ∧ ∃ k : Fin N_b, ∀ i : Fin N_b, Z k = Z i) := by
  rintro ⟨hZ, k, hconst⟩
  let i₀ : Fin N_b := ⟨0, by omega⟩
  let i₁ : Fin N_b := ⟨1, by omega⟩
  let l₀ : Fin N_a := ⟨0, hNa⟩
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have heq : Z i₀ = Z i₁ := (hconst i₀).symm.trans (hconst i₁)
  have horth := hZ.2 i₀ i₁ hne l₀
  rw [← heq] at horth
  obtain ⟨s, hs⟩ := isUnitBinaryRow_iff_exists_single.mp (hZ.1 i₀ l₀)
  rw [hs, dotProduct_pi_single_one] at horth
  simp at horth

/-- Specialization at `N_b = N_s = 7`: equating all `Z i` (`i : Fin 7`) to a fixed index `k` makes
orthogonal segment placement impossible whenever `0 < N_a`. -/
theorem not_isOrthogonalSegmentPlacement_seven_const {N_a : ℕ} (hNa : 0 < N_a)
    (Z : Fin 7 → Matrix (Fin N_a) (Fin 7) ℝ) (k : Fin 7) (hconst : ∀ i : Fin 7, Z k = Z i) :
    ¬ IsOrthogonalSegmentPlacement Z :=
  fun hZ ↦ not_isOrthogonalSegmentPlacement_of_const_index (by norm_num) hNa Z ⟨hZ, k, hconst⟩

end OrthogonalSegmentPlacement

/-! ### Section 2: Multiple Inter-Clusters on the Hexagonal Cellular Lattice -/

section HexagonalLatticeReuse

/-- Euclidean plane embedding of axial hexagonal cell coordinates `(w, z) ∈ ℤ × ℤ`, mapping
`(1, 0)` to `(1, 0)` and `(0, 1)` to `(1 / 2, √3 / 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
def hexLatticeEmbed (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![(p.1 : ℝ) + (p.2 : ℝ) / 2, Real.sqrt 3 / 2 * (p.2 : ℝ)]

lemma hexLatticeEmbed_def (p : ℤ × ℤ) :
    hexLatticeEmbed p =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![(p.1 : ℝ) + (p.2 : ℝ) / 2, Real.sqrt 3 / 2 * (p.2 : ℝ)] := by rfl

@[simp, grind =]
lemma hexLatticeEmbed_coord_zero (p : ℤ × ℤ) :
    hexLatticeEmbed p 0 = (p.1 : ℝ) + (p.2 : ℝ) / 2 := by rfl

@[simp, grind =]
lemma hexLatticeEmbed_coord_one (p : ℤ × ℤ) :
    hexLatticeEmbed p 1 = Real.sqrt 3 / 2 * (p.2 : ℝ) := by rfl

/-- The hexagonal lattice embedding maps the origin `(0, 0)` to `0` in `ℝ²`. -/
@[simp]
theorem hexLatticeEmbed_origin : hexLatticeEmbed (0, 0) = 0 := by
  ext i; fin_cases i <;> simp

/-- The hexagonal lattice embedding is additive on axial coordinates `ℤ × ℤ`. -/
theorem hexLatticeEmbed_add (p q : ℤ × ℤ) :
    hexLatticeEmbed (p.1 + q.1, p.2 + q.2) = hexLatticeEmbed p + hexLatticeEmbed q := by
  ext i; fin_cases i <;> simp <;> ring

/-- The hexagonal lattice embedding `ℤ × ℤ → EuclideanSpace ℝ (Fin 2)` is injective. -/
theorem hexLatticeEmbed_injective : Function.Injective hexLatticeEmbed := by
  intro p q hpq
  have h1 : hexLatticeEmbed p 1 = hexLatticeEmbed q 1 := congrArg (fun v ↦ v 1) hpq
  simp only [hexLatticeEmbed_coord_one] at h1
  have hsqrt : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have hzR : (p.2 : ℝ) = (q.2 : ℝ) := mul_left_cancel₀ hsqrt h1
  have hz : p.2 = q.2 := Int.cast_injective hzR
  have h0 : hexLatticeEmbed p 0 = hexLatticeEmbed q 0 := congrArg (fun v ↦ v 0) hpq
  simp only [hexLatticeEmbed_coord_zero, hzR] at h0
  have hwR : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
  have hw : p.1 = q.1 := Int.cast_injective hwR
  exact Prod.ext hw hz

/-- Counter-clockwise $60^\circ$ rotation on axial hexagonal coordinates `(w, z) ↦ (-z, w + z)`. -/
def hexRot60 (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1 + p.2)

lemma hexRot60_def (p : ℤ × ℤ) : hexRot60 p = (-p.2, p.1 + p.2) := by rfl

@[simp, grind =]
lemma hexRot60_fst (p : ℤ × ℤ) : (hexRot60 p).1 = -p.2 := by rfl

@[simp, grind =]
lemma hexRot60_snd (p : ℤ × ℤ) : (hexRot60 p).2 = p.1 + p.2 := by rfl

/-- `hexRot60` packaged as an additive group automorphism `ℤ × ℤ ≃+ ℤ × ℤ` with explicit inverse
`(w, z) ↦ (w + z, -w)`. -/
def hexRot60AddEquiv : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun := hexRot60
  invFun p := (p.1 + p.2, -p.1)
  left_inv p := by ext <;> simp [hexRot60]
  right_inv p := by ext <;> simp [hexRot60]
  map_add' p q := by ext <;> simp [hexRot60] <;> ring

@[simp]
lemma hexRot60AddEquiv_apply (p : ℤ × ℤ) : hexRot60AddEquiv p = hexRot60 p := by rfl

/-- `hexRot60` is a bijection on `ℤ × ℤ`. -/
theorem hexRot60_bijective : Function.Bijective hexRot60 := hexRot60AddEquiv.bijective

/-- Iterating `hexRot60` three times negates axial coordinates ($180^\circ$ half-turn). -/
@[simp]
theorem hexRot60_iterate_three (p : ℤ × ℤ) : hexRot60^[3] p = (-p.1, -p.2) := by
  ext <;> simp [Function.iterate_succ_apply', hexRot60]

/-- Iterating `hexRot60` six times is the identity on `ℤ × ℤ` (exact rotational order $6$). -/
@[simp]
theorem hexRot60_iterate_six (p : ℤ × ℤ) : hexRot60^[6] p = p := by
  change hexRot60^[3] (hexRot60^[3] p) = p
  simp

/-- Cellular cluster reuse factor $N = w^2 + w z + z^2$ for hexagonal shift parameters
$(w, z) ∈ \mathbb{Z} \times \mathbb{Z}$. -/
def hexReuseFactor (w z : ℤ) : ℤ := w ^ 2 + w * z + z ^ 2

lemma hexReuseFactor_def (w z : ℤ) : hexReuseFactor w z = w ^ 2 + w * z + z ^ 2 := by rfl

@[simp, grind =]
lemma hexReuseFactor_apply (w z : ℤ) : hexReuseFactor w z = w ^ 2 + w * z + z ^ 2 := by rfl

/-- Squared Euclidean norm identity: the squared Euclidean distance of `hexLatticeEmbed (w, z)` from
the origin equals `hexReuseFactor w z`. -/
theorem norm_sq_hexLatticeEmbed (w z : ℤ) :
    ‖hexLatticeEmbed (w, z)‖ ^ 2 = (hexReuseFactor w z : ℝ) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, hexLatticeEmbed_coord_zero, hexLatticeEmbed_coord_one,
    hexReuseFactor_apply, Int.cast_add, Int.cast_pow, Int.cast_mul]
  calc ((w : ℝ) + (z : ℝ) / 2) ^ 2 + (Real.sqrt 3 / 2 * (z : ℝ)) ^ 2
      = (w : ℝ) ^ 2 + (w : ℝ) * (z : ℝ) + (z : ℝ) ^ 2 / 4 +
          Real.sqrt 3 ^ 2 * ((z : ℝ) ^ 2 / 4) := by ring
    _ = (w : ℝ) ^ 2 + (w : ℝ) * (z : ℝ) + (z : ℝ) ^ 2 := by rw [hsq3]; ring

/-- `hexReuseFactor` is invariant under the $60^\circ$ lattice rotation `hexRot60`. -/
theorem hexReuseFactor_hexRot60 (p : ℤ × ℤ) :
    hexReuseFactor (hexRot60 p).1 (hexRot60 p).2 = hexReuseFactor p.1 p.2 := by
  simp only [hexRot60_fst, hexRot60_snd, hexReuseFactor_apply]
  ring

/-- The $60^\circ$ lattice rotation `hexRot60` is a Euclidean isometry with respect to
`hexLatticeEmbed`. -/
theorem norm_hexLatticeEmbed_hexRot60 (p : ℤ × ℤ) :
    ‖hexLatticeEmbed (hexRot60 p)‖ = ‖hexLatticeEmbed p‖ := by
  have hsq : ‖hexLatticeEmbed (hexRot60 p)‖ ^ 2 = ‖hexLatticeEmbed p‖ ^ 2 := by
    rw [norm_sq_hexLatticeEmbed, norm_sq_hexLatticeEmbed, hexReuseFactor_hexRot60]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- Euclidean $60^\circ$ angle identity: the inner product between `hexLatticeEmbed p` and its
rotated image `hexLatticeEmbed (hexRot60 p)` equals `‖hexLatticeEmbed p‖ ^ 2 / 2`
($\cos 60^\circ = 1 / 2$). -/
theorem inner_hexLatticeEmbed_hexRot60 (p : ℤ × ℤ) :
    ⟪hexLatticeEmbed p, hexLatticeEmbed (hexRot60 p)⟫ = ‖hexLatticeEmbed p‖ ^ 2 / 2 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [norm_sq_hexLatticeEmbed, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, hexLatticeEmbed_coord_zero,
    hexLatticeEmbed_coord_one, hexRot60_fst, hexRot60_snd, hexReuseFactor_apply,
    Int.cast_add, Int.cast_neg, Int.cast_pow, Int.cast_mul]
  calc (-(p.2 : ℝ) + ((p.1 : ℝ) + (p.2 : ℝ)) / 2) * ((p.1 : ℝ) + (p.2 : ℝ) / 2) +
        Real.sqrt 3 / 2 * ((p.1 : ℝ) + (p.2 : ℝ)) * (Real.sqrt 3 / 2 * (p.2 : ℝ))
      = (-(p.2 : ℝ) + ((p.1 : ℝ) + (p.2 : ℝ)) / 2) * ((p.1 : ℝ) + (p.2 : ℝ) / 2) +
          (Real.sqrt 3 * Real.sqrt 3) * (((p.1 : ℝ) + (p.2 : ℝ)) * (p.2 : ℝ) / 4) := by ring
    _ = ((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) / 2 := by rw [hsq3]; ring

/-- Completing-the-square identity $4(w^2 + w z + z^2) = (2w + z)^2 + 3z^2$ over `ℤ`. -/
theorem four_mul_hexReuseFactor (w z : ℤ) :
    4 * hexReuseFactor w z = (2 * w + z) ^ 2 + 3 * z ^ 2 := by
  rw [hexReuseFactor_apply]; ring

/-- Nonnegativity of the hexagonal reuse factor `hexReuseFactor w z` for all `w, z : ℤ`. -/
theorem hexReuseFactor_nonneg (w z : ℤ) : 0 ≤ hexReuseFactor w z := by
  have h4 := four_mul_hexReuseFactor w z
  have hsq1 : 0 ≤ (2 * w + z) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ z ^ 2 := sq_nonneg _
  linarith

/-- Positive-definiteness of `hexReuseFactor`: `0 < hexReuseFactor w z` holds if and only if
`(w, z) ≠ (0, 0)`. -/
theorem hexReuseFactor_pos_iff (w z : ℤ) :
    0 < hexReuseFactor w z ↔ (w, z) ≠ (0, 0) := by
  constructor
  · rintro hpos hzero
    injection hzero with hw hz
    subst hw hz
    simp [hexReuseFactor_apply] at hpos
  · intro hne
    have hnn := hexReuseFactor_nonneg w z
    refine lt_of_le_of_ne hnn fun h0 ↦ hne ?_
    have h4 := four_mul_hexReuseFactor w z
    rw [← h0] at h4
    have hsq1 : 0 ≤ (2 * w + z) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ z ^ 2 := sq_nonneg _
    have hz2 : z ^ 2 = 0 := by linarith
    have hz : z = 0 := sq_eq_zero_iff.mp hz2
    subst hz
    have hw2 : (2 * w + 0) ^ 2 = 0 := by linarith
    have hw0 : 2 * w + 0 = 0 := sq_eq_zero_iff.mp hw2
    exact Prod.ext (by omega) rfl

/-- Integer $2 \times 2$ sublattice generator matrix whose columns are `(w, z)` and its $60^\circ$
rotation `hexRot60 (w, z) = (-z, w + z)`. -/
def hexReuseMatrix (w z : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then w else -z)
    else (if j = 0 then z else w + z)

lemma hexReuseMatrix_def (w z : ℤ) :
    hexReuseMatrix w z = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then w else -z)
      else (if j = 0 then z else w + z) := by rfl

/-- The determinant of the co-content sublattice generator matrix `hexReuseMatrix w z` equals the
reuse factor `hexReuseFactor w z = w ^ 2 + w * z + z ^ 2` (the index of the co-channel sublattice
in $\mathbb{Z}^2$). -/
theorem det_hexReuseMatrix (w z : ℤ) :
    (hexReuseMatrix w z).det = hexReuseFactor w z := by
  simp only [Matrix.det_fin_two, hexReuseMatrix_def, Matrix.of_apply, Fin.isValue,
    one_ne_zero, ↓reduceIte, hexReuseFactor_apply]
  ring

/-- Hexagonal $(w, z)$ shift operator: starting from cell `p`, steps `w` cells along lattice vector
`u` and `z` cells along the $60^\circ$-rotated vector `hexRot60 u`. -/
def hexReuseShift (u : ℤ × ℤ) (w z : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + w * u.1 + z * (hexRot60 u).1, p.2 + w * u.2 + z * (hexRot60 u).2)

lemma hexReuseShift_def (u : ℤ × ℤ) (w z : ℤ) (p : ℤ × ℤ) :
    hexReuseShift u w z p =
      (p.1 + w * u.1 + z * (hexRot60 u).1, p.2 + w * u.2 + z * (hexRot60 u).2) := by rfl

/-- The six unit lattice directions obtained by rotating `(1, 0)` through multiples of $60^\circ$.
-/
def hexUnitDir (r : Fin 6) : ℤ × ℤ := hexRot60^[r.1] (1, 0)

lemma hexUnitDir_def (r : Fin 6) : hexUnitDir r = hexRot60^[r.1] (1, 0) := by rfl

/-- Each unit direction `hexUnitDir r` has unit Euclidean norm
(`‖hexLatticeEmbed (hexUnitDir r)‖ = 1`). -/
theorem norm_hexLatticeEmbed_hexUnitDir (r : Fin 6) :
    ‖hexLatticeEmbed (hexUnitDir r)‖ = 1 := by
  have hit : ∀ n : ℕ, ‖hexLatticeEmbed (hexRot60^[n] (1, 0))‖ = ‖hexLatticeEmbed (1, 0)‖ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', norm_hexLatticeEmbed_hexRot60, ih]
  rw [hexUnitDir_def, hit r.1]
  have hsq1 : ‖hexLatticeEmbed (1, 0)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_hexLatticeEmbed, hexReuseFactor_apply]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq1

/-- Shifting any cell `p` by `(w, z)` along any of the six unit hexagonal directions `hexUnitDir r`
displaces `p` by squared Euclidean distance `hexReuseFactor w z`. -/
theorem norm_sq_sub_hexReuseShift_hexUnitDir (r : Fin 6) (w z : ℤ) (p : ℤ × ℤ) :
    ‖hexLatticeEmbed (hexReuseShift (hexUnitDir r) w z p) - hexLatticeEmbed p‖ ^ 2 =
      (hexReuseFactor w z : ℝ) := by
  have hlin : ∀ n : ℕ,
      (w * (hexRot60^[n] (1, 0)).1 + z * (hexRot60 (hexRot60^[n] (1, 0))).1,
       w * (hexRot60^[n] (1, 0)).2 + z * (hexRot60 (hexRot60^[n] (1, 0))).2) =
        hexRot60^[n] (w, z) := by
    intro n
    induction n with
    | zero => ext <;> simp [hexRot60]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      ext <;> simp [hexRot60] <;> ring
  have hshift : hexLatticeEmbed (hexReuseShift (hexUnitDir r) w z p) - hexLatticeEmbed p =
      hexLatticeEmbed (hexRot60^[r.1] (w, z)) := by
    let d : ℤ × ℤ :=
      (w * (hexRot60^[r.1] (1, 0)).1 + z * (hexRot60 (hexRot60^[r.1] (1, 0))).1,
       w * (hexRot60^[r.1] (1, 0)).2 + z * (hexRot60 (hexRot60^[r.1] (1, 0))).2)
    have hpair : hexReuseShift (hexUnitDir r) w z p = (p.1 + d.1, p.2 + d.2) := by
      ext <;> simp [hexReuseShift_def, hexUnitDir_def, d, add_assoc]
    rw [hpair, hexLatticeEmbed_add p d, show d = hexRot60^[r.1] (w, z) from hlin r.1,
      add_sub_cancel_left]
  have hit : ∀ n : ℕ, ‖hexLatticeEmbed (hexRot60^[n] (w, z))‖ = ‖hexLatticeEmbed (w, z)‖ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', norm_hexLatticeEmbed_hexRot60, ih]
  rw [hshift, hit r.1, norm_sq_hexLatticeEmbed]

/-- The $7$-cell hexagonal inter-cluster centered at `c : ℤ × ℤ`, consisting of `c` together with
its six nearest hexagonal neighbors `c + hexUnitDir r`. -/
def hexSevenCellCluster (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  insert c (Finset.univ.image fun r : Fin 6 ↦ (c.1 + (hexUnitDir r).1, c.2 + (hexUnitDir r).2))

lemma hexSevenCellCluster_def (c : ℤ × ℤ) :
    hexSevenCellCluster c =
      insert c (Finset.univ.image fun r : Fin 6 ↦
        (c.1 + (hexUnitDir r).1, c.2 + (hexUnitDir r).2)) := by rfl

private lemma hexUnitDir_ne_zero (r : Fin 6) : hexUnitDir r ≠ (0, 0) := by
  fin_cases r <;> simp [hexUnitDir, Function.iterate_succ_apply', hexRot60]

private lemma hexUnitDir_injective : Function.Injective hexUnitDir := by
  intro r₁ r₂ h
  fin_cases r₁ <;> fin_cases r₂ <;>
    simp_all [hexUnitDir, Function.iterate_succ_apply', hexRot60]

/-- Every $7$-cell hexagonal inter-cluster `hexSevenCellCluster c` contains exactly $7$ distinct
lattice cells. -/
theorem card_hexSevenCellCluster (c : ℤ × ℤ) : (hexSevenCellCluster c).card = 7 := by
  rw [hexSevenCellCluster_def, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h
      apply hexUnitDir_injective
      ext <;> [exact add_left_cancel (congrArg Prod.fst h);
               exact add_left_cancel (congrArg Prod.snd h)]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r hr
    have h1 : (hexUnitDir r).1 = 0 := by linarith [congrArg Prod.fst hr]
    have h2 : (hexUnitDir r).2 = 0 := by linarith [congrArg Prod.snd hr]
    exact hexUnitDir_ne_zero r (Prod.ext h1 h2)

/-- At the shift parameters `(w, z) = (2, 1)`, the hexagonal reuse factor equals `7`. -/
theorem hexReuseFactor_two_one : hexReuseFactor 2 1 = 7 := by
  simp [hexReuseFactor_apply]

/-- Canonical $7$-coloring `ℤ × ℤ → Fin 7` of the hexagonal lattice sending `(a, b)` to
`(a - 2b) mod 7`. -/
def hexColor7 (p : ℤ × ℤ) : Fin 7 :=
  ⟨Int.toNat ((p.1 - 2 * p.2) % 7), by
    have h0 : 0 ≤ (p.1 - 2 * p.2) % 7 := Int.emod_nonneg _ (by norm_num)
    have h7 : (p.1 - 2 * p.2) % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
    omega⟩

/-- Integer residue characterization of `hexColor7 p`. -/
@[simp]
theorem coe_hexColor7_zcast (p : ℤ × ℤ) : ((hexColor7 p : ℕ) : ℤ) = (p.1 - 2 * p.2) % 7 := by
  have h0 : 0 ≤ (p.1 - 2 * p.2) % 7 := Int.emod_nonneg _ (by norm_num)
  exact Int.toNat_of_nonneg h0

/-- Two cells `p, q : ℤ × ℤ` receive the same color under `hexColor7` iff their linear forms
`a - 2b` are congruent modulo `7`. -/
theorem hexColor7_eq_iff (p q : ℤ × ℤ) :
    hexColor7 p = hexColor7 q ↔ (p.1 - 2 * p.2) % 7 = (q.1 - 2 * q.2) % 7 := by
  constructor
  · intro h
    have hz := congrArg (fun x : Fin 7 ↦ ((x : ℕ) : ℤ)) h
    simpa only [coe_hexColor7_zcast] using hz
  · intro h
    apply Fin.ext
    have hz : ((hexColor7 p : ℕ) : ℤ) = ((hexColor7 q : ℕ) : ℤ) := by
      rw [coe_hexColor7_zcast, coe_hexColor7_zcast, h]
    exact Int.ofNat.inj hz

/-- Plane-wide $7$-color periodic placement tiling induced on all cells `p : ℤ × ℤ` from a single
$7$-FAP inter-cluster placement `Z : Fin 7 → Matrix (Fin N_a) (Fin 7) ℝ`. -/
def hexTiledPlacement7 {N_a : ℕ} (Z : Fin 7 → Matrix (Fin N_a) (Fin 7) ℝ) (p : ℤ × ℤ) :
    Matrix (Fin N_a) (Fin 7) ℝ :=
  Z (hexColor7 p)

lemma hexTiledPlacement7_def {N_a : ℕ} (Z : Fin 7 → Matrix (Fin N_a) (Fin 7) ℝ) (p : ℤ × ℤ) :
    hexTiledPlacement7 Z p = Z (hexColor7 p) := by rfl

@[simp, grind =]
lemma hexTiledPlacement7_apply {N_a : ℕ} (Z : Fin 7 → Matrix (Fin N_a) (Fin 7) ℝ) (p : ℤ × ℤ) :
    hexTiledPlacement7 Z p = Z (hexColor7 p) := by rfl

/-- **Multi-cluster $(2, 1)$-shift color invariance**: shifting any cell `p : ℤ × ℤ` with
`(w, z) = (2, 1)` along any lattice vector `u : ℤ × ℤ` (and in particular any `hexUnitDir r`)
preserves `hexColor7`. -/
theorem hexColor7_hexReuseShift (u : ℤ × ℤ) (p : ℤ × ℤ) :
    hexColor7 (hexReuseShift u 2 1 p) = hexColor7 p := by
  rw [hexColor7_eq_iff, hexReuseShift_def, hexRot60_fst, hexRot60_snd]
  have hmod : (p.1 + 2 * u.1 + 1 * -u.2 - 2 * (p.2 + 2 * u.2 + 1 * (u.1 + u.2))) =
      (p.1 - 2 * p.2) + 7 * (-u.2) := by ring
  rw [hmod, Int.add_mul_emod_self_left]

/-- **Multi-cluster $(2, 1)$ placement periodicity**: for every unit hexagonal direction
`r : Fin 6` and every cell `p : ℤ × ℤ`, moving $w = 2$ steps along `hexUnitDir r` and $z = 1$ step
after a $60^\circ$ counter-clockwise turn lands on a cell storing the identical placement matrix. -/
theorem hexTiledPlacement7_hexReuseShift {N_a : ℕ} (Z : Fin 7 → Matrix (Fin N_a) (Fin 7) ℝ)
    (r : Fin 6) (p : ℤ × ℤ) :
    hexTiledPlacement7 Z (hexReuseShift (hexUnitDir r) 2 1 p) = hexTiledPlacement7 Z p := by
  simp only [hexTiledPlacement7_apply, hexColor7_hexReuseShift]

/-- `hexColor7` is injective on every $7$-cell hexagonal inter-cluster `hexSevenCellCluster c`. -/
theorem injOn_hexColor7_hexSevenCellCluster (c : ℤ × ℤ) :
    Set.InjOn hexColor7 (hexSevenCellCluster c) := by
  intro p hp q hq heq
  rw [Finset.mem_coe, hexSevenCellCluster_def, Finset.mem_insert, Finset.mem_image] at hp hq
  rw [hexColor7_eq_iff] at heq
  rcases hp with rfl | ⟨r₁, _, rfl⟩ <;> rcases hq with rfl | ⟨r₂, _, rfl⟩
  · rfl
  · fin_cases r₂ <;>
      simp only [hexUnitDir, Function.iterate_succ_apply', Function.iterate_zero_apply,
        hexRot60] at heq <;> omega
  · fin_cases r₁ <;>
      simp only [hexUnitDir, Function.iterate_succ_apply', Function.iterate_zero_apply,
        hexRot60] at heq <;> omega
  · fin_cases r₁ <;> fin_cases r₂ <;>
      simp only [hexUnitDir, Function.iterate_succ_apply', Function.iterate_zero_apply,
        hexRot60] at heq ⊢ <;> omega

/-- **$7$-cell inter-cluster color bijection**: every $7$-cell hexagonal inter-cluster
`hexSevenCellCluster c` realizes all $7$ color classes in `Fin 7`. -/
theorem image_hexColor7_hexSevenCellCluster (c : ℤ × ℤ) :
    (hexSevenCellCluster c).image hexColor7 = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn (injOn_hexColor7_hexSevenCellCluster c),
    card_hexSevenCellCluster, Fintype.card_fin]

/-- **Intra-cluster orthogonality across the tiled lattice**: whenever `Z` satisfies
`IsOrthogonalSegmentPlacement Z`, any two distinct cells `p ≠ q` belonging to a common $7$-cell
hexagonal inter-cluster `hexSevenCellCluster c` have orthogonal segment rows for every file `l`. -/
theorem dotProduct_hexTiledPlacement7_eq_zero {N_a : ℕ}
    {Z : Fin 7 → Matrix (Fin N_a) (Fin 7) ℝ} (hZ : IsOrthogonalSegmentPlacement Z)
    {c p q : ℤ × ℤ} (hp : p ∈ hexSevenCellCluster c) (hq : q ∈ hexSevenCellCluster c)
    (hne : p ≠ q) (l : Fin N_a) :
    dotProduct (hexTiledPlacement7 Z p l) (hexTiledPlacement7 Z q l) = 0 := by
  have hcne : hexColor7 p ≠ hexColor7 q := fun h ↦
    hne (injOn_hexColor7_hexSevenCellCluster c hp hq h)
  exact hZ.2 (hexColor7 p) (hexColor7 q) hcne l

/-- **Full segment coverage in every $7$-cell inter-cluster**: whenever `Z` satisfies
`IsOrthogonalSegmentPlacement Z`, every segment `s : Fin 7` of every mediocre file `l : Fin N_a`
appears with total indicator sum $1$ across every $7$-cell hexagonal inter-cluster
`hexSevenCellCluster c`. -/
theorem sum_hexTiledPlacement7_hexSevenCellCluster {N_a : ℕ}
    {Z : Fin 7 → Matrix (Fin N_a) (Fin 7) ℝ} (hZ : IsOrthogonalSegmentPlacement Z)
    (c : ℤ × ℤ) (l : Fin N_a) (s : Fin 7) :
    ∑ p ∈ hexSevenCellCluster c, hexTiledPlacement7 Z p l s = 1 := by
  have hsum := Finset.sum_image (f := fun k : Fin 7 ↦ Z k l s)
    (injOn_hexColor7_hexSevenCellCluster c)
  rw [image_hexColor7_hexSevenCellCluster c] at hsum
  simpa only [hexTiledPlacement7_apply] using
    hsum.symm.trans (sum_orthogonalSegmentPlacement_eq_one hZ l s)

end HexagonalLatticeReuse

/-! ### Section 3: 2-D Deployment of UAVs in Intra-Clusters -/

section UAVDeployment

/-- Unsquared 2-D Euclidean intra-cluster UAV deployment objective
$\sum_{k \in C} \sum_{j \in K(k)} \|l_j - \mathrm{center}_k\|$ over `EuclideanSpace ℝ (Fin 2)`. -/
def uavUnsquaredDistObj {κ α : Type*} (C : Finset α) (K : α → Finset κ)
    (l : κ → EuclideanSpace ℝ (Fin 2)) (center : α → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k ∈ C, ∑ j ∈ K k, ‖l j - center k‖

lemma uavUnsquaredDistObj_def {κ α : Type*} (C : Finset α) (K : α → Finset κ)
    (l : κ → EuclideanSpace ℝ (Fin 2)) (center : α → EuclideanSpace ℝ (Fin 2)) :
    uavUnsquaredDistObj C K l center = ∑ k ∈ C, ∑ j ∈ K k, ‖l j - center k‖ := by rfl

@[simp, grind =]
lemma uavUnsquaredDistObj_apply {κ α : Type*} (C : Finset α) (K : α → Finset κ)
    (l : κ → EuclideanSpace ℝ (Fin 2)) (center : α → EuclideanSpace ℝ (Fin 2)) :
    uavUnsquaredDistObj C K l center = ∑ k ∈ C, ∑ j ∈ K k, ‖l j - center k‖ := by rfl

/-- Nonnegativity of the unsquared UAV deployment objective `uavUnsquaredDistObj`. -/
theorem uavUnsquaredDistObj_nonneg {κ α : Type*} (C : Finset α) (K : α → Finset κ)
    (l : κ → EuclideanSpace ℝ (Fin 2)) (center : α → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ uavUnsquaredDistObj C K l center :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Intra-cluster 2-D UAV centroid on `EuclideanSpace ℝ (Fin 2)`, defined via Mathlib's
`Finset.centroid ℝ`. -/
def uavClusterCentroid {κ : Type*} (s : Finset κ)
    (l : κ → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  s.centroid ℝ l

lemma uavClusterCentroid_def {κ : Type*} (s : Finset κ)
    (l : κ → EuclideanSpace ℝ (Fin 2)) :
    uavClusterCentroid s l = s.centroid ℝ l := by rfl

/-- On any nonempty ground-user cluster `s`, `uavClusterCentroid s l` equals the arithmetic mean
`(#s)⁻¹ • ∑ j ∈ s, l j` of the ground users' 2-D coordinates. -/
theorem uavClusterCentroid_eq_mean {κ : Type*} {s : Finset κ} (hs : s.Nonempty)
    (l : κ → EuclideanSpace ℝ (Fin 2)) :
    uavClusterCentroid s l = (s.card : ℝ)⁻¹ • ∑ j ∈ s, l j := by
  have h := s.centroid_vsub_eq_smul_sum_vsub ℝ (p := l) hs 0
  simpa only [vsub_eq_sub, sub_zero, uavClusterCentroid_def] using h

/-- Coordinate-wise arithmetic mean formula for `uavClusterCentroid` on any nonempty cluster `s`. -/
theorem uavClusterCentroid_coord {κ : Type*} {s : Finset κ} (hs : s.Nonempty)
    (l : κ → EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    uavClusterCentroid s l c = (∑ j ∈ s, l j c) / (s.card : ℝ) := by
  rw [uavClusterCentroid_eq_mean hs l]
  simp [div_eq_inv_mul]

/-- Strict nearest-center Voronoi cell membership predicate: ground user location `u` is strictly
closer in Euclidean norm to candidate point `P k` (`k ∈ C`) than to any other `P r` (`r ∈ C`,
`r ≠ k`). -/
def IsStrictNearestCenter {α : Type*} (C : Finset α)
    (P : α → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) (k : α) : Prop :=
  k ∈ C ∧ ∀ r ∈ C, r ≠ k → ‖u - P k‖ < ‖u - P r‖

lemma isStrictNearestCenter_def {α : Type*} (C : Finset α)
    (P : α → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) (k : α) :
    IsStrictNearestCenter C P u k =
      (k ∈ C ∧ ∀ r ∈ C, r ≠ k → ‖u - P k‖ < ‖u - P r‖) := by rfl

@[simp, grind =]
lemma isStrictNearestCenter_iff {α : Type*} (C : Finset α)
    (P : α → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) (k : α) :
    IsStrictNearestCenter C P u k ↔
      k ∈ C ∧ ∀ r ∈ C, r ≠ k → ‖u - P k‖ < ‖u - P r‖ := by rfl

/-- Strict nearest-center assignment is unique: at most one cluster index `k ∈ C` can satisfy
`IsStrictNearestCenter C P u k` for a given user position `u`. -/
theorem IsStrictNearestCenter.unique {α : Type*} {C : Finset α}
    {P : α → EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 2)} {k₁ k₂ : α}
    (h₁ : IsStrictNearestCenter C P u k₁) (h₂ : IsStrictNearestCenter C P u k₂) :
    k₁ = k₂ := by
  by_contra hne
  have hlt₁ := h₁.2 k₂ h₂.1 (Ne.symm hne)
  have hlt₂ := h₂.2 k₁ h₁.1 hne
  linarith

/-- Whenever `IsStrictNearestCenter Finset.univ P u k` holds on `Fin N_u` (`[NeZero N_u]`), the
canonical tie-breaking Voronoi assignment `ProbabilityTheory.genVoronoiAssign` under Euclidean
distance selects `k`. -/
theorem genVoronoiAssign_eq_of_isStrictNearestCenter {N_u : ℕ} [NeZero N_u]
    {P : Fin N_u → EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 2)} {k : Fin N_u}
    (hk : IsStrictNearestCenter Finset.univ P u k) :
    ProbabilityTheory.genVoronoiAssign (fun x y ↦ ‖x - y‖) P u = k :=
  ProbabilityTheory.genVoronoiAssign_eq_of_strict (fun x y ↦ ‖x - y‖) P fun r hr ↦
    hk.2 r (Finset.mem_univ r) hr

/-- Because $t \mapsto t^2$ is strictly increasing on $[0, \infty)$, canonical tie-breaking Voronoi
assignment `ProbabilityTheory.genVoronoiAssign` on `Fin N_u` produces identical clusters under
unsquared Euclidean distance and squared Euclidean $K$-means distance. -/
theorem genVoronoiAssign_sq_eq_unsquared {N_u : ℕ} [NeZero N_u]
    (P : Fin N_u → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.genVoronoiAssign (fun x y ↦ ‖x - y‖ ^ 2) P u =
      ProbabilityTheory.genVoronoiAssign (fun x y ↦ ‖x - y‖) P u := by
  let k := ProbabilityTheory.genVoronoiAssign (fun x y ↦ ‖x - y‖) P u
  obtain ⟨hcell, hlt⟩ :=
    (ProbabilityTheory.genVoronoiAssign_eq_iff (fun x y ↦ ‖x - y‖) P k u).mp rfl
  rw [ProbabilityTheory.genVoronoiAssign_eq_iff (fun x y ↦ ‖x - y‖ ^ 2) P k u,
    ProbabilityTheory.isInGenVoronoiCell_iff]
  rw [ProbabilityTheory.isInGenVoronoiCell_iff] at hcell
  refine ⟨fun j ↦ pow_le_pow_left₀ (norm_nonneg _) (hcell j) 2,
    fun j hj ↦ pow_lt_pow_left₀ (hlt j hj) (norm_nonneg _) two_ne_zero⟩

/-- **Voronoi assignment optimality (unsquared Euclidean objective)**: reassigning every ground
user `j ∈ S` to a nearest UAV center `assign j ∈ C` monotonically decreases (never increases)
`uavUnsquaredDistObj` relative to any cluster partition `K` of `S`. -/
theorem uavUnsquaredDistObj_voronoi_le {κ α : Type*} [DecidableEq κ] [DecidableEq α]
    {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (hK : ProbabilityTheory.IsClusterPartition S C K) {assign : κ → α}
    (hassign : ∀ j ∈ S, assign j ∈ C) (l : κ → EuclideanSpace ℝ (Fin 2))
    (center : α → EuclideanSpace ℝ (Fin 2))
    (hvor : ∀ j ∈ S, ∀ r ∈ C, ‖l j - center (assign j)‖ ≤ ‖l j - center r‖) :
    uavUnsquaredDistObj C (ProbabilityTheory.voronoiCluster S assign) l center ≤
      uavUnsquaredDistObj C K l center := by
  have hV := ProbabilityTheory.isClusterPartition_voronoiCluster hassign
  have hlhs : uavUnsquaredDistObj C (ProbabilityTheory.voronoiCluster S assign) l center =
      ∑ j ∈ S, ‖l j - center (assign j)‖ :=
    calc uavUnsquaredDistObj C (ProbabilityTheory.voronoiCluster S assign) l center
        = ∑ k ∈ C, ∑ j ∈ ProbabilityTheory.voronoiCluster S assign k, ‖l j - center k‖ := by
          rw [uavUnsquaredDistObj_apply]
      _ = ∑ k ∈ C, ∑ j ∈ ProbabilityTheory.voronoiCluster S assign k,
            ‖l j - center (assign j)‖ :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ by
            rw [((ProbabilityTheory.mem_voronoiCluster_iff S assign k j).mp hj).2]
      _ = ∑ j ∈ S, ‖l j - center (assign j)‖ := (hV.sum_biUnion _).symm
  rw [hlhs, hK.sum_biUnion (fun j ↦ ‖l j - center (assign j)‖), uavUnsquaredDistObj_apply]
  exact Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun j hj ↦
    hvor j (hK.subset hk hj) k hk

/-- **Simultaneous Voronoi optimality for both unsquared and squared objectives**: for fixed UAV
centers, nearest-UAV Voronoi reassignment minimizes both `uavUnsquaredDistObj` and
`ProbabilityTheory.partitionWCSS` over all cluster partitions of `S`. -/
theorem voronoiCluster_le_both_objectives {κ α : Type*} [DecidableEq κ] [DecidableEq α]
    {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (hK : ProbabilityTheory.IsClusterPartition S C K) {assign : κ → α}
    (hassign : ∀ j ∈ S, assign j ∈ C) (l : κ → EuclideanSpace ℝ (Fin 2))
    (center : α → EuclideanSpace ℝ (Fin 2))
    (hvor : ∀ j ∈ S, ∀ r ∈ C, ‖l j - center (assign j)‖ ≤ ‖l j - center r‖) :
    uavUnsquaredDistObj C (ProbabilityTheory.voronoiCluster S assign) l center ≤
        uavUnsquaredDistObj C K l center ∧
      ProbabilityTheory.partitionWCSS C (ProbabilityTheory.voronoiCluster S assign) l center ≤
        ProbabilityTheory.partitionWCSS C K l center :=
  ⟨uavUnsquaredDistObj_voronoi_le hK hassign l center hvor,
   ProbabilityTheory.partitionWCSS_voronoiCluster_le hK hassign l center hvor⟩

/-- **Squared $K$-means centroid optimality**: on every finite ground-user cluster `s`,
`uavClusterCentroid s l` minimizes `ProbabilityTheory.clusterWCSS s l`. -/
theorem clusterWCSS_uavClusterCentroid_le {κ : Type*} (s : Finset κ)
    (l : κ → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.clusterWCSS s l (uavClusterCentroid s l) ≤
      ProbabilityTheory.clusterWCSS s l p := by
  rw [uavClusterCentroid_def]
  exact ProbabilityTheory.clusterWCSS_centroid_le s l p

/-- **Unique squared $K$-means centroid optimality**: on any nonempty ground-user cluster `s`, a
point `p` attains the minimal within-cluster sum of squared Euclidean distances iff
`p = uavClusterCentroid s l`. -/
theorem clusterWCSS_eq_uavClusterCentroid_iff {κ : Type*} {s : Finset κ} (hs : s.Nonempty)
    (l : κ → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.clusterWCSS s l p =
        ProbabilityTheory.clusterWCSS s l (uavClusterCentroid s l) ↔
      p = uavClusterCentroid s l := by
  rw [uavClusterCentroid_def]
  exact ProbabilityTheory.clusterWCSS_eq_centroid_iff hs l p

/-- On any nonempty cluster `s`, `uavClusterCentroid s l` strictly reduces `clusterWCSS` relative
to every distinct point `p ≠ uavClusterCentroid s l`. -/
theorem clusterWCSS_uavClusterCentroid_lt_of_ne {κ : Type*} {s : Finset κ} (hs : s.Nonempty)
    (l : κ → EuclideanSpace ℝ (Fin 2)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ uavClusterCentroid s l) :
    ProbabilityTheory.clusterWCSS s l (uavClusterCentroid s l) <
      ProbabilityTheory.clusterWCSS s l p :=
  lt_of_le_of_ne (clusterWCSS_uavClusterCentroid_le s l p) fun heq ↦
    hp ((clusterWCSS_eq_uavClusterCentroid_iff hs l p).mp heq.symm)

/-- **One-step Lloyd $K$-means descent for UAV deployment**: Voronoi nearest-UAV reassignment
followed by updating each UAV position to `uavClusterCentroid` monotonically decreases
`ProbabilityTheory.partitionWCSS`. -/
theorem partitionWCSS_uavLloydStep_le {κ α : Type*} [DecidableEq κ] [DecidableEq α]
    {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (hK : ProbabilityTheory.IsClusterPartition S C K) {assign : κ → α}
    (hassign : ∀ j ∈ S, assign j ∈ C) (l : κ → EuclideanSpace ℝ (Fin 2))
    (center : α → EuclideanSpace ℝ (Fin 2))
    (hvor : ∀ j ∈ S, ∀ r ∈ C, ‖l j - center (assign j)‖ ≤ ‖l j - center r‖) :
    ProbabilityTheory.partitionWCSS C (ProbabilityTheory.voronoiCluster S assign) l
        (fun k ↦ uavClusterCentroid (ProbabilityTheory.voronoiCluster S assign k) l) ≤
      ProbabilityTheory.partitionWCSS C K l center := by
  simpa only [uavClusterCentroid_def] using
    ProbabilityTheory.partitionWCSS_lloydStep_le hK hassign l center hvor

/-- **No infinite strict descent of cluster partitions**: on finite ground-user set `S` and finite
UAV label set `C`, no sequence `K : ℕ → α → Finset κ` of cluster partitions of `S` across `C` can
strictly decrease `partitionWCSS` at `uavClusterCentroid` at every step. -/
theorem not_strictAnti_partitionWCSS_uavClusterCentroid {κ α : Type*} [DecidableEq κ]
    (S : Finset κ) (C : Finset α) (l : κ → EuclideanSpace ℝ (Fin 2))
    (K : ℕ → α → Finset κ)
    (hK : ∀ n, ProbabilityTheory.IsClusterPartition S C (K n)) :
    ¬ StrictAnti (fun n ↦
      ProbabilityTheory.partitionWCSS C (K n) l (fun k ↦ uavClusterCentroid (K n k) l)) := by
  intro hstrict
  let restrict : ℕ → ({k // k ∈ C} → {t // t ∈ S.powerset}) :=
    fun n k ↦ ⟨K n k.1, Finset.mem_powerset.mpr ((hK n).subset k.2)⟩
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite restrict
  have hkeq : ∀ k ∈ C, K m k = K n k := fun k hk ↦
    congrArg Subtype.val (congrFun heq ⟨k, hk⟩)
  have hwcss :
      ProbabilityTheory.partitionWCSS C (K m) l (fun k ↦ uavClusterCentroid (K m k) l) =
        ProbabilityTheory.partitionWCSS C (K n) l (fun k ↦ uavClusterCentroid (K n k) l) := by
    simp only [ProbabilityTheory.partitionWCSS_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hkeq k hk]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd hwcss (ne_of_gt (hstrict hlt))
  · exact hne rfl
  · exact absurd hwcss.symm (ne_of_gt (hstrict hgt))

/-- `uavClusterCentroid` satisfies `ProbabilityTheory.IsIndexedGenCentroid` over `Set.univ` for
squared Euclidean norm loss `fun x y ↦ ‖x - y‖ ^ 2`. -/
theorem isIndexedGenCentroid_uavClusterCentroid {ι : Type*}
    (l : ι → EuclideanSpace ℝ (Fin 2)) (s : Finset ι) :
    ProbabilityTheory.IsIndexedGenCentroid (fun x y ↦ ‖x - y‖ ^ 2) l Set.univ s
      (uavClusterCentroid s l) := by
  rw [ProbabilityTheory.isIndexedGenCentroid_iff]
  refine ⟨Set.mem_univ _, fun g' _ ↦ ?_⟩
  rw [ProbabilityTheory.indexedGenClusterLoss_norm_sq_eq_clusterWCSS,
    ProbabilityTheory.indexedGenClusterLoss_norm_sq_eq_clusterWCSS]
  exact clusterWCSS_uavClusterCentroid_le s l g'

/-- **Unconditional finite-step convergence of 2-D UAV $K$-means**: iterating
`ProbabilityTheory.lloydGenStep` with canonical tie-breaking Voronoi assignment and
`uavClusterCentroid` from any initial state reaches an exact stopped fixed point
(`ProbabilityTheory.IsGenCVTStopped`, hence a centroidal Voronoi tessellation
`ProbabilityTheory.IsIndexedGenCVT`) in finitely many iterations. -/
theorem exists_isGenCVTStopped_iterate_uav {ι : Type*} [Fintype ι] {N_u : ℕ} [NeZero N_u]
    (l : ι → EuclideanSpace ℝ (Fin 2))
    (state : (ι → Fin N_u) × (Fin N_u → EuclideanSpace ℝ (Fin 2))) :
    ∃ n : ℕ,
      ProbabilityTheory.IsGenCVTStopped (fun x y ↦ ‖x - y‖ ^ 2) l
        (fun _ s ↦ uavClusterCentroid s l)
        ((ProbabilityTheory.lloydGenStep (fun x y ↦ ‖x - y‖ ^ 2) l
          (fun _ s ↦ uavClusterCentroid s l))^[n] state) ∧
      ProbabilityTheory.IsIndexedGenCVT (fun x y ↦ ‖x - y‖ ^ 2) l (fun _ ↦ Set.univ)
        (((ProbabilityTheory.lloydGenStep (fun x y ↦ ‖x - y‖ ^ 2) l
          (fun _ s ↦ uavClusterCentroid s l))^[n] state).1)
        (((ProbabilityTheory.lloydGenStep (fun x y ↦ ‖x - y‖ ^ 2) l
          (fun _ s ↦ uavClusterCentroid s l))^[n] state).2) := by
  let loss : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun x y ↦ ‖x - y‖ ^ 2
  let φ : Fin N_u → Finset ι → EuclideanSpace ℝ (Fin 2) := fun _ s ↦ uavClusterCentroid s l
  let step := ProbabilityTheory.lloydGenStep loss l φ
  have hcent : ∀ (k : Fin N_u) (s : Finset ι),
      ProbabilityTheory.IsIndexedGenCentroid loss l Set.univ s (φ k s) :=
    fun _ s ↦ isIndexedGenCentroid_uavClusterCentroid l s
  have hant : Antitone fun n : ℕ ↦
      ProbabilityTheory.indexedGenCVTEnergy loss l (step^[n] state).1 (step^[n] state).2 :=
    ProbabilityTheory.antitone_indexedGenCVTEnergy_iterate (A := fun _ ↦ Set.univ)
      (fun _ ↦ Set.mem_univ _) hcent
  have htie : ∀ st : (ι → Fin N_u) × (Fin N_u → EuclideanSpace ℝ (Fin 2)),
      ProbabilityTheory.indexedGenCVTEnergy loss l (step st).1 (step st).2 =
        ProbabilityTheory.indexedGenCVTEnergy loss l st.1 st.2 →
      ∀ i : ι, (step st).1 i ≤ st.1 i := by
    intro st heq i
    have h1 : ProbabilityTheory.indexedGenCVTEnergy loss l (step st).1 (step st).2 ≤
        ProbabilityTheory.indexedGenCVTEnergy loss l (step st).1 st.2 :=
      ProbabilityTheory.indexedGenCVTEnergy_centroid_le (A := fun _ ↦ Set.univ)
        (fun _ ↦ Set.mem_univ _) fun k ↦ hcent k _
    have hvor_assign : ProbabilityTheory.IsGenVoronoiAssignment loss st.2 l (step st).1 :=
      ProbabilityTheory.isGenVoronoiAssignment_comp_genVoronoiAssign loss st.2 l
    have h2 : ProbabilityTheory.indexedGenCVTEnergy loss l (step st).1 st.2 ≤
        ProbabilityTheory.indexedGenCVTEnergy loss l st.1 st.2 :=
      ProbabilityTheory.indexedGenCVTEnergy_voronoi_le hvor_assign
    have hsum_eq : ∑ j : ι, loss (l j) (st.2 ((step st).1 j)) =
        ∑ j : ι, loss (l j) (st.2 (st.1 j)) := by
      rw [← ProbabilityTheory.indexedGenCVTEnergy_eq_sum_assign,
          ← ProbabilityTheory.indexedGenCVTEnergy_eq_sum_assign]
      linarith
    have hterm_le : ∀ j ∈ (Finset.univ : Finset ι),
        loss (l j) (st.2 ((step st).1 j)) ≤ loss (l j) (st.2 (st.1 j)) := fun j _ ↦
      (ProbabilityTheory.isInGenVoronoiCell_iff loss st.2 ((step st).1 j) (l j)).mp
        (hvor_assign j) (st.1 j)
    have hi_eq : loss (l i) (st.2 ((step st).1 i)) = loss (l i) (st.2 (st.1 i)) :=
      (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq i (Finset.mem_univ i)
    have hcell : ProbabilityTheory.IsInGenVoronoiCell loss st.2 (st.1 i) (l i) :=
      (ProbabilityTheory.isInGenVoronoiCell_iff loss st.2 (st.1 i) (l i)).mpr fun k ↦
        hi_eq.symm.trans_le
          ((ProbabilityTheory.isInGenVoronoiCell_iff loss st.2 ((step st).1 i) (l i)).mp
            (hvor_assign i) k)
    exact ProbabilityTheory.genVoronoiAssign_le_of_isInGenVoronoiCell loss st.2 hcell
  let seq1 : ℕ → (ι → Fin N_u) := fun n ↦ (step^[n + 1] state).1
  obtain ⟨p, q, hpq_ne, hpq_eq⟩ := Finite.exists_ne_map_eq_of_infinite seq1
  have hstate_eq_of_fst : ∀ a b : ℕ, (step^[a + 1] state).1 = (step^[b + 1] state).1 →
      step^[a + 1] state = step^[b + 1] state := by
    intro a b hfst
    refine Prod.ext hfst (funext fun k ↦ ?_)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [step, ProbabilityTheory.lloydGenStep_snd]
    have hfst' : ProbabilityTheory.genVoronoiAssign loss (step^[a] state).2 ∘ l =
        ProbabilityTheory.genVoronoiAssign loss (step^[b] state).2 ∘ l := by
      simpa only [Function.iterate_succ_apply', step, ProbabilityTheory.lloydGenStep_fst]
        using hfst
    rw [hfst']
  have hab_ex : ∃ a d : ℕ, 0 < d ∧ step^[a + 1] state = step^[a + 1 + d] state := by
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact ⟨p, q - p, Nat.sub_pos_of_lt hlt,
        by simpa only [show p + 1 + (q - p) = q + 1 by omega] using hstate_eq_of_fst p q hpq_eq⟩
    · exact absurd rfl hpq_ne
    · exact ⟨q, p - q, Nat.sub_pos_of_lt hgt,
        by simpa only [show q + 1 + (p - q) = p + 1 by omega] using
          (hstate_eq_of_fst p q hpq_eq).symm⟩
  obtain ⟨a, d, hd_pos, hcycle⟩ := hab_ex
  have hE_eq : ∀ t : ℕ, t < d →
      ProbabilityTheory.indexedGenCVTEnergy loss l (step^[a + 1 + t + 1] state).1
        (step^[a + 1 + t + 1] state).2 =
      ProbabilityTheory.indexedGenCVTEnergy loss l (step^[a + 1 + t] state).1
        (step^[a + 1 + t] state).2 := by
    intro t ht
    have hle1 := hant (show a + 1 ≤ a + 1 + t by omega)
    have hle2 := hant (show a + 1 + t ≤ a + 1 + t + 1 by omega)
    have hle3 := hant (show a + 1 + t + 1 ≤ a + 1 + d by omega)
    have hend : ProbabilityTheory.indexedGenCVTEnergy loss l (step^[a + 1 + d] state).1
        (step^[a + 1 + d] state).2 =
        ProbabilityTheory.indexedGenCVTEnergy loss l (step^[a + 1] state).1
          (step^[a + 1] state).2 := by rw [← hcycle]
    linarith
  have hchain :
      ∀ t : ℕ, t ≤ d → ∀ i : ι, (step^[a + 1 + t] state).1 i ≤ (step^[a + 1] state).1 i :=
    fun t ht ↦ by
      induction t with
      | zero => intro i; simp
      | succ t ih =>
        intro i
        have hstep_le : (step^[a + 1 + t + 1] state).1 i ≤ (step^[a + 1 + t] state).1 i := by
          rw [Function.iterate_succ_apply']
          exact htie (step^[a + 1 + t] state)
            (by simpa only [Function.iterate_succ_apply'] using hE_eq t (by omega)) i
        exact hstep_le.trans (ih (by omega) i)
  have hfst_stop : (step^[a + 2] state).1 = (step^[a + 1] state).1 := by
    ext i
    have h1 : (step^[a + 1 + 1] state).1 i ≤ (step^[a + 1] state).1 i := hchain 1 hd_pos i
    have h2 : (step^[a + 1 + d] state).1 i ≤ (step^[a + 1 + 1] state).1 i := by
      have hrec : ∀ t : ℕ, 1 ≤ t → t ≤ d →
          (step^[a + 1 + t] state).1 i ≤ (step^[a + 1 + 1] state).1 i := by
        intro t ht1 htd
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases ht0 : t = 0
          · subst ht0; exact le_rfl
          · have hstep_le : (step^[a + 1 + t + 1] state).1 i ≤ (step^[a + 1 + t] state).1 i := by
              rw [Function.iterate_succ_apply']
              exact htie (step^[a + 1 + t] state)
                (by simpa only [Function.iterate_succ_apply'] using hE_eq t (by omega)) i
            exact hstep_le.trans (ih (by omega) (by omega))
      exact hrec d hd_pos le_rfl
    rw [← hcycle] at h2
    exact congrArg Fin.val (le_antisymm h1 h2)
  have hstop : ProbabilityTheory.IsGenCVTStopped loss l φ (step^[a + 1] state) := by
    rw [ProbabilityTheory.isGenCVTStopped_iff]
    exact (Function.iterate_succ_apply' step (a + 1) state).symm.trans
      (hstate_eq_of_fst (a + 1) a hfst_stop)
  exact ⟨a + 1, hstop, ProbabilityTheory.isIndexedGenCVT_of_isGenCVTStopped hstop hcent⟩

private lemma sq_sum_le_card_mul_sum_sq {κ : Type*} (s : Finset κ) (f : κ → ℝ) :
    (∑ j ∈ s, f j) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * (∑ j ∈ s, f j ^ 2) - (∑ j ∈ s, f j) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i _ ↦ by
      have hsub : ∀ j ∈ s, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j = 2 * (∑ j ∈ s, f j) ^ 2 := by
      calc ∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j
          = ∑ x ∈ s, f x * (2 * ∑ j ∈ s, f j) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ x ∈ s, f x) * (2 * ∑ j ∈ s, f j) := (Finset.sum_mul s f _).symm
        _ = 2 * (∑ j ∈ s, f j) ^ 2 := by ring
    rw [hmid]; ring
  linarith

/-- **Cauchy–Schwarz bridge between unsquared and squared UAV objectives**: for any cluster
partition `IsClusterPartition S C K`, the unsquared Euclidean distance sum `uavUnsquaredDistObj` is
at most `√(#S · partitionWCSS)`. -/
theorem uavUnsquaredDistObj_le_sqrt_card_mul_partitionWCSS {κ α : Type*} [DecidableEq κ]
    {S : Finset κ} {C : Finset α} {K : α → Finset κ}
    (hK : ProbabilityTheory.IsClusterPartition S C K)
    (l : κ → EuclideanSpace ℝ (Fin 2)) (center : α → EuclideanSpace ℝ (Fin 2)) :
    uavUnsquaredDistObj C K l center ≤
      Real.sqrt ((S.card : ℝ) * ProbabilityTheory.partitionWCSS C K l center) := by
  let d : κ → ℝ := fun j ↦ ∑ k ∈ C, if j ∈ K k then ‖l j - center k‖ else 0
  have hd_on : ∀ k ∈ C, ∀ j ∈ K k, d j = ‖l j - center k‖ := by
    intro k hk j hj
    simp only [d]
    rw [Finset.sum_eq_single k]
    · simp [hj]
    · intro r hr hne
      have hnot : j ∉ K r := Finset.disjoint_left.mp (hK.disjoint hk hr hne.symm) hj
      simp [hnot]
    · intro habs; exact absurd hk habs
  have hsum1 : uavUnsquaredDistObj C K l center = ∑ j ∈ S, d j := by
    rw [hK.sum_biUnion d, uavUnsquaredDistObj_apply]
    exact Finset.sum_congr rfl fun k hk ↦
      Finset.sum_congr rfl fun j hj ↦ (hd_on k hk j hj).symm
  have hsum2 : ProbabilityTheory.partitionWCSS C K l center = ∑ j ∈ S, d j ^ 2 := by
    rw [hK.sum_biUnion (fun j ↦ d j ^ 2), ProbabilityTheory.partitionWCSS_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ProbabilityTheory.clusterWCSS_apply]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hd_on k hk j hj]
  rw [hsum1, hsum2]
  exact Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq S d)

/-- **Explicit non-collinear separation of unsquared distance vs. cluster centroid**: there exist
three pairwise distinct, affinely independent (non-collinear) ground user positions
`l : Fin 3 → EuclideanSpace ℝ (Fin 2)` (namely `(0, 1/10)`, `(0, -1/10)`, and `(3, 0)`) and a UAV
position `p₀ = (0, 0)` such that replacing `p₀` with the cluster mean
`uavClusterCentroid Finset.univ l = (1, 0)` strictly *increases* the unsquared Euclidean distance
objective `uavUnsquaredDistObj` while strictly *decreasing* the squared $K$-means objective
`ProbabilityTheory.clusterWCSS`. -/
theorem exists_unsquaredDist_lt_uavClusterCentroid :
    ∃ (l : Fin 3 → EuclideanSpace ℝ (Fin 2)) (p₀ : EuclideanSpace ℝ (Fin 2)),
      Function.Injective l ∧
      AffineIndependent ℝ l ∧
      uavUnsquaredDistObj {()} (fun _ ↦ Finset.univ) l (fun _ ↦ p₀) <
        uavUnsquaredDistObj {()} (fun _ ↦ Finset.univ) l
          (fun _ ↦ uavClusterCentroid Finset.univ l) ∧
      ProbabilityTheory.clusterWCSS Finset.univ l (uavClusterCentroid Finset.univ l) <
        ProbabilityTheory.clusterWCSS Finset.univ l p₀ := by
  let l : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    match i with
    | 0 => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, (1 : ℝ) / 10]
    | 1 => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -(1 : ℝ) / 10]
    | 2 => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 0]
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  have haff : AffineIndependent ℝ l := by
    rw [affineIndependent_def]
    intro s w hw0 hwv
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 0,
      Finset.weightedVSubOfPoint_apply] at hwv
    let w' : Fin 3 → ℝ := fun i ↦ if i ∈ s then w i else 0
    have hw'0 : ∑ i : Fin 3, w' i = 0 := by
      simpa only [w', Finset.sum_ite_mem, Finset.univ_inter] using hw0
    have hw'v : ∑ i : Fin 3, w' i • l i = 0 := by
      have heq : ∑ i ∈ s, w i • l i = ∑ i : Fin 3, w' i • l i := by
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun x _ hxs ↦ by simp [w', hxs])]
        exact Finset.sum_congr rfl fun x hxs ↦ by simp [w', hxs]
      simpa only [vsub_eq_sub, sub_zero, heq] using hwv
    have hc0 : (∑ i : Fin 3, w' i • l i) 0 = 0 := by rw [hw'v]; rfl
    have hc1 : (∑ i : Fin 3, w' i • l i) 1 = 0 := by rw [hw'v]; rfl
    rw [Fin.sum_univ_three] at hw'0 hc0 hc1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, l, WithLp.equiv_symm_apply] at hc0 hc1
    change w' 0 * 0 + w' 1 * 0 + w' 2 * 3 = 0 at hc0
    change w' 0 * (1 / 10) + w' 1 * (-1 / 10) + w' 2 * 0 = 0 at hc1
    have hw2 : w' 2 = 0 := by linarith
    have hw1 : w' 1 = 0 := by linarith
    have hw0' : w' 0 = 0 := by linarith
    intro i hi
    have hiw : w i = w' i := by simp [w', hi]
    rw [hiw]
    fin_cases i
    · exact hw0'
    · exact hw1
    · exact hw2
  have hinj : Function.Injective l := haff.injective
  let c : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  have hcent : uavClusterCentroid Finset.univ l = c := by
    ext j
    rw [uavClusterCentroid_coord Finset.univ_nonempty l j, Fin.sum_univ_three]
    fin_cases j <;> simp [l, c, WithLp.equiv_symm_apply]
    norm_num
  have hnorm2 : ∀ x y : ℝ,
      ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    intro x y
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hp0_obj : uavUnsquaredDistObj {()} (fun _ ↦ Finset.univ) l (fun _ ↦ p₀) = 16 / 5 := by
    simp only [uavUnsquaredDistObj_apply, Finset.sum_singleton, Fin.sum_univ_three, p₀, sub_zero]
    have h0 : ‖l 0‖ = 1 / 10 := by
      rw [show l 0 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, (1 : ℝ) / 10] from rfl,
        hnorm2, show (0 : ℝ) ^ 2 + (1 / 10) ^ 2 = (1 / 10 : ℝ) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    have h1 : ‖l 1‖ = 1 / 10 := by
      rw [show l 1 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -(1 : ℝ) / 10] from rfl,
        hnorm2, show (0 : ℝ) ^ 2 + (-(1 : ℝ) / 10) ^ 2 = (1 / 10 : ℝ) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    have h2 : ‖l 2‖ = 3 := by
      rw [show l 2 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 0] from rfl,
        hnorm2, show (3 : ℝ) ^ 2 + 0 ^ 2 = (3 : ℝ) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    rw [h0, h1, h2]; norm_num
  have hc_gt : 4 < uavUnsquaredDistObj {()} (fun _ ↦ Finset.univ) l (fun _ ↦ c) := by
    simp only [uavUnsquaredDistObj_apply, Finset.sum_singleton, Fin.sum_univ_three]
    have hd0 : 1 < ‖l 0 - c‖ := by
      have heq : l 0 - c = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, (1 : ℝ) / 10] := by
        ext j; fin_cases j <;> simp [l, c]
      rw [heq, hnorm2, Real.lt_sqrt zero_le_one]
      norm_num
    have hd1 : 1 < ‖l 1 - c‖ := by
      have heq : l 1 - c = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, -(1 : ℝ) / 10] := by
        ext j; fin_cases j <;> simp [l, c]
      rw [heq, hnorm2, Real.lt_sqrt zero_le_one]
      norm_num
    have hd2 : ‖l 2 - c‖ = 2 := by
      have heq : l 2 - c = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0] := by
        ext j; fin_cases j <;> simp [l, c]; norm_num
      rw [heq, hnorm2, show (2 : ℝ) ^ 2 + 0 ^ 2 = (2 : ℝ) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
    linarith
  have hc_ne_p0 : p₀ ≠ uavClusterCentroid Finset.univ l := by
    rw [hcent]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [p₀, c] at h0
  refine ⟨l, p₀, hinj, haff, ?_,
    clusterWCSS_uavClusterCentroid_lt_of_ne Finset.univ_nonempty l hc_ne_p0⟩
  rw [hcent, hp0_obj]
  linarith

end UAVDeployment

end Papers.arxiv_2101_11787
