module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Mikula, Michal Kollar, Aneta A.
   Ozvat, Martin Ambroz, Lucia Cahojova, Ivan Jarolimek, Jozef Sibik, Maria Sibikova, "Natural
   Numerical Networks for Natura 2000 habitats classification by satellite images",
   arXiv:2108.04327, https://arxiv.org/abs/2108.04327. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Natural Numerical Networks: Histogram Stopping, Classification, and Relevancy

Formalization of Section 2.2 of Mikula et al. (`arXiv:2108.04327`): the histogram stopping
criterion on spatial grid cells with Chebyshev annulus isolation, nearest-neighbor outlier and
cluster assignment, cluster centroids, linear relevancy $R_p$, the logistic function $\mathcal{L}$
and rescaled relevancy coefficient $R(w)$, together with cluster-separation stopping theorems, a
non-stopping counterexample matching the grid-histogram illustration, and a four-cluster witness in
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- Spatial grid and histogram: `gridCell`, `cellFreq`, `occupiedCells`, `sum_cellFreq`,
  `chebyshevDistZ`, `chebyshevDistZ_comm`, `chebyshevDistZ_triangle`.
- Stopping criterion: `IsMarkedCell`, `IsAnnulusEmpty`, `IsFormedClusterCell`,
  `formedClusterCells`, `IsStoppingReached`, `isStoppingReached_of_singleCell_separated`,
  `isStoppingReached_of_ball_separated`, `exists_nonstopping_fig5_example`.
- Outlier and cluster classification: `IsOutlier`, `IsClassifiedInto`,
  `exists_isClassifiedInto_iff_not_isOutlier`, `isClassifiedInto_unique_of_minimizers_agree`,
  `clusterLabel`.
- Centroids and linear relevancy: `clusterCentroid`, `clusterCentroid_eq_smul_sum`,
  `clusterCentroid_wcss_le`, `distToAssignedCentroid`, `avgDistToOtherCentroids`,
  `linearRelevancy`, `linearRelevancy_mem_Icc`, `linearRelevancy_le_half_iff`.
- Logistic rescaling and relevancy coefficient: `logisticFn`, `logisticFn_eq_sigmoid`,
  `rescaledLogistic`, `tendsto_rescaledLogistic_atTop_one`,
  `tendsto_rescaledLogistic_atTop_zero`, `relevancyCoeff`, `relevancyCoeff_of_isOutlier`,
  `relevancyCoeff_eq_of_isClassifiedInto`, `relevancyCoeff_mem_Icc`.
- Four-cluster witness: `witness_isClusterPartition`, `witness_isStoppingReached`,
  `witness_high_relevancy_near_centroid`, `witness_mid_relevancy_equidistant`,
  `witness_outlier_zero`.

## Source correspondence (`NatNets.tex`, `arXiv:2108.04327`, §2.2)

- Fig. 5 and histogram stopping criterion (lines 250–258): `gridCell`, `cellFreq`,
  `chebyshevDistZ`, `IsMarkedCell`, `IsAnnulusEmpty`, `IsFormedClusterCell`,
  `formedClusterCells`, `IsStoppingReached`, `isStoppingReached_of_singleCell_separated`,
  `isStoppingReached_of_ball_separated`, `exists_nonstopping_fig5_example`.
- Outlier and cluster assignment (lines 270–272): `IsOutlier`, `IsClassifiedInto`,
  `exists_isClassifiedInto_iff_not_isOutlier`, `isClassifiedInto_unique_of_minimizers_agree`.
- Cluster centroids and distances $l_1, l_2$ (lines 274–285): `clusterCentroid`,
  `distToAssignedCentroid`, `avgDistToOtherCentroids`.
- Linear relevancy `` (lines 286–291): `linearRelevancy`.
- Logistic function `` and rescaled relevancy ``
  (lines 292–302): `logisticFn`, `rescaledLogistic`, `relevancyCoeff`.
- Numerical configuration ($h = 0.01$, $H_1 = 1$, $H_2 = 8$, $H = 10 h$, $\lambda = 12$):
  `witness_isStoppingReached`, `witness_high_relevancy_near_centroid`,
  `witness_mid_relevancy_equidistant`, `witness_outlier_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_04327

section GridHistogram

/-- Integer grid cell coordinates `fun i ↦ ⌊x i / h⌋` for grid spacing `h`. -/
noncomputable def gridCell {k : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin k)) : Fin k → ℤ :=
  fun i ↦ Int.floor (x i / h)
lemma gridCell_def {k : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    gridCell h x = fun i ↦ Int.floor (x i / h) := rfl
@[simp, grind =]
lemma gridCell_apply {k : ℕ} (h : ℝ) (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    gridCell h x i = Int.floor (x i / h) := rfl

/-- For `0 < h`, `gridCell h x = c` iff every coordinate lies in `[(c i : ℝ) * h, (c i + 1) * h)`.
-/
theorem gridCell_eq_iff {k : ℕ} {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin k))
    (c : Fin k → ℤ) :
    gridCell h x = c ↔ ∀ i, (c i : ℝ) * h ≤ x i ∧ x i < ((c i : ℝ) + 1) * h := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [gridCell_apply, Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]

/-- Points in the same `h`-grid cell (`0 < h`) differ by strictly less than `h` per coordinate. -/
theorem coord_abs_sub_lt_of_gridCell_eq {k : ℕ} {h : ℝ} (hh : 0 < h)
    {x y : EuclideanSpace ℝ (Fin k)} (hxy : gridCell h x = gridCell h y) (i : Fin k) :
    |x i - y i| < h := by
  have hx := (gridCell_eq_iff hh x (gridCell h x)).mp rfl i
  have hy := (gridCell_eq_iff hh y (gridCell h x)).mp hxy.symm i
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- Histogram cell frequency: number of vertices `v : V` mapped into grid cell `c`. -/
noncomputable def cellFreq {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) : ℕ :=
  (Finset.univ.filter fun v ↦ gridCell h (X v) = c).card
lemma cellFreq_def {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (X : V → EuclideanSpace ℝ (Fin k)) :
    cellFreq h X = fun c ↦ (Finset.univ.filter fun v ↦ gridCell h (X v) = c).card := rfl
@[simp, grind =]
lemma cellFreq_apply {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    cellFreq h X c = (Finset.univ.filter fun v ↦ gridCell h (X v) = c).card := rfl

lemma cellFreq_eq_zero_iff {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    cellFreq h X c = 0 ↔ ∀ v, gridCell h (X v) ≠ c := by
  rw [cellFreq_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

lemma cellFreq_pos_iff {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    0 < cellFreq h X c ↔ ∃ v, gridCell h (X v) = c := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cellFreq_eq_zero_iff]; push Not; rfl

/-- If every vertex in `s` lies in cell `c`, then `s.card ≤ cellFreq h X c`. -/
lemma card_subset_le_cellFreq {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (X : V → EuclideanSpace ℝ (Fin k)) {s : Finset V} {c : Fin k → ℤ}
    (hs : ∀ v ∈ s, gridCell h (X v) = c) :
    s.card ≤ cellFreq h X c := by
  rw [cellFreq_apply]
  exact Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs v hv⟩

/-- Finite set of all occupied `h`-grid cells for configuration `X`. -/
noncomputable def occupiedCells {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (X : V → EuclideanSpace ℝ (Fin k)) : Finset (Fin k → ℤ) :=
  Finset.univ.image fun v ↦ gridCell h (X v)
lemma occupiedCells_def {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (X : V → EuclideanSpace ℝ (Fin k)) :
    occupiedCells h X = Finset.univ.image fun v ↦ gridCell h (X v) := rfl
@[simp, grind =]
lemma mem_occupiedCells_iff {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    c ∈ occupiedCells h X ↔ ∃ v, gridCell h (X v) = c := by
  simp [occupiedCells_def]

/-- Total histogram mass over any finite cell set covering `occupiedCells h X` equals
`Fintype.card V`. -/
theorem sum_cellFreq {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (X : V → EuclideanSpace ℝ (Fin k)) {s : Finset (Fin k → ℤ)}
    (hs : occupiedCells h X ⊆ s) :
    ∑ c ∈ s, cellFreq h X c = Fintype.card V := by
  classical
  have hsum : ∑ c ∈ s, cellFreq h X c =
      ∑ c ∈ s, (Finset.univ.filter fun v ↦ gridCell h (X v) = c).card := rfl
  rw [hsum, ← Finset.card_biUnion]
  · congr 1; ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨gridCell h (X v), hs ((mem_occupiedCells_iff h X _).mpr ⟨v, rfl⟩), rfl⟩
  · intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)

/-- Total histogram mass over `occupiedCells h X` equals `Fintype.card V`. -/
theorem sum_cellFreq_occupiedCells {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (X : V → EuclideanSpace ℝ (Fin k)) :
    ∑ c ∈ occupiedCells h X, cellFreq h X c = Fintype.card V :=
  sum_cellFreq h X Finset.Subset.rfl

/-- Discrete Chebyshev ($\ell_\infty$) distance between two grid cells in `ℤ^k`. -/
def chebyshevDistZ {k : ℕ} (c₁ c₂ : Fin k → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ (c₁ i - c₂ i).natAbs
lemma chebyshevDistZ_def {k : ℕ} (c₁ c₂ : Fin k → ℤ) :
    chebyshevDistZ c₁ c₂ = Finset.univ.sup fun i ↦ (c₁ i - c₂ i).natAbs := rfl
@[simp, grind =]
lemma chebyshevDistZ_apply {k : ℕ} (c₁ c₂ : Fin k → ℤ) :
    chebyshevDistZ c₁ c₂ = Finset.univ.sup fun i ↦ (c₁ i - c₂ i).natAbs := rfl

lemma chebyshevDistZ_self {k : ℕ} (c : Fin k → ℤ) : chebyshevDistZ c c = 0 := by
  simp [chebyshevDistZ_apply]

/-- Symmetry of `chebyshevDistZ`. -/
theorem chebyshevDistZ_comm {k : ℕ} (c₁ c₂ : Fin k → ℤ) :
    chebyshevDistZ c₁ c₂ = chebyshevDistZ c₂ c₁ := by
  simp only [chebyshevDistZ_apply]
  congr 1; ext i; rw [← Int.natAbs_neg (c₁ i - c₂ i), neg_sub]

/-- `chebyshevDistZ c₁ c₂ ≤ d` iff every coordinate difference has absolute value at most `d`. -/
theorem chebyshevDistZ_le_iff {k : ℕ} (c₁ c₂ : Fin k → ℤ) (d : ℕ) :
    chebyshevDistZ c₁ c₂ ≤ d ↔ ∀ i, (c₁ i - c₂ i).natAbs ≤ d := by
  simp [chebyshevDistZ_apply]

lemma coord_natAbs_le_chebyshevDistZ {k : ℕ} (c₁ c₂ : Fin k → ℤ) (i : Fin k) :
    (c₁ i - c₂ i).natAbs ≤ chebyshevDistZ c₁ c₂ :=
  Finset.le_sup (f := fun j ↦ (c₁ j - c₂ j).natAbs) (Finset.mem_univ i)

/-- Definiteness of `chebyshevDistZ`: distance zero iff the two grid cells coincide. -/
theorem chebyshevDistZ_eq_zero_iff {k : ℕ} (c₁ c₂ : Fin k → ℤ) :
    chebyshevDistZ c₁ c₂ = 0 ↔ c₁ = c₂ := by
  rw [← Nat.le_zero, chebyshevDistZ_le_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Nat.le_zero, Int.natAbs_eq_zero, sub_eq_zero]

/-- Triangle inequality for `chebyshevDistZ`. -/
theorem chebyshevDistZ_triangle {k : ℕ} (c₁ c₂ c₃ : Fin k → ℤ) :
    chebyshevDistZ c₁ c₃ ≤ chebyshevDistZ c₁ c₂ + chebyshevDistZ c₂ c₃ := by
  rw [chebyshevDistZ_le_iff]
  intro i
  calc (c₁ i - c₃ i).natAbs
      = ((c₁ i - c₂ i) + (c₂ i - c₃ i)).natAbs := by ring_nf
    _ ≤ (c₁ i - c₂ i).natAbs + (c₂ i - c₃ i).natAbs := Int.natAbs_add_le _ _
    _ ≤ chebyshevDistZ c₁ c₂ + chebyshevDistZ c₂ c₃ :=
        Nat.add_le_add (coord_natAbs_le_chebyshevDistZ c₁ c₂ i)
          (coord_natAbs_le_chebyshevDistZ c₂ c₃ i)

end GridHistogram

section StoppingCriterion

/-- A grid cell `c` is marked when its frequency is at least `S_min`. -/
def IsMarkedCell {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (S_min : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) : Prop :=
  S_min ≤ cellFreq h X c
lemma isMarkedCell_def {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (S_min : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    IsMarkedCell h S_min X c = (S_min ≤ cellFreq h X c) := rfl
@[simp, grind =] lemma isMarkedCell_iff {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (S_min : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    IsMarkedCell h S_min X c ↔ S_min ≤ cellFreq h X c := Iff.rfl

/-- The Chebyshev annulus `(H₁, H₂]` around `c` has zero frequency in every cell. -/
def IsAnnulusEmpty {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) : Prop :=
  ∀ c', H₁ < chebyshevDistZ c c' → chebyshevDistZ c c' ≤ H₂ → cellFreq h X c' = 0
lemma isAnnulusEmpty_def {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    IsAnnulusEmpty h H₁ H₂ X c =
      (∀ c', H₁ < chebyshevDistZ c c' → chebyshevDistZ c c' ≤ H₂ → cellFreq h X c' = 0) := rfl
@[simp, grind =] lemma isAnnulusEmpty_iff {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    IsAnnulusEmpty h H₁ H₂ X c ↔
      ∀ c', H₁ < chebyshevDistZ c c' → chebyshevDistZ c c' ≤ H₂ → cellFreq h X c' = 0 := Iff.rfl

/-- Vertex-level characterization of `IsAnnulusEmpty`: no vertex lies in `(H₁, H₂]` around `c`. -/
theorem isAnnulusEmpty_iff_forall_vertex {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    IsAnnulusEmpty h H₁ H₂ X c ↔ ∀ v : V,
      chebyshevDistZ c (gridCell h (X v)) ≤ H₁ ∨ H₂ < chebyshevDistZ c (gridCell h (X v)) := by
  constructor
  · intro hempty v
    by_contra hcon; push Not at hcon
    have hzero := hempty (gridCell h (X v)) hcon.1 hcon.2
    exact absurd ((cellFreq_pos_iff h X (gridCell h (X v))).mpr ⟨v, rfl⟩) (by omega)
  · intro hv c' h1 h2
    rw [cellFreq_eq_zero_iff]
    intro v hvc'
    rcases hv v with hle | hgt <;> [rw [hvc'] at hle; rw [hvc'] at hgt] <;> omega

lemma not_isAnnulusEmpty_of_mem_annulus {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) {v : V}
    (h1 : H₁ < chebyshevDistZ c (gridCell h (X v)))
    (h2 : chebyshevDistZ c (gridCell h (X v)) ≤ H₂) : ¬ IsAnnulusEmpty h H₁ H₂ X c := by
  intro hempty
  rcases (isAnnulusEmpty_iff_forall_vertex h H₁ H₂ X c).mp hempty v with hle | hgt <;> omega

/-- A cluster is formed in cell `c` when `c` is marked and its `(H₁, H₂]`-annulus is empty. -/
def IsFormedClusterCell {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (S_min H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) : Prop :=
  IsMarkedCell h S_min X c ∧ IsAnnulusEmpty h H₁ H₂ X c
lemma isFormedClusterCell_def {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (S_min H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    IsFormedClusterCell h S_min H₁ H₂ X c =
      (IsMarkedCell h S_min X c ∧ IsAnnulusEmpty h H₁ H₂ X c) := rfl
@[simp, grind =] lemma isFormedClusterCell_iff {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (S_min H₁ H₂ : ℕ) (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    IsFormedClusterCell h S_min H₁ H₂ X c ↔
      IsMarkedCell h S_min X c ∧ IsAnnulusEmpty h H₁ H₂ X c := Iff.rfl

/-- Finite set of occupied grid cells where a cluster is formed. -/
noncomputable def formedClusterCells {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (S_min H₁ H₂ : ℕ) (X : V → EuclideanSpace ℝ (Fin k)) : Finset (Fin k → ℤ) := by
  classical
  exact (occupiedCells h X).filter fun c ↦ IsFormedClusterCell h S_min H₁ H₂ X c

lemma mem_formedClusterCells_of_occupied {V : Type*} [Fintype V] {k : ℕ} (h : ℝ)
    (S_min H₁ H₂ : ℕ) (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    c ∈ formedClusterCells h S_min H₁ H₂ X ↔
      c ∈ occupiedCells h X ∧ IsFormedClusterCell h S_min H₁ H₂ X c := by
  classical
  simp [formedClusterCells]

/-- For `0 < S_min`, `c ∈ formedClusterCells h S_min H₁ H₂ X` iff `IsFormedClusterCell`. -/
@[simp]
lemma mem_formedClusterCells_iff {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) {S_min : ℕ}
    (hS : 0 < S_min) (H₁ H₂ : ℕ) (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin k → ℤ) :
    c ∈ formedClusterCells h S_min H₁ H₂ X ↔ IsFormedClusterCell h S_min H₁ H₂ X c := by
  rw [mem_formedClusterCells_of_occupied]
  refine ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨?_, hc⟩⟩
  rw [mem_occupiedCells_iff, ← cellFreq_pos_iff]
  exact lt_of_lt_of_le hS hc.1

/-- Histogram stopping criterion: the number of formed cluster cells equals `N_C`. -/
def IsStoppingReached {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (S_min H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (N_C : ℕ) : Prop :=
  (formedClusterCells h S_min H₁ H₂ X).card = N_C
lemma isStoppingReached_def {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (S_min H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (N_C : ℕ) :
    IsStoppingReached h S_min H₁ H₂ X N_C =
      ((formedClusterCells h S_min H₁ H₂ X).card = N_C) := rfl
@[simp, grind =]
lemma isStoppingReached_iff {V : Type*} [Fintype V] {k : ℕ} (h : ℝ) (S_min H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) (N_C : ℕ) :
    IsStoppingReached h S_min H₁ H₂ X N_C ↔
      (formedClusterCells h S_min H₁ H₂ X).card = N_C := Iff.rfl

private lemma formedClusterCells_eq_image_card {V : Type*} [Fintype V] {N_C k : ℕ} (h : ℝ)
    (S_min H₁ H₂ : ℕ) (X : V → EuclideanSpace ℝ (Fin k)) (c : Fin N_C → Fin k → ℤ)
    (hinj : Function.Injective c)
    (heq : ∀ c', c' ∈ formedClusterCells h S_min H₁ H₂ X ↔ c' ∈ Finset.univ.image c) :
    formedClusterCells h S_min H₁ H₂ X = Finset.univ.image c ∧
      IsStoppingReached h S_min H₁ H₂ X N_C := by
  have himg : formedClusterCells h S_min H₁ H₂ X = Finset.univ.image c := Finset.ext heq
  refine ⟨himg, ?_⟩
  rw [isStoppingReached_iff, himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Under a cluster partition whose clusters lie in Chebyshev `H₁`-balls around centers `c i`
with `H₂ + H₁ < chebyshevDistZ (c i) (c j)` for `i ≠ j`, every `c i` has an empty annulus. -/
theorem isAnnulusEmpty_of_ball_separated {V : Type*} [Fintype V] [DecidableEq V] {N_C k : ℕ}
    (h : ℝ) (H₁ H₂ : ℕ) (X : V → EuclideanSpace ℝ (Fin k)) {C : Fin N_C → Finset V}
    (hC : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ C)
    (c : Fin N_C → Fin k → ℤ)
    (hball : ∀ i, ∀ v ∈ C i, chebyshevDistZ (gridCell h (X v)) (c i) ≤ H₁)
    (hsep : ∀ i j, i ≠ j → H₂ + H₁ < chebyshevDistZ (c i) (c j)) (i : Fin N_C) :
    IsAnnulusEmpty h H₁ H₂ X (c i) := by
  rw [isAnnulusEmpty_iff_forall_vertex]
  intro v
  obtain ⟨j, -, hvj⟩ := hC.exists_mem_of_mem (Finset.mem_univ v)
  have hvi : chebyshevDistZ (gridCell h (X v)) (c j) ≤ H₁ := hball j v hvj
  by_cases hij : j = i
  · left; rw [hij, chebyshevDistZ_comm] at hvi; exact hvi
  · right
    have htri := chebyshevDistZ_triangle (c i) (gridCell h (X v)) (c j)
    have hsepi := hsep i j (Ne.symm hij)
    omega

/-- **Single-cell cluster-separation stopping theorem**: if `C : Fin N_C → Finset V` partitions
`V` into clusters of size at least `S_min > 0`, each `C i` lies in cell `c i`, and distinct
cells satisfy `H₂ < chebyshevDistZ (c i) (c j)`, then `IsStoppingReached` holds. -/
theorem isStoppingReached_of_singleCell_separated {V : Type*} [Fintype V] [DecidableEq V]
    {N_C k : ℕ} (h : ℝ) {S_min : ℕ} (hS : 0 < S_min) (H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) {C : Fin N_C → Finset V}
    (hC : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ C)
    (hcard : ∀ i, S_min ≤ (C i).card) (c : Fin N_C → Fin k → ℤ)
    (hcell : ∀ i, ∀ v ∈ C i, gridCell h (X v) = c i)
    (hsep : ∀ i j, i ≠ j → H₂ < chebyshevDistZ (c i) (c j)) :
    formedClusterCells h S_min H₁ H₂ X = Finset.univ.image c ∧
      IsStoppingReached h S_min H₁ H₂ X N_C := by
  have hinj : Function.Injective c := by
    intro i j hceq; by_contra hne
    have hlt := hsep i j hne; rw [hceq, chebyshevDistZ_self] at hlt; omega
  refine formedClusterCells_eq_image_card h S_min H₁ H₂ X c hinj fun c' ↦ ?_
  rw [mem_formedClusterCells_iff h hS, Finset.mem_image]
  constructor
  · rintro ⟨hmark, -⟩
    obtain ⟨v, hv⟩ := (cellFreq_pos_iff h X c').mp (lt_of_lt_of_le hS hmark)
    obtain ⟨i, -, hvi⟩ := hC.exists_mem_of_mem (Finset.mem_univ v)
    exact ⟨i, Finset.mem_univ i, (hcell i v hvi).symm.trans hv⟩
  · rintro ⟨i, -, rfl⟩
    refine ⟨(hcard i).trans (card_subset_le_cellFreq h X (hcell i)), ?_⟩
    rw [isAnnulusEmpty_iff_forall_vertex]
    intro v
    obtain ⟨j, -, hvj⟩ := hC.exists_mem_of_mem (Finset.mem_univ v)
    rw [hcell j v hvj]
    by_cases hij : j = i
    · left; rw [hij, chebyshevDistZ_self]; exact Nat.zero_le _
    · right; exact hsep i j (Ne.symm hij)

/-- **Chebyshev-ball cluster-separation stopping theorem**: if each cluster `C i` lies within
Chebyshev distance `H₁` of `c i`, has at least `S_min > 0` points in `c i` and fewer than
`S_min` spillover points outside `c i`, and distinct `c i` satisfy
`H₂ + 2 * H₁ < chebyshevDistZ (c i) (c j)`, then `IsStoppingReached` holds. -/
theorem isStoppingReached_of_ball_separated {V : Type*} [Fintype V] [DecidableEq V]
    {N_C k : ℕ} (h : ℝ) {S_min : ℕ} (hS : 0 < S_min) (H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) {C : Fin N_C → Finset V}
    (hC : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ C)
    (c : Fin N_C → Fin k → ℤ)
    (hball : ∀ i, ∀ v ∈ C i, chebyshevDistZ (gridCell h (X v)) (c i) ≤ H₁)
    (hcore : ∀ i, S_min ≤ ((C i).filter fun v ↦ gridCell h (X v) = c i).card)
    (hspill : ∀ i, ((C i).filter fun v ↦ gridCell h (X v) ≠ c i).card < S_min)
    (hsep : ∀ i j, i ≠ j → H₂ + 2 * H₁ < chebyshevDistZ (c i) (c j)) :
    formedClusterCells h S_min H₁ H₂ X = Finset.univ.image c ∧
      IsStoppingReached h S_min H₁ H₂ X N_C := by
  have hinj : Function.Injective c := by
    intro i j hceq; by_contra hne
    have hlt := hsep i j hne; rw [hceq, chebyshevDistZ_self] at hlt; omega
  have hsep1 : ∀ i j, i ≠ j → H₂ + H₁ < chebyshevDistZ (c i) (c j) := fun i j hij ↦ by
    have hlt := hsep i j hij; omega
  refine formedClusterCells_eq_image_card h S_min H₁ H₂ X c hinj fun c' ↦ ?_
  rw [mem_formedClusterCells_iff h hS, Finset.mem_image]
  constructor
  · rintro ⟨hmark, -⟩
    obtain ⟨v, hv⟩ := (cellFreq_pos_iff h X c').mp (lt_of_lt_of_le hS hmark)
    obtain ⟨i, -, hvi⟩ := hC.exists_mem_of_mem (Finset.mem_univ v)
    by_cases hci : c' = c i
    · exact ⟨i, Finset.mem_univ i, hci.symm⟩
    · have hsub : Finset.univ.filter (fun u ↦ gridCell h (X u) = c') ⊆
          (C i).filter (fun u ↦ gridCell h (X u) ≠ c i) := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        obtain ⟨j, -, huj⟩ := hC.exists_mem_of_mem (Finset.mem_univ u)
        have hvc' : chebyshevDistZ c' (c i) ≤ H₁ := hv ▸ hball i v hvi
        have huc' : chebyshevDistZ c' (c j) ≤ H₁ := hu.2 ▸ hball j u huj
        have hij : j = i := by
          by_contra hne
          have htri := chebyshevDistZ_triangle (c i) c' (c j)
          rw [chebyshevDistZ_comm (c i) c'] at htri
          have hlt := hsep i j (Ne.symm hne)
          omega
        exact ⟨hij ▸ huj, hu.2 ▸ hci⟩
      have hle : cellFreq h X c' ≤ ((C i).filter fun u ↦ gridCell h (X u) ≠ c i).card :=
        (Finset.card_le_card hsub).trans_eq' (cellFreq_apply h X c').symm
      have hlt := hspill i
      have hm : S_min ≤ cellFreq h X c' := hmark
      omega
  · rintro ⟨i, -, rfl⟩
    refine ⟨?_, isAnnulusEmpty_of_ball_separated h H₁ H₂ X hC c hball hsep1 i⟩
    have hsub : ((C i).filter fun v ↦ gridCell h (X v) = c i) ⊆
        Finset.univ.filter fun v ↦ gridCell h (X v) = c i := fun v hv ↦ by
      rw [Finset.mem_filter] at hv ⊢; exact ⟨Finset.mem_univ v, hv.2⟩
    exact (hcore i).trans (Finset.card_le_card hsub)

/-- Variant of `isStoppingReached_of_ball_separated` deriving the spillover bound from
`(C i).card < 2 * S_min`. -/
theorem isStoppingReached_of_ball_separated_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    {N_C k : ℕ} (h : ℝ) {S_min : ℕ} (hS : 0 < S_min) (H₁ H₂ : ℕ)
    (X : V → EuclideanSpace ℝ (Fin k)) {C : Fin N_C → Finset V}
    (hC : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ C)
    (c : Fin N_C → Fin k → ℤ)
    (hball : ∀ i, ∀ v ∈ C i, chebyshevDistZ (gridCell h (X v)) (c i) ≤ H₁)
    (hcore : ∀ i, S_min ≤ ((C i).filter fun v ↦ gridCell h (X v) = c i).card)
    (hlt : ∀ i, (C i).card < 2 * S_min)
    (hsep : ∀ i j, i ≠ j → H₂ + 2 * H₁ < chebyshevDistZ (c i) (c j)) :
    formedClusterCells h S_min H₁ H₂ X = Finset.univ.image c ∧
      IsStoppingReached h S_min H₁ H₂ X N_C := by
  refine isStoppingReached_of_ball_separated h hS H₁ H₂ X hC c hball hcore (fun i ↦ ?_) hsep
  have hpart := (C i).card_filter_add_card_filter_not (fun v ↦ gridCell h (X v) = c i)
  simp only [ne_eq]
  have h1 := hcore i
  have h2 := hlt i
  omega

/-- Non-stopping theorem: if every vertex maps into one of two occupied cells `c₀, c₁` at
Chebyshev distance in `(H₁, H₂]`, then `formedClusterCells = ∅` and `IsStoppingReached` fails. -/
theorem not_isStoppingReached_of_two_cells_in_annulus {V : Type*} [Fintype V] {N_C k : ℕ}
    (h : ℝ) (S_min H₁ H₂ : ℕ) (hNC : 0 < N_C) (X : V → EuclideanSpace ℝ (Fin k))
    (c₀ c₁ : Fin k → ℤ) (v₀ v₁ : V)
    (hv₀ : gridCell h (X v₀) = c₀) (hv₁ : gridCell h (X v₁) = c₁)
    (hcover : ∀ v : V, gridCell h (X v) = c₀ ∨ gridCell h (X v) = c₁)
    (h1 : H₁ < chebyshevDistZ c₀ c₁) (h2 : chebyshevDistZ c₀ c₁ ≤ H₂) :
    formedClusterCells h S_min H₁ H₂ X = ∅ ∧
      ¬ IsStoppingReached h S_min H₁ H₂ X N_C := by
  have hempty : formedClusterCells h S_min H₁ H₂ X = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    obtain ⟨hocc, ⟨_, hann⟩⟩ := (mem_formedClusterCells_of_occupied h S_min H₁ H₂ X c).mp hc
    obtain ⟨v, rfl⟩ := (mem_occupiedCells_iff h X c).mp hocc
    rcases hcover v with hvc₀ | hvc₁
    · rw [hvc₀] at hann
      exact not_isAnnulusEmpty_of_mem_annulus h H₁ H₂ X c₀ (hv₁ ▸ h1) (hv₁ ▸ h2) hann
    · rw [hvc₁] at hann
      have h1' : H₁ < chebyshevDistZ c₁ (gridCell h (X v₀)) := by
        rw [hv₀, chebyshevDistZ_comm]; exact h1
      have h2' : chebyshevDistZ c₁ (gridCell h (X v₀)) ≤ H₂ := by
        rw [hv₀, chebyshevDistZ_comm]; exact h2
      exact not_isAnnulusEmpty_of_mem_annulus h H₁ H₂ X c₁ h1' h2' hann
  refine ⟨hempty, ?_⟩
  rw [isStoppingReached_iff, hempty, Finset.card_empty]
  omega

/-- Concrete non-stopping counterexample matching the 2D grid histogram illustration
(`h = 0.015625`, `S_min = 6`, `H₁ = 1`, `H₂ = 8`): two 6-point clusters occupy cells `![0, 0]` and
`![3, 0]` at Chebyshev distance `3 ∈ (1, 8]`, so both cells are marked yet stopping is not
reached. -/
theorem exists_nonstopping_fig5_example :
    ∃ (X : Fin 12 → EuclideanSpace ℝ (Fin 2)) (C : Fin 2 → Finset (Fin 12))
      (c : Fin 2 → Fin 2 → ℤ),
      ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ C ∧
      (∀ i, 6 ≤ (C i).card) ∧
      (∀ i, ∀ v ∈ C i, gridCell 0.015625 (X v) = c i) ∧
      (∀ i, IsMarkedCell 0.015625 6 X (c i)) ∧
      1 < chebyshevDistZ (c 0) (c 1) ∧ chebyshevDistZ (c 0) (c 1) ≤ 8 ∧
      formedClusterCells 0.015625 6 1 8 X = ∅ ∧
      ¬ IsStoppingReached 0.015625 6 1 8 X 2 := by
  let assign : Fin 12 → Fin 2 := fun v ↦ if v.1 < 6 then 0 else 1
  let X : Fin 12 → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ if v.1 < 6 then !₂[0, 0] else !₂[3 * 0.015625, 0]
  let C : Fin 2 → Finset (Fin 12) := ProbabilityTheory.voronoiCluster Finset.univ assign
  let c : Fin 2 → Fin 2 → ℤ := fun i ↦ if i = 0 then ![0, 0] else ![3, 0]
  have hpart : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ C :=
    ProbabilityTheory.isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _
  have hcard : ∀ i, 6 ≤ (C i).card := by
    intro i; fin_cases i <;>
      · simp only [C, ProbabilityTheory.voronoiCluster_apply, assign]; decide
  have hcell0 : gridCell (0.015625 : ℝ) !₂[0, 0] = ![0, 0] := by
    ext j; fin_cases j <;> simp [gridCell_apply]
  have hcell1 : gridCell (0.015625 : ℝ) !₂[3 * 0.015625, 0] = ![3, 0] := by
    ext j; fin_cases j <;> simp [gridCell_apply]; norm_num
  have hcell : ∀ i, ∀ v ∈ C i, gridCell 0.015625 (X v) = c i := by
    intro i v hv
    simp only [C, ProbabilityTheory.mem_voronoiCluster_iff, Finset.mem_univ, true_and,
      assign] at hv
    fin_cases i
    · have hv6 : v.1 < 6 := by by_contra hge; simp [hge] at hv
      simp [X, c, hv6, hcell0]
    · have hv6 : ¬ v.1 < 6 := by intro hlt; simp [hlt] at hv
      simp [X, c, hv6, hcell1]
  have hmark : ∀ i, IsMarkedCell 0.015625 6 X (c i) := fun i ↦
    (hcard i).trans (card_subset_le_cellFreq 0.015625 X (hcell i))
  have hdist : chebyshevDistZ (c 0) (c 1) = 3 := by
    simp only [c, chebyshevDistZ_apply]; decide
  have hcover : ∀ v : Fin 12, gridCell 0.015625 (X v) = c 0 ∨ gridCell 0.015625 (X v) = c 1 := by
    intro v; by_cases hv : v.1 < 6
    · left; simp [X, c, hv, hcell0]
    · right; simp [X, c, hv, hcell1]
  have hv0 : gridCell 0.015625 (X 0) = c 0 := by simp [X, c, hcell0]
  have hv6 : gridCell 0.015625 (X 6) = c 1 := by simp [X, c, hcell1]
  obtain ⟨hempty, hnostop⟩ := not_isStoppingReached_of_two_cells_in_annulus (N_C := 2) 0.015625
    6 1 8 (by decide) X (c 0) (c 1) 0 6 hv0 hv6 hcover (by omega) (by omega)
  exact ⟨X, C, c, hpart, hcard, hcell, hmark, by omega, by omega, hempty, hnostop⟩

end StoppingCriterion

section OutlierAndClassification

/-- A query point `x_w` is an outlier when every training point `X_T v` is at distance `≥ H`. -/
def IsOutlier {V : Type*} {k : ℕ} (X_T : V → EuclideanSpace ℝ (Fin k)) (H : ℝ)
    (x_w : EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ v, H ≤ ‖x_w - X_T v‖
lemma isOutlier_def {V : Type*} {k : ℕ} (X_T : V → EuclideanSpace ℝ (Fin k)) (H : ℝ)
    (x_w : EuclideanSpace ℝ (Fin k)) :
    IsOutlier X_T H x_w = (∀ v, H ≤ ‖x_w - X_T v‖) := rfl
@[simp, grind =]
lemma isOutlier_iff {V : Type*} {k : ℕ} (X_T : V → EuclideanSpace ℝ (Fin k)) (H : ℝ)
    (x_w : EuclideanSpace ℝ (Fin k)) :
    IsOutlier X_T H x_w ↔ ∀ v, H ≤ ‖x_w - X_T v‖ := Iff.rfl

/-- `x_w` is classified into cluster `a` when some nearest training point has label `a` and
distance strictly less than `H`. -/
def IsClassifiedInto {V : Type*} {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (H : ℝ) (x_w : EuclideanSpace ℝ (Fin k))
    (a : Fin N_C) : Prop :=
  ∃ v, cls v = a ∧ ‖x_w - X_T v‖ < H ∧ ∀ u, ‖x_w - X_T v‖ ≤ ‖x_w - X_T u‖
lemma isClassifiedInto_def {V : Type*} {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (H : ℝ) (x_w : EuclideanSpace ℝ (Fin k))
    (a : Fin N_C) :
    IsClassifiedInto cls X_T H x_w a =
      (∃ v, cls v = a ∧ ‖x_w - X_T v‖ < H ∧ ∀ u, ‖x_w - X_T v‖ ≤ ‖x_w - X_T u‖) := rfl
@[simp, grind =]
lemma isClassifiedInto_iff {V : Type*} {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (H : ℝ) (x_w : EuclideanSpace ℝ (Fin k))
    (a : Fin N_C) :
    IsClassifiedInto cls X_T H x_w a ↔
      ∃ v, cls v = a ∧ ‖x_w - X_T v‖ < H ∧ ∀ u, ‖x_w - X_T v‖ ≤ ‖x_w - X_T u‖ := Iff.rfl

/-- Any classified point is not an outlier. -/
lemma not_isOutlier_of_isClassifiedInto {V : Type*} {N_C k : ℕ} {cls : V → Fin N_C}
    {X_T : V → EuclideanSpace ℝ (Fin k)} {H : ℝ} {x_w : EuclideanSpace ℝ (Fin k)} {a : Fin N_C}
    (hcls : IsClassifiedInto cls X_T H x_w a) :
    ¬ IsOutlier X_T H x_w := by
  obtain ⟨v, -, hvlt, -⟩ := hcls
  intro hout; exact not_lt_of_ge (hout v) hvlt

/-- Classification-outlier dichotomy on any nonempty finite vertex set `V`: `x_w` is classified
into some cluster `a` iff `x_w` is not an outlier. -/
theorem exists_isClassifiedInto_iff_not_isOutlier {V : Type*} [Finite V] [Nonempty V]
    {N_C k : ℕ} (cls : V → Fin N_C) (X_T : V → EuclideanSpace ℝ (Fin k)) (H : ℝ)
    (x_w : EuclideanSpace ℝ (Fin k)) :
    (∃ a, IsClassifiedInto cls X_T H x_w a) ↔ ¬ IsOutlier X_T H x_w := by
  constructor
  · rintro ⟨a, hcls⟩; exact not_isOutlier_of_isClassifiedInto hcls
  · intro hnot
    have hfin : Fintype V := Fintype.ofFinite V
    rw [isOutlier_iff] at hnot; push Not at hnot
    obtain ⟨u₀, hu₀⟩ := hnot
    obtain ⟨v, -, hvmin⟩ :=
      Finset.exists_min_image Finset.univ (fun v ↦ ‖x_w - X_T v‖) Finset.univ_nonempty
    exact ⟨cls v, v, rfl, lt_of_le_of_lt (hvmin u₀ (Finset.mem_univ u₀)) hu₀,
      fun u ↦ hvmin u (Finset.mem_univ u)⟩

/-- Uniqueness of the assigned cluster whenever all distance minimizers share the same label. -/
theorem isClassifiedInto_unique_of_minimizers_agree {V : Type*} {N_C k : ℕ}
    {cls : V → Fin N_C} {X_T : V → EuclideanSpace ℝ (Fin k)} {H : ℝ}
    {x_w : EuclideanSpace ℝ (Fin k)} {a b : Fin N_C}
    (ha : IsClassifiedInto cls X_T H x_w a) (hb : IsClassifiedInto cls X_T H x_w b)
    (hagree : ∀ v₁ v₂, (∀ u, ‖x_w - X_T v₁‖ ≤ ‖x_w - X_T u‖) →
      (∀ u, ‖x_w - X_T v₂‖ ≤ ‖x_w - X_T u‖) → cls v₁ = cls v₂) :
    a = b := by
  obtain ⟨v₁, rfl, -, hv₁⟩ := ha
  obtain ⟨v₂, rfl, -, hv₂⟩ := hb
  exact hagree v₁ v₂ hv₁ hv₂

/-- Uniqueness of the assigned cluster when `x_w` has a unique nearest training point. -/
theorem isClassifiedInto_unique_of_unique_minimizer {V : Type*} {N_C k : ℕ}
    {cls : V → Fin N_C} {X_T : V → EuclideanSpace ℝ (Fin k)} {H : ℝ}
    {x_w : EuclideanSpace ℝ (Fin k)} {a b : Fin N_C}
    (ha : IsClassifiedInto cls X_T H x_w a) (hb : IsClassifiedInto cls X_T H x_w b)
    (huniq : ∀ v₁ v₂, (∀ u, ‖x_w - X_T v₁‖ ≤ ‖x_w - X_T u‖) →
      (∀ u, ‖x_w - X_T v₂‖ ≤ ‖x_w - X_T u‖) → v₁ = v₂) :
    a = b :=
  isClassifiedInto_unique_of_minimizers_agree ha hb fun v₁ v₂ hv₁ hv₂ ↦
    congrArg cls (huniq v₁ v₂ hv₁ hv₂)

/-- Cluster label function extracted from a cluster partition `C : Fin N_C → Finset V`. -/
noncomputable def clusterLabel {V : Type*} [Fintype V] [DecidableEq V] {N_C : ℕ}
    {C : Fin N_C → Finset V}
    (hC : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ C) (v : V) : Fin N_C := by
  classical
  exact (hC.existsUnique_mem_of_mem (Finset.mem_univ v)).choose

lemma clusterLabel_mem {V : Type*} [Fintype V] [DecidableEq V] {N_C : ℕ}
    {C : Fin N_C → Finset V}
    (hC : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ C) (v : V) :
    v ∈ C (clusterLabel hC v) := by
  classical
  exact ((hC.existsUnique_mem_of_mem (Finset.mem_univ v)).choose_spec.1).2

/-- A vertex belongs to cluster `C i` iff its `clusterLabel` equals `i`. -/
theorem mem_cluster_iff_clusterLabel_eq {V : Type*} [Fintype V] [DecidableEq V] {N_C : ℕ}
    {C : Fin N_C → Finset V}
    (hC : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ C) (v : V) (i : Fin N_C) :
    v ∈ C i ↔ clusterLabel hC v = i := by
  classical
  refine ⟨fun hvi ↦ ?_, fun heq ↦ heq ▸ clusterLabel_mem hC v⟩
  unfold clusterLabel
  exact ((hC.existsUnique_mem_of_mem (Finset.mem_univ v)).choose_spec.2 i
    ⟨Finset.mem_univ i, hvi⟩).symm

/-- Rebuilding clusters from `clusterLabel hC` via `voronoiCluster` recovers `C`. -/
theorem voronoiCluster_clusterLabel {V : Type*} [Fintype V] [DecidableEq V] {N_C : ℕ}
    {C : Fin N_C → Finset V}
    (hC : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ C) (i : Fin N_C) :
    ProbabilityTheory.voronoiCluster Finset.univ (clusterLabel hC) i = C i := by
  ext v
  rw [ProbabilityTheory.mem_voronoiCluster_iff, and_iff_right (Finset.mem_univ v),
    mem_cluster_iff_clusterLabel_eq]

end OutlierAndClassification

section CentroidsAndLinearRelevancy

/-- Empirical cluster centroid $\mathcal{C}_i = \frac{1}{|C_i|} \sum_{v \in C_i} X_T(v)$. -/
noncomputable def clusterCentroid {V : Type*} {k : ℕ} (C_i : Finset V)
    (X_T : V → EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  Finset.centroid ℝ C_i X_T
lemma clusterCentroid_def {V : Type*} {k : ℕ} (C_i : Finset V)
    (X_T : V → EuclideanSpace ℝ (Fin k)) :
    clusterCentroid C_i X_T = Finset.centroid ℝ C_i X_T := rfl
@[simp, grind =]
lemma clusterCentroid_apply {V : Type*} {k : ℕ} (C_i : Finset V)
    (X_T : V → EuclideanSpace ℝ (Fin k)) :
    clusterCentroid C_i X_T = Finset.centroid ℝ C_i X_T := rfl

/-- On any nonempty cluster `C_i`, `clusterCentroid C_i X_T` equals
`((C_i.card : ℝ)⁻¹) • ∑ v ∈ C_i, X_T v`. -/
theorem clusterCentroid_eq_smul_sum {V : Type*} {k : ℕ} {C_i : Finset V} (hC : C_i.Nonempty)
    (X_T : V → EuclideanSpace ℝ (Fin k)) :
    clusterCentroid C_i X_T = ((C_i.card : ℝ)⁻¹) • ∑ v ∈ C_i, X_T v := by
  have h := C_i.centroid_vsub_eq_smul_sum_vsub ℝ (p := X_T) hC 0
  simpa only [clusterCentroid_apply, vsub_eq_sub, sub_zero] using h

/-- For a nonempty cluster `C_i`, deviations from `clusterCentroid C_i X_T` sum to zero. -/
theorem sum_sub_clusterCentroid {V : Type*} {k : ℕ} {C_i : Finset V} (hC : C_i.Nonempty)
    (X_T : V → EuclideanSpace ℝ (Fin k)) :
    ∑ v ∈ C_i, (X_T v - clusterCentroid C_i X_T) = 0 :=
  Finset.sum_sub_centroid ℝ hC X_T

/-- Centroid WCSS optimality: `clusterCentroid C_i X_T` minimizes within-cluster sum of squares. -/
theorem clusterCentroid_wcss_le {V : Type*} {k : ℕ} (C_i : Finset V)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (μ : EuclideanSpace ℝ (Fin k)) :
    ProbabilityTheory.clusterWCSS C_i X_T (clusterCentroid C_i X_T) ≤
      ProbabilityTheory.clusterWCSS C_i X_T μ :=
  ProbabilityTheory.clusterWCSS_centroid_le C_i X_T μ

/-- On a nonempty cluster `C_i`, `μ` achieves the minimal WCSS iff `μ = clusterCentroid C_i X_T`.
-/
theorem clusterCentroid_wcss_eq_iff {V : Type*} {k : ℕ} {C_i : Finset V} (hC : C_i.Nonempty)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (μ : EuclideanSpace ℝ (Fin k)) :
    ProbabilityTheory.clusterWCSS C_i X_T μ =
        ProbabilityTheory.clusterWCSS C_i X_T (clusterCentroid C_i X_T) ↔
      μ = clusterCentroid C_i X_T :=
  ProbabilityTheory.clusterWCSS_eq_centroid_iff hC X_T μ

/-- Distance $l_1(w) = \|x_{w,0} - \mathcal{C}_a\|$ to the assigned cluster centroid. -/
noncomputable def distToAssignedCentroid {N_C k : ℕ}
    (centroids : Fin N_C → EuclideanSpace ℝ (Fin k)) (a : Fin N_C)
    (x_w0 : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖x_w0 - centroids a‖
lemma distToAssignedCentroid_def {N_C k : ℕ}
    (centroids : Fin N_C → EuclideanSpace ℝ (Fin k)) (a : Fin N_C)
    (x_w0 : EuclideanSpace ℝ (Fin k)) :
    distToAssignedCentroid centroids a x_w0 = ‖x_w0 - centroids a‖ := rfl
@[simp, grind =]
lemma distToAssignedCentroid_apply {N_C k : ℕ}
    (centroids : Fin N_C → EuclideanSpace ℝ (Fin k)) (a : Fin N_C)
    (x_w0 : EuclideanSpace ℝ (Fin k)) :
    distToAssignedCentroid centroids a x_w0 = ‖x_w0 - centroids a‖ := rfl

lemma distToAssignedCentroid_nonneg {N_C k : ℕ}
    (centroids : Fin N_C → EuclideanSpace ℝ (Fin k)) (a : Fin N_C)
    (x_w0 : EuclideanSpace ℝ (Fin k)) :
    0 ≤ distToAssignedCentroid centroids a x_w0 :=
  norm_nonneg _

/-- Average distance $l_2(w) = \frac{1}{N_C - 1} \sum_{i \neq a} \|x_{w,0} - \mathcal{C}_i\|$
to all other cluster centroids. -/
noncomputable def avgDistToOtherCentroids {N_C k : ℕ}
    (centroids : Fin N_C → EuclideanSpace ℝ (Fin k)) (a : Fin N_C)
    (x_w0 : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ((N_C : ℝ) - 1)⁻¹ * ∑ i ∈ Finset.univ.erase a, ‖x_w0 - centroids i‖
lemma avgDistToOtherCentroids_def {N_C k : ℕ}
    (centroids : Fin N_C → EuclideanSpace ℝ (Fin k)) (a : Fin N_C)
    (x_w0 : EuclideanSpace ℝ (Fin k)) :
    avgDistToOtherCentroids centroids a x_w0 =
      ((N_C : ℝ) - 1)⁻¹ * ∑ i ∈ Finset.univ.erase a, ‖x_w0 - centroids i‖ := rfl
@[simp, grind =]
lemma avgDistToOtherCentroids_apply {N_C k : ℕ}
    (centroids : Fin N_C → EuclideanSpace ℝ (Fin k)) (a : Fin N_C)
    (x_w0 : EuclideanSpace ℝ (Fin k)) :
    avgDistToOtherCentroids centroids a x_w0 =
      ((N_C : ℝ) - 1)⁻¹ * ∑ i ∈ Finset.univ.erase a, ‖x_w0 - centroids i‖ := rfl

lemma avgDistToOtherCentroids_nonneg {N_C k : ℕ}
    (centroids : Fin N_C → EuclideanSpace ℝ (Fin k)) (a : Fin N_C)
    (x_w0 : EuclideanSpace ℝ (Fin k)) :
    0 ≤ avgDistToOtherCentroids centroids a x_w0 := by
  rw [avgDistToOtherCentroids_apply]
  have hden : 0 ≤ (N_C : ℝ) - 1 := by
    by_cases h0 : N_C = 0
    · subst h0; exact Fin.elim0 a
    · have h1 : (1 : ℝ) ≤ (N_C : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
      linarith
  exact mul_nonneg (inv_nonneg.mpr hden) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Positivity of `avgDistToOtherCentroids` when `2 ≤ N_C` and `x_w0 ≠ centroids i` for some
`i ≠ a`. -/
theorem avgDistToOtherCentroids_pos_of_exists_ne {N_C k : ℕ} (hNC : 2 ≤ N_C)
    (centroids : Fin N_C → EuclideanSpace ℝ (Fin k)) (a : Fin N_C)
    (x_w0 : EuclideanSpace ℝ (Fin k)) (hne : ∃ i, i ≠ a ∧ x_w0 ≠ centroids i) :
    0 < avgDistToOtherCentroids centroids a x_w0 := by
  obtain ⟨i, hia, hxne⟩ := hne
  have hden : 0 < (N_C : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N_C := by exact_mod_cast hNC
    linarith
  have hsum : 0 < ∑ j ∈ Finset.univ.erase a, ‖x_w0 - centroids j‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hxne))
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x_w0 - centroids j))
        (Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩))
  rw [avgDistToOtherCentroids_apply]
  exact mul_pos (inv_pos.mpr hden) hsum

/-- When `2 ≤ N_C` and some centroid differs from `centroids a`, `l₁ + l₂ > 0` everywhere. -/
theorem distToAssignedCentroid_add_avgDistToOtherCentroids_pos {N_C k : ℕ} (hNC : 2 ≤ N_C)
    (centroids : Fin N_C → EuclideanSpace ℝ (Fin k)) (a : Fin N_C)
    (hdiff : ∃ i, centroids i ≠ centroids a) (x_w0 : EuclideanSpace ℝ (Fin k)) :
    0 < distToAssignedCentroid centroids a x_w0 + avgDistToOtherCentroids centroids a x_w0 := by
  by_cases hxa : x_w0 = centroids a
  · obtain ⟨i, hi⟩ := hdiff
    have hpos := avgDistToOtherCentroids_pos_of_exists_ne hNC centroids a x_w0
      ⟨i, fun h ↦ hi (h ▸ rfl), hxa ▸ hi.symm⟩
    linarith [distToAssignedCentroid_nonneg centroids a x_w0]
  · have hpos : 0 < distToAssignedCentroid centroids a x_w0 :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
    linarith [avgDistToOtherCentroids_nonneg centroids a x_w0]

/-- Linear relevancy $R_p = 1 - \frac{l_1}{l_1 + l_2}$. -/
noncomputable def linearRelevancy (l₁ l₂ : ℝ) : ℝ :=
  1 - l₁ / (l₁ + l₂)
lemma linearRelevancy_def (l₁ l₂ : ℝ) : linearRelevancy l₁ l₂ = 1 - l₁ / (l₁ + l₂) := rfl
@[simp, grind =]
lemma linearRelevancy_apply (l₁ l₂ : ℝ) : linearRelevancy l₁ l₂ = 1 - l₁ / (l₁ + l₂) := rfl

/-- Equivalent ratio representation `linearRelevancy l₁ l₂ = l₂ / (l₁ + l₂)` when `l₁ + l₂ ≠ 0`.
-/
theorem linearRelevancy_eq_div {l₁ l₂ : ℝ} (hsum : l₁ + l₂ ≠ 0) :
    linearRelevancy l₁ l₂ = l₂ / (l₁ + l₂) := by
  rw [linearRelevancy_apply]; field_simp [hsum]; ring

/-- Nonnegativity of `linearRelevancy` for `0 ≤ l₁` and `0 ≤ l₂`. -/
theorem linearRelevancy_nonneg {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) :
    0 ≤ linearRelevancy l₁ l₂ := by
  rw [linearRelevancy_apply, sub_nonneg]
  by_cases hsum : l₁ + l₂ = 0
  · simp [hsum]
  · have hpos : 0 < l₁ + l₂ := lt_of_le_of_ne (add_nonneg h₁ h₂) (Ne.symm hsum)
    rw [div_le_one hpos]; linarith

/-- Upper bound `linearRelevancy l₁ l₂ ≤ 1` for `0 ≤ l₁` and `0 ≤ l₂`. -/
theorem linearRelevancy_le_one {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) :
    linearRelevancy l₁ l₂ ≤ 1 := by
  rw [linearRelevancy_apply, sub_le_self_iff]
  exact div_nonneg h₁ (add_nonneg h₁ h₂)

/-- Range of `linearRelevancy`: `linearRelevancy l₁ l₂ ∈ [0, 1]` for `0 ≤ l₁` and `0 ≤ l₂`. -/
theorem linearRelevancy_mem_Icc {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) :
    0 ≤ linearRelevancy l₁ l₂ ∧ linearRelevancy l₁ l₂ ≤ 1 :=
  ⟨linearRelevancy_nonneg h₁ h₂, linearRelevancy_le_one h₁ h₂⟩

lemma linearRelevancy_zero_left (l₂ : ℝ) : linearRelevancy 0 l₂ = 1 := by
  simp [linearRelevancy_apply]

lemma linearRelevancy_zero_right {l₁ : ℝ} (h₁ : 0 < l₁) : linearRelevancy l₁ 0 = 0 := by
  rw [linearRelevancy_eq_div (ne_of_gt (by linarith)), zero_div]

lemma linearRelevancy_self {l : ℝ} (hl : 0 < l) : linearRelevancy l l = 1 / 2 := by
  rw [linearRelevancy_eq_div (ne_of_gt (by linarith))]
  have hlne : l ≠ 0 := ne_of_gt hl
  field_simp [hlne]; norm_num

/-- `linearRelevancy l₁ l₂ ≤ 1 / 2 ↔ l₂ ≤ l₁` when `0 < l₁ + l₂`. -/
theorem linearRelevancy_le_half_iff {l₁ l₂ : ℝ} (hsum : 0 < l₁ + l₂) :
    linearRelevancy l₁ l₂ ≤ 1 / 2 ↔ l₂ ≤ l₁ := by
  rw [linearRelevancy_eq_div (ne_of_gt hsum), div_le_iff₀ hsum]
  constructor <;> intro h <;> linarith

/-- `1 / 2 ≤ linearRelevancy l₁ l₂ ↔ l₁ ≤ l₂` when `0 < l₁ + l₂`. -/
theorem half_le_linearRelevancy_iff {l₁ l₂ : ℝ} (hsum : 0 < l₁ + l₂) :
    1 / 2 ≤ linearRelevancy l₁ l₂ ↔ l₁ ≤ l₂ := by
  rw [linearRelevancy_eq_div (ne_of_gt hsum), le_div_iff₀ hsum]
  constructor <;> intro h <;> linarith

/-- `1 / 2 < linearRelevancy l₁ l₂ ↔ l₁ < l₂` when `0 < l₁ + l₂`. -/
theorem half_lt_linearRelevancy_iff {l₁ l₂ : ℝ} (hsum : 0 < l₁ + l₂) :
    1 / 2 < linearRelevancy l₁ l₂ ↔ l₁ < l₂ := by
  rw [linearRelevancy_eq_div (ne_of_gt hsum), lt_div_iff₀ hsum]
  constructor <;> intro h <;> linarith

/-- `linearRelevancy` is antitone in `l₁` when `0 ≤ l₂` and `0 < l₁ + l₂`. -/
theorem linearRelevancy_antitone_left {l₁ l₁' l₂ : ℝ} (h₁ : l₁ ≤ l₁')
    (h₂ : 0 ≤ l₂) (hsum : 0 < l₁ + l₂) :
    linearRelevancy l₁' l₂ ≤ linearRelevancy l₁ l₂ := by
  have hsum' : 0 < l₁' + l₂ := by linarith
  rw [linearRelevancy_eq_div (ne_of_gt hsum'), linearRelevancy_eq_div (ne_of_gt hsum)]
  exact div_le_div_of_nonneg_left h₂ hsum (by linarith)

/-- `linearRelevancy` is strictly antitone in `l₁` when `0 ≤ l₁` and `0 < l₂`. -/
theorem linearRelevancy_strictAnti_left {l₁ l₁' l₂ : ℝ} (h₁ : 0 ≤ l₁) (hlt : l₁ < l₁')
    (h₂ : 0 < l₂) :
    linearRelevancy l₁' l₂ < linearRelevancy l₁ l₂ := by
  have hsum : 0 < l₁ + l₂ := add_pos_of_nonneg_of_pos h₁ h₂
  have hsum' : 0 < l₁' + l₂ := by linarith
  rw [linearRelevancy_eq_div (ne_of_gt hsum'), linearRelevancy_eq_div (ne_of_gt hsum)]
  exact div_lt_div_of_pos_left h₂ hsum (by linarith)

/-- `linearRelevancy` is monotone in `l₂` when `0 ≤ l₁` and `0 < l₁ + l₂`. -/
theorem linearRelevancy_monotone_right {l₁ l₂ l₂' : ℝ} (h₁ : 0 ≤ l₁) (h₂ : l₂ ≤ l₂')
    (hsum : 0 < l₁ + l₂) :
    linearRelevancy l₁ l₂ ≤ linearRelevancy l₁ l₂' := by
  rw [linearRelevancy_apply, linearRelevancy_apply, sub_le_sub_iff_left]
  exact div_le_div_of_nonneg_left h₁ hsum (by linarith)

/-- `linearRelevancy` is strictly monotone in `l₂` when `0 < l₁` and `0 ≤ l₂`. -/
theorem linearRelevancy_strictMono_right {l₁ l₂ l₂' : ℝ} (h₁ : 0 < l₁) (h₂ : 0 ≤ l₂)
    (hlt : l₂ < l₂') :
    linearRelevancy l₁ l₂ < linearRelevancy l₁ l₂' := by
  have hsum : 0 < l₁ + l₂ := by linarith
  rw [linearRelevancy_apply, linearRelevancy_apply, sub_lt_sub_iff_left]
  exact div_lt_div_of_pos_left h₁ hsum (by linarith)

end CentroidsAndLinearRelevancy

section LogisticAndRelevancyCoeff

/-- Shifted logistic function $\mathcal{L}(x) = \frac{1}{1 + e^{\lambda (0.5 - x)}}$. -/
noncomputable def logisticFn (lam x : ℝ) : ℝ :=
  1 / (1 + Real.exp (lam * (0.5 - x)))
lemma logisticFn_def (lam x : ℝ) :
    logisticFn lam x = 1 / (1 + Real.exp (lam * (0.5 - x))) := rfl
@[simp, grind =]
lemma logisticFn_apply (lam x : ℝ) :
    logisticFn lam x = 1 / (1 + Real.exp (lam * (0.5 - x))) := rfl

/-- Bridge to Mathlib's `Real.sigmoid`: `logisticFn lam x = Real.sigmoid (lam * (x - 1 / 2))`. -/
theorem logisticFn_eq_sigmoid (lam x : ℝ) :
    logisticFn lam x = Real.sigmoid (lam * (x - 1 / 2)) := by
  rw [logisticFn_apply, Real.sigmoid_def, one_div]; congr 2; ring_nf

lemma logisticFn_pos (lam x : ℝ) : 0 < logisticFn lam x := by
  rw [logisticFn_eq_sigmoid]; exact Real.sigmoid_pos _

lemma logisticFn_lt_one (lam x : ℝ) : logisticFn lam x < 1 := by
  rw [logisticFn_eq_sigmoid]; exact Real.sigmoid_lt_one _

lemma logisticFn_half (lam : ℝ) : logisticFn lam (1 / 2) = 1 / 2 := by
  rw [logisticFn_eq_sigmoid]; norm_num

/-- Reflection symmetry `logisticFn lam (1 - x) = 1 - logisticFn lam x`. -/
theorem logisticFn_one_sub (lam x : ℝ) :
    logisticFn lam (1 - x) = 1 - logisticFn lam x := by
  rw [logisticFn_eq_sigmoid, logisticFn_eq_sigmoid]
  have harg : lam * (1 - x - 1 / 2) = -(lam * (x - 1 / 2)) := by ring
  rw [harg, Real.sigmoid_neg]

/-- Strict monotonicity of `logisticFn lam` for `0 < lam`. -/
theorem logisticFn_strictMono {lam : ℝ} (hlam : 0 < lam) : StrictMono (logisticFn lam) := by
  intro x y hxy
  rw [logisticFn_eq_sigmoid, logisticFn_eq_sigmoid]
  exact Real.sigmoid_strictMono (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy (1 / 2)) hlam)

lemma logisticFn_zero_lt_one {lam : ℝ} (hlam : 0 < lam) :
    logisticFn lam 0 < logisticFn lam 1 :=
  logisticFn_strictMono hlam zero_lt_one

/-- Linearly rescaled logistic function mapping `[0, 1]` onto `[0, 1]`. -/
noncomputable def rescaledLogistic (lam x : ℝ) : ℝ :=
  (logisticFn lam x - logisticFn lam 0) / (logisticFn lam 1 - logisticFn lam 0)
lemma rescaledLogistic_def (lam x : ℝ) :
    rescaledLogistic lam x =
      (logisticFn lam x - logisticFn lam 0) / (logisticFn lam 1 - logisticFn lam 0) := rfl
@[simp, grind =]
lemma rescaledLogistic_apply (lam x : ℝ) :
    rescaledLogistic lam x =
      (logisticFn lam x - logisticFn lam 0) / (logisticFn lam 1 - logisticFn lam 0) := rfl

lemma rescaledLogistic_zero (lam : ℝ) : rescaledLogistic lam 0 = 0 := by
  simp [rescaledLogistic_apply]

lemma rescaledLogistic_one {lam : ℝ} (hlam : 0 < lam) : rescaledLogistic lam 1 = 1 := by
  rw [rescaledLogistic_apply]
  exact div_self (ne_of_gt (sub_pos.mpr (logisticFn_zero_lt_one hlam)))

private lemma logisticFn_one_eq_one_sub (lam : ℝ) :
    logisticFn lam 1 = 1 - logisticFn lam 0 := by
  simpa only [sub_zero] using logisticFn_one_sub lam 0

/-- Midpoint value at `1 / 2` for `0 < lam`: `rescaledLogistic lam (1 / 2) = 1 / 2`. -/
theorem rescaledLogistic_half {lam : ℝ} (hlam : 0 < lam) :
    rescaledLogistic lam (1 / 2) = 1 / 2 := by
  have hden : (1 - logisticFn lam 0) - logisticFn lam 0 ≠ 0 := by
    rw [← logisticFn_one_eq_one_sub]; exact ne_of_gt (sub_pos.mpr (logisticFn_zero_lt_one hlam))
  rw [rescaledLogistic_apply, logisticFn_half, logisticFn_one_eq_one_sub]
  field_simp [hden]; ring

/-- Reflection symmetry for `0 < lam`: `rescaledLogistic lam (1 - x) = 1 - rescaledLogistic lam x`.
-/
theorem rescaledLogistic_one_sub {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    rescaledLogistic lam (1 - x) = 1 - rescaledLogistic lam x := by
  have hden : (1 - logisticFn lam 0) - logisticFn lam 0 ≠ 0 := by
    rw [← logisticFn_one_eq_one_sub]; exact ne_of_gt (sub_pos.mpr (logisticFn_zero_lt_one hlam))
  rw [rescaledLogistic_apply, rescaledLogistic_apply, logisticFn_one_sub, logisticFn_one_eq_one_sub]
  field_simp [hden]; ring

/-- Strict monotonicity of `rescaledLogistic lam` for `0 < lam`. -/
theorem rescaledLogistic_strictMono {lam : ℝ} (hlam : 0 < lam) :
    StrictMono (rescaledLogistic lam) := by
  intro x y hxy
  rw [rescaledLogistic_apply, rescaledLogistic_apply]
  exact div_lt_div_of_pos_right (sub_lt_sub_right (logisticFn_strictMono hlam hxy) _)
    (sub_pos.mpr (logisticFn_zero_lt_one hlam))

/-- Range preservation on `[0, 1]`: for `0 < lam` and `0 ≤ x ≤ 1`,
`rescaledLogistic lam x ∈ [0, 1]`. -/
theorem rescaledLogistic_mem_Icc {lam x : ℝ} (hlam : 0 < lam) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ rescaledLogistic lam x ∧ rescaledLogistic lam x ≤ 1 := by
  have hmono := (rescaledLogistic_strictMono hlam).monotone
  exact ⟨(rescaledLogistic_zero lam) ▸ hmono hx0, (rescaledLogistic_one hlam) ▸ hmono hx1⟩

private lemma tendsto_logisticFn_atTop_one {x : ℝ} (hx : 1 / 2 < x) :
    Filter.Tendsto (fun lam ↦ logisticFn lam x) Filter.atTop (nhds 1) := by
  simp only [logisticFn_eq_sigmoid]
  exact Real.tendsto_sigmoid_atTop.comp
    (Filter.Tendsto.atTop_mul_const (sub_pos.mpr hx) Filter.tendsto_id)

private lemma tendsto_logisticFn_atTop_zero {x : ℝ} (hx : x < 1 / 2) :
    Filter.Tendsto (fun lam ↦ logisticFn lam x) Filter.atTop (nhds 0) := by
  simp only [logisticFn_eq_sigmoid]
  exact Real.tendsto_sigmoid_atBot.comp
    (Filter.Tendsto.atTop_mul_const_of_neg (sub_neg.mpr hx) Filter.tendsto_id)

private lemma tendsto_logistic_denom :
    Filter.Tendsto (fun lam ↦ logisticFn lam 1 - logisticFn lam 0) Filter.atTop (nhds 1) := by
  simpa using (tendsto_logisticFn_atTop_one (x := 1) (by norm_num)).sub
    (tendsto_logisticFn_atTop_zero (x := 0) (by norm_num))

/-- High-`λ` step-function limit above `1 / 2`: `rescaledLogistic lam x → 1` as `lam → +∞`. -/
theorem tendsto_rescaledLogistic_atTop_one {x : ℝ} (hx : 1 / 2 < x) :
    Filter.Tendsto (fun lam ↦ rescaledLogistic lam x) Filter.atTop (nhds 1) := by
  have hnum := (tendsto_logisticFn_atTop_one hx).sub
    (tendsto_logisticFn_atTop_zero (x := 0) (by norm_num))
  have hdiv : Filter.Tendsto (fun lam ↦ rescaledLogistic lam x) Filter.atTop
      (nhds ((1 - 0) / 1)) := hnum.div tendsto_logistic_denom one_ne_zero
  simpa using hdiv

/-- High-`λ` step-function limit below `1 / 2`: `rescaledLogistic lam x → 0` as `lam → +∞`. -/
theorem tendsto_rescaledLogistic_atTop_zero {x : ℝ} (hx : x < 1 / 2) :
    Filter.Tendsto (fun lam ↦ rescaledLogistic lam x) Filter.atTop (nhds 0) := by
  have hnum := (tendsto_logisticFn_atTop_zero hx).sub
    (tendsto_logisticFn_atTop_zero (x := 0) (by norm_num))
  have hdiv : Filter.Tendsto (fun lam ↦ rescaledLogistic lam x) Filter.atTop
      (nhds ((0 - 0) / 1)) := hnum.div tendsto_logistic_denom one_ne_zero
  simpa using hdiv

/-- Cluster-indexed relevancy coefficient `R(w)` given centroids, steepness `lam`, initial query
point `x_w0`, and assigned cluster `a`. -/
noncomputable def relevancyOfCluster {N_C k : ℕ}
    (centroids : Fin N_C → EuclideanSpace ℝ (Fin k)) (lam : ℝ)
    (x_w0 : EuclideanSpace ℝ (Fin k)) (a : Fin N_C) : ℝ :=
  rescaledLogistic lam (linearRelevancy (distToAssignedCentroid centroids a x_w0)
    (avgDistToOtherCentroids centroids a x_w0))
lemma relevancyOfCluster_def {N_C k : ℕ} (centroids : Fin N_C → EuclideanSpace ℝ (Fin k))
    (lam : ℝ) (x_w0 : EuclideanSpace ℝ (Fin k)) (a : Fin N_C) :
    relevancyOfCluster centroids lam x_w0 a = rescaledLogistic lam (linearRelevancy
      (distToAssignedCentroid centroids a x_w0) (avgDistToOtherCentroids centroids a x_w0)) := rfl
@[simp, grind =]
lemma relevancyOfCluster_apply {N_C k : ℕ} (centroids : Fin N_C → EuclideanSpace ℝ (Fin k))
    (lam : ℝ) (x_w0 : EuclideanSpace ℝ (Fin k)) (a : Fin N_C) :
    relevancyOfCluster centroids lam x_w0 a = rescaledLogistic lam (linearRelevancy
      (distToAssignedCentroid centroids a x_w0) (avgDistToOtherCentroids centroids a x_w0)) := rfl

/-- Nonlinear relevancy coefficient $R(w)$ for final state `x_wT` and initial state `x_w0`:
equals `0` for outliers and `rescaledLogistic lam (linearRelevancy l₁ l₂)` when classified. -/
noncomputable def relevancyCoeff {V : Type*} [Fintype V] {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (H lam : ℝ)
    (x_wT x_w0 : EuclideanSpace ℝ (Fin k)) : ℝ := by
  classical
  exact if hcls : ∃ a, IsClassifiedInto cls X_T H x_wT a then
    relevancyOfCluster
      (fun i ↦ clusterCentroid (ProbabilityTheory.voronoiCluster Finset.univ cls i) X_T)
      lam x_w0 hcls.choose
  else 0

/-- An outlier has relevancy coefficient `0`. -/
theorem relevancyCoeff_of_isOutlier {V : Type*} [Fintype V] {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (H lam : ℝ)
    {x_wT : EuclideanSpace ℝ (Fin k)} (x_w0 : EuclideanSpace ℝ (Fin k))
    (hout : IsOutlier X_T H x_wT) :
    relevancyCoeff cls X_T H lam x_wT x_w0 = 0 := by
  classical
  have hnot : ¬ ∃ a, IsClassifiedInto cls X_T H x_wT a := by
    rintro ⟨a, ha⟩; exact not_isOutlier_of_isClassifiedInto ha hout
  unfold relevancyCoeff
  split_ifs
  rfl

/-- If `x_wT` is uniquely classified into cluster `a`, `relevancyCoeff` evaluates to the
rescaled logistic relevancy of `x_w0` relative to `a` and the cluster centroids. -/
theorem relevancyCoeff_eq_of_isClassifiedInto {V : Type*} [Fintype V] {N_C k : ℕ}
    (cls : V → Fin N_C) (X_T : V → EuclideanSpace ℝ (Fin k)) (H lam : ℝ)
    {x_wT : EuclideanSpace ℝ (Fin k)} (x_w0 : EuclideanSpace ℝ (Fin k)) {a : Fin N_C}
    (ha : IsClassifiedInto cls X_T H x_wT a)
    (huniq : ∀ b, IsClassifiedInto cls X_T H x_wT b → b = a) :
    relevancyCoeff cls X_T H lam x_wT x_w0 =
      relevancyOfCluster
        (fun i ↦ clusterCentroid (ProbabilityTheory.voronoiCluster Finset.univ cls i) X_T)
        lam x_w0 a := by
  classical
  unfold relevancyCoeff
  split_ifs with hex
  · rw [huniq hex.choose hex.choose_spec]
  · exact absurd ⟨a, ha⟩ hex

/-- For `0 < lam`, `relevancyCoeff` always lies in `[0, 1]`. -/
theorem relevancyCoeff_mem_Icc {V : Type*} [Fintype V] {N_C k : ℕ} (cls : V → Fin N_C)
    (X_T : V → EuclideanSpace ℝ (Fin k)) (H : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (x_wT x_w0 : EuclideanSpace ℝ (Fin k)) :
    0 ≤ relevancyCoeff cls X_T H lam x_wT x_w0 ∧
      relevancyCoeff cls X_T H lam x_wT x_w0 ≤ 1 := by
  classical
  unfold relevancyCoeff
  split_ifs
  · refine rescaledLogistic_mem_Icc hlam ?_ ?_
    · exact linearRelevancy_nonneg (distToAssignedCentroid_nonneg _ _ _)
        (avgDistToOtherCentroids_nonneg _ _ _)
    · exact linearRelevancy_le_one (distToAssignedCentroid_nonneg _ _ _)
        (avgDistToOtherCentroids_nonneg _ _ _)
  · exact ⟨le_rfl, zero_le_one⟩

end LogisticAndRelevancyCoeff

section FourClusterWitness

private lemma abs_coord_le_norm {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |x i| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq_eq_abs (x i), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simpa using Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

private lemma coord_sub_le_norm {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |x i - y i| ≤ ‖x - y‖ := by
  simpa only [PiLp.sub_apply] using abs_coord_le_norm (x - y) i

private lemma norm_sub_same_snd (x x' y : ℝ) :
    ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2)) - !₂[x', y]‖ = |x - x'| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs]

private lemma norm_sub_same_fst (x y y' : ℝ) :
    ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2)) - !₂[x, y']‖ = |y - y'| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs]

/-- Concrete 8-point dataset in `EuclideanSpace ℝ (Fin 2)` partitioned into 4 well-separated
2-point clusters for `h = 0.01`, `H₁ = 1`, `H₂ = 8`, `H = 10 * h`, `λ = 12`. -/
def witnessPositions : Fin 8 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0.402, 0.5]
  | 1 => !₂[0.408, 0.5]
  | 2 => !₂[0.593, 0.5]
  | 3 => !₂[0.597, 0.5]
  | 4 => !₂[0.5, 0.403]
  | 5 => !₂[0.5, 0.407]
  | 6 => !₂[0.5, 0.593]
  | 7 => !₂[0.5, 0.597]

/-- Cluster labels `Fin 8 → Fin 4` assigning pairs `{2i, 2i + 1}` to cluster `i`. -/
def witnessLabel : Fin 8 → Fin 4
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 3
  | 7 => 3

/-- Four clusters `C_i` induced by `witnessLabel`. -/
def witnessClusters (i : Fin 4) : Finset (Fin 8) :=
  ProbabilityTheory.voronoiCluster Finset.univ witnessLabel i

/-- `witnessClusters` forms an `IsClusterPartition` of `Finset.univ : Finset (Fin 8)` with each
cluster of cardinality `2`. -/
theorem witness_isClusterPartition :
    ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ witnessClusters ∧
      ∀ i, (witnessClusters i).card = 2 := by
  refine ⟨ProbabilityTheory.isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _,
    fun i ↦ ?_⟩
  fin_cases i <;>
    · simp only [witnessClusters, ProbabilityTheory.voronoiCluster_apply]; decide

private lemma witness_gridCells (i : Fin 4) (v : Fin 8) (hv : v ∈ witnessClusters i) :
    gridCell 0.01 (witnessPositions v) =
      (![![40, 50], ![59, 50], ![50, 40], ![50, 59]] : Fin 4 → Fin 2 → ℤ) i := by
  simp only [witnessClusters, ProbabilityTheory.mem_voronoiCluster_iff, Finset.mem_univ,
    true_and] at hv
  fin_cases i <;> fin_cases v <;> simp [witnessLabel] at hv
  all_goals
    ext j
    fin_cases j <;> simp [witnessPositions, gridCell_apply] <;> norm_num

/-- Under `h = 0.01`, `S_min = 2`, `H₁ = 1`, `H₂ = 8`, the four-cluster witness reaches the
histogram stopping criterion (`N_C = 4`). -/
theorem witness_isStoppingReached :
    IsStoppingReached 0.01 2 1 8 witnessPositions 4 := by
  let c : Fin 4 → Fin 2 → ℤ := ![![40, 50], ![59, 50], ![50, 40], ![50, 59]]
  refine (isStoppingReached_of_singleCell_separated 0.01 (by decide) 1 8 witnessPositions
    witness_isClusterPartition.1 (fun i ↦ by rw [witness_isClusterPartition.2 i]) c
    witness_gridCells ?_).2
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd rfl hij
    | (simp only [c, chebyshevDistZ_apply]; decide)

private lemma witness_centroid_eq_pair (i : Fin 4) (u v : Fin 8) (hne : u ≠ v)
    (h : ∀ x : Fin 8, witnessLabel x = i ↔ x = u ∨ x = v)
    {a b : ℝ} (ha : (2 : ℝ)⁻¹ * (witnessPositions u 0 + witnessPositions v 0) = a)
    (hb : (2 : ℝ)⁻¹ * (witnessPositions u 1 + witnessPositions v 1) = b) :
    clusterCentroid (witnessClusters i) witnessPositions = !₂[a, b] := by
  have hset : witnessClusters i = {u, v} := by
    ext x
    simp only [witnessClusters, ProbabilityTheory.mem_voronoiCluster_iff, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    exact h x
  have hcard : (witnessClusters i).Nonempty := by rw [hset]; exact ⟨u, by simp⟩
  rw [clusterCentroid_eq_smul_sum hcard, hset, Finset.card_pair hne, Finset.sum_pair hne]
  ext j; fin_cases j
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; exact ha
  · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; exact hb

/-- Explicit centroids of the four clusters in `witnessPositions`. -/
theorem witness_centroids (i : Fin 4) :
    clusterCentroid (witnessClusters i) witnessPositions =
      (![!₂[0.405, 0.5], !₂[0.595, 0.5], !₂[0.5, 0.405], !₂[0.5, 0.595]] :
        Fin 4 → EuclideanSpace ℝ (Fin 2)) i := by
  have h0 : clusterCentroid (witnessClusters 0) witnessPositions = !₂[0.405, 0.5] :=
    witness_centroid_eq_pair 0 0 1 (by decide) (by decide)
      (by simp [witnessPositions]; norm_num) (by simp [witnessPositions]; norm_num)
  have h1 : clusterCentroid (witnessClusters 1) witnessPositions = !₂[0.595, 0.5] :=
    witness_centroid_eq_pair 1 2 3 (by decide) (by decide)
      (by simp [witnessPositions]; norm_num) (by simp [witnessPositions]; norm_num)
  have h2 : clusterCentroid (witnessClusters 2) witnessPositions = !₂[0.5, 0.405] :=
    witness_centroid_eq_pair 2 4 5 (by decide) (by decide)
      (by simp [witnessPositions]; norm_num) (by simp [witnessPositions]; norm_num)
  have h3 : clusterCentroid (witnessClusters 3) witnessPositions = !₂[0.5, 0.595] :=
    witness_centroid_eq_pair 3 6 7 (by decide) (by decide)
      (by simp [witnessPositions]; norm_num) (by simp [witnessPositions]; norm_num)
  fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

private lemma witness_near_dist_ge (u : Fin 8) :
    (0.002 : ℝ) ≤ ‖(!₂[0.406, 0.5] : EuclideanSpace ℝ (Fin 2)) - witnessPositions u‖ := by
  fin_cases u <;>
    first
    | (simp only [witnessPositions, norm_sub_same_snd]; norm_num; done)
    | (refine le_trans ?_ (coord_sub_le_norm !₂[0.406, 0.5] (witnessPositions _) 0)
       simp only [witnessPositions, Matrix.cons_val_zero]; norm_num)

private lemma witness_near_classified_unique :
    IsClassifiedInto witnessLabel witnessPositions (10 * 0.01) !₂[0.406, 0.5] 0 ∧
      ∀ b, IsClassifiedInto witnessLabel witnessPositions (10 * 0.01) !₂[0.406, 0.5] b →
        b = 0 := by
  have h1 : ‖(!₂[0.406, 0.5] : EuclideanSpace ℝ (Fin 2)) - witnessPositions 1‖ = 0.002 := by
    simp only [witnessPositions, norm_sub_same_snd]; norm_num
  refine ⟨⟨1, rfl, by rw [h1]; norm_num, fun u ↦ h1 ▸ witness_near_dist_ge u⟩, fun b hb ↦ ?_⟩
  obtain ⟨v, rfl, -, hv⟩ := hb
  have hvle : ‖(!₂[0.406, 0.5] : EuclideanSpace ℝ (Fin 2)) - witnessPositions v‖ ≤ 0.002 :=
    h1 ▸ hv 1
  fin_cases v <;>
    first
    | rfl
    | (simp only [witnessPositions, norm_sub_same_snd] at hvle; norm_num at hvle; done)
    | (have hlt := (coord_sub_le_norm !₂[0.406, 0.5] (witnessPositions _) 0).trans hvle
       simp only [witnessPositions, Matrix.cons_val_zero] at hlt; norm_num at hlt)

private lemma witness_cent0 :
    clusterCentroid (witnessClusters 0) witnessPositions = !₂[0.405, 0.5] := by
  simpa using witness_centroids 0

private lemma witness_sum_erase0 (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase 0,
      f (clusterCentroid (witnessClusters i) witnessPositions) =
      f !₂[0.595, 0.5] + f !₂[0.5, 0.405] + f !₂[0.5, 0.595] := by
  have herase : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  rw [herase, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [witness_centroids, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
  ring

private lemma pow_27_lt_exp (n : ℕ) : (2.7 : ℝ) ^ n ≤ Real.exp n := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h1 n

/-- High-relevancy witness near centroid `0` (`x = !₂[0.406, 0.5]`, `H = 10 * 0.01`, `λ = 12`):
classified uniquely into cluster `0` with `0.99 < relevancyCoeff < 1`. -/
theorem witness_high_relevancy_near_centroid :
    IsClassifiedInto witnessLabel witnessPositions (10 * 0.01) !₂[0.406, 0.5] 0 ∧
      0.99 < relevancyCoeff witnessLabel witnessPositions (10 * 0.01) 12
        !₂[0.406, 0.5] !₂[0.406, 0.5] ∧
      relevancyCoeff witnessLabel witnessPositions (10 * 0.01) 12
        !₂[0.406, 0.5] !₂[0.406, 0.5] < 1 := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0.406, 0.5]
  let cents : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ clusterCentroid (witnessClusters i) witnessPositions
  have hcls := witness_near_classified_unique
  have heq : relevancyCoeff witnessLabel witnessPositions (10 * 0.01) 12 x x =
      relevancyOfCluster cents 12 x 0 :=
    relevancyCoeff_eq_of_isClassifiedInto witnessLabel witnessPositions (10 * 0.01) 12 x
      hcls.1 hcls.2
  have hl₁ : distToAssignedCentroid cents 0 x = 0.001 := by
    rw [distToAssignedCentroid_apply, show cents 0 = !₂[0.405, 0.5] from witness_cent0]
    simp only [x, norm_sub_same_snd]; norm_num
  have hl₂_ge : (0.12 : ℝ) < avgDistToOtherCentroids cents 0 x := by
    rw [avgDistToOtherCentroids_apply, witness_sum_erase0 (fun c ↦ ‖x - c‖)]
    have hd1 : ‖x - !₂[0.595, 0.5]‖ = 0.189 := by
      simp only [x, norm_sub_same_snd]; norm_num
    have hd2 : 0.095 ≤ ‖x - !₂[0.5, 0.405]‖ := by
      refine le_trans ?_ (coord_sub_le_norm x !₂[0.5, 0.405] 1)
      simp only [x, Matrix.cons_val_one]; norm_num
    have hd3 : 0.095 ≤ ‖x - !₂[0.5, 0.595]‖ := by
      refine le_trans ?_ (coord_sub_le_norm x !₂[0.5, 0.595] 1)
      simp only [x, Matrix.cons_val_one]; norm_num
    norm_num; linarith
  have hRp_gt : (0.99 : ℝ) < linearRelevancy (distToAssignedCentroid cents 0 x)
      (avgDistToOtherCentroids cents 0 x) := by
    rw [hl₁]
    have hmono := linearRelevancy_strictMono_right (l₁ := (0.001 : ℝ))
      (by norm_num) (by norm_num) hl₂_ge
    have hval : linearRelevancy 0.001 0.12 = 120 / 121 := by
      rw [linearRelevancy_apply]; norm_num
    linarith [show (0.99 : ℝ) < 120 / 121 by norm_num]
  have hRp_lt : linearRelevancy (distToAssignedCentroid cents 0 x)
      (avgDistToOtherCentroids cents 0 x) < 1 := by
    rw [linearRelevancy_apply, sub_lt_self_iff]
    exact div_pos (by linarith [hl₁]) (by linarith [hl₁])
  have hexp5 : (140 : ℝ) < Real.exp 5 := by
    have h5 := pow_27_lt_exp 5; norm_num at h5 ⊢; linarith
  have hexp6 : (380 : ℝ) < Real.exp 6 := by
    have h6 := pow_27_lt_exp 6; norm_num at h6 ⊢; linarith
  have hL_gt : (0.99 : ℝ) < rescaledLogistic 12 0.99 := by
    have hL0 : logisticFn 12 0 < 1 / 381 := by
      rw [logisticFn_apply, div_lt_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
    have hLx : 1 - 1 / 141 < logisticFn 12 0.99 := by
      rw [logisticFn_apply]
      have hexplt := Real.exp_lt_exp.mpr (show (12 : ℝ) * (0.5 - 0.99) < -5 by norm_num)
      have hexpneg : Real.exp (-5) < 1 / 140 := by
        rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      have he : Real.exp (12 * (0.5 - 0.99)) < 1 / 140 := hexplt.trans hexpneg
      rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.exp_pos (12 * (0.5 - 0.99))]
    have hL1 : 1 - 1 / 381 < logisticFn 12 1 := by
      have hsym : logisticFn 12 1 = 1 - logisticFn 12 0 := by
        simpa only [sub_zero] using logisticFn_one_sub 12 0
      linarith
    have hden_pos : 0 < logisticFn 12 1 - logisticFn 12 0 :=
      sub_pos.mpr (logisticFn_zero_lt_one (by norm_num))
    have hden_le : logisticFn 12 1 - logisticFn 12 0 < 1 := by
      linarith [logisticFn_lt_one 12 1, logisticFn_pos 12 0]
    rw [rescaledLogistic_apply, lt_div_iff₀ hden_pos]; nlinarith
  have hres_gt : (0.99 : ℝ) < rescaledLogistic 12
      (linearRelevancy (distToAssignedCentroid cents 0 x)
        (avgDistToOtherCentroids cents 0 x)) :=
    hL_gt.trans (rescaledLogistic_strictMono (by norm_num) hRp_gt)
  have hres_lt : rescaledLogistic 12
      (linearRelevancy (distToAssignedCentroid cents 0 x)
        (avgDistToOtherCentroids cents 0 x)) < 1 :=
    (rescaledLogistic_strictMono (by norm_num) hRp_lt).trans_eq (rescaledLogistic_one (by norm_num))
  refine ⟨hcls.1, ?_, ?_⟩
  · change (0.99 : ℝ) < relevancyCoeff witnessLabel witnessPositions (10 * 0.01) 12 x x
    rw [heq, relevancyOfCluster_apply]; exact hres_gt
  · change relevancyCoeff witnessLabel witnessPositions (10 * 0.01) 12 x x < 1
    rw [heq, relevancyOfCluster_apply]; exact hres_lt

private lemma witness_eq_dist_ge (u : Fin 8) :
    (0.092 : ℝ) ≤ ‖(!₂[0.5, 0.5] : EuclideanSpace ℝ (Fin 2)) - witnessPositions u‖ := by
  fin_cases u <;>
    first
    | (simp only [witnessPositions, norm_sub_same_snd]; norm_num; done)
    | (simp only [witnessPositions, norm_sub_same_fst]; norm_num)

private lemma witness_eq_classified_unique :
    IsClassifiedInto witnessLabel witnessPositions (10 * 0.01) !₂[0.5, 0.5] 0 ∧
      ∀ b, IsClassifiedInto witnessLabel witnessPositions (10 * 0.01) !₂[0.5, 0.5] b →
        b = 0 := by
  have h1 : ‖(!₂[0.5, 0.5] : EuclideanSpace ℝ (Fin 2)) - witnessPositions 1‖ = 0.092 := by
    simp only [witnessPositions, norm_sub_same_snd]; norm_num
  refine ⟨⟨1, rfl, by rw [h1]; norm_num, fun u ↦ h1 ▸ witness_eq_dist_ge u⟩, fun b hb ↦ ?_⟩
  obtain ⟨v, rfl, -, hv⟩ := hb
  have hvle : ‖(!₂[0.5, 0.5] : EuclideanSpace ℝ (Fin 2)) - witnessPositions v‖ ≤ 0.092 :=
    h1 ▸ hv 1
  fin_cases v <;>
    first
    | rfl
    | (simp only [witnessPositions, norm_sub_same_snd] at hvle; norm_num at hvle; done)
    | (simp only [witnessPositions, norm_sub_same_fst] at hvle; norm_num at hvle)

/-- Mid-relevancy witness at `x = !₂[0.5, 0.5]`, equidistant to all four cluster centroids while
uniquely nearest to cluster `0` within distance `0.092 < H = 0.1`: `relevancyCoeff = 1 / 2`. -/
theorem witness_mid_relevancy_equidistant :
    IsClassifiedInto witnessLabel witnessPositions (10 * 0.01) !₂[0.5, 0.5] 0 ∧
      relevancyCoeff witnessLabel witnessPositions (10 * 0.01) 12
        !₂[0.5, 0.5] !₂[0.5, 0.5] = 1 / 2 := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[0.5, 0.5]
  let cents : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ clusterCentroid (witnessClusters i) witnessPositions
  have hcls := witness_eq_classified_unique
  have heq : relevancyCoeff witnessLabel witnessPositions (10 * 0.01) 12 x x =
      relevancyOfCluster cents 12 x 0 :=
    relevancyCoeff_eq_of_isClassifiedInto witnessLabel witnessPositions (10 * 0.01) 12 x
      hcls.1 hcls.2
  have hl₁ : distToAssignedCentroid cents 0 x = 0.095 := by
    rw [distToAssignedCentroid_apply, show cents 0 = !₂[0.405, 0.5] from witness_cent0]
    simp only [x, norm_sub_same_snd]; norm_num
  have hd1 : ‖x - !₂[0.595, 0.5]‖ = 0.095 := by simp only [x, norm_sub_same_snd]; norm_num
  have hd2 : ‖x - !₂[0.5, 0.405]‖ = 0.095 := by simp only [x, norm_sub_same_fst]; norm_num
  have hd3 : ‖x - !₂[0.5, 0.595]‖ = 0.095 := by simp only [x, norm_sub_same_fst]; norm_num
  have hl₂ : avgDistToOtherCentroids cents 0 x = 0.095 := by
    rw [avgDistToOtherCentroids_apply, witness_sum_erase0 (fun c ↦ ‖x - c‖), hd1, hd2, hd3]
    norm_num
  refine ⟨hcls.1, ?_⟩
  change relevancyCoeff witnessLabel witnessPositions (10 * 0.01) 12 x x = 1 / 2
  rw [heq, relevancyOfCluster_apply, hl₁, hl₂, linearRelevancy_self (by norm_num)]
  exact rescaledLogistic_half (by norm_num)

/-- Outlier witness at `x = !₂[0.9, 0.9]`: every training point lies at distance at least
`0.3 > H = 0.1`, so `IsOutlier` holds and `relevancyCoeff = 0`. -/
theorem witness_outlier_zero :
    IsOutlier witnessPositions (10 * 0.01) !₂[0.9, 0.9] ∧
      relevancyCoeff witnessLabel witnessPositions (10 * 0.01) 12
        !₂[0.9, 0.9] !₂[0.9, 0.9] = 0 := by
  have hout : IsOutlier witnessPositions (10 * 0.01) !₂[0.9, 0.9] := by
    intro v
    refine le_trans ?_ (coord_sub_le_norm !₂[0.9, 0.9] (witnessPositions v) 0)
    fin_cases v <;>
      · simp only [witnessPositions, Matrix.cons_val_zero]; norm_num
  exact ⟨hout, relevancyCoeff_of_isOutlier witnessLabel witnessPositions (10 * 0.01) 12 _ hout⟩

end FourClusterWitness

end Papers.arxiv_2108_04327
