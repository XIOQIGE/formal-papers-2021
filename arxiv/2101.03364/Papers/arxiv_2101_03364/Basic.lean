module

/- Source paper attribution (adapted work):
Authors: Santanu Mandal and Ranjit Mehatari
Title: "On the Seidel spectrum of threshold graphs"
Source: arXiv:2101.03364 (v1), https://arxiv.org/abs/2101.03364
Copyright (c) 2021 Santanu Mandal and Ranjit Mehatari (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors is implied. -/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdCreation
public import PaperLib.Combinatorics.SpectralGraph.SeidelSwitching
public import PaperLib.LinearAlgebra.Determinant.TridiagonalPivot

/-!
# Seidel Spectrum and Creation-Sequence Matrices of Threshold Graphs

Foundational API for the Seidel spectrum of finite simple graphs, threshold-graph creation
characterizations, and the symmetric max-indexed form of the Seidel matrix of a threshold graph
from its binary creation sequence, following Section 1 of Santanu Mandal and Ranjit Mehatari,
*On the Seidel spectrum of threshold graphs* (`arXiv:2101.03364v1`).

## Main declarations

1. **Threshold-graph creation recalls**:
   - `thresholdGraph_tfae`, `thresholdGraph_creationSeq_unique`,
     `card_connected_thresholdGraphs`.
2. **Seidel spectrum, multiplicities, and cospectrality**:
   - `isHermitian_seidelMatrix`, `reindex_seidelMatrix_of_iso`, `seidelSpectrumMultiset`,
     `card_seidelSpectrumMultiset`, `seidelSpectrumMultiset_eq_eigenvalues`,
     `charpoly_seidelMatrix_real_eq_prod`, `mem_seidelSpectrumMultiset_iff`,
     `seidelDistinctEigenvalues`, `mem_seidelDistinctEigenvalues_iff`,
     `seidelEigenvalueMultiplicity`, `finrank_eigenspace_seidelMatrix_eq_multiplicity`,
     `AreSeidelCospectral`, `areSeidelCospectral_iff`,
     `areSeidelCospectral_iff_seidelSpectrumMultiset_eq`.
   - `charpoly_seidelMatrix_eq_of_iso`, `seidelSpectrumMultiset_eq_of_iso`,
     `seidelDistinctEigenvalues_eq_of_iso`, `seidelEigenvalueMultiplicity_eq_of_iso`,
     `areSeidelCospectral_of_iso`.
3. **Creation-sequence Seidel matrix (`S = symmetricMaxMatrix β`)**:
   - `seidelCreationBeta`, `seidelCreationBeta_eq_one_sub_two_mul`,
     `abs_seidelCreationBeta_eq_one`, `seidelCreationBeta_eq_one_or_neg_one`,
     `seidelMatrix_creationThresholdGraph_eq_symmetricMaxMatrix`,
     `seidelMatrix_creationThresholdGraph_apply_lt`,
     `seidelMatrix_creationThresholdGraph_apply_gt`.
4. **Sanity witness**:
   - `seidelMatrix_creationThresholdGraph_false_true`.

## Source correspondence

From `Seidel_Threshold_21_01_09_RM.tex`:
- Section 1 (lines 41–53): `thresholdGraph_tfae`, `thresholdGraph_creationSeq_unique`,
  `card_connected_thresholdGraphs`.
- Section 1 (lines 54–60): `isHermitian_seidelMatrix`, `seidelSpectrumMultiset`,
  `seidelDistinctEigenvalues`, `seidelEigenvalueMultiplicity`, `AreSeidelCospectral`,
  and isomorphism invariance lemmas.
- Section 1 (lines 75–106): `seidelCreationBeta`,
  `seidelMatrix_creationThresholdGraph_eq_symmetricMaxMatrix`.
-/

public section

namespace Papers.arxiv_2101_03364

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Threshold-Graph Creation Recalls -/

section ThresholdRecalls

/-- **Chvátal–Hammer Three-Way Equivalence**: on any finite vertex type `V`, being a threshold
graph, excluding induced `P₄`, `C₄`, and `2K₂`, and being isomorphic to a creation threshold
graph with initial `false` are all equivalent. -/
theorem thresholdGraph_tfae {V : Type*} [Finite V] (G : SimpleGraph V) :
    List.TFAE [
      G.IsThresholdGraph,
      IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G),
      ∃ b : List Bool, (∀ h : 0 < b.length, b[0] = false) ∧
        Nonempty (G ≃g creationThresholdGraph b)
    ] :=
  SimpleGraph.tfae_isThresholdGraph_creation G

/-- Uniqueness of binary creation sequences starting with `false`: two creation threshold
graphs whose sequences begin with `false` are isomorphic if and only if their sequences are
equal. -/
theorem thresholdGraph_creationSeq_unique {b₁ b₂ : List Bool}
    (hb₁ : ∀ h : 0 < b₁.length, b₁[0] = false)
    (hb₂ : ∀ h : 0 < b₂.length, b₂[0] = false) :
    Nonempty (creationThresholdGraph b₁ ≃g creationThresholdGraph b₂) ↔ b₁ = b₂ :=
  SimpleGraph.creationThresholdGraph_iso_iff hb₁ hb₂

/-- For `2 ≤ n`, there are exactly `2 ^ (n - 2)` non-isomorphic connected threshold graphs
on `n` vertices. -/
theorem card_connected_thresholdGraphs {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Quotient (connectedThresholdIsoSetoid n)) = 2 ^ (n - 2) :=
  SimpleGraph.natCard_quotient_connectedThresholdIsoSetoid hn

end ThresholdRecalls

/-! ### 2. Seidel Spectrum, Multiplicities, and Cospectrality -/

section SeidelSpectrum

/-- The real Seidel matrix `G.seidelMatrix ℝ` of any simple graph is Hermitian. -/
theorem isHermitian_seidelMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] : (G.seidelMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    (G.isSymm_seidelMatrix ℝ).eq]

/-- Reindexing `G.seidelMatrix R` along a graph isomorphism `e : G ≃g H` yields
`H.seidelMatrix R`. -/
theorem reindex_seidelMatrix_of_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (R : Type*) [Ring R] :
    Matrix.reindex e.toEquiv e.toEquiv (G.seidelMatrix R) = H.seidelMatrix R := by
  ext x y
  simp only [Matrix.reindex_apply, seidelMatrix_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : e.toEquiv.symm x ≠ e.toEquiv.symm y := e.toEquiv.symm.injective.ne hxy
    have hadj : G.Adj (e.toEquiv.symm x) (e.toEquiv.symm y) ↔ H.Adj x y := e.symm.map_adj_iff
    simp [hxy, hne, hadj]

section FiniteSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real Seidel spectrum multiset of a finite simple graph `G`, defined as the multiset of
real roots of `(G.seidelMatrix ℝ).charpoly`. -/
noncomputable def seidelSpectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℝ :=
  ((G.seidelMatrix ℝ).charpoly).roots

/-- Definitional unfolding of `seidelSpectrumMultiset`. -/
theorem seidelSpectrumMultiset_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    seidelSpectrumMultiset G = ((G.seidelMatrix ℝ).charpoly).roots := by
  delta seidelSpectrumMultiset; rfl

/-- `seidelSpectrumMultiset G` coincides with the multiset of real Hermitian eigenvalues of
`G.seidelMatrix ℝ`. -/
theorem seidelSpectrumMultiset_eq_eigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    seidelSpectrumMultiset G =
      Multiset.map (isHermitian_seidelMatrix G).eigenvalues Finset.univ.val := by
  simpa [seidelSpectrumMultiset_def] using
    (isHermitian_seidelMatrix G).roots_charpoly_eq_eigenvalues

/-- The total cardinality (with multiplicity) of `seidelSpectrumMultiset G` equals
`Fintype.card V`. -/
@[simp, grind =]
theorem card_seidelSpectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj] :
    (seidelSpectrumMultiset G).card = Fintype.card V := by
  rw [seidelSpectrumMultiset_eq_eigenvalues, Multiset.card_map]; simp

/-- Linear factorization of `(G.seidelMatrix ℝ).charpoly` over `ℝ` into its real Seidel
spectrum multiset. -/
theorem charpoly_seidelMatrix_real_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.seidelMatrix ℝ).charpoly =
      ((seidelSpectrumMultiset G).map fun lam ↦ Polynomial.X - Polynomial.C lam).prod := by
  rw [(isHermitian_seidelMatrix G).charpoly_eq, seidelSpectrumMultiset_eq_eigenvalues G,
    Multiset.map_map]; rfl

/-- A real number `lam` belongs to `seidelSpectrumMultiset G` if and only if it is a root of
`(G.seidelMatrix ℝ).charpoly`. -/
theorem mem_seidelSpectrumMultiset_iff (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    lam ∈ seidelSpectrumMultiset G ↔ ((G.seidelMatrix ℝ).charpoly).IsRoot lam := by
  rw [seidelSpectrumMultiset_def, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]

/-- The finite set of distinct real Seidel eigenvalues of a finite simple graph `G`. -/
noncomputable def seidelDistinctEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset ℝ :=
  (seidelSpectrumMultiset G).toFinset

/-- Definitional unfolding of `seidelDistinctEigenvalues`. -/
theorem seidelDistinctEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    seidelDistinctEigenvalues G = (seidelSpectrumMultiset G).toFinset := by
  delta seidelDistinctEigenvalues; rfl

/-- Membership in `seidelDistinctEigenvalues G` is membership in `seidelSpectrumMultiset G`. -/
@[simp, grind =]
theorem mem_seidelDistinctEigenvalues_iff (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    lam ∈ seidelDistinctEigenvalues G ↔ lam ∈ seidelSpectrumMultiset G := by
  rw [seidelDistinctEigenvalues_def, Multiset.mem_toFinset]

/-- The algebraic multiplicity of `lam : ℝ` as a Seidel eigenvalue of a finite simple graph `G`.
-/
noncomputable def seidelEigenvalueMultiplicity (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : ℝ) : ℕ :=
  (seidelSpectrumMultiset G).count lam

/-- Definitional unfolding of `seidelEigenvalueMultiplicity`. -/
theorem seidelEigenvalueMultiplicity_def (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    seidelEigenvalueMultiplicity G lam = (seidelSpectrumMultiset G).count lam := by
  delta seidelEigenvalueMultiplicity; rfl

private noncomputable def seidelKerEquivEuclideanEigenspace (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) :
    LinearMap.ker ((G.seidelMatrix ℝ).mulVecLin - lam • LinearMap.id) ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toEuclideanLin (G.seidelMatrix ℝ)) lam where
  toFun u := ⟨WithLp.toLp 2 u.1, by
    rw [Module.End.mem_eigenspace_iff]
    have hmem : G.seidelMatrix ℝ *ᵥ u.1 - lam • u.1 = 0 := LinearMap.mem_ker.mp u.2
    have hu : G.seidelMatrix ℝ *ᵥ u.1 = lam • u.1 := sub_eq_zero.mp hmem
    exact WithLp.ofLp_injective 2 (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hu)⟩
  invFun w := ⟨w.1.ofLp, by
    have hw := congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp w.2)
    simpa [LinearMap.mem_ker, sub_eq_zero, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hw⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Because `G.seidelMatrix ℝ` is real symmetric, the geometric multiplicity of `lam` (dimension
of `ker ((G.seidelMatrix ℝ).mulVecLin - lam • LinearMap.id)`) equals its algebraic multiplicity
`seidelEigenvalueMultiplicity G lam`. -/
theorem finrank_eigenspace_seidelMatrix_eq_multiplicity (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) :
    Module.finrank ℝ (LinearMap.ker ((G.seidelMatrix ℝ).mulVecLin - lam • LinearMap.id)) =
      seidelEigenvalueMultiplicity G lam := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_seidelMatrix G)
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) lam
  have hroots : seidelSpectrumMultiset G =
      Multiset.map (isHermitian_seidelMatrix G).eigenvalues₀ Finset.univ.val := by
    simpa [seidelSpectrumMultiset_def] using
      (isHermitian_seidelMatrix G).roots_charpoly_eq_eigenvalues₀
  rw [(seidelKerEquivEuclideanEigenspace G lam).finrank_eq, ← hcard,
    seidelEigenvalueMultiplicity_def, hroots, Multiset.count_map, Finset.card_def,
    Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun i _ ↦ by simp [Matrix.IsHermitian.eigenvalues₀, eq_comm]

end FiniteSpectrum

section SeidelCospectral

variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

/-- Two finite simple graphs `G` and `H` are **Seidel cospectral** if their real Seidel matrices
have the same characteristic polynomial. -/
def AreSeidelCospectral (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  (G.seidelMatrix ℝ).charpoly = (H.seidelMatrix ℝ).charpoly

/-- Definitional unfolding of `AreSeidelCospectral`. -/
theorem areSeidelCospectral_def (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    AreSeidelCospectral G H = ((G.seidelMatrix ℝ).charpoly = (H.seidelMatrix ℝ).charpoly) := by
  delta AreSeidelCospectral; rfl

/-- Logical characterization of `AreSeidelCospectral`. -/
@[grind =]
theorem areSeidelCospectral_iff (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    AreSeidelCospectral G H ↔ (G.seidelMatrix ℝ).charpoly = (H.seidelMatrix ℝ).charpoly := by
  delta AreSeidelCospectral; rfl

/-- Reflexivity of Seidel cospectrality. -/
theorem AreSeidelCospectral.refl (G : SimpleGraph V) [DecidableRel G.Adj] :
    AreSeidelCospectral G G := (areSeidelCospectral_iff G G).mpr rfl

/-- Symmetry of Seidel cospectrality. -/
@[symm]
theorem AreSeidelCospectral.symm {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : AreSeidelCospectral G H) :
    AreSeidelCospectral H G :=
  (areSeidelCospectral_iff H G).mpr ((areSeidelCospectral_iff G H).mp h).symm

/-- Transitivity of Seidel cospectrality. -/
@[trans]
theorem AreSeidelCospectral.trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hGH : AreSeidelCospectral G H) (hHK : AreSeidelCospectral H K) :
    AreSeidelCospectral G K :=
  (areSeidelCospectral_iff G K).mpr
    (((areSeidelCospectral_iff G H).mp hGH).trans ((areSeidelCospectral_iff H K).mp hHK))

/-- Seidel cospectrality is equivalent to equality of real Seidel spectrum multisets. -/
theorem areSeidelCospectral_iff_seidelSpectrumMultiset_eq (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    AreSeidelCospectral G H ↔ seidelSpectrumMultiset G = seidelSpectrumMultiset H := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [seidelSpectrumMultiset_def, seidelSpectrumMultiset_def, (areSeidelCospectral_iff G H).mp h]
  · rw [areSeidelCospectral_iff, charpoly_seidelMatrix_real_eq_prod G,
      charpoly_seidelMatrix_real_eq_prod H, h]

/-- Seidel cospectral graphs have equal vertex cardinalities. -/
theorem AreSeidelCospectral.card_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : AreSeidelCospectral G H) :
    Fintype.card V = Fintype.card W := by
  simpa [Matrix.charpoly_natDegree_eq_dim] using
    congrArg Polynomial.natDegree ((areSeidelCospectral_iff G H).mp h)

/-- Isomorphic finite simple graphs have equal Seidel characteristic polynomials over any `R`. -/
theorem charpoly_seidelMatrix_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (R : Type*) [CommRing R] :
    (G.seidelMatrix R).charpoly = (H.seidelMatrix R).charpoly := by
  rw [← reindex_seidelMatrix_of_iso e R, Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have equal real Seidel spectrum multisets. -/
theorem seidelSpectrumMultiset_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    seidelSpectrumMultiset G = seidelSpectrumMultiset H := by
  rw [seidelSpectrumMultiset_def, seidelSpectrumMultiset_def,
    charpoly_seidelMatrix_eq_of_iso e ℝ]

/-- Isomorphic finite simple graphs have equal sets of distinct real Seidel eigenvalues. -/
theorem seidelDistinctEigenvalues_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    seidelDistinctEigenvalues G = seidelDistinctEigenvalues H := by
  rw [seidelDistinctEigenvalues_def, seidelDistinctEigenvalues_def,
    seidelSpectrumMultiset_eq_of_iso e]

/-- Isomorphic finite simple graphs have equal Seidel eigenvalue multiplicities. -/
theorem seidelEigenvalueMultiplicity_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (lam : ℝ) :
    seidelEigenvalueMultiplicity G lam = seidelEigenvalueMultiplicity H lam := by
  rw [seidelEigenvalueMultiplicity_def, seidelEigenvalueMultiplicity_def,
    seidelSpectrumMultiset_eq_of_iso e]

/-- Isomorphic finite simple graphs are Seidel cospectral. -/
theorem areSeidelCospectral_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    AreSeidelCospectral G H :=
  (areSeidelCospectral_iff G H).mpr (charpoly_seidelMatrix_eq_of_iso e ℝ)

end SeidelCospectral

end SeidelSpectrum

/-! ### 3. Creation-Sequence Seidel Matrix (`S = symmetricMaxMatrix β`) -/

section CreationSeidelMatrix

/-- The `±1` sequence `β_i = 1 - 2 α_i` associated with a binary creation sequence `b : List Bool`:
`-1` if `b[i] = true`, `1` if `b[i] = false`, and `0` when `b.length ≤ i`. -/
@[expose] def seidelCreationBeta {R : Type*} [Ring R] (b : List Bool) (i : ℕ) : R :=
  if h : i < b.length then if b[i] then -1 else 1 else 0

/-- Definitional unfolding of `seidelCreationBeta`. -/
theorem seidelCreationBeta_def {R : Type*} [Ring R] (b : List Bool) (i : ℕ) :
    seidelCreationBeta (R := R) b i =
      if h : i < b.length then if b[i] then -1 else 1 else 0 := rfl

/-- Evaluation of `seidelCreationBeta` within list bounds. -/
@[simp, grind =]
theorem seidelCreationBeta_of_lt {R : Type*} [Ring R] (b : List Bool) {i : ℕ}
    (hi : i < b.length) :
    seidelCreationBeta (R := R) b i = if b[i] then -1 else 1 := by
  rw [seidelCreationBeta_def]; simp [hi]

/-- Evaluation of `seidelCreationBeta` outside list bounds. -/
@[simp, grind =]
theorem seidelCreationBeta_of_le {R : Type*} [Ring R] (b : List Bool) {i : ℕ}
    (hi : b.length ≤ i) :
    seidelCreationBeta (R := R) b i = 0 := by
  rw [seidelCreationBeta_def]; simp [hi]

/-- For `i < b.length`, `seidelCreationBeta b i` equals `1 - 2 * α_i`, where `α_i ∈ {0, 1}` is the
indicator of `b[i] = true`. -/
theorem seidelCreationBeta_eq_one_sub_two_mul {R : Type*} [Ring R] (b : List Bool) {i : ℕ}
    (hi : i < b.length) :
    seidelCreationBeta (R := R) b i = 1 - 2 * (if b[i] then (1 : R) else 0) := by
  rw [seidelCreationBeta_of_lt b hi]; cases b[i]
  · simp
  · simp only [↓reduceIte, mul_one]
    rw [show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, sub_add_eq_sub_sub, sub_self, zero_sub]

/-- For `i < b.length`, `seidelCreationBeta b i` is `1` or `-1`. -/
theorem seidelCreationBeta_eq_one_or_neg_one {R : Type*} [Ring R] (b : List Bool) {i : ℕ}
    (hi : i < b.length) :
    seidelCreationBeta (R := R) b i = 1 ∨ seidelCreationBeta (R := R) b i = -1 := by
  rw [seidelCreationBeta_of_lt b hi]; cases b[i] <;> simp

/-- Over `ℝ`, `|seidelCreationBeta b i| = 1` for every `i < b.length`. -/
theorem abs_seidelCreationBeta_eq_one (b : List Bool) {i : ℕ} (hi : i < b.length) :
    |seidelCreationBeta (R := ℝ) b i| = 1 := by
  rcases seidelCreationBeta_eq_one_or_neg_one (R := ℝ) b hi with h | h <;> simp [h]

/-- Over any ring `R`, the Seidel matrix of `creationThresholdGraph b` equals
`Matrix.symmetricMaxMatrix (seidelCreationBeta b) b.length`. -/
theorem seidelMatrix_creationThresholdGraph_eq_symmetricMaxMatrix (b : List Bool)
    (R : Type*) [Ring R] :
    (creationThresholdGraph b).seidelMatrix R =
      Matrix.symmetricMaxMatrix (seidelCreationBeta b) b.length := by
  ext i j
  rw [seidelMatrix_apply, Matrix.symmetricMaxMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp [hij, hval, creationThresholdGraph_adj]

/-- For `i < j`, `(creationThresholdGraph b).seidelMatrix R i j = seidelCreationBeta b j`. -/
theorem seidelMatrix_creationThresholdGraph_apply_lt (b : List Bool) (R : Type*) [Ring R]
    {i j : Fin b.length} (hij : i < j) :
    (creationThresholdGraph b).seidelMatrix R i j = seidelCreationBeta b j := by
  rw [seidelMatrix_creationThresholdGraph_eq_symmetricMaxMatrix, Matrix.symmetricMaxMatrix_apply]
  have hlt : (i : ℕ) < (j : ℕ) := hij
  simp [Nat.ne_of_lt hlt, max_eq_right (Nat.le_of_lt hlt)]

/-- For `j < i`, `(creationThresholdGraph b).seidelMatrix R i j = seidelCreationBeta b i`. -/
theorem seidelMatrix_creationThresholdGraph_apply_gt (b : List Bool) (R : Type*) [Ring R]
    {i j : Fin b.length} (hji : j < i) :
    (creationThresholdGraph b).seidelMatrix R i j = seidelCreationBeta b i := by
  rw [seidelMatrix_creationThresholdGraph_eq_symmetricMaxMatrix, Matrix.symmetricMaxMatrix_apply]
  have hgt : (j : ℕ) < (i : ℕ) := hji
  simp [Nat.ne_of_gt hgt, max_eq_left (Nat.le_of_lt hgt)]

end CreationSeidelMatrix

/-! ### 4. Concrete Sanity Witness -/

section Witnesses

/-- Concrete sanity witness showing `seidelMatrix_creationThresholdGraph_eq_symmetricMaxMatrix` on
`[false, true]` and `seidelCreationBeta` evaluation. -/
theorem seidelMatrix_creationThresholdGraph_false_true :
    (creationThresholdGraph [false, true]).seidelMatrix ℝ =
      Matrix.symmetricMaxMatrix (seidelCreationBeta [false, true]) 2 ∧
      seidelCreationBeta (R := ℝ) [false, true] 0 = 1 ∧
      seidelCreationBeta (R := ℝ) [false, true] 1 = -1 := by
  refine ⟨seidelMatrix_creationThresholdGraph_eq_symmetricMaxMatrix [false, true] ℝ, ?_, ?_⟩
  · simp [seidelCreationBeta_of_lt]
  · simp [seidelCreationBeta_of_lt]

end Witnesses

end Papers.arxiv_2101_03364
