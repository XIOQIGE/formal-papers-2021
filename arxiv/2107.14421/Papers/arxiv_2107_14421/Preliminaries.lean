module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14421.Defs
public import PaperLib.Combinatorics.SpectralGraph.DiameterBounds
public import PaperLib.Combinatorics.SpectralGraph.PrincipalRatio
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic
import Papers.arxiv_2107_14421.GraphOperations
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# General Spectral and Structural Preliminaries

This module formalizes the spectral graph theory, matrix spectrum, diameter, and Chebyshev
polynomial preliminaries from Sections 2 and 3 of Yueheng Zhang's "On the principal eigenvector of
a graph" (`arXiv:2107.14421`), proved entirely under standard Lean axioms on canonical `Mathlib`
and `PaperLib` carriers.

## Main declarations

- **Cycle and Kronecker spectra**: `charpoly_adjMatrix_cycleGraph`, `spectrumMultiset_cycleGraph`,
  `roots_charpoly_kronecker_of_splits`, `roots_charpoly_kronecker_of_isHermitian`.
- **Adjacency eigenvectors and degree bounds**: `adjSpectralRadius_rootMultiplicity_eq_one`,
  `adjSpectralRadius_eigenvalueMultiplicity_eq_one`, `principal_vector`,
  `adjMatrix_mulVec_apply_sum`, `adjMatrix_mulVec_eq_smul_iff`,
  `isRegular_iff_allOnes_eigenvector`, `eq_adjSpectralRadius_of_pos_eigenvector`,
  `regular_adjSpectralRadius_eq`, `adjSpectralRadius_le_maxDegree`,
  `adjSpectralRadius_eq_maxDegree_iff_isRegular`, `quadraticMeanDegree`,
  `sqrt_sum_sq_degree_div_card_le_adjSpectralRadius`.
- **Laplacian and regular spectra**: `algebraicConnectivity_eq_zero_iff_not_connected`,
  `IsRegularOfDegree.lapMatrix_eq_smul_sub_adjMatrix`,
  `IsRegularOfDegree.eval_charpoly_lapMatrix_sub`,
  `IsRegularOfDegree.ascLapEigenvalue_eq_sub_adjEigenvalues`,
  `IsRegularOfDegree.algebraicConnectivity_eq_sub_secondAdjEigenvalue`,
  `IsEpsilonExpander.secondAdjEigenvalue_le`, `isEpsilonExpander_iff_secondAdjEigenvalue`.
- **Subgraph monotonicity and lexicographic products**: `adjSpectralRadius_lt_of_ssubset_edge`,
  `adjSpectralRadius_induce_lt_of_ssubset`, `adjSpectralRadius_lt_of_proper_subgraph`,
  `adjMatrix_lexProd`.
- **Principal eigenvector ratios, diameter bounds, and Chebyshev polynomials**:
  `principalEigenvector_comp_aut`, `principalEigenvector_div_le_pow_dist`,
  `principalRatio_le_diam_bounds`, `isPolyBoundedSeq_of_bounded_diam`,
  `regular_diam_le_three_card_div`, `half_diam_le_diam_addEdge`, `diam_delEdge_le_two_mul_diam`,
  `eval_chebyshevT_real_eq_sqrt`, `eval_chebyshevU_real_eq_sqrt`,
  `strictMonoOn_chebyshevT_Ioi_one`, `strictMonoOn_chebyshevU_Ioi_one`,
  `pendantPath_eigenvector_ratio`.
-/

public section

namespace Papers.arxiv_2107_14421

open scoped Matrix Kronecker Polynomial

/-! ### 1. Cycle Spectrum -/

section CycleSpectrum

private lemma cos_two_pi_cycleFourierFreq {r : ℕ} (hr : 3 ≤ r) (k : Fin r) :
    Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq r k : ℝ) / (r : ℝ)) =
      Real.cos (2 * Real.pi * (k : ℝ) / (r : ℝ)) := by
  rw [SimpleGraph.cycleFourierFreq_apply]
  split_ifs with hk
  · rfl
  · have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((r - k.val : ℕ) : ℝ) = (r : ℝ) - (k.val : ℝ) := Nat.cast_sub k.isLt.le
    rw [hsub]
    have harg : 2 * Real.pi * ((r : ℝ) - (k.val : ℝ)) / (r : ℝ) =
        2 * Real.pi - 2 * Real.pi * (k.val : ℝ) / (r : ℝ) := by
      field_simp [hr0]
    rw [harg, Real.cos_two_pi_sub]

private lemma adjMatrix_mulVec_cycleFourierBasis_cos {r : ℕ} (hr : 3 ≤ r) (k : Fin r) :
    (SimpleGraph.cycleGraph r).adjMatrix ℝ *ᵥ ⇑(SimpleGraph.cycleFourierBasis r k) =
      (2 * Real.cos (2 * Real.pi * (k : ℝ) / (r : ℝ))) •
        ⇑(SimpleGraph.cycleFourierBasis r k) := by
  let c : ℝ :=
    if k.val = 0 ∨ 2 * k.val = r then 1 / Real.sqrt (r : ℝ) else Real.sqrt (2 / (r : ℝ))
  have hvec : ⇑(SimpleGraph.cycleFourierBasis r k) = c • ⇑(SimpleGraph.cycleFourierVec r k) := by
    rw [SimpleGraph.cycleFourierBasis_apply]; rfl
  rw [hvec, Matrix.mulVec_smul, SimpleGraph.adjMatrix_mulVec_cycleFourierVec hr k,
    cos_two_pi_cycleFourierFreq hr k, smul_comm]

/-- The characteristic polynomial of `(SimpleGraph.cycleGraph r).adjMatrix ℝ` for `3 ≤ r`
splits over `ℝ` with exact eigenvalues `2 * Real.cos (2 * Real.pi * j / r)` for `j : Fin r`. -/
theorem charpoly_adjMatrix_cycleGraph {r : ℕ} (hr : 3 ≤ r) :
    ((SimpleGraph.cycleGraph r).adjMatrix ℝ).charpoly =
      ∏ j : Fin r,
        (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ)))) := by
  let B := SimpleGraph.cycleFourierBasis r
  let μ : Fin r → ℝ := fun j ↦ 2 * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ))
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin r)) :=
    Matrix.toEuclideanLin ((SimpleGraph.cycleGraph r).adjMatrix ℝ)
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin r) ℝ).toBasis T =
        (SimpleGraph.cycleGraph r).adjMatrix ℝ := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B : LinearMap.toMatrix B.toBasis B.toBasis T = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply]
    have hTj : T (B j) = μ j • B j := by
      apply PiLp.ext
      intro x
      simp only [T, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      exact congrFun (adjMatrix_mulVec_cycleFourierBasis_cos hr j) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have h1 : ((SimpleGraph.cycleGraph r).adjMatrix ℝ).charpoly = T.charpoly := by
    rw [← hT_std, LinearMap.charpoly_toMatrix]
  have h2 : (Matrix.diagonal μ).charpoly = T.charpoly := by
    rw [← hT_B, LinearMap.charpoly_toMatrix]
  rw [h1, ← h2, Matrix.charpoly_diagonal]

/-- The real adjacency spectrum multiset of `SimpleGraph.cycleGraph r` (`3 ≤ r`) consists of
`2 * Real.cos (2 * Real.pi * j / r)` for `j : Fin r`. -/
theorem spectrumMultiset_cycleGraph {r : ℕ} (hr : 3 ≤ r) :
    (SimpleGraph.cycleGraph r).spectrumMultiset =
      Finset.univ.val.map fun j : Fin r ↦ 2 * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ)) := by
  have hprod :
      (∏ j : Fin r,
        (Polynomial.X - Polynomial.C (2 * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ))))) =
        ((Finset.univ.val.map
          fun j : Fin r ↦ 2 * Real.cos (2 * Real.pi * (j : ℝ) / (r : ℝ))).map
            fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]
    rfl
  rw [SimpleGraph.spectrumMultiset_def, charpoly_adjMatrix_cycleGraph hr, hprod,
    Polynomial.roots_multiset_prod_X_sub_C]

end CycleSpectrum

/-! ### 2. Kronecker Product Spectrum -/

section KroneckerSpectrum

/-- Over an integral domain `K`, if the characteristic polynomials of `B` and `M` split, then the
roots of `(B ⊗ₖ M).charpoly` are the pairwise products of the roots of `B.charpoly` and
`M.charpoly`. -/
theorem roots_charpoly_kronecker_of_splits {V W K : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [CommRing K] [IsDomain K]
    {B : Matrix V V K} {M : Matrix W W K}
    (hB : B.charpoly.Splits) (hM : M.charpoly.Splits) :
    ((B ⊗ₖ M).charpoly).roots =
      (B.charpoly.roots ×ˢ M.charpoly.roots).map fun p ↦ p.1 * p.2 := by
  rw [Matrix.charpoly_kronecker_of_splits hB hM]
  have hmap :
      ((B.charpoly.roots ×ˢ M.charpoly.roots).map
          fun pq ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2)) =
        ((B.charpoly.roots ×ˢ M.charpoly.roots).map fun p ↦ p.1 * p.2).map
          fun a ↦ Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]

/-- For real Hermitian matrices `B` and `M`, the multiset of characteristic roots of `B ⊗ₖ M`
consists of all products `hB.eigenvalues p.1 * hM.eigenvalues p.2`. -/
theorem roots_charpoly_kronecker_of_isHermitian {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {B : Matrix V V ℝ} {M : Matrix W W ℝ}
    (hB : B.IsHermitian) (hM : M.IsHermitian) :
    ((B ⊗ₖ M).charpoly).roots =
      (Finset.univ.val ×ˢ Finset.univ.val).map
        fun p ↦ hB.eigenvalues p.1 * hM.eigenvalues p.2 := by
  have hB_splits : B.charpoly.Splits := by
    rw [hB.charpoly_eq]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have hM_splits : M.charpoly.Splits := by
    rw [hM.charpoly_eq]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  rw [roots_charpoly_kronecker_of_splits hB_splits hM_splits,
    hB.roots_charpoly_eq_eigenvalues, hM.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
  have hprod : ∀ s : Multiset V,
      (s.map hB.eigenvalues ×ˢ Finset.univ.val.map hM.eigenvalues).map (fun p ↦ p.1 * p.2) =
        (s ×ˢ Finset.univ.val).map (fun p ↦ hB.eigenvalues p.1 * hM.eigenvalues p.2) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.cons_product, Multiset.map_add, Multiset.map_map,
        Function.comp_def, ih]
  exact hprod Finset.univ.val

end KroneckerSpectrum

/-! ### 3. Adjacency Eigenvectors and Degree Bounds -/

section AdjacencyAndDegreeBounds

/-- For every connected finite simple graph `G`, the spectral radius `G.adjSpectralRadius` is a
simple root of `(G.adjMatrix ℝ).charpoly`. -/
theorem adjSpectralRadius_rootMultiplicity_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.adjMatrix ℝ).charpoly.rootMultiplicity G.adjSpectralRadius = 1 := by
  by_cases hsub : Subsingleton V
  · have : Nonempty V := hG.nonempty
    have : Unique V := uniqueOfSubsingleton (Classical.arbitrary V)
    have himg : Finset.image (fun v ↦ G.degree v) Finset.univ = {0} := by
      ext x
      simp
    have hmax_zero : G.maxDegree = 0 := by
      rw [SimpleGraph.maxDegree, himg]
      simp
    have hrad_zero : G.adjSpectralRadius = 0 := by
      apply le_antisymm _ G.adjSpectralRadius_nonneg
      have hle := G.adjSpectralRadius_le_maxDegree
      rw [hmax_zero, Nat.cast_zero] at hle
      exact hle
    rw [SimpleGraph.charpoly_adjMatrix_of_unique G ℝ, hrad_zero, ← sub_zero Polynomial.X,
      ← Polynomial.C_0, Polynomial.rootMultiplicity_X_sub_C_self]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨v, hv_pos, _, hv_eig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
    exact hG.isIrreducible_adjMatrix.rootMultiplicity_charpoly_eq_one hv_pos hv_eig

/-- For every connected finite simple graph `G`, the spectral radius `G.adjSpectralRadius` has
eigenvalue multiplicity `1`. -/
theorem adjSpectralRadius_eigenvalueMultiplicity_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.eigenvalueMultiplicity G.adjSpectralRadius = 1 := by
  rw [SimpleGraph.eigenvalueMultiplicity_def, SimpleGraph.spectrumMultiset_def,
    Polynomial.count_roots]
  exact adjSpectralRadius_rootMultiplicity_eq_one hG

/-- Perron–Frobenius simplicity and positivity for the principal eigenvector of a connected finite
simple graph `G`: `G.adjSpectralRadius` is a simple root of `(G.adjMatrix ℝ).charpoly`,
`G.principalEigenvector` is strictly positive with `A *ᵥ q = λ₁ • q`, every `λ₁`-eigenvector is a
scalar multiple of `q`, and every strictly positive eigenvector is a positive scalar multiple of
`q`. -/
theorem principal_vector {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.adjMatrix ℝ).charpoly.rootMultiplicity G.adjSpectralRadius = 1 ∧
      (∀ v : V, 0 < G.principalEigenvector v) ∧
      G.adjMatrix ℝ *ᵥ G.principalEigenvector = G.adjSpectralRadius • G.principalEigenvector ∧
      (∀ w : V → ℝ, G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w →
        ∃ c : ℝ, w = c • G.principalEigenvector) ∧
      (∀ (w : V → ℝ) (r : ℝ), (∀ v, 0 < w v) → G.adjMatrix ℝ *ᵥ w = r • w →
        ∃ c : ℝ, 0 < c ∧ w = c • G.principalEigenvector) := by
  refine ⟨adjSpectralRadius_rootMultiplicity_eq_one hG, hG.principalEigenvector_pos,
    hG.adjMatrix_mulVec_principalEigenvector, ?_, ?_⟩
  · intro w hw
    by_cases hsub : Subsingleton V
    · obtain ⟨v₀⟩ := hG.nonempty
      have hq₀ : G.principalEigenvector v₀ ≠ 0 := (hG.principalEigenvector_pos v₀).ne'
      refine ⟨w v₀ / G.principalEigenvector v₀, funext fun v ↦ ?_⟩
      rw [Subsingleton.elim v v₀, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hq₀]
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      exact hG.isIrreducible_adjMatrix.exists_eq_smul_of_mulVec_eq_smul
        hG.principalEigenvector_pos hG.adjMatrix_mulVec_principalEigenvector hw
  · intro w r hw heig
    obtain ⟨v₀⟩ := hG.nonempty
    exact hG.exists_pos_smul_principalEigenvector_of_nonneg_mulVec_eq_smul
      (fun v ↦ (hw v).le) (Function.ne_iff.mpr ⟨v₀, (hw v₀).ne'⟩) heig

/-- For every connected finite simple graph `G`, `1 ≤ G.principalRatio`. -/
theorem one_le_principalRatio {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    1 ≤ G.principalRatio :=
  hG.one_le_principalRatio

/-- For a connected finite simple graph `G`, `G.principalRatio = 1` if and only if `G` is
regular. -/
theorem principalRatio_eq_one_iff_isRegular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.principalRatio = 1 ↔ ∃ d : ℕ, G.IsRegularOfDegree d :=
  hG.principalRatio_eq_one_iff_isRegular

/-- Entrywise expansion of `G.adjMatrix R *ᵥ y` as the sum of `y` over neighbors of `i`. -/
theorem adjMatrix_mulVec_apply_sum {V R : Type*} [Fintype V] [NonAssocSemiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → R) (i : V) :
    (G.adjMatrix R *ᵥ y) i = ∑ j ∈ G.neighborFinset i, y j :=
  SimpleGraph.adjMatrix_mulVec_apply G i y

/-- Coordinatewise characterization of the adjacency eigenvalue equation `A y = ρ y`. -/
theorem adjMatrix_mulVec_eq_smul_iff {V R : Type*} [Fintype V] [NonAssocSemiring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → R) (ρ : R) :
    G.adjMatrix R *ᵥ y = ρ • y ↔ ∀ i : V, ρ * y i = ∑ j ∈ G.neighborFinset i, y j := by
  simp only [funext_iff, Pi.smul_apply, smul_eq_mul, adjMatrix_mulVec_apply_sum]
  exact forall_congr' fun _ ↦ eq_comm

/-- The all-ones vector `fun _ : V ↦ (1 : ℝ)` is an eigenvector of `G.adjMatrix ℝ` if and only
if `G` is regular. -/
theorem isRegular_iff_allOnes_eigenvector {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ ρ : ℝ, G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) = ρ • (fun _ : V ↦ (1 : ℝ))) ↔
      ∃ d : ℕ, G.IsRegularOfDegree d := by
  constructor
  · rintro ⟨ρ, hρ⟩
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨0, fun v ↦ isEmptyElim v⟩
    · obtain ⟨v₀⟩ := hV
      refine ⟨G.degree v₀, fun v ↦ Nat.cast_injective (R := ℝ) ?_⟩
      have hv : (G.degree v : ℝ) = ρ := by
        simpa [adjMatrix_mulVec_apply_sum, SimpleGraph.card_neighborFinset_eq_degree] using
          congrFun hρ v
      have hv₀ : (G.degree v₀ : ℝ) = ρ := by
        simpa [adjMatrix_mulVec_apply_sum, SimpleGraph.card_neighborFinset_eq_degree] using
          congrFun hρ v₀
      exact hv.trans hv₀.symm
  · rintro ⟨d, hd⟩
    refine ⟨(d : ℝ), ?_⟩
    ext v
    simpa [adjMatrix_mulVec_apply_sum, SimpleGraph.card_neighborFinset_eq_degree] using
      congrArg (Nat.cast : ℕ → ℝ) (hd.degree_eq v)

/-- Any real eigenvalue of a connected finite simple graph admitting a strictly positive
eigenvector equals `G.adjSpectralRadius`. -/
theorem eq_adjSpectralRadius_of_pos_eigenvector {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {y : V → ℝ} (hy : ∀ i, 0 < y i) {ρ : ℝ} (heig : G.adjMatrix ℝ *ᵥ y = ρ • y) :
    ρ = G.adjSpectralRadius := by
  obtain ⟨v₀⟩ := hG.nonempty
  exact hG.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul (fun i ↦ (hy i).le)
    (Function.ne_iff.mpr ⟨v₀, (hy v₀).ne'⟩) heig

/-- For a connected `d`-regular finite simple graph, `G.adjSpectralRadius = d`. -/
theorem regular_adjSpectralRadius_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ}
    (hd : G.IsRegularOfDegree d) :
    G.adjSpectralRadius = d :=
  hd.adjSpectralRadius_eq_of_connected hG

/-- For every finite simple graph `G`, `G.adjSpectralRadius ≤ G.maxDegree`. -/
theorem adjSpectralRadius_le_maxDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ (G.maxDegree : ℝ) :=
  SimpleGraph.adjSpectralRadius_le_maxDegree G

/-- For a connected finite simple graph `G`, `G.adjSpectralRadius = G.maxDegree` if and only if
`G` is regular. -/
theorem adjSpectralRadius_eq_maxDegree_iff_isRegular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.adjSpectralRadius = (G.maxDegree : ℝ) ↔ ∃ d : ℕ, G.IsRegularOfDegree d :=
  hG.adjSpectralRadius_eq_maxDegree_iff_isRegular

/-- The quadratic mean degree `√((∑ v, deg(v) ^ 2) / |V|)` of a finite simple graph. -/
noncomputable def quadraticMeanDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  Real.sqrt ((∑ v : V, (G.degree v : ℝ) ^ 2) / Fintype.card V)

/-- Definitional unfolding of `quadraticMeanDegree`. -/
theorem quadraticMeanDegree_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    quadraticMeanDegree G = Real.sqrt ((∑ v : V, (G.degree v : ℝ) ^ 2) / Fintype.card V) := by
  rfl

/-- The quadratic mean degree of any finite simple graph is at most `G.adjSpectralRadius`. -/
theorem quadraticMeanDegree_le_adjSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    quadraticMeanDegree G ≤ G.adjSpectralRadius := by
  rw [quadraticMeanDegree_def]
  exact SimpleGraph.sqrt_sum_sq_degree_div_card_le_adjSpectralRadius G

/-- For any finite simple graph `G`, `√((∑ v, deg(v) ^ 2) / |V|) ≤ G.adjSpectralRadius`. -/
theorem sqrt_sum_sq_degree_div_card_le_adjSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Real.sqrt ((∑ v : V, (G.degree v : ℝ) ^ 2) / Fintype.card V) ≤ G.adjSpectralRadius :=
  SimpleGraph.sqrt_sum_sq_degree_div_card_le_adjSpectralRadius G

end AdjacencyAndDegreeBounds

/-! ### 4. Regular Graph Laplacian vs. Adjacency Spectrum -/

section RegularLaplacian

/-- On a nontrivial finite vertex type, the algebraic connectivity `G.algebraicConnectivity`
vanishes if and only if `G` is disconnected. -/
theorem algebraicConnectivity_eq_zero_iff_not_connected {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    G.algebraicConnectivity = 0 ↔ ¬ G.Connected := by
  rw [← (SimpleGraph.algebraicConnectivity_pos_iff_connected G).not, not_lt]
  exact ⟨fun h ↦ le_of_eq h, fun h ↦ le_antisymm h (SimpleGraph.algebraicConnectivity_nonneg G)⟩

/-- For a `d`-regular finite simple graph, `G.lapMatrix ℝ = (d : ℝ) • 1 - G.adjMatrix ℝ`. -/
theorem IsRegularOfDegree.lapMatrix_eq_smul_sub_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.lapMatrix ℝ = (d : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
  rw [SimpleGraph.lapMatrix, hd.degMatrix_eq ℝ]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.natCast_apply, hij]

/-- For a `d`-regular finite simple graph on `V`, evaluating the Laplacian characteristic
polynomial at `d - t` equals `(-1) ^ |V|` times the adjacency characteristic polynomial evaluated
at `t`. -/
theorem IsRegularOfDegree.eval_charpoly_lapMatrix_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) (t : ℝ) :
    (G.lapMatrix ℝ).charpoly.eval ((d : ℝ) - t) =
      (-1 : ℝ) ^ Fintype.card V * (G.adjMatrix ℝ).charpoly.eval t := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly,
    IsRegularOfDegree.lapMatrix_eq_smul_sub_adjMatrix hd]
  have hmat : Matrix.scalar V ((d : ℝ) - t) - ((d : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) =
      -(Matrix.scalar V t - G.adjMatrix ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [hmat, Matrix.det_neg]

/-- For a `d`-regular finite simple graph, the `i`-th ascending Laplacian eigenvalue equals
`d - G.adjEigenvalues i`. -/
theorem IsRegularOfDegree.ascLapEigenvalue_eq_sub_adjEigenvalues {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (i : Fin (Fintype.card V)) :
    G.ascLapEigenvalue i = (d : ℝ) - G.adjEigenvalues i := by
  let μ : Fin (Fintype.card V) → ℝ := fun j ↦ (d : ℝ) - G.adjEigenvalues j.rev
  have hμ_anti : Antitone μ := fun a b hab ↦ by
    dsimp [μ]
    exact sub_le_sub_left (G.adjEigenvalues_antitone (Fin.rev_le_rev.mpr hab)) _
  have hchar : (G.lapMatrix ℝ).charpoly =
      ∏ j : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (μ j)) := by
    have hprod_rev :
        (∏ j : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (μ j))) =
          ∏ j : Fin (Fintype.card V),
            (Polynomial.X - Polynomial.C ((d : ℝ) - G.adjEigenvalues j)) :=
      Equiv.prod_comp Fin.revPerm
        (fun j ↦ Polynomial.X - Polynomial.C ((d : ℝ) - G.adjEigenvalues j))
    rw [hprod_rev]
    apply Polynomial.funext
    intro s
    have heval := IsRegularOfDegree.eval_charpoly_lapMatrix_sub hd ((d : ℝ) - s)
    rw [sub_sub_cancel] at heval
    rw [heval, SimpleGraph.charpoly_adjMatrix_real_eq_prod G, Polynomial.eval_prod,
      Polynomial.eval_prod]
    have hneg : (-1 : ℝ) ^ Fintype.card V = ∏ _j : Fin (Fintype.card V), (-1 : ℝ) := by simp
    rw [hneg, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hroots : (G.lapMatrix ℝ).charpoly.roots = Multiset.map μ Finset.univ.val := by
    have hprod :
        (∏ j : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (μ j))) =
          ((Finset.univ.val.map μ).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [hchar, hprod, Polynomial.roots_multiset_prod_X_sub_C]
  have hsort : ((G.lapMatrix ℝ).charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn μ := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hμ_anti.sortedGE_ofFn
  have heig0 : (G.isHermitian_lapMatrix ℝ).eigenvalues₀ = μ :=
    List.ofFn_inj.mp
      ((G.isHermitian_lapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)
  rw [SimpleGraph.ascLapEigenvalue_apply, heig0]
  simp [μ, Fin.rev_rev]

/-- For a `d`-regular finite simple graph on a nontrivial vertex type, the algebraic connectivity
equals `d - G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩`. -/
theorem IsRegularOfDegree.algebraicConnectivity_eq_sub_secondAdjEigenvalue {V : Type*}
    [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.algebraicConnectivity = (d : ℝ) - G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ := by
  rw [← SimpleGraph.ascLapEigenvalue_one_eq_algebraicConnectivity G,
    IsRegularOfDegree.ascLapEigenvalue_eq_sub_adjEigenvalues hd ⟨1, Fintype.one_lt_card⟩]

/-- The real Laplacian matrix `G.lapMatrix ℝ` of any finite simple graph is positive
semidefinite. -/
theorem lapMatrix_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).PosSemidef :=
  G.posSemidef_lapMatrix ℝ

/-- The all-ones vector lies in the kernel of `G.lapMatrix ℝ`. -/
theorem lapMatrix_mulVec_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 :=
  G.lapMatrix_mulVec_one_eq_zero ℝ

/-- For a `d`-regular finite simple graph with `0 < d` on a nontrivial vertex type,
`G.algebraicConnectivity / d = 1 - G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ / d`. -/
theorem IsRegularOfDegree.algebraicConnectivity_div_eq {V : Type*}
    [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (hd0 : 0 < d) :
    G.algebraicConnectivity / (d : ℝ) =
      1 - G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  rw [IsRegularOfDegree.algebraicConnectivity_eq_sub_secondAdjEigenvalue hd, sub_div,
    div_self hd_ne]

/-- For a nontrivial `d`-regular `ε`-expander, the second largest adjacency eigenvalue satisfies
`G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ ≤ (1 - ε) * d`. -/
theorem IsEpsilonExpander.secondAdjEigenvalue_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {ε : ℝ}
    (h : IsEpsilonExpander G d ε) :
    G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ ≤ (1 - ε) * (d : ℝ) := by
  obtain ⟨_, _, hd, hgap⟩ := (isEpsilonExpander_iff G d ε).mp h
  have halg : G.algebraicConnectivity = (d : ℝ) - G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ :=
    IsRegularOfDegree.algebraicConnectivity_eq_sub_secondAdjEigenvalue hd
  have hring : (1 - ε) * (d : ℝ) = (d : ℝ) - ε * (d : ℝ) := by ring
  linarith

/-- Characterization of `IsEpsilonExpander` on a nontrivial vertex type in terms of the second
largest adjacency eigenvalue: `G` is a `d`-regular `ε`-expander iff `0 < ε < 1`, `G` is
`d`-regular, and `G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ ≤ (1 - ε) * d`. -/
theorem isEpsilonExpander_iff_secondAdjEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (ε : ℝ) :
    IsEpsilonExpander G d ε ↔
      0 < ε ∧ ε < 1 ∧ G.IsRegularOfDegree d ∧
        G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ ≤ (1 - ε) * (d : ℝ) := by
  rw [isEpsilonExpander_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hd ↦ ?_
  rw [IsRegularOfDegree.algebraicConnectivity_eq_sub_secondAdjEigenvalue hd]
  have hring : (1 - ε) * (d : ℝ) = (d : ℝ) - ε * (d : ℝ) := by ring
  rw [hring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end RegularLaplacian

/-! ### 5. Subgraph Monotonicity and Lexicographic Products -/

section SubgraphsAndProducts

/-- Strict spanning-subgraph monotonicity of `adjSpectralRadius` for connected supergraphs. -/
theorem adjSpectralRadius_lt_of_ssubset_edge {V : Type*} [Fintype V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hG : G.Connected) (hHG : H < G) :
    H.adjSpectralRadius < G.adjSpectralRadius :=
  hG.adjSpectralRadius_lt_of_lt_right hHG

/-- Strict induced-subgraph monotonicity of `adjSpectralRadius` for nonempty proper vertex
subsets of a connected graph. -/
theorem adjSpectralRadius_induce_lt_of_ssubset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    (hSne : S.Nonempty) (hSlt : S ≠ Set.univ) :
    (G.induce S).adjSpectralRadius < G.adjSpectralRadius :=
  hG.adjSpectralRadius_induce_lt_of_ssubset hSne hSlt

/-- Strict subgraph monotonicity of `adjSpectralRadius` for any nonempty proper subgraph
(missing at least one vertex or at least one edge) of a connected finite simple graph. -/
theorem adjSpectralRadius_lt_of_proper_subgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {S : Set V} [Fintype S]
    {H : SimpleGraph S} [DecidableRel H.Adj]
    (hSne : S.Nonempty) (hHG : H ≤ G.induce S)
    (hprop : S ≠ Set.univ ∨ H < G.induce S) :
    H.adjSpectralRadius < G.adjSpectralRadius := by
  classical
  rcases hprop with hSlt | hHlt
  · exact (SimpleGraph.adjSpectralRadius_mono hHG).trans_lt
      (hG.adjSpectralRadius_induce_lt_of_ssubset hSne hSlt)
  · by_cases hS : S = Set.univ
    · let e : G.induce S ≃g G :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, hS ▸ Set.mem_univ v⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hGS : (G.induce S).Connected := e.connected_iff.mpr hG
      rw [← e.adjSpectralRadius_eq]
      exact hGS.adjSpectralRadius_lt_of_lt_right hHlt
    · exact (SimpleGraph.adjSpectralRadius_mono hHG).trans_lt
        (hG.adjSpectralRadius_induce_lt_of_ssubset hSne hS)

/-- Adjacency matrix of the lexicographic product `H.lexProd G` over any semiring `R`. -/
theorem adjMatrix_lexProd {W V R : Type*} [DecidableEq W] [Semiring R]
    (H : SimpleGraph W) (G : SimpleGraph V)
    [DecidableRel H.Adj] [DecidableRel G.Adj] [DecidableRel (H.lexProd G).Adj] :
    (H.lexProd G).adjMatrix R =
      H.adjMatrix R ⊗ₖ Matrix.of (fun _ _ : V ↦ (1 : R)) +
        (1 : Matrix W W R) ⊗ₖ G.adjMatrix R := by
  ext ⟨w₁, v₁⟩ ⟨w₂, v₂⟩
  simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.lexProd_adj, Matrix.add_apply,
    Matrix.kronecker_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hw : w₁ = w₂
  · subst hw
    simp only [H.loopless.irrefl, false_or, true_and, ↓reduceIte, mul_one, one_mul, zero_add]
  · simp only [hw, false_and, or_false, ↓reduceIte, mul_one, zero_mul, add_zero]

end SubgraphsAndProducts

/-! ### 6. Section 3 Preliminaries: Principal Ratio, Diameter, and Chebyshev Polynomials -/

section PrincipalRatioAndChebyshev

/-- The principal eigenvector of a connected finite simple graph is invariant under graph
automorphisms. -/
theorem principalEigenvector_comp_aut {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (e : G ≃g G) (v : V) :
    G.principalEigenvector (e v) = G.principalEigenvector v :=
  hG.principalEigenvector_comp_aut e v

/-- Ratio bound between principal eigenvector coordinates in terms of graph distance:
`q j / q i ≤ λ₁ ^ dist(i, j)`. -/
theorem principalEigenvector_div_le_pow_dist {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (i j : V) :
    G.principalEigenvector j / G.principalEigenvector i ≤
      G.adjSpectralRadius ^ G.dist i j :=
  hG.principalEigenvector_div_le_adjSpectralRadius_pow_dist i j

/-- Diameter-based chain of upper bounds on the principal ratio of a connected finite simple
graph: `γ(G) ≤ λ₁ ^ D ≤ Δ ^ D ≤ (|V| - 1) ^ D`. -/
theorem principalRatio_le_diam_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.principalRatio ≤ G.adjSpectralRadius ^ G.diam ∧
      G.adjSpectralRadius ^ G.diam ≤ (G.maxDegree : ℝ) ^ G.diam ∧
      (G.maxDegree : ℝ) ^ G.diam ≤ ((Fintype.card V : ℝ) - 1) ^ G.diam := by
  have : Nonempty V := hG.nonempty
  have hmax_le : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have hlt : G.maxDegree ≤ Fintype.card V - 1 := Nat.le_pred_of_lt G.maxDegree_lt_card_verts
    calc (G.maxDegree : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hlt
      _ = (Fintype.card V : ℝ) - 1 := by rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  refine ⟨hG.principalRatio_le_adjSpectralRadius_pow_diam,
    pow_le_pow_left₀ G.adjSpectralRadius_nonneg G.adjSpectralRadius_le_maxDegree G.diam,
    pow_le_pow_left₀ (Nat.cast_nonneg _) hmax_le G.diam⟩

/-- Any sequence of graphs that are eventually connected, have diameter bounded by `B`, and have
eventually at least `2` vertices has a polynomially bounded principal ratio sequence. -/
theorem isPolyBoundedSeq_of_eventually_bounded_diam
    {V : ℕ → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (G i).Adj] {B N₀ : ℕ}
    (hconn : ∀ i, N₀ ≤ i → (G i).Connected) (hdiam : ∀ i, N₀ ≤ i → (G i).diam ≤ B)
    (hn : ∀ i, N₀ ≤ i → 2 ≤ Fintype.card (V i)) :
    IsPolyBoundedSeq (fun i ↦ Fintype.card (V i)) (fun i ↦ (G i).principalRatio) := by
  rw [isPolyBoundedSeq_iff]
  refine ⟨((B + 1 : ℕ) : ℝ), N₀, fun i hi ↦ ?_⟩
  have hci := hconn i hi
  have hdi := hdiam i hi
  have hni := hn i hi
  have hni_real : (2 : ℝ) ≤ (Fintype.card (V i) : ℝ) := by exact_mod_cast hni
  have hsub_ge : (1 : ℝ) ≤ (Fintype.card (V i) : ℝ) - 1 := by linarith
  have hsub_lt : (Fintype.card (V i) : ℝ) - 1 < (Fintype.card (V i) : ℝ) := by linarith
  have hle1 : (G i).principalRatio ≤ ((Fintype.card (V i) : ℝ) - 1) ^ (G i).diam :=
    hci.principalRatio_le_card_sub_one_pow_diam
  have hle2 : ((Fintype.card (V i) : ℝ) - 1) ^ (G i).diam ≤
      ((Fintype.card (V i) : ℝ) - 1) ^ B :=
    pow_le_pow_right₀ hsub_ge hdi
  have hle3 : ((Fintype.card (V i) : ℝ) - 1) ^ B ≤ (Fintype.card (V i) : ℝ) ^ B :=
    pow_le_pow_left₀ (by linarith) hsub_lt.le B
  have hlt4 : (Fintype.card (V i) : ℝ) ^ B < (Fintype.card (V i) : ℝ) ^ (B + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos (by linarith) B) (by linarith)
  rw [Real.rpow_natCast]
  exact ((hle1.trans hle2).trans hle3).trans_lt hlt4

/-- Any sequence of connected finite simple graphs of bounded diameter `diam ≤ B` and eventually
at least `2` vertices has a polynomially bounded principal ratio sequence. -/
theorem isPolyBoundedSeq_of_bounded_diam
    {V : ℕ → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (G i).Adj] {B : ℕ}
    (hconn : ∀ i, (G i).Connected) (hdiam : ∀ i, (G i).diam ≤ B)
    {N₀ : ℕ} (hn : ∀ i, N₀ ≤ i → 2 ≤ Fintype.card (V i)) :
    IsPolyBoundedSeq (fun i ↦ Fintype.card (V i)) (fun i ↦ (G i).principalRatio) :=
  isPolyBoundedSeq_of_eventually_bounded_diam G (fun i _ ↦ hconn i) (fun i _ ↦ hdiam i) hn

/-- Linear diameter upper bound for connected `d`-regular finite simple graphs:
`G.diam ≤ 3 * |V| / d`. -/
theorem regular_diam_le_three_card_div {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    (G.diam : ℝ) ≤ 3 * (Fintype.card V : ℝ) / (d : ℝ) :=
  hreg.diam_le_three_mul_card_div hG

/-- Adding a single edge decreases the diameter of a connected graph by at most a factor of
`2`: `(G.diam : ℝ) / 2 ≤ (addEdge G u v).diam`. -/
theorem half_diam_le_diam_addEdge {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u v : V) :
    (G.diam : ℝ) / 2 ≤ ((addEdge G u v).diam : ℝ) := by
  rw [addEdge_def]
  exact hG.half_diam_le_diam_sup_edge u v

/-- Deleting a single edge from a simple graph, when the resulting graph remains connected, at
most doubles its diameter. -/
theorem diam_delEdge_le_two_mul_diam {V : Type*} {G : SimpleGraph V} {u v : V}
    (hdel : (delEdge G u v).Connected) :
    (delEdge G u v).diam ≤ 2 * G.diam := by
  rw [delEdge_def] at hdel ⊢
  exact SimpleGraph.Connected.diam_deleteEdges_le_two_mul_diam hdel

/-- Explicit square-root formula for the Chebyshev polynomial of the first kind `T_n(t)` when
`1 ≤ |t|`. -/
theorem eval_chebyshevT_real_eq_sqrt {t : ℝ} (ht : 1 ≤ |t|) (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval t =
      ((t + Real.sqrt (t ^ 2 - 1)) ^ n + (t - Real.sqrt (t ^ 2 - 1)) ^ n) / 2 :=
  Polynomial.Chebyshev.eval_T_real_eq_sqrt ht n

/-- Explicit square-root formula for the Chebyshev polynomial of the second kind `U_n(t)` when
`1 < |t|`. -/
theorem eval_chebyshevU_real_eq_sqrt {t : ℝ} (ht : 1 < |t|) (n : ℕ) :
    (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t =
      ((t + Real.sqrt (t ^ 2 - 1)) ^ (n + 1) - (t - Real.sqrt (t ^ 2 - 1)) ^ (n + 1)) /
        (2 * Real.sqrt (t ^ 2 - 1)) :=
  Polynomial.Chebyshev.eval_U_real_eq_sqrt ht n

private lemma strictMonoOn_chebyshev_recurrence (P : ℕ → ℝ[X])
    (hrec : ∀ k : ℕ, P (k + 2) = 2 * Polynomial.X * P (k + 1) - P k)
    (h0 : ∀ x : ℝ, (P 0).eval x = 1)
    (h1 : ∀ {x y : ℝ}, 1 < x → x < y →
      0 < (P 1).eval x - (P 0).eval x ∧ (P 1).eval x - (P 0).eval x < (P 1).eval y - (P 0).eval y)
    {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun x : ℝ ↦ (P n).eval x) (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) < x := hx
  have hstep : ∀ k : ℕ,
      (0 < (P k).eval x ∧ (P k).eval x ≤ (P k).eval y) ∧
        (0 < (P (k + 1)).eval x - (P k).eval x ∧
          (P (k + 1)).eval x - (P k).eval x < (P (k + 1)).eval y - (P k).eval y) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨by rw [h0]; norm_num, by rw [h0, h0]⟩, h1 hx1 hxy⟩
    | succ k ih =>
      rcases ih with ⟨⟨hxk_pos, hxk_le⟩, ⟨hd_pos, hd_lt⟩⟩
      have hxk1_pos : 0 < (P (k + 1)).eval x := by linarith
      have hxk1_lt : (P (k + 1)).eval x < (P (k + 1)).eval y := by linarith
      have hid : ∀ z : ℝ, (P (k + 2)).eval z - (P (k + 1)).eval z =
          2 * (z - 1) * (P (k + 1)).eval z + ((P (k + 1)).eval z - (P k).eval z) := fun z ↦ by
        rw [hrec k]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
          Polynomial.eval_X]
        ring
      refine ⟨⟨hxk1_pos, hxk1_lt.le⟩, ?_, ?_⟩
      · rw [hid x]
        have : 0 < 2 * (x - 1) * (P (k + 1)).eval x := by nlinarith
        linarith
      · rw [hid x, hid y]
        have hmul : 2 * (x - 1) * (P (k + 1)).eval x < 2 * (y - 1) * (P (k + 1)).eval y := by
          nlinarith
        linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm := hstep m
  linarith

/-- For every `1 ≤ n`, the Chebyshev polynomial of the first kind `T_n` is strictly increasing on
`(1, ∞)`. -/
theorem strictMonoOn_chebyshevT_Ioi_one {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval x) (Set.Ioi 1) :=
  strictMonoOn_chebyshev_recurrence (fun k ↦ Polynomial.Chebyshev.T ℝ (k : ℤ))
    (fun k ↦ by simp [Nat.cast_add])
    (fun x ↦ by simp)
    (fun {x y} hx1 hxy ↦ by simp; constructor <;> linarith)
    hn

/-- For every `1 ≤ n`, the Chebyshev polynomial of the second kind `U_n` is strictly increasing on
`(1, ∞)`. -/
theorem strictMonoOn_chebyshevU_Ioi_one {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun x : ℝ ↦ (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x) (Set.Ioi 1) :=
  strictMonoOn_chebyshev_recurrence (fun k ↦ Polynomial.Chebyshev.U ℝ (k : ℤ))
    (fun k ↦ by simp [Nat.cast_add])
    (fun x ↦ by simp)
    (fun {x y} hx1 hxy ↦ by simp; constructor <;> linarith)
    hn

/-- Along a pendant path `p 0, ..., p (k - 1)` in a connected finite simple graph `G`, the
principal eigenvector ratios satisfy `q (p j) / q (p 0) = U_j (λ₁ / 2)` for every `j < k`. -/
theorem pendantPath_eigenvector_ratio {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {p : ℕ → V} {k : ℕ} (hp : IsPendantPath G p k) {j : ℕ} (hj : j < k) :
    G.principalEigenvector (p j) / G.principalEigenvector (p 0) =
      (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (G.adjSpectralRadius / 2) := by
  classical
  have hq0 : G.principalEigenvector (p 0) ≠ 0 := (hG.principalEigenvector_pos (p 0)).ne'
  induction j using Nat.twoStepInduction with
  | zero =>
    simp [div_self hq0]
  | one =>
    have hnb : G.neighborFinset (p 0) = {p 1} := hp.neighborFinset_zero hj
    have hsum := hG.sum_neighborFinset_principalEigenvector (p 0)
    rw [hnb, Finset.sum_singleton] at hsum
    rw [hsum, mul_div_cancel_right₀ _ hq0]
    simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    ring
  | more m ih0 ih1 =>
    have ihm0 := ih0 (by omega)
    have ihm1 := ih1 (by omega)
    have hnb : G.neighborFinset (p (m + 1)) = {p m, p (m + 2)} :=
      hp.neighborFinset_interior (j := m + 1) (by omega) hj
    have hne : p m ≠ p (m + 2) := by
      intro heq
      have hinj := hp.injOn (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) heq
      omega
    have hsum := hG.sum_neighborFinset_principalEigenvector (p (m + 1))
    rw [hnb, Finset.sum_pair hne] at hsum
    have hsucc : G.principalEigenvector (p (m + 2)) =
        G.adjSpectralRadius * G.principalEigenvector (p (m + 1)) -
          G.principalEigenvector (p m) := by
      linarith
    have hrec : Polynomial.Chebyshev.U ℝ ((m + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.U ℝ (m : ℤ) := by
      simp [Nat.cast_add]
    rw [hrec, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, ← ihm0, ← ihm1, hsucc, sub_div, mul_div_assoc]
    ring

/-- Joint-hypothesis witness on the kite graph `kiteGraph 3 4` (`Fin 3 ⊕ Fin 3`): it is
connected, its path vertices form a pendant path of length `3`, and the principal eigenvector
ratios along the pendant path satisfy the Chebyshev `U_j(λ₁ / 2)` formula. -/
theorem pendantPath_eigenvector_ratio_kiteGraph_witness :
    let p : ℕ → Fin 3 ⊕ Fin 3 :=
      fun j ↦ if hj : j < 3 then Sum.inl ⟨j, hj⟩ else Sum.inl ⟨0, by decide⟩
    (kiteGraph 3 4).Connected ∧ IsPendantPath (kiteGraph 3 4) p 3 ∧
      (∀ j < 3, (kiteGraph 3 4).principalEigenvector (p j) /
        (kiteGraph 3 4).principalEigenvector (p 0) =
        (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval ((kiteGraph 3 4).adjSpectralRadius / 2)) := by
  intro p
  have hconn : (kiteGraph 3 4).Connected := connected_kiteGraph (by decide) (by decide)
  have hp : IsPendantPath (kiteGraph 3 4) p 3 := isPendantPath_kiteGraph (s := 4) (by decide)
  exact ⟨hconn, hp, fun j hj ↦ pendantPath_eigenvector_ratio hconn hp hj⟩

end PrincipalRatioAndChebyshev

end Papers.arxiv_2107_14421
