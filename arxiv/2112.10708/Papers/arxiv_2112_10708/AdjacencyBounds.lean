module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, James M. Murphy, Thomas
   Weighill, "Measuring Segregation via Analysis on Graphs", arXiv:2112.10708,
   https://arxiv.org/abs/2112.10708, DOI: https://doi.org/10.1137/21m1466773. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.MetropolisWalk
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Papers.arxiv_2112_10708.MoranI

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.ThreeEigenvalues
import Papers.arxiv_2112_10708.LaplacianDirichlet
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Near-Uniform Scale Insensitivity, Rayleigh Extrema, and Adjacency Bounds for Moran's $I$

Near-uniform scale insensitivity of Moran's spatial autocorrelation index $\mathcal{I}(v; W)$,
extremal and eigenspace characterizations of the symmetric Rayleigh quotient $R(v; W)$, spectral
characterizations and connectedness counterexamples for graph adjacency matrices $A$, spectral and
degree enclosures for $\mathcal{I}(X; A)$ and $\mathcal{I}(X; P)$ on general graphs, and exact
achievable intervals and connectivity/bipartiteness criteria for $d$-regular graphs, formalizing
Section 2.3, Section 3 intro, and Section 3.1 of Moon Duchin, James M. Murphy, and Thomas Weighill,
*Measuring Segregation via Analysis on Graphs* (`arXiv:2112.10708`,
`arXiv.tex`) under standard Lean axioms.

## Main declarations

- **Near-uniform scale-insensitivity & Rayleigh extrema**:
  `exists_mem_Ioo_sampleMean_eq_and_moranI_eq`, `isLeast_image_rayleighQuotient_of_isSymm`,
  `isGreatest_image_rayleighQuotient_of_isSymm`,
  `rayleighQuotient_eq_eigenvalues₀_zero_iff_of_isSymm`,
  `rayleighQuotient_eq_eigenvalues₀_last_iff_of_isSymm`.
- **Adjacency spectral facts & counterexamples**:
  `isRegularOfDegree_iff_adjMatrix_mulVec_one`, `sum_adjEigenvalues_sq_eq_card_mul_moranAvgDegree`,
  `abs_adjEigenvalues_le_maxDegree`, `adjEigenvalues_one_lt_zero_of_connected`,
  `adjSpectralRadius_eq_maxDegree_iff_exists_isRegularOfDegree_of_connected`,
  `connected_iff_adjEigenvalues_one_lt_zero_of_isRegularOfDegree`,
  `abs_adjEigenvalues_last_lt_zero_of_connected`,
  `adjEigenvalues_zero_eq_maxDegree_sum_top_fin_three_two`,
  `adjEigenvalues_one_lt_zero_sum_top_fin_three_two`,
  `abs_adjEigenvalues_last_eq_zero_cycle_four_sum_top_three`.
- **General adjacency & walk bounds and counterexamples**:
  `moranRange_adjMatrix_subset_Icc_adjEigenvalues`, `moranRange_adjMatrix_subset_Icc_maxDegree`,
  `moranRange_walkMatrix_subset_Icc_neg_adjEigenvalues_zero`,
  `moranRange_walkMatrix_subset_Icc_adjEigenvalues_of_isBipartite`,
  `moranRange_walkMatrix_subset_Icc_maxDegree`, `walkBoundGadget`, `walkBoundGadgetVec`,
  `not_isSymm_invSqrtDeg_mul_adj_mul_sqrtDeg_pathGraph_three`,
  `not_moranRange_walkMatrix_walkBoundGadget_subset_Icc`,
  `moranRange_adjMatrix_ssubset_Ioo_maxDegree_of_connected`,
  `moranRange_adjMatrix_ssubset_Ioo_of_connected_not_isBipartite`,
  `maxDegree_div_moranAvgDegree_mem_moranRange_disconnected`.
- **Regular-graph sharp bounds, walk transfer & disconnected counterexample**:
  `exists_orthonormal_adjMatrix_eigenbasis_of_isRegularOfDegree`,
  `moranRange_adjMatrix_eq_Icc_of_isRegularOfDegree`,
  `moranRange_walkMatrix_eq_Icc_of_isRegularOfDegree`,
  `adjEigenvalues_one_div_eq_one_iff_not_connected_of_isRegularOfDegree`,
  `adjEigenvalues_last_div_eq_neg_one_iff_of_isRegularOfDegree`,
  `adjEigenvalues_last_div_eq_neg_one_iff_isBipartite_of_isRegularOfDegree`,
  `neg_one_mem_moranRange_cycle_four_sum_top_three`.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2112.10708`):
- Section 2.3 (`\label{subsec:LitReview}`, lines 282–283)
- Section 3 intro (`\label{sec:SpectralGraphTheoryAndI}`, lines 294–302)
- Section 3.1 bullets (lines 305–314), `\label{lem:BoundingI}` (lines 318–348), and
  `\label{thm:ConnectedBipartite}` (lines 407–424).
-/
@[expose] public section

namespace Papers.arxiv_2112_10708

open Matrix SimpleGraph
open scoped Matrix InnerProductSpace

/-! ### 1. Near-Uniform Scale Insensitivity and Rayleigh Quotient Extrema -/

section NearUniformScaleInsensitivity
variable {V : Type*} [Fintype V]
private lemma dotProduct_self_pos {v : V → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv
/-- For every `r ∈ moranRange W`, `μ₀ : ℝ`, and `0 < ε`, some `v : V → ℝ` has `sampleMean v = μ₀`,
all entries in `(μ₀ - ε, μ₀ + ε)`, `centerVec v ≠ 0`, and `moranI W v = r`. -/
theorem exists_mem_Ioo_sampleMean_eq_and_moranI_eq {W : Matrix V V ℝ} {r : ℝ}
    (hr : r ∈ moranRange W) (μ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : V → ℝ, ProbabilityTheory.sampleMean v = μ₀ ∧ (∀ i, v i ∈ Set.Ioo (μ₀ - ε) (μ₀ + ε)) ∧
      ProbabilityTheory.centerVec v ≠ 0 ∧ moranI W v = r := by
  obtain ⟨x, hx_mem, hx_ne, rfl⟩ := mem_moranRange_iff.mp hr
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx_ne; have : Nonempty V := ⟨i₀⟩
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let M : ℝ := (∑ j : V, |x j|) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  let α : ℝ := (ε / 2) / M; have hα_pos : 0 < α := div_pos (half_pos hε) hM_pos
  let v : V → ℝ := fun i ↦ (α • x) i + μ₀
  have hmean : ProbabilityTheory.sampleMean v = μ₀ := by
    rw [ProbabilityTheory.sampleMean_apply]; simp only [v, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mem_meanZeroSubspace_iff.mp hx_mem, mul_zero,
      zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]
  have hcvec : ProbabilityTheory.centerVec v = α • x := by
    ext i; rw [ProbabilityTheory.centerVec_apply, hmean]; simp [v]
  refine ⟨v, hmean, fun i ↦ ?_, hcvec ▸ smul_ne_zero hα_pos.ne' hx_ne, ?_⟩
  · have hxi : |x i| < M := lt_add_of_le_of_pos
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)) zero_lt_one
    have habs : |α * x i| < ε := by
      rw [abs_mul, abs_of_pos hα_pos]
      linarith [mul_lt_mul_of_pos_left hxi hα_pos, div_mul_cancel₀ (ε / 2) hM_pos.ne']
    obtain ⟨hlo, hhi⟩ := abs_lt.mp habs; exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  · dsimp only [v]; rw [moranI_add_const, moranI_smul_right W hα_pos.ne' x]
end NearUniformScaleInsensitivity
section RayleighExtrema
variable {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
private lemma exists_unit_eigenvector_eigenvalues₀ (hW : W.IsSymm) (k : Fin (Fintype.card V)) :
    ∃ u : V → ℝ, u ≠ 0 ∧ u ⬝ᵥ u = 1 ∧
      W *ᵥ u = (isHermitian_iff_isSymm.mpr hW).eigenvalues₀ k • u := by
  let hH : W.IsHermitian := isHermitian_iff_isSymm.mpr hW
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let u : V → ℝ := ⇑(hH.eigenvectorBasis (e k))
  have h1 := congrArg (· ^ 2) (hH.eigenvectorBasis.orthonormal.1 (e k))
  rw [one_pow, EuclideanSpace.norm_sq_eq] at h1
  have hu_eig := hH.mulVec_eigenvectorBasis (e k); rw [hH.eigenvalues_apply_equivOfCardEq] at hu_eig
  exact ⟨u, (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero (e k)),
    by simpa [u, dotProduct, Real.norm_eq_abs, sq_abs, sq] using h1, hu_eig⟩
variable [Nonempty V]
/-- Every nonzero vector `v` satisfies `λ_min(W) ≤ rayleighQuotient W v` for symmetric `W`. -/
theorem eigenvalues₀_last_le_rayleighQuotient_of_isSymm (hW : W.IsSymm) {v : V → ℝ} (hv : v ≠ 0) :
    (isHermitian_iff_isSymm.mpr hW).eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ ≤ rayleighQuotient W v := by
  have hle := (isHermitian_iff_isSymm.mpr hW).eigenvaluesInc_zero_le_rayleighQuotient hv
  rwa [IsHermitian.eigenvaluesInc_def, show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev =
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ from Fin.ext (by simp)] at hle
/-- Every nonzero vector `v` satisfies `rayleighQuotient W v ≤ λ_max(W)` for symmetric `W`. -/
theorem rayleighQuotient_le_eigenvalues₀_zero_of_isSymm (hW : W.IsSymm) {v : V → ℝ} (hv : v ≠ 0) :
    rayleighQuotient W v ≤ (isHermitian_iff_isSymm.mpr hW).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hle := (isHermitian_iff_isSymm.mpr hW).rayleighQuotient_le_eigenvaluesInc_last hv
  rwa [IsHermitian.eigenvaluesInc_def, show (⟨Fintype.card V - 1,
    Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : Fin (Fintype.card V)).rev = ⟨0, Fintype.card_pos⟩
    from Fin.ext (by simp [Fin.val_rev]; omega)] at hle
/-- Minimum of `rayleighQuotient W` over `{v : V → ℝ | v ≠ 0}` for symmetric `W`. -/
theorem isLeast_image_rayleighQuotient_of_isSymm (hW : W.IsSymm) :
    IsLeast (rayleighQuotient W '' {v : V → ℝ | v ≠ 0})
      ((isHermitian_iff_isSymm.mpr hW).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩) := by
  obtain ⟨u, hu_ne, hu1, hu_eig⟩ := exists_unit_eigenvector_eigenvalues₀ hW _
  exact ⟨⟨u, hu_ne, by
    rw [rayleighQuotient_def, hu_eig, dotProduct_smul, smul_eq_mul, hu1, mul_one, div_one]⟩,
    fun _ ⟨_, hv_ne, hr⟩ ↦ hr ▸ eigenvalues₀_last_le_rayleighQuotient_of_isSymm hW hv_ne⟩
/-- Maximum of `rayleighQuotient W` over `{v : V → ℝ | v ≠ 0}` for symmetric `W`. -/
theorem isGreatest_image_rayleighQuotient_of_isSymm (hW : W.IsSymm) :
    IsGreatest (rayleighQuotient W '' {v : V → ℝ | v ≠ 0})
      ((isHermitian_iff_isSymm.mpr hW).eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  obtain ⟨u, hu_ne, hu1, hu_eig⟩ := exists_unit_eigenvector_eigenvalues₀ hW ⟨0, Fintype.card_pos⟩
  exact ⟨⟨u, hu_ne, by
    rw [rayleighQuotient_def, hu_eig, dotProduct_smul, smul_eq_mul, hu1, mul_one, div_one]⟩,
    fun _ ⟨_, hv_ne, hr⟩ ↦ hr ▸ rayleighQuotient_le_eigenvalues₀_zero_of_isSymm hW hv_ne⟩
/-- For `v ≠ 0` and symmetric `W`, `rayleighQuotient W v = λ_max ↔ W *ᵥ v = λ_max • v`. -/
theorem rayleighQuotient_eq_eigenvalues₀_zero_iff_of_isSymm (hW : W.IsSymm) {v : V → ℝ}
    (hv : v ≠ 0) :
    rayleighQuotient W v = (isHermitian_iff_isSymm.mpr hW).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ↔
      W *ᵥ v = (isHermitian_iff_isSymm.mpr hW).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • v := by
  rw [← hW.maxEigenvalue_eq_eigenvalues₀_zero]; have hvv : 0 < v ⬝ᵥ v := dotProduct_self_pos hv
  refine ⟨fun hray ↦ hW.mulVec_eq_maxEigenvalue_smul_of_dotProduct
    ((div_eq_iff hvv.ne').mp (rayleighQuotient_def W v ▸ hray)), fun heig ↦ ?_⟩
  rw [rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hvv.ne']
/-- For `v ≠ 0` and symmetric `W`, `rayleighQuotient W v = λ_min ↔ W *ᵥ v = λ_min • v`. -/
theorem rayleighQuotient_eq_eigenvalues₀_last_iff_of_isSymm (hW : W.IsSymm) {v : V → ℝ}
    (hv : v ≠ 0) :
    rayleighQuotient W v = (isHermitian_iff_isSymm.mpr hW).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ ↔
      W *ᵥ v = (isHermitian_iff_isSymm.mpr hW).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ • v := by
  let hH : W.IsHermitian := isHermitian_iff_isSymm.mpr hW
  have h1 := hH.eigenvalues₀_neg ⟨0, Fintype.card_pos⟩
  rw [show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev =
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ from Fin.ext (by simp)] at h1
  have htop := rayleighQuotient_eq_eigenvalues₀_zero_iff_of_isSymm hW.neg hv
  rwa [rayleighQuotient_neg_matrix, h1, neg_inj, neg_mulVec, neg_smul, neg_inj] at htop
end RayleighExtrema

/-! ### 2. Adjacency Spectral Facts and Connectedness Counterexamples -/

section AdjacencySpectralFacts
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- `G` is `d`-regular iff `1 : V → ℝ` is an eigenvector of `G.adjMatrix ℝ` with eigenvalue `d`. -/
theorem isRegularOfDegree_iff_adjMatrix_mulVec_one (d : ℕ) :
    G.IsRegularOfDegree d ↔ G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
  refine ⟨fun hreg ↦ by ext u; simp [hreg u], fun heig u ↦ Nat.cast_injective (R := ℝ) ?_⟩
  simpa only [show (1 : V → ℝ) = Function.const V 1 from rfl, adjMatrix_mulVec_const_apply,
    mul_one, Pi.smul_apply, Function.const_apply, smul_eq_mul] using congr_fun heig u
/-- `∑ i, G.adjEigenvalues i ^ 2 = Fintype.card V * moranAvgDegree (G.adjMatrix ℝ)`. -/
theorem sum_adjEigenvalues_sq_eq_card_mul_moranAvgDegree [DecidableEq V] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 =
      (Fintype.card V : ℝ) * moranAvgDegree (G.adjMatrix ℝ) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [Fintype.card_eq_zero]
  · rw [G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset, moranAvgDegree_adjMatrix G,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
/-- Every real adjacency eigenvalue of `G` satisfies `|G.adjEigenvalues i| ≤ G.maxDegree`. -/
theorem abs_adjEigenvalues_le_maxDegree [DecidableEq V] (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ (G.maxDegree : ℝ) :=
  (G.abs_adjEigenvalues_le_adjSpectralRadius i).trans G.adjSpectralRadius_le_maxDegree
/-- Every real adjacency eigenvalue of `G` is at most `(G.maxDegree : ℝ)`. -/
theorem adjEigenvalues_le_maxDegree [DecidableEq V] (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i ≤ (G.maxDegree : ℝ) :=
  (le_abs_self _).trans (abs_adjEigenvalues_le_maxDegree G i)
/-- Every real adjacency eigenvalue of `G` is at least `-(G.maxDegree : ℝ)`. -/
theorem neg_maxDegree_le_adjEigenvalues [DecidableEq V] (i : Fin (Fintype.card V)) :
    -(G.maxDegree : ℝ) ≤ G.adjEigenvalues i :=
  neg_le.mp ((neg_le_abs _).trans (abs_adjEigenvalues_le_maxDegree G i))
end AdjacencySpectralFacts
section ConnectedAdjacencySpectralFacts
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
private lemma maxDegree_eq_of_isRegularOfDegree_local [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) : G.maxDegree = d := by
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex; rw [hu, hreg u]
/-- On a nonempty vertex set, `G.IsRegularOfDegree d → moranAvgDegree (G.adjMatrix ℝ) = d`. -/
theorem moranAvgDegree_adjMatrix_of_isRegularOfDegree [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) : moranAvgDegree (G.adjMatrix ℝ) = (d : ℝ) := by
  rw [moranAvgDegree_eq_sampleMean_moranDegree, show moranDegree (G.adjMatrix ℝ) =
    fun _ ↦ (d : ℝ) from funext fun u ↦ (moranDegree_adjMatrix G u).trans (by simp [hreg u]),
    ProbabilityTheory.sampleMean_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
/-- On a nonempty vertex set, `G.IsRegularOfDegree d → G.adjSpectralRadius = G.maxDegree`. -/
theorem adjSpectralRadius_eq_maxDegree_of_isRegularOfDegree [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) : G.adjSpectralRadius = (G.maxDegree : ℝ) := by
  rw [hreg.adjSpectralRadius_eq, maxDegree_eq_of_isRegularOfDegree_local hreg]
/-- For connected `G`, `G.adjSpectralRadius = G.maxDegree ↔ G.IsRegularOfDegree G.maxDegree`. -/
theorem adjSpectralRadius_eq_maxDegree_iff_isRegularOfDegree_of_connected (hG : G.Connected) :
    G.adjSpectralRadius = (G.maxDegree : ℝ) ↔ G.IsRegularOfDegree G.maxDegree := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun heq ↦ ?_, fun hreg ↦ adjSpectralRadius_eq_maxDegree_of_isRegularOfDegree hreg⟩
  obtain ⟨v, hv_pos, -, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  obtain ⟨u₀, -, hu₀_max⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hv_u₀_pos : 0 < v u₀ := hv_pos u₀
  have hstep {u : V} (hvu : v u = v u₀) :
      G.degree u = G.maxDegree ∧ ∀ w, G.Adj u w → v w = v u₀ := by
    have hrow := congr_fun heig u
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, heq, hvu] at hrow
    have hsum_le : ∑ w ∈ G.neighborFinset u, v w ≤ (G.degree u : ℝ) * v u₀ :=
      (Finset.sum_le_sum fun w _ ↦ hu₀_max w (Finset.mem_univ w)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree])
    have hdeg_eq : (G.degree u : ℝ) = (G.maxDegree : ℝ) := mul_right_cancel₀ hv_u₀_pos.ne'
      (le_antisymm (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree u))
        hv_u₀_pos.le) (hrow ▸ hsum_le))
    refine ⟨Nat.cast_injective hdeg_eq, fun w hadj ↦ ?_⟩
    have hdiff0 : ∑ z ∈ G.neighborFinset u, (v u₀ - v z) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree,
        hdeg_eq, hrow, sub_self]
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦
      sub_nonneg.mpr (hu₀_max z (Finset.mem_univ z))).mp hdiff0 w
        ((G.mem_neighborFinset u w).mpr hadj)]
  have hreach {a x : V} (hr : G.Reachable a x) (ha : v a = v u₀) : v x = v u₀ := by
    obtain ⟨p⟩ := hr; induction p with
    | nil => exact ha | @cons _ c _ hadj _ ih => exact ih ((hstep ha).2 c hadj)
  exact fun x ↦ (hstep (hreach (hG.preconnected u₀ x) rfl)).1
/-- For connected `G`, `G.adjSpectralRadius = G.maxDegree ↔ ∃ d, G.IsRegularOfDegree d`. -/
theorem adjSpectralRadius_eq_maxDegree_iff_exists_isRegularOfDegree_of_connected
    (hG : G.Connected) :
    G.adjSpectralRadius = (G.maxDegree : ℝ) ↔ ∃ d, G.IsRegularOfDegree d := by
  have : Nonempty V := hG.nonempty
  rw [adjSpectralRadius_eq_maxDegree_iff_isRegularOfDegree_of_connected hG]
  exact ⟨fun hreg ↦ ⟨G.maxDegree, hreg⟩,
    fun ⟨_, hreg⟩ ↦ maxDegree_eq_of_isRegularOfDegree_local hreg ▸ hreg⟩
/-- Every connected irregular graph satisfies `G.adjSpectralRadius < G.maxDegree`. -/
theorem adjSpectralRadius_lt_maxDegree_of_connected_not_regular (hG : G.Connected)
    (hirreg : ¬ ∃ d, G.IsRegularOfDegree d) : G.adjSpectralRadius < (G.maxDegree : ℝ) :=
  G.adjSpectralRadius_le_maxDegree.lt_of_ne
    (mt (adjSpectralRadius_eq_maxDegree_iff_exists_isRegularOfDegree_of_connected hG).mp hirreg)
/-- For connected `G` on `2 ≤ |V|` vertices, `G.adjEigenvalues 1 < G.adjEigenvalues 0`. -/
theorem adjEigenvalues_one_lt_zero_of_connected [DecidableEq V] (hcard : 2 ≤ Fintype.card V)
    (hG : G.Connected) : G.adjEigenvalues ⟨1, by omega⟩ < G.adjEigenvalues ⟨0, by omega⟩ := by
  have : Nonempty V := hG.nonempty
  refine (G.adjEigenvalues_antitone (by simp)).lt_of_ne fun heq ↦ ?_
  have h0_eq : G.adjEigenvalues ⟨0, by omega⟩ = G.adjSpectralRadius :=
    G.adjSpectralRadius_eq_adjEigenvalues_zero.symm
  have hmult := G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues G.adjSpectralRadius ▸
    hG.eigenvalueMultiplicity_adjSpectralRadius
  have hgt : 1 < (Finset.univ.filter fun i ↦ G.adjEigenvalues i = G.adjSpectralRadius).card :=
    Finset.one_lt_card_iff.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_eq⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans h0_eq⟩, by simp⟩
  omega
/-- On a `d`-regular graph (`2 ≤ |V|`), `G.Connected ↔ G.adjEigenvalues 1 < G.adjEigenvalues 0`. -/
theorem connected_iff_adjEigenvalues_one_lt_zero_of_isRegularOfDegree [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.Connected ↔ G.adjEigenvalues ⟨1, by omega⟩ < G.adjEigenvalues ⟨0, by omega⟩ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hlap0 := G.ascLapEigenvalue_zero
  rw [ascLapEigenvalue_eq_sub_adjEigenvalues_of_isRegularOfDegree hreg] at hlap0
  rw [← algebraicConnectivity_pos_iff_connected, ← G.ascLapEigenvalue_one_eq_algebraicConnectivity,
    ascLapEigenvalue_eq_sub_adjEigenvalues_of_isRegularOfDegree hreg]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- For connected non-bipartite `G`, `|G.adjEigenvalues (|V| - 1)| < G.adjEigenvalues 0`. -/
theorem abs_adjEigenvalues_last_lt_zero_of_connected [DecidableEq V] (hG : G.Connected)
    (hnb : ¬ G.IsBipartite) : |G.adjEigenvalues
      ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hG.nonempty) zero_lt_one⟩| <
      G.adjEigenvalues ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ := by
  have : Nonempty V := hG.nonempty; have : Nontrivial V := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    exact hnb ⟨Coloring.mk (fun _ ↦ (0 : Fin 2))
      fun {u w} hadj ↦ (G.ne_of_adj hadj (Subsingleton.elim u w)).elim⟩
  let i_last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hlo : -G.adjEigenvalues ⟨0, Fintype.card_pos⟩ < G.adjEigenvalues i_last :=
    G.adjSpectralRadius_eq_adjEigenvalues_zero ▸ hG.neg_adjSpectralRadius_lt_adjEigenvalues_last hnb
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hle : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ i_last := by
    simp only [i_last, Fin.le_def]; omega
  exact abs_lt.mpr ⟨hlo,
    (G.adjEigenvalues_antitone hle).trans_lt (adjEigenvalues_one_lt_zero_of_connected hcard hG)⟩
end ConnectedAdjacencySpectralFacts
section AdjacencyBulletCounterexamples
private lemma degree_eq_card_filter_adj {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (u : U) [Fintype (H.neighborSet u)] :
    H.degree u = (Finset.univ.filter (H.Adj u)).card := by
  rw [← H.card_neighborFinset_eq_degree]; congr 1; ext w
  rw [H.mem_neighborFinset, Finset.mem_filter]; simp
private lemma maxDegree_eq_of_filter {U : Type*} [Fintype U] [Nonempty U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (u₀ : U) (d : ℕ) (h₀ : d ≤ (Finset.univ.filter (H.Adj u₀)).card)
    (hle : ∀ u, (Finset.univ.filter (H.Adj u)).card ≤ d) : H.maxDegree = d := by
  refine le_antisymm ?_
    (h₀.trans (by simpa [degree_eq_card_filter_adj] using H.degree_le_maxDegree u₀))
  obtain ⟨u, hu⟩ := H.exists_maximal_degree_vertex; rw [hu, degree_eq_card_filter_adj]; exact hle u
private lemma not_regular_of_filter {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] [H.LocallyFinite] (u₁ u₂ : U)
    (hne : (Finset.univ.filter (H.Adj u₁)).card ≠ (Finset.univ.filter (H.Adj u₂)).card) :
    ¬ ∃ d, H.IsRegularOfDegree d := fun ⟨_, hreg⟩ ↦ by
  have h1 := hreg u₁; have h2 := hreg u₂; rw [degree_eq_card_filter_adj] at h1 h2
  exact hne (h1.trans h2.symm)
private lemma rayleighQuotient_adjMatrix_of_int_eig {U : Type*} [Fintype U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (wZ : U → ℤ) (k : ℤ) (u₀ : U) (heigZ : H.adjMatrix ℤ *ᵥ wZ = k • wZ)
    (hneZ : wZ u₀ ≠ 0) : let w : U → ℝ := fun u ↦ (wZ u : ℝ)
    w ≠ 0 ∧ rayleighQuotient (H.adjMatrix ℝ) w = (k : ℝ) ∧
      (∑ u, wZ u = 0 → w ∈ meanZeroSubspace U) := by
  intro w; have hw_ne : w ≠ 0 := fun h0 ↦ hneZ (Int.cast_eq_zero.mp (congr_fun h0 u₀))
  have hw_eig : H.adjMatrix ℝ *ᵥ w = (k : ℝ) • w := funext fun u ↦ by
    simpa [Matrix.mulVec, dotProduct, adjMatrix_apply, w] using
      congrArg (Int.cast (R := ℝ)) (congr_fun heigZ u)
  have hww : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  refine ⟨hw_ne, ?_, fun hsum ↦ by
    rw [mem_meanZeroSubspace_iff]; dsimp only [w]; exact_mod_cast hsum⟩
  rw [rayleighQuotient_def, hw_eig, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ hww.ne']
private lemma sum_top_fin_three_two_props :
    let G := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))
    (∀ u, 0 < G.degree u) ∧ G.maxDegree = 2 ∧ G.adjEigenvalues ⟨0, by decide⟩ = 2 ∧
      G.adjEigenvalues ⟨1, by decide⟩ < G.adjEigenvalues ⟨0, by decide⟩ ∧
      ¬ ∃ d, G.IsRegularOfDegree d := by
  intro G
  have hmax : G.maxDegree = 2 := maxDegree_eq_of_filter G (.inl 0) 2 (by decide) (by decide)
  obtain ⟨hw_ne, hw_ray, -⟩ := rayleighQuotient_adjMatrix_of_int_eig G (Sum.elim 1 0) 2 (.inl 0)
    (by decide) (by decide)
  have h0 : G.adjEigenvalues ⟨0, by decide⟩ = 2 := le_antisymm
    (by simpa [hmax] using adjEigenvalues_le_maxDegree G ⟨0, by decide⟩)
    (by simpa only [adjEigenvalues_def, hw_ray, Int.cast_ofNat] using
      rayleighQuotient_le_eigenvalues₀_zero_of_isSymm (G.isSymm_adjMatrix (α := ℝ)) hw_ne)
  have hlt : G.adjEigenvalues ⟨1, by decide⟩ < G.adjEigenvalues ⟨0, by decide⟩ := by
    refine (G.adjEigenvalues_antitone (by simp)).lt_of_ne fun h10 ↦ ?_
    have h1 : G.adjEigenvalues ⟨1, by decide⟩ = 2 := h10.trans h0
    let e5 : Fin 5 ≃ Fin (Fintype.card (Fin 3 ⊕ Fin 2)) := finCongr (by decide)
    have htr := G.sum_adjEigenvalues_eq_zero; have hsq := G.sum_adjEigenvalues_sq_eq_sum_degrees
    simp_rw [degree_eq_card_filter_adj] at hsq
    have hdeg : (∑ v : Fin 3 ⊕ Fin 2, ((Finset.univ.filter (G.Adj v)).card : ℝ)) = 8 := by
      exact_mod_cast (by decide : (∑ v : Fin 3 ⊕ Fin 2, (Finset.univ.filter (G.Adj v)).card) = 8)
    rw [← Equiv.sum_comp e5, Fin.sum_univ_five] at htr hsq
    have he0 : e5 0 = ⟨0, by decide⟩ := rfl; have he1 : e5 1 = ⟨1, by decide⟩ := rfl
    rw [hdeg, he0, he1, h0, h1] at hsq; rw [he0, he1, h0, h1] at htr
    set x₂ := G.adjEigenvalues (e5 2); set x₃ := G.adjEigenvalues (e5 3)
    set x₄ := G.adjEigenvalues (e5 4)
    have hnn : 0 ≤ (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₃ - x₄) ^ 2 := by positivity
    have hid : (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₃ - x₄) ^ 2 =
        3 * (x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) - (x₂ + x₃ + x₄) ^ 2 := by ring
    linarith [show (x₂ + x₃ + x₄) ^ 2 = 16 by linear_combination (x₂ + x₃ + x₄ - 4) * htr]
  exact ⟨fun u ↦ by rw [degree_eq_card_filter_adj]; revert u; decide, hmax, h0, hlt,
    not_regular_of_filter G (.inl 0) (.inr 0) (by decide)⟩
/-- Disconnected witness for $\lambda_1 = d_{\max}$ without regularity: $G = K_3 \sqcup K_2$. -/
theorem adjEigenvalues_zero_eq_maxDegree_sum_top_fin_three_two :
    let G := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))
    (∀ u, 0 < G.degree u) ∧ G.adjEigenvalues ⟨0, by decide⟩ = (G.maxDegree : ℝ) ∧
      ¬ ∃ d, G.IsRegularOfDegree d := by
  obtain ⟨hpos, hmax, h0, -, hirreg⟩ := sum_top_fin_three_two_props
  exact ⟨hpos, by rw [h0, hmax]; norm_num, hirreg⟩
/-- Disconnected irregular witness $K_3 \sqcup K_2$ with $\lambda_2 < \lambda_1$. -/
theorem adjEigenvalues_one_lt_zero_sum_top_fin_three_two :
    let G := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2))
    (∀ u, 0 < G.degree u) ∧ G.adjEigenvalues ⟨1, by decide⟩ < G.adjEigenvalues ⟨0, by decide⟩ ∧
      ¬ G.Connected :=
  ⟨sum_top_fin_three_two_props.1, sum_top_fin_three_two_props.2.2.2.1, not_connected_sum⟩
private lemma cycle_four_sum_top_three_props :
    let G := cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 3))
    G.IsRegularOfDegree 2 ∧ ¬ G.IsBipartite ∧ G.adjEigenvalues ⟨0, by decide⟩ = 2 ∧
      G.adjEigenvalues ⟨6, by decide⟩ = -2 ∧ (-1 : ℝ) ∈ moranRange (G.adjMatrix ℝ) := by
  intro G; have hreg_any (inst : G.LocallyFinite) : @IsRegularOfDegree _ G inst 2 := fun u ↦ by
    rw [degree_eq_card_filter_adj]; revert u; decide
  have h0 : G.adjEigenvalues ⟨0, by decide⟩ = 2 := by
    simpa using G.adjSpectralRadius_eq_adjEigenvalues_zero.symm.trans
      (hreg_any _).adjSpectralRadius_eq
  let wZ : Fin 4 ⊕ Fin 3 → ℤ := Sum.elim ![(1 : ℤ), -1, 1, -1] 0
  obtain ⟨hw_ne, hw_ray, hw_mz⟩ := rayleighQuotient_adjMatrix_of_int_eig G wZ (-2) (.inl 0)
    (by decide) (by decide)
  have hw_mem := hw_mz (by decide)
  have hidx : (⟨6, by decide⟩ : Fin (Fintype.card (Fin 4 ⊕ Fin 3))) =
      ⟨Fintype.card (Fin 4 ⊕ Fin 3) - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ :=
    Fin.ext (by decide)
  have h6 : G.adjEigenvalues ⟨6, by decide⟩ = -2 := le_antisymm
    (by rw [hidx, adjEigenvalues_def]; simpa [hw_ray] using
      eigenvalues₀_last_le_rayleighQuotient_of_isSymm (G.isSymm_adjMatrix (α := ℝ)) hw_ne)
    (by simpa [maxDegree_eq_of_isRegularOfDegree_local (hreg_any _)] using
      neg_maxDegree_le_adjEigenvalues G _)
  refine ⟨hreg_any _, fun hbip ↦ not_colorable_two_top_fin_three (Colorable.of_sum_right hbip),
    h0, h6, fun u ↦ (wZ u : ℝ), hw_mem, hw_ne, ?_⟩
  rw [moranI_eq_div_moranAvgDegree_mul_rayleighQuotient,
    centerVec_eq_self_of_mem_meanZeroSubspace hw_mem, hw_ray,
    moranAvgDegree_adjMatrix_of_isRegularOfDegree (hreg_any _)]; norm_num
/-- Disconnected $2$-regular non-bipartite witness $G = C_4 \sqcup K_3$ with `|λ_7| = λ_1`. -/
theorem abs_adjEigenvalues_last_eq_zero_cycle_four_sum_top_three :
    let G := cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 3))
    G.IsRegularOfDegree 2 ∧ ¬ G.IsBipartite ∧
      |G.adjEigenvalues ⟨6, by decide⟩| = G.adjEigenvalues ⟨0, by decide⟩ := by
  obtain ⟨hreg, hnb, h0, h6, -⟩ := cycle_four_sum_top_three_props
  exact ⟨hreg, hnb, by rw [h6, h0]; norm_num⟩
end AdjacencyBulletCounterexamples

/-! ### 3. General Adjacency and Walk Bounds and Counterexamples -/

section GeneralAdjacencyAndWalkBounds
variable {V : Type*} [Fintype V]
/-- `0 < moranAvgDegree (G.adjMatrix ℝ)` holds if and only if `G.edgeFinset.Nonempty`. -/
theorem moranAvgDegree_adjMatrix_pos_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < moranAvgDegree (G.adjMatrix ℝ) ↔ G.edgeFinset.Nonempty := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [Subsingleton.elim (G.adjMatrix ℝ) 0, Finset.eq_empty_of_isEmpty G.edgeFinset]
  · rw [moranAvgDegree_adjMatrix G, div_pos_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos),
      mul_pos_iff_of_pos_left zero_lt_two, Nat.cast_pos, Finset.card_pos]
/-- Positive-denominator guard: `G.edgeFinset.Nonempty → 0 < moranAvgDegree (G.adjMatrix ℝ)`. -/
theorem moranAvgDegree_adjMatrix_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (he : G.edgeFinset.Nonempty) : 0 < moranAvgDegree (G.adjMatrix ℝ) :=
  (moranAvgDegree_adjMatrix_pos_iff G).mpr he
variable [Nonempty V]
/-- Adjacency eigenvalue enclosure: `moranRange (G.adjMatrix ℝ) ⊆ [λ_n / d_avg, λ_1 / d_avg]`. -/
theorem moranRange_adjMatrix_subset_Icc_adjEigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : moranRange (G.adjMatrix ℝ) ⊆ Set.Icc
      (G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ /
        moranAvgDegree (G.adjMatrix ℝ))
      (G.adjEigenvalues ⟨0, Fintype.card_pos⟩ / moranAvgDegree (G.adjMatrix ℝ)) := by
  rintro r ⟨x, hx_mem, hx_ne, rfl⟩
  rw [moranI_eq_div_moranAvgDegree_mul_rayleighQuotient,
    centerVec_eq_self_of_mem_meanZeroSubspace hx_mem]
  have hd_nn := moranAvgDegree_nonneg (G.adjMatrix ℝ)
  exact ⟨div_le_div_of_nonneg_right (by simpa only [adjEigenvalues_def] using
      eigenvalues₀_last_le_rayleighQuotient_of_isSymm (G.isSymm_adjMatrix (α := ℝ)) hx_ne) hd_nn,
    div_le_div_of_nonneg_right (by simpa only [adjEigenvalues_def] using
      rayleighQuotient_le_eigenvalues₀_zero_of_isSymm (G.isSymm_adjMatrix (α := ℝ)) hx_ne) hd_nn⟩
/-- `[λ_n / d_avg, λ_1 / d_avg] ⊆ [-d_max / d_avg, d_max / d_avg]`. -/
theorem Icc_adjEigenvalues_div_moranAvgDegree_subset_Icc_maxDegree [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Set.Icc (G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ /
        moranAvgDegree (G.adjMatrix ℝ))
      (G.adjEigenvalues ⟨0, Fintype.card_pos⟩ / moranAvgDegree (G.adjMatrix ℝ)) ⊆
      Set.Icc (-(G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ))
        ((G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ)) :=
  Set.Icc_subset_Icc
    (div_le_div_of_nonneg_right (neg_maxDegree_le_adjEigenvalues G _)
      (moranAvgDegree_nonneg _))
    (div_le_div_of_nonneg_right (adjEigenvalues_le_maxDegree G _) (moranAvgDegree_nonneg _))
/-- Adjacency degree enclosure: `moranRange (G.adjMatrix ℝ) ⊆ [-d_max / d_avg, d_max / d_avg]`. -/
theorem moranRange_adjMatrix_subset_Icc_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    moranRange (G.adjMatrix ℝ) ⊆ Set.Icc
      (-(G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ))
      ((G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ)) := by
  classical
  exact (moranRange_adjMatrix_subset_Icc_adjEigenvalues G).trans
    (Icc_adjEigenvalues_div_moranAvgDegree_subset_Icc_maxDegree G)
/-- Positive-denominator guard: `(∀ u, 0 < G.degree u) → 0 < G.minDegree` on `[Nonempty V]`. -/
theorem minDegree_pos_of_forall_degree_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ u, 0 < G.degree u) : 0 < G.minDegree := by
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex; rw [hu]; exact hdeg u
private lemma abs_dotProduct_walkMatrix_mulVec_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ u, 0 < G.degree u) (x : V → ℝ) :
    |x ⬝ᵥ (G.walkMatrix *ᵥ x)| ≤ (G.adjSpectralRadius / (G.minDegree : ℝ)) * (x ⬝ᵥ x) := by
  classical
  have hdmin_pos : (0 : ℝ) < (G.minDegree : ℝ) :=
    Nat.cast_pos.mpr (minDegree_pos_of_forall_degree_pos hdeg)
  have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (x u)
  let y : V → ℝ := fun u ↦ x u / (G.degree u : ℝ)
  have hwalk_eq : x ⬝ᵥ (G.walkMatrix *ᵥ x) = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, walkMatrix_apply, y]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let ye : EuclideanSpace ℝ V := WithLp.toLp 2 y
  let ze : EuclideanSpace ℝ V := WithLp.toLp 2 (G.adjMatrix ℝ *ᵥ x)
  have hcs : |y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)| ≤ ‖ye‖ * ‖ze‖ := by
    have hinner : ⟪ye, ze⟫_ℝ = y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact hinner ▸ abs_real_inner_le_norm ye ze
  have hye_le : ‖ye‖ ≤ Real.sqrt (x ⬝ᵥ x) / (G.minDegree : ℝ) := by
    have hye_sq : ‖ye‖ ^ 2 = ∑ u : V, (y u) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [ye, Real.norm_eq_abs, sq_abs]
    have hxx_div : (x ⬝ᵥ x) / (G.minDegree : ℝ) ^ 2 =
        ∑ u : V, x u ^ 2 / (G.minDegree : ℝ) ^ 2 := by simp [dotProduct, sq, Finset.sum_div]
    refine le_of_sq_le_sq ?_ (div_nonneg (Real.sqrt_nonneg _) hdmin_pos.le)
    rw [div_pow, Real.sq_sqrt hxx_nn, hye_sq, hxx_div]
    refine Finset.sum_le_sum fun u _ ↦ ?_; dsimp only [y]; rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hdmin_pos 2)
      (pow_le_pow_left₀ hdmin_pos.le (Nat.cast_le.mpr (G.minDegree_le_degree u)) 2)
  have hze_le : ‖ze‖ ≤ G.adjSpectralRadius * Real.sqrt (x ⬝ᵥ x) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg G.adjSpectralRadius_nonneg (Real.sqrt_nonneg _))
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hxx_nn]
    simpa [ze, dotProduct, Real.norm_eq_abs, sq_abs, sq] using
      G.dotProduct_adjMatrix_mulVec_self_le_adjSpectralRadius_sq x
  calc |x ⬝ᵥ (G.walkMatrix *ᵥ x)| = |y ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)| := by rw [hwalk_eq]
    _ ≤ ‖ye‖ * ‖ze‖ := hcs
    _ ≤ (Real.sqrt (x ⬝ᵥ x) / (G.minDegree : ℝ)) * (G.adjSpectralRadius * Real.sqrt (x ⬝ᵥ x)) :=
        mul_le_mul hye_le hze_le (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hdmin_pos.le)
    _ = (G.adjSpectralRadius / (G.minDegree : ℝ)) * (x ⬝ᵥ x) := by
        rw [div_mul_eq_mul_div, mul_comm (Real.sqrt (x ⬝ᵥ x)), mul_assoc,
          Real.mul_self_sqrt hxx_nn, mul_div_right_comm]
/-- Walk-matrix spectral enclosure: `moranRange G.walkMatrix ⊆ [-λ_1 / d_min, λ_1 / d_min]`. -/
theorem moranRange_walkMatrix_subset_Icc_neg_adjEigenvalues_zero [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ u, 0 < G.degree u) : moranRange G.walkMatrix ⊆
      Set.Icc (-G.adjEigenvalues ⟨0, Fintype.card_pos⟩ / (G.minDegree : ℝ))
        (G.adjEigenvalues ⟨0, Fintype.card_pos⟩ / (G.minDegree : ℝ)) := by
  rintro r ⟨x, hx_mem, hx_ne, rfl⟩
  rw [moranI_of_mem_rowStochastic (G.walkMatrix_mem_rowStochastic hdeg),
    centerVec_eq_self_of_mem_meanZeroSubspace hx_mem, neg_div]
  have hxx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx_ne
  refine abs_le.mp ?_; rw [abs_div, abs_of_pos hxx_pos, div_le_iff₀ hxx_pos,
    ← G.adjSpectralRadius_eq_adjEigenvalues_zero]
  exact abs_dotProduct_walkMatrix_mulVec_le hdeg x
/-- Bipartite walk-matrix spectral enclosure: `moranRange P ⊆ [λ_n / d_min, λ_1 / d_min]`. -/
theorem moranRange_walkMatrix_subset_Icc_adjEigenvalues_of_isBipartite [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (hdeg : ∀ u, 0 < G.degree u) :
    moranRange G.walkMatrix ⊆ Set.Icc
      (G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ /
        (G.minDegree : ℝ)) (G.adjEigenvalues ⟨0, Fintype.card_pos⟩ / (G.minDegree : ℝ)) := by
  have hrev : G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ =
      -G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
    simpa [Fin.rev] using hbip.adjEigenvalues_rev ⟨0, Fintype.card_pos⟩
  rw [hrev]; exact moranRange_walkMatrix_subset_Icc_neg_adjEigenvalues_zero hdeg
/-- Universal walk-matrix degree enclosure: `moranRange P ⊆ [-d_max / d_min, d_max / d_min]`. -/
theorem moranRange_walkMatrix_subset_Icc_maxDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ u, 0 < G.degree u) : moranRange G.walkMatrix ⊆
      Set.Icc (-(G.maxDegree : ℝ) / (G.minDegree : ℝ)) ((G.maxDegree : ℝ) / (G.minDegree : ℝ)) := by
  classical
  have hd_nn : (0 : ℝ) ≤ (G.minDegree : ℝ) := Nat.cast_nonneg _
  have hle := adjEigenvalues_le_maxDegree G ⟨0, Fintype.card_pos⟩
  exact (moranRange_walkMatrix_subset_Icc_neg_adjEigenvalues_zero hdeg).trans
    (Set.Icc_subset_Icc (div_le_div_of_nonneg_right (neg_le_neg hle) hd_nn)
      (div_le_div_of_nonneg_right hle hd_nn))
end GeneralAdjacencyAndWalkBounds
section WalkBoundCounterexamples
/-- Non-symmetry witness on `pathGraph 3`: `D^{-1/2} A D^{1/2}` is not symmetric. -/
theorem not_isSymm_invSqrtDeg_mul_adj_mul_sqrtDeg_pathGraph_three :
    ¬ ((pathGraph 3).invSqrtDegMatrix * (pathGraph 3).adjMatrix ℝ *
        (pathGraph 3).sqrtDegMatrix).IsSymm := fun hsymm ↦ by
  have hd0 : (pathGraph 3).degree 0 = 1 := by decide
  have hd1 : (pathGraph 3).degree 1 = 2 := by decide
  have hadj01 : (pathGraph 3).Adj 0 1 := by decide
  have hadj10 : (pathGraph 3).Adj 1 0 := by decide
  have hentry := hsymm.apply 0 1; simp only [(pathGraph 3).invSqrtDegMatrix_def,
    (pathGraph 3).sqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul, adjMatrix_apply,
    hadj01, hadj10, ↓reduceIte, hd0, hd1, Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, inv_one,
    one_mul, mul_one] at hentry
  have hmul := congrArg (· * Real.sqrt 2) hentry
  rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', Real.mul_self_sqrt zero_le_two] at hmul
  norm_num at hmul
/-- Vertex type `Unit ⊕ Fin 25 ⊕ (Fin 25 × Fin 500)` of the line-graph tree gadget. -/
abbrev WalkBoundGadgetVert : Type := Unit ⊕ Fin 25 ⊕ (Fin 25 × Fin 500)
/-- Connected irregular non-bipartite line-graph tree gadget on `WalkBoundGadgetVert`. -/
def walkBoundGadget : SimpleGraph WalkBoundGadgetVert where
  Adj u w := match u, w with
    | .inl (), .inr (.inl _) | .inr (.inl _), .inl () => True
    | .inr (.inl i), .inr (.inl i') => i ≠ i'
    | .inr (.inl i), .inr (.inr p) => i = p.1 | .inr (.inr p), .inr (.inl i) => p.1 = i
    | .inr (.inr p), .inr (.inr p') => p.1 = p'.1 ∧ p.2 ≠ p'.2 | _, _ => False
  symm := ⟨fun u w h ↦ by
    rcases u with ⟨⟩ | (i | p) <;> rcases w with ⟨⟩ | (i' | p') <;>
      first | exact h | exact Ne.symm h | exact Eq.symm h | exact ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun u h ↦ by rcases u with ⟨⟩ | (i | p) <;> simp at h⟩
lemma walkBoundGadget_def : walkBoundGadget.Adj = fun u w ↦ match u, w with
    | .inl (), .inr (.inl _) | .inr (.inl _), .inl () => True
    | .inr (.inl i), .inr (.inl i') => i ≠ i'
    | .inr (.inl i), .inr (.inr p) => i = p.1 | .inr (.inr p), .inr (.inl i) => p.1 = i
    | .inr (.inr p), .inr (.inr p') => p.1 = p'.1 ∧ p.2 ≠ p'.2 | _, _ => False := rfl
@[simp, grind =] theorem walkBoundGadget_adj (u w : WalkBoundGadgetVert) :
    walkBoundGadget.Adj u w ↔ match u, w with
      | .inl (), .inr (.inl _) | .inr (.inl _), .inl () => True
      | .inr (.inl i), .inr (.inl i') => i ≠ i'
      | .inr (.inl i), .inr (.inr p) => i = p.1 | .inr (.inr p), .inr (.inl i) => p.1 = i
      | .inr (.inr p), .inr (.inr p') => p.1 = p'.1 ∧ p.2 ≠ p'.2 | _, _ => False := Iff.rfl
/-- Decidable adjacency instance for `walkBoundGadget`. -/
instance instDecidableRelWalkBoundGadgetAdj : DecidableRel walkBoundGadget.Adj
  | .inl (), .inl () | .inl (), .inr (.inr _) | .inr (.inr _), .inl () => isFalse not_false
  | .inl (), .inr (.inl _) | .inr (.inl _), .inl () => isTrue trivial
  | .inr (.inl i), .inr (.inl i') => inferInstanceAs (Decidable (i ≠ i'))
  | .inr (.inl i), .inr (.inr p) => inferInstanceAs (Decidable (i = p.1))
  | .inr (.inr p), .inr (.inl i) => inferInstanceAs (Decidable (p.1 = i))
  | .inr (.inr p), .inr (.inr p') => inferInstanceAs (Decidable (p.1 = p'.1 ∧ p.2 ≠ p'.2))
private lemma sum_walkBoundGadgetVert {M : Type*} [AddCommMonoid M] (f : WalkBoundGadgetVert → M) :
    (∑ u : WalkBoundGadgetVert, f u) = f (.inl ()) + (∑ i : Fin 25, f (.inr (.inl i))) +
      ∑ i : Fin 25, ∑ j : Fin 500, f (.inr (.inr (i, j))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_prod_type,
    add_assoc]
private lemma sum_ite_ne_fin {n : ℕ} {M : Type*} [AddCommGroup M] (i : Fin n) (g : Fin n → M) :
    (∑ i' : Fin n, if i ≠ i' then g i' else 0) = (∑ i' : Fin n, g i') - g i := by
  have h1 := (Finset.add_sum_erase Finset.univ (fun i' ↦ if i ≠ i' then g i' else 0)
    (Finset.mem_univ i)).symm
  have h2 := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)).symm
  have herase : (∑ x ∈ Finset.univ.erase i, if i ≠ x then g x else 0) =
      ∑ x ∈ Finset.univ.erase i, g x :=
    Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.ne_of_mem_erase hx).symm]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, herase] at h1; rw [h1, h2]; abel
private lemma sum_prod_ite_eq {M : Type*} [AddCommMonoid M] (i : Fin 25)
    (g : Fin 25 → Fin 500 → M) :
    (∑ i' : Fin 25, ∑ j : Fin 500, if i = i' then g i' j else 0) = ∑ j : Fin 500, g i j := by
  have h (i' : Fin 25) :
      (∑ j, if i = i' then g i' j else 0) = if i = i' then ∑ j, g i' j else 0 := by
    by_cases hi : i = i' <;> simp [hi]
  simp_rw [h]; simp
/-- The gadget graph `walkBoundGadget` is connected. -/
theorem connected_walkBoundGadget : walkBoundGadget.Connected := by
  have hto (u : WalkBoundGadgetVert) : walkBoundGadget.Reachable u (.inl ()) := by
    rcases u with ⟨⟩ | (i | ⟨i, j⟩)
    · exact Reachable.refl _
    · exact Adj.reachable trivial
    · have h1 : walkBoundGadget.Adj (.inr (.inr (i, j))) (.inr (.inl i)) := rfl
      have h2 : walkBoundGadget.Adj (.inr (.inl i)) (.inl ()) := trivial
      exact h1.reachable.trans h2.reachable
  exact ⟨fun u w ↦ (hto u).trans (hto w).symm⟩
private lemma degree_walkBoundGadget : walkBoundGadget.degree (.inl ()) = 25 ∧
    (∀ i : Fin 25, walkBoundGadget.degree (.inr (.inl i)) = 525) ∧
    ∀ (i : Fin 25) (j : Fin 500), walkBoundGadget.degree (.inr (.inr (i, j))) = 500 := by
  refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have h := walkBoundGadget.degree_eq_sum_if_adj (R := ℤ) (.inl ())
    rw [sum_walkBoundGadgetVert] at h; simp at h; omega
  · have h := walkBoundGadget.degree_eq_sum_if_adj (R := ℤ) (.inr (.inl i))
    rw [sum_walkBoundGadgetVert] at h; simp only [walkBoundGadget_adj, ↓reduceIte, sum_ite_ne_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ] at h; omega
  · have h := walkBoundGadget.degree_eq_sum_if_adj (R := ℤ) (.inr (.inr (i, j)))
    rw [sum_walkBoundGadgetVert] at h; simp_rw [walkBoundGadget_adj,
      show ∀ (i' : Fin 25) (j' : Fin 500), (if i = i' ∧ j ≠ j' then (1 : ℤ) else 0) =
        if i = i' then (if j ≠ j' then 1 else 0) else 0 from fun _ _ ↦ by split_ifs <;> tauto,
      sum_prod_ite_eq, sum_ite_ne_fin] at h; simp at h; omega
/-- Every vertex of `walkBoundGadget` has strictly positive degree (`25`, `525`, or `500`). -/
theorem degree_walkBoundGadget_pos (u : WalkBoundGadgetVert) : 0 < walkBoundGadget.degree u := by
  rcases u with ⟨⟩ | (i | ⟨i, j⟩) <;> [rw [degree_walkBoundGadget.1];
    rw [degree_walkBoundGadget.2.1]; rw [degree_walkBoundGadget.2.2]] <;> omega
/-- The gadget graph `walkBoundGadget` is irregular (`25 ≠ 525`). -/
theorem not_regular_walkBoundGadget : ¬ ∃ d, walkBoundGadget.IsRegularOfDegree d := by
  rintro ⟨_, hreg⟩; have h1 := (hreg (.inl ())).symm.trans degree_walkBoundGadget.1
  have h2 := (hreg (.inr (.inl 0))).symm.trans (degree_walkBoundGadget.2.1 0); omega
/-- The gadget graph `walkBoundGadget` is not bipartite. -/
theorem not_isBipartite_walkBoundGadget : ¬ walkBoundGadget.IsBipartite := fun ⟨c⟩ ↦ by
  have h01 : c (.inl ()) ≠ c (.inr (.inl 0)) := c.valid trivial
  have h02 : c (.inl ()) ≠ c (.inr (.inl 1)) := c.valid trivial
  have h12 : c (.inr (.inl 0)) ≠ c (.inr (.inl 1)) := c.valid (by decide : (0 : Fin 25) ≠ 1); omega
/-- The minimum vertex degree of `walkBoundGadget` is `25`. -/
theorem minDegree_walkBoundGadget : walkBoundGadget.minDegree = 25 := by
  refine le_antisymm
    ((walkBoundGadget.minDegree_le_degree (.inl ())).trans_eq degree_walkBoundGadget.1) ?_
  obtain ⟨u, hu⟩ := walkBoundGadget.exists_minimal_degree_vertex; rw [hu]
  rcases u with ⟨⟩ | (i | ⟨i, j⟩) <;> [rw [degree_walkBoundGadget.1];
    rw [degree_walkBoundGadget.2.1]; rw [degree_walkBoundGadget.2.2]] <;> omega
private lemma adjMatrix_mulVec_walkBoundGadget (x : WalkBoundGadgetVert → ℝ) :
    let v := walkBoundGadget.adjMatrix ℝ *ᵥ x
    v (.inl ()) = (∑ i : Fin 25, x (.inr (.inl i))) ∧
      (∀ i : Fin 25, v (.inr (.inl i)) = x (.inl ()) +
        ((∑ i' : Fin 25, x (.inr (.inl i'))) - x (.inr (.inl i))) +
          ∑ j : Fin 500, x (.inr (.inr (i, j)))) ∧
      ∀ (i : Fin 25) (j : Fin 500), v (.inr (.inr (i, j))) = x (.inr (.inl i)) +
        ((∑ j' : Fin 500, x (.inr (.inr (i, j')))) - x (.inr (.inr (i, j)))) := by
  refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [Matrix.mulVec, dotProduct, sum_walkBoundGadgetVert]; simp [adjMatrix_apply]
  · rw [Matrix.mulVec, dotProduct, sum_walkBoundGadgetVert]
    simp_rw [adjMatrix_apply, walkBoundGadget_adj, ite_mul, one_mul, zero_mul, sum_ite_ne_fin,
      sum_prod_ite_eq]; simp
  · rw [Matrix.mulVec, dotProduct, sum_walkBoundGadgetVert]
    simp_rw [adjMatrix_apply, walkBoundGadget_adj, ite_mul, one_mul, zero_mul,
      show ∀ (i' : Fin 25) (j' : Fin 500), (if i = i' ∧ j ≠ j' then x (.inr (.inr (i', j'))) else 0)
        = if i = i' then (if j ≠ j' then x (.inr (.inr (i', j'))) else 0) else 0 from
          fun _ _ ↦ by split_ifs <;> tauto, sum_prod_ite_eq, sum_ite_ne_fin]; simp
private lemma sum_mul_add_sum_sub {n : ℕ} (b c : Fin n → ℝ) :
    (∑ i : Fin n, b i * (c i + ((∑ i', b i') - b i))) =
      (∑ i, b i * c i) + (∑ i, b i) ^ 2 - ∑ i, b i ^ 2 := by
  simp_rw [show ∀ i, b i * (c i + ((∑ i', b i') - b i)) =
    b i * c i + b i * (∑ i', b i') - b i ^ 2 from fun _ ↦ by ring]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
/-- Every adjacency eigenvalue of `walkBoundGadget` is at least `-2`. -/
theorem neg_two_le_adjEigenvalues_last_walkBoundGadget : (-2 : ℝ) ≤ walkBoundGadget.adjEigenvalues
    ⟨Fintype.card WalkBoundGadgetVert - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by
  obtain ⟨⟨x, hx_ne, hray⟩, -⟩ :=
    isLeast_image_rayleighQuotient_of_isSymm (walkBoundGadget.isSymm_adjMatrix (α := ℝ))
  rw [adjEigenvalues_def, ← hray, Matrix.le_rayleighQuotient_iff hx_ne]
  obtain ⟨h0, h1, h2⟩ := adjMatrix_mulVec_walkBoundGadget x
  let a : ℝ := x (.inl ()); let b : Fin 25 → ℝ := fun i ↦ x (.inr (.inl i))
  let c : Fin 25 → Fin 500 → ℝ := fun i j ↦ x (.inr (.inr (i, j)))
  let B : ℝ := ∑ i, b i; let C : Fin 25 → ℝ := fun i ↦ ∑ j, c i j
  have hmid : (∑ i, b i * (a + (B - b i) + C i)) =
      a * B + (∑ i, b i * C i) + B ^ 2 - ∑ i, b i ^ 2 := by
    rw [show (∑ i, b i * (a + (B - b i) + C i)) = ∑ i, b i * ((a + C i) + ((∑ i', b i') - b i))
      from Finset.sum_congr rfl fun _ _ ↦ by dsimp [B]; ring, sum_mul_add_sum_sub]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; dsimp [B]; ring
  have hleaf (i : Fin 25) :
      (∑ j, c i j * (b i + (C i - c i j))) = b i * C i + C i ^ 2 - ∑ j, c i j ^ 2 := by
    have hrw := sum_mul_add_sum_sub (c i) (fun _ ↦ b i)
    simp only [← Finset.sum_mul] at hrw; dsimp [C]; linarith
  have hid : 2 * (x ⬝ᵥ x) + x ⬝ᵥ (walkBoundGadget.adjMatrix ℝ *ᵥ x) =
      a ^ 2 + (a + B) ^ 2 + (∑ i, (b i + C i) ^ 2) + ∑ i, ∑ j, c i j ^ 2 := by
    have hxx : x ⬝ᵥ x = a ^ 2 + (∑ i, b i ^ 2) + ∑ i, ∑ j, c i j ^ 2 := by
      rw [dotProduct, sum_walkBoundGadgetVert]; simp [a, b, c, sq]
    have hquad : x ⬝ᵥ (walkBoundGadget.adjMatrix ℝ *ᵥ x) = 2 * a * B + B ^ 2 - (∑ i, b i ^ 2) +
        (∑ i, 2 * (b i * C i)) + (∑ i, C i ^ 2) - ∑ i, ∑ j, c i j ^ 2 := by
      rw [dotProduct, sum_walkBoundGadgetVert, h0]; simp_rw [h1, h2]
      change a * B + (∑ i, b i * (a + (B - b i) + C i)) +
        (∑ i, ∑ j, c i j * (b i + (C i - c i j))) = _
      simp_rw [hmid, hleaf, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hsq : (∑ i, (b i + C i) ^ 2) =
        (∑ i, b i ^ 2) + (∑ i, 2 * (b i * C i)) + ∑ i, C i ^ 2 := by
      simp_rw [show ∀ i, (b i + C i) ^ 2 = b i ^ 2 + 2 * (b i * C i) + C i ^ 2 from
        fun _ ↦ by ring, Finset.sum_add_distrib]
    rw [hxx, hquad, hsq]; ring
  linarith [show 0 ≤ 2 * (x ⬝ᵥ x) + x ⬝ᵥ (walkBoundGadget.adjMatrix ℝ *ᵥ x) by
    rw [hid]; exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
/-- Mean-zero integer test vector on `WalkBoundGadgetVert` (`12500`, `-2500`, `4`). -/
def walkBoundGadgetVec : WalkBoundGadgetVert → ℝ
  | .inl () => 12500 | .inr (.inl _) => -2500 | .inr (.inr _) => 4
lemma walkBoundGadgetVec_def : walkBoundGadgetVec = fun u ↦ match u with
    | .inl () => 12500 | .inr (.inl _) => -2500 | .inr (.inr _) => 4 := rfl
@[simp, grind =] lemma walkBoundGadgetVec_root : walkBoundGadgetVec (.inl ()) = 12500 := rfl
@[simp, grind =] lemma walkBoundGadgetVec_hub (i : Fin 25) :
    walkBoundGadgetVec (.inr (.inl i)) = -2500 := rfl
@[simp, grind =] lemma walkBoundGadgetVec_leaf (p : Fin 25 × Fin 500) :
    walkBoundGadgetVec (.inr (.inr p)) = 4 := rfl
/-- On `walkBoundGadget`, `moranI P walkBoundGadgetVec < -2 / 25 ≤ λ_n / d_min`. -/
theorem moranI_walkMatrix_walkBoundGadgetVec_lt :
    walkBoundGadgetVec ∈ meanZeroSubspace WalkBoundGadgetVert ∧ walkBoundGadgetVec ≠ 0 ∧
      moranI walkBoundGadget.walkMatrix walkBoundGadgetVec < -2 / 25 ∧
      (-2 / 25 : ℝ) ≤ walkBoundGadget.adjEigenvalues
        ⟨Fintype.card WalkBoundGadgetVert - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ /
          (walkBoundGadget.minDegree : ℝ) := by
  have hv_mem : walkBoundGadgetVec ∈ meanZeroSubspace WalkBoundGadgetVert := by
    rw [mem_meanZeroSubspace_iff, sum_walkBoundGadgetVert]; simp; norm_num
  have hv_ne : walkBoundGadgetVec ≠ 0 := fun h0 ↦ by have h := congr_fun h0 (.inl ()); simp at h
  obtain ⟨ha0, ha1, ha2⟩ := adjMatrix_mulVec_walkBoundGadget walkBoundGadgetVec
  have hwalk_apply (u : WalkBoundGadgetVert) :
      (walkBoundGadget.walkMatrix *ᵥ walkBoundGadgetVec) u =
        (walkBoundGadget.adjMatrix ℝ *ᵥ walkBoundGadgetVec) u / (walkBoundGadget.degree u : ℝ) := by
    simp only [Matrix.mulVec, dotProduct, walkMatrix_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  have hvv : walkBoundGadgetVec ⬝ᵥ walkBoundGadgetVec = 312700000 := by
    rw [dotProduct, sum_walkBoundGadgetVert]; simp; norm_num
  have hquad :
      walkBoundGadgetVec ⬝ᵥ (walkBoundGadget.walkMatrix *ᵥ walkBoundGadgetVec) = -77651200 / 3 := by
    rw [dotProduct, sum_walkBoundGadgetVert]; simp_rw [hwalk_apply]
    rw [ha0, degree_walkBoundGadget.1]; simp only [ha1, ha2, degree_walkBoundGadget.2.1,
      degree_walkBoundGadget.2.2, walkBoundGadgetVec_root, walkBoundGadgetVec_hub,
      walkBoundGadgetVec_leaf, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; norm_num
  refine ⟨hv_mem, hv_ne, ?_, ?_⟩
  · rw [moranI_of_mem_rowStochastic
      (walkBoundGadget.walkMatrix_mem_rowStochastic degree_walkBoundGadget_pos),
      centerVec_eq_self_of_mem_meanZeroSubspace hv_mem, hquad, hvv]; norm_num
  · rw [minDegree_walkBoundGadget]; simpa [neg_div] using div_le_div_of_nonneg_right
      neg_two_le_adjEigenvalues_last_walkBoundGadget (by norm_num : (0 : ℝ) ≤ 25)
/-- Connected irregular non-bipartite counterexample to `moranRange P ⊆ [λ_n / d_min, λ_1 / d_min]`.
-/
theorem not_moranRange_walkMatrix_walkBoundGadget_subset_Icc :
    walkBoundGadget.Connected ∧ (∀ u, 0 < walkBoundGadget.degree u) ∧
      (¬ ∃ d, walkBoundGadget.IsRegularOfDegree d) ∧ ¬ walkBoundGadget.IsBipartite ∧
      ¬ (moranRange walkBoundGadget.walkMatrix ⊆ Set.Icc (walkBoundGadget.adjEigenvalues
          ⟨Fintype.card WalkBoundGadgetVert - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ /
            (walkBoundGadget.minDegree : ℝ))
        (walkBoundGadget.adjEigenvalues ⟨0, Fintype.card_pos⟩ /
          (walkBoundGadget.minDegree : ℝ))) := by
  obtain ⟨hv_mem, hv_ne, hI_lt, hspec_ge⟩ := moranI_walkMatrix_walkBoundGadgetVec_lt
  exact ⟨connected_walkBoundGadget, degree_walkBoundGadget_pos, not_regular_walkBoundGadget,
    not_isBipartite_walkBoundGadget,
    fun hsub ↦ by linarith [(hsub ⟨walkBoundGadgetVec, hv_mem, hv_ne, rfl⟩).1]⟩
end WalkBoundCounterexamples
section StrictIrregularAdjacencyBound
variable {V : Type*} [Fintype V]
/-- Every connected irregular graph satisfies `moranRange A ⊂ (-d_max / d_avg, d_max / d_avg)`. -/
theorem moranRange_adjMatrix_ssubset_Ioo_maxDegree_of_connected {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hirreg : ¬ ∃ d, G.IsRegularOfDegree d) :
    moranRange (G.adjMatrix ℝ) ⊂ Set.Ioo
      (-(G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ))
      ((G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ)) := by
  classical
  have : Nonempty V := hG.nonempty; have : Nontrivial V := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot; refine hirreg ⟨0, fun u ↦ ?_⟩
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun w hw ↦ G.ne_of_adj ((G.mem_neighborFinset u w).mp hw) (Subsingleton.elim u w)
  obtain ⟨u, w, huw⟩ := exists_pair_ne V
  have hedge : G.edgeFinset.Nonempty := by
    obtain ⟨p⟩ := hG.preconnected u w; cases p with
    | nil => exact (huw rfl).elim
    | @cons _ z _ hadj _ => exact ⟨s(u, z), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)⟩
  have hd_pos : 0 < moranAvgDegree (G.adjMatrix ℝ) := moranAvgDegree_adjMatrix_pos hedge
  let i_last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hρ_lt : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ < (G.maxDegree : ℝ) :=
    G.adjSpectralRadius_eq_adjEigenvalues_zero ▸
      adjSpectralRadius_lt_maxDegree_of_connected_not_regular hG hirreg
  have hlast_gt : -(G.maxDegree : ℝ) < G.adjEigenvalues i_last := by
    have hge := G.neg_adjSpectralRadius_le_adjEigenvalues i_last
    rw [G.adjSpectralRadius_eq_adjEigenvalues_zero] at hge; linarith
  set a : ℝ := G.adjEigenvalues ⟨0, Fintype.card_pos⟩ / moranAvgDegree (G.adjMatrix ℝ)
  set b : ℝ := (G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ)
  have hhi_lt : a < b := div_lt_div_of_pos_right hρ_lt hd_pos
  have hlo_gt : -(G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ) <
      G.adjEigenvalues i_last / moranAvgDegree (G.adjMatrix ℝ) :=
    div_lt_div_of_pos_right hlast_gt hd_pos
  have hsub_spec := moranRange_adjMatrix_subset_Icc_adjEigenvalues G
  rw [Set.ssubset_iff_subset_ne]; refine ⟨fun r hr ↦
    ⟨hlo_gt.trans_le (hsub_spec hr).1, (hsub_spec hr).2.trans_lt hhi_lt⟩, fun heq ↦ ?_⟩
  have ha_nn : 0 ≤ a := div_nonneg
    (G.adjSpectralRadius_eq_adjEigenvalues_zero ▸ G.adjSpectralRadius_nonneg) hd_pos.le
  have hz_mem :
      (a + b) / 2 ∈ Set.Ioo (-(G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ)) b := by
    rw [neg_div, Set.mem_Ioo]; exact ⟨by linarith, by linarith⟩
  rw [← heq] at hz_mem; linarith [(hsub_spec hz_mem).2]
/-- For connected irregular non-bipartite `G`, `-d_max / d_avg < -λ_1 / d_avg < λ_n / d_avg` and
`moranRange (G.adjMatrix ℝ) ⊂ (-d_max / d_avg, d_max / d_avg)`. -/
theorem moranRange_adjMatrix_ssubset_Ioo_of_connected_not_isBipartite [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hirreg : ¬ ∃ d, G.IsRegularOfDegree d) (hnb : ¬ G.IsBipartite) :
    let d_avg := moranAvgDegree (G.adjMatrix ℝ)
    let hn := Fintype.card_pos_iff.mpr hG.nonempty;
    -(G.maxDegree : ℝ) / d_avg < -G.adjEigenvalues ⟨0, hn⟩ / d_avg ∧
      -G.adjEigenvalues ⟨0, hn⟩ / d_avg <
        G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt hn zero_lt_one⟩ / d_avg ∧
      moranRange (G.adjMatrix ℝ) ⊂ Set.Ioo (-(G.maxDegree : ℝ) / d_avg)
        ((G.maxDegree : ℝ) / d_avg) := by
  intro d_avg hn; have : Nonempty V := hG.nonempty
  have hss := moranRange_adjMatrix_ssubset_Ioo_maxDegree_of_connected hG hirreg
  obtain ⟨z, hz, _⟩ := Set.not_subset.mp hss.2
  have hd_pos : 0 < d_avg := by
    by_contra hle; simp [d_avg, le_antisymm (not_lt.mp hle) (moranAvgDegree_nonneg _)] at hz
  exact ⟨div_lt_div_of_pos_right (neg_lt_neg (G.adjSpectralRadius_eq_adjEigenvalues_zero ▸
      adjSpectralRadius_lt_maxDegree_of_connected_not_regular hG hirreg)) hd_pos,
    div_lt_div_of_pos_right (G.adjSpectralRadius_eq_adjEigenvalues_zero ▸
      hG.neg_adjSpectralRadius_lt_adjEigenvalues_last hnb) hd_pos, hss⟩
/-- Disconnected irregular non-bipartite witness $K_3 \sqcup (K_3 \sqcup K_2)$ with `d_max / d_avg ∈
moranRange A`. -/
theorem maxDegree_div_moranAvgDegree_mem_moranRange_disconnected :
    let G := (⊤ : SimpleGraph (Fin 3)) ⊕g ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 2)))
    (∀ u, 0 < G.degree u) ∧ (¬ ∃ d, G.IsRegularOfDegree d) ∧ ¬ G.IsBipartite ∧
      (G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ) ∈
        moranRange (G.adjMatrix ℝ) ∧ ¬ (moranRange (G.adjMatrix ℝ) ⊆
          Set.Ioo (-(G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ))
            ((G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ))) := by
  intro G
  have hmax : G.maxDegree = 2 := maxDegree_eq_of_filter G (.inl 0) 2 (by decide) (by decide)
  let xZ : Fin 3 ⊕ Fin 3 ⊕ Fin 2 → ℤ := Sum.elim 1 (Sum.elim (-1) 0)
  obtain ⟨hx_ne, hx_ray, hx_mz⟩ := rayleighQuotient_adjMatrix_of_int_eig G xZ 2 (.inl 0)
    (by decide) (by decide)
  have hx_mem := hx_mz (by decide)
  have hmem : (G.maxDegree : ℝ) / moranAvgDegree (G.adjMatrix ℝ) ∈
      moranRange (G.adjMatrix ℝ) := ⟨fun u ↦ (xZ u : ℝ), hx_mem, hx_ne, by
    rw [moranI_eq_div_moranAvgDegree_mul_rayleighQuotient,
      centerVec_eq_self_of_mem_meanZeroSubspace hx_mem, hx_ray, hmax]; norm_num⟩
  exact ⟨fun u ↦ by rw [degree_eq_card_filter_adj]; revert u; decide,
    not_regular_of_filter G (.inl 0) (.inr (.inr 0)) (by decide),
    fun hbip ↦ not_colorable_two_top_fin_three (Colorable.of_sum_left hbip), hmem,
    fun hsub ↦ (hsub hmem).2.ne rfl⟩
end StrictIrregularAdjacencyBound

/-! ### 4. Sharp Bounds on Regular Graphs, Walk Transfer, and Disconnected Counterexample -/

section RegularGraphBoundsNoDecEq
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
private lemma moranI_adjMatrix_of_eigenvector_of_isRegularOfDegree (hreg : G.IsRegularOfDegree d)
    {θ : ℝ} {φ : V → ℝ} (hmem : φ ∈ meanZeroSubspace V) (hne : φ ≠ 0)
    (heig : G.adjMatrix ℝ *ᵥ φ = θ • φ) : moranI (G.adjMatrix ℝ) φ = θ / (d : ℝ) := by
  obtain ⟨u₀, _⟩ := Function.ne_iff.mp hne; have : Nonempty V := ⟨u₀⟩
  have hφφ : 0 < φ ⬝ᵥ φ := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := φ)).mpr hne
  rw [moranI_eq_div_moranAvgDegree_mul_rayleighQuotient,
    centerVec_eq_self_of_mem_meanZeroSubspace hmem, moranAvgDegree_adjMatrix_of_isRegularOfDegree
      hreg,
    rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ hφφ.ne']
/-- On every nonempty `d`-regular graph (`0 < d`), `moranRange (G.adjMatrix ℝ) ⊆ [-1, 1]`. -/
theorem moranRange_adjMatrix_subset_Icc_neg_one_one_of_isRegularOfDegree [Nonempty V]
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    moranRange (G.adjMatrix ℝ) ⊆ Set.Icc (-1 : ℝ) 1 := by
  refine (moranRange_adjMatrix_subset_Icc_maxDegree G).trans ?_
  rw [maxDegree_eq_of_isRegularOfDegree_local hreg,
    moranAvgDegree_adjMatrix_of_isRegularOfDegree hreg, neg_div,
    div_self (Nat.cast_ne_zero.mpr hd.ne')]
/-- On every nonempty `d`-regular graph (`0 < d`), `moranRange G.walkMatrix ⊆ [-1, 1]`. -/
theorem moranRange_walkMatrix_subset_Icc_neg_one_one_of_isRegularOfDegree [Nonempty V]
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    moranRange G.walkMatrix ⊆ Set.Icc (-1 : ℝ) 1 :=
  moranRange_walkMatrix_eq_adjMatrix_of_isRegularOfDegree hreg hd ▸
    moranRange_adjMatrix_subset_Icc_neg_one_one_of_isRegularOfDegree hreg hd
end RegularGraphBoundsNoDecEq
section RegularGraphBounds
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
/-- Every nonempty `d`-regular graph admits an orthonormal adjacency eigenbasis `Φ` with
`Φ 0 = (√|V|)⁻¹ • 1` and mean-zero modes `Φ k` (`0 < k.val`) having `moranI A (Φ k) = λ_k / d`. -/
theorem exists_orthonormal_adjMatrix_eigenbasis_of_isRegularOfDegree [Nonempty V]
    (hreg : G.IsRegularOfDegree d) :
    ∃ Φ : Fin (Fintype.card V) → V → ℝ, Orthonormal ℝ (WithLp.toLp 2 ∘ Φ) ∧
      (∀ k, G.adjMatrix ℝ *ᵥ Φ k = G.adjEigenvalues k • Φ k) ∧
      Φ ⟨0, Fintype.card_pos⟩ = (Real.sqrt (Fintype.card V : ℝ))⁻¹ • (1 : V → ℝ) ∧
      ∀ k : Fin (Fintype.card V), 0 < k.val → Φ k ∈ meanZeroSubspace V ∧ Φ k ≠ 0 ∧
        moranI (G.adjMatrix ℝ) (Φ k) = G.adjEigenvalues k / (d : ℝ) := by
  obtain ⟨Φ, horth, hlap_eig, h0, hpos⟩ := exists_orthonormal_lapMatrix_eigenbasis G
  have hadj_eig (k : Fin (Fintype.card V)) : G.adjMatrix ℝ *ᵥ Φ k = G.adjEigenvalues k • Φ k := by
    rw [show G.adjMatrix ℝ = (d : ℝ) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ by
      rw [lapMatrix_eq_smul_one_sub_adjMatrix_of_isRegularOfDegree hreg, sub_sub_cancel],
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hlap_eig k,
      ascLapEigenvalue_eq_sub_adjEigenvalues_of_isRegularOfDegree hreg k, ← sub_smul,
      sub_sub_cancel]
  exact ⟨Φ, horth, hadj_eig, h0, fun k hk ↦ ⟨(hpos k hk).1, (hpos k hk).2,
    moranI_adjMatrix_of_eigenvector_of_isRegularOfDegree hreg (hpos k hk).1 (hpos k hk).2
      (hadj_eig k)⟩⟩
/-- On `d`-regular `G` (`0 < d`, `2 ≤ |V|`), `moranRange (G.adjMatrix ℝ) = [λ_n / d, λ_2 / d]`. -/
theorem moranRange_adjMatrix_eq_Icc_of_isRegularOfDegree (hcard : 2 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) : moranRange (G.adjMatrix ℝ) =
      Set.Icc (G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩ / (d : ℝ))
        (G.adjEigenvalues ⟨1, by omega⟩ / (d : ℝ)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hedges : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    exact_mod_cast (G.sum_degrees_eq_twice_card_edges.symm.trans (by simp [hreg.degree_eq]))
  have haff (k : Fin (Fintype.card V)) : 1 - 2 * (((Fintype.card V : ℝ) /
      (4 * (G.edgeFinset.card : ℝ))) * G.ascLapEigenvalue k) = G.adjEigenvalues k / (d : ℝ) := by
    rw [show 4 * (G.edgeFinset.card : ℝ) = 2 * (Fintype.card V : ℝ) * (d : ℝ) by linarith,
      ascLapEigenvalue_eq_sub_adjEigenvalues_of_isRegularOfDegree hreg]; field_simp [hn_ne, hd_ne]
    ring
  have h1 := G.ascLapEigenvalue_one_eq_algebraicConnectivity ▸ haff ⟨1, by omega⟩
  have hlast := G.ascLapEigenvalue_last_eq_maxLapEigenvalue ▸ haff ⟨Fintype.card V - 1, by omega⟩
  rw [moranRange_adjMatrix_eq_image_lapMatrix_of_isRegularOfDegree hreg hd,
    moranRange_lapMatrix_eq_Icc G]
  ext r; simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨_, ⟨ht1, ht2⟩, hr⟩ ↦ ⟨by linarith [hlast], by linarith [h1]⟩,
    fun ⟨hr1, hr2⟩ ↦ ⟨(1 - r) / 2, ⟨by linarith [h1], by linarith [hlast]⟩, by ring⟩⟩
/-- Eigenvector-evaluation form: `moranRange (G.adjMatrix ℝ) = [moranI A φ_n, moranI A φ₂]`. -/
theorem moranRange_adjMatrix_eq_Icc_moranI_of_isRegularOfDegree (hcard : 2 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {φ₂ φn : V → ℝ}
    (hm₂ : φ₂ ∈ meanZeroSubspace V) (hne₂ : φ₂ ≠ 0)
    (he₂ : G.adjMatrix ℝ *ᵥ φ₂ = G.adjEigenvalues ⟨1, by omega⟩ • φ₂)
    (hmn : φn ∈ meanZeroSubspace V) (hnen : φn ≠ 0)
    (hen : G.adjMatrix ℝ *ᵥ φn = G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩ • φn) :
    moranRange (G.adjMatrix ℝ) =
      Set.Icc (moranI (G.adjMatrix ℝ) φn) (moranI (G.adjMatrix ℝ) φ₂) := by
  rw [moranRange_adjMatrix_eq_Icc_of_isRegularOfDegree hcard hreg hd,
    moranI_adjMatrix_of_eigenvector_of_isRegularOfDegree hreg hmn hnen hen,
    moranI_adjMatrix_of_eigenvector_of_isRegularOfDegree hreg hm₂ hne₂ he₂]
/-- Connectivity criterion on `d`-regular `G` (`0 < d`, `2 ≤ |V|`): `λ_2 / d = 1 ↔ ¬Connected`. -/
theorem adjEigenvalues_one_div_eq_one_iff_not_connected_of_isRegularOfDegree
    (hcard : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    G.adjEigenvalues ⟨1, by omega⟩ / (d : ℝ) = 1 ↔ ¬ G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h0 : G.adjEigenvalues ⟨0, by omega⟩ = (d : ℝ) :=
    G.adjSpectralRadius_eq_adjEigenvalues_zero.symm.trans hreg.adjSpectralRadius_eq
  rw [connected_iff_adjEigenvalues_one_lt_zero_of_isRegularOfDegree hcard hreg,
    div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hd.ne'), ← h0]
  exact ⟨fun heq ↦ by rw [heq]; exact lt_irrefl _,
    fun hnot ↦ le_antisymm (G.adjEigenvalues_antitone (by simp)) (not_lt.mp hnot)⟩
/-- Eigenvector form: `moranI (G.adjMatrix ℝ) φ₂ = 1 ↔ ¬ G.Connected`. -/
theorem moranI_adjMatrix_one_eq_one_iff_not_connected_of_isRegularOfDegree
    (hcard : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {φ₂ : V → ℝ}
    (hm₂ : φ₂ ∈ meanZeroSubspace V) (hne₂ : φ₂ ≠ 0)
    (he₂ : G.adjMatrix ℝ *ᵥ φ₂ = G.adjEigenvalues ⟨1, by omega⟩ • φ₂) :
    moranI (G.adjMatrix ℝ) φ₂ = 1 ↔ ¬ G.Connected := by
  rw [moranI_adjMatrix_of_eigenvector_of_isRegularOfDegree hreg hm₂ hne₂ he₂,
    adjEigenvalues_one_div_eq_one_iff_not_connected_of_isRegularOfDegree hcard hreg hd]
/-- On any nonempty `d`-regular bipartite graph (`0 < d`), `λ_n / d = -1`. -/
theorem adjEigenvalues_last_div_eq_neg_one_of_isRegularOfDegree_isBipartite [Nonempty V]
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (hbip : G.IsBipartite) :
    G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ /
      (d : ℝ) = -1 := by
  have hrev : G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ =
      -G.adjEigenvalues ⟨0, Fintype.card_pos⟩ := by
    simpa [Fin.rev] using hbip.adjEigenvalues_rev ⟨0, Fintype.card_pos⟩
  rw [hrev, ← G.adjSpectralRadius_eq_adjEigenvalues_zero, hreg.adjSpectralRadius_eq, neg_div,
    div_self (Nat.cast_ne_zero.mpr hd.ne')]
/-- On any nonempty `d`-regular graph (`0 < d`), `λ_n / d = -1` iff some component is bipartite. -/
theorem adjEigenvalues_last_div_eq_neg_one_iff_of_isRegularOfDegree [Nonempty V]
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ / (d : ℝ) = -1 ↔
      ∃ C : G.ConnectedComponent, (G.induce C.supp).IsBipartite := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [← G.exists_walkMatrix_mulVec_eq_neg_smul_iff (fun u ↦ (hreg u).symm ▸ hd),
    div_eq_iff hd_pos.ne', neg_one_mul]
  let idxLast : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  refine ⟨fun heig ↦ ?_, fun ⟨v, hv_ne, hv_walk⟩ ↦ ?_⟩
  · obtain ⟨u, hu_ne, -, hu_eig⟩ :=
      exists_unit_eigenvector_eigenvalues₀ (G.isSymm_adjMatrix (α := ℝ)) idxLast
    rw [← adjEigenvalues_def, heig] at hu_eig
    exact ⟨u, hu_ne, by rw [hreg.walkMatrix_eq, Matrix.smul_mulVec, hu_eig, smul_smul, mul_neg,
      inv_mul_cancel₀ hd_pos.ne', neg_one_smul]⟩
  · have hv_adj : G.adjMatrix ℝ *ᵥ v = (-(d : ℝ)) • v := by
      rw [hreg.walkMatrix_eq, Matrix.smul_mulVec] at hv_walk
      simpa [smul_smul, mul_inv_cancel₀ hd_pos.ne'] using congrArg ((d : ℝ) • ·) hv_walk
    have hvv : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := v)).mpr hv_ne
    have hray : rayleighQuotient (G.adjMatrix ℝ) v = -(d : ℝ) := by
      rw [rayleighQuotient_def, hv_adj, dotProduct_smul, smul_eq_mul,
        mul_div_cancel_right₀ _ hvv.ne']
    exact le_antisymm (by simpa only [adjEigenvalues_def, hray] using
        eigenvalues₀_last_le_rayleighQuotient_of_isSymm (G.isSymm_adjMatrix (α := ℝ)) hv_ne)
      (by simpa [maxDegree_eq_of_isRegularOfDegree_local hreg] using
        neg_maxDegree_le_adjEigenvalues G idxLast)
/-- For connected `d`-regular `G` (`0 < d`), `λ_n / d = -1 ↔ G.IsBipartite`. -/
theorem adjEigenvalues_last_div_eq_neg_one_iff_isBipartite_of_isRegularOfDegree (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) : G.adjEigenvalues
      ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hG.nonempty) zero_lt_one⟩ /
        (d : ℝ) = -1 ↔ G.IsBipartite := by
  have : Nonempty V := hG.nonempty
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hd.ne'), neg_one_mul, ← hreg.adjSpectralRadius_eq,
    hG.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite]
/-- Eigenvector form on connected `d`-regular `G` (`0 < d`): `moranI A φ_n = -1 ↔ G.IsBipartite`. -/
theorem moranI_adjMatrix_last_eq_neg_one_iff_isBipartite_of_isRegularOfDegree (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {φn : V → ℝ}
    (hmn : φn ∈ meanZeroSubspace V) (hnen : φn ≠ 0) (hen : G.adjMatrix ℝ *ᵥ φn =
      G.adjEigenvalues
        ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hG.nonempty) zero_lt_one⟩ • φn) :
    moranI (G.adjMatrix ℝ) φn = -1 ↔ G.IsBipartite := by
  rw [moranI_adjMatrix_of_eigenvector_of_isRegularOfDegree hreg hmn hnen hen,
    adjEigenvalues_last_div_eq_neg_one_iff_isBipartite_of_isRegularOfDegree hG hreg hd]
/-- Disconnected $2$-regular non-bipartite witness $C_4 \sqcup K_3$ with `-1 ∈ moranRange A`. -/
theorem neg_one_mem_moranRange_cycle_four_sum_top_three :
    let G := cycleGraph 4 ⊕g (⊤ : SimpleGraph (Fin 3))
    G.IsRegularOfDegree 2 ∧ ¬ G.IsBipartite ∧ G.adjEigenvalues ⟨6, by decide⟩ / (2 : ℝ) = -1 ∧
      (-1 : ℝ) ∈ moranRange (G.adjMatrix ℝ) := by
  obtain ⟨hreg, hnb, -, h6, hmem⟩ := cycle_four_sum_top_three_props
  exact ⟨hreg, hnb, by rw [h6]; norm_num, hmem⟩
/-- On a `d`-regular graph (`0 < d`, `2 ≤ |V|`), `moranRange G.walkMatrix = [λ_n / d, λ_2 / d]`. -/
theorem moranRange_walkMatrix_eq_Icc_of_isRegularOfDegree (hcard : 2 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) : moranRange G.walkMatrix =
      Set.Icc (G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩ / (d : ℝ))
        (G.adjEigenvalues ⟨1, by omega⟩ / (d : ℝ)) := by
  rw [moranRange_walkMatrix_eq_adjMatrix_of_isRegularOfDegree hreg hd,
    moranRange_adjMatrix_eq_Icc_of_isRegularOfDegree hcard hreg hd]
/-- Eigenvector-evaluation form for `G.walkMatrix` on a `d`-regular graph (`0 < d`, `2 ≤ |V|`). -/
theorem moranRange_walkMatrix_eq_Icc_moranI_of_isRegularOfDegree (hcard : 2 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {φ₂ φn : V → ℝ}
    (hm₂ : φ₂ ∈ meanZeroSubspace V) (hne₂ : φ₂ ≠ 0)
    (he₂ : G.adjMatrix ℝ *ᵥ φ₂ = G.adjEigenvalues ⟨1, by omega⟩ • φ₂)
    (hmn : φn ∈ meanZeroSubspace V) (hnen : φn ≠ 0)
    (hen : G.adjMatrix ℝ *ᵥ φn = G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩ • φn) :
    moranRange G.walkMatrix =
      Set.Icc (moranI G.walkMatrix φn) (moranI G.walkMatrix φ₂) := by
  rw [moranRange_walkMatrix_eq_adjMatrix_of_isRegularOfDegree hreg hd,
    moranI_walkMatrix_eq_adjMatrix_of_isRegularOfDegree hreg hd φn,
    moranI_walkMatrix_eq_adjMatrix_of_isRegularOfDegree hreg hd φ₂,
    moranRange_adjMatrix_eq_Icc_moranI_of_isRegularOfDegree hcard hreg hd hm₂ hne₂ he₂ hmn hnen hen]
/-- Walk-matrix connectivity criterion on `d`-regular `G`: `moranI P φ₂ = 1 ↔ ¬ G.Connected`. -/
theorem moranI_walkMatrix_one_eq_one_iff_not_connected_of_isRegularOfDegree
    (hcard : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {φ₂ : V → ℝ}
    (hm₂ : φ₂ ∈ meanZeroSubspace V) (hne₂ : φ₂ ≠ 0)
    (he₂ : G.adjMatrix ℝ *ᵥ φ₂ = G.adjEigenvalues ⟨1, by omega⟩ • φ₂) :
    moranI G.walkMatrix φ₂ = 1 ↔ ¬ G.Connected := by
  rw [moranI_walkMatrix_eq_adjMatrix_of_isRegularOfDegree hreg hd φ₂,
    moranI_adjMatrix_one_eq_one_iff_not_connected_of_isRegularOfDegree hcard hreg hd hm₂ hne₂ he₂]
/-- On `d`-regular `G` (`0 < d`), `moranI P φ_n = -1` iff some component is bipartite. -/
theorem moranI_walkMatrix_last_eq_neg_one_iff_of_isRegularOfDegree [Nonempty V]
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {φn : V → ℝ}
    (hmn : φn ∈ meanZeroSubspace V) (hnen : φn ≠ 0) (hen : G.adjMatrix ℝ *ᵥ φn =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ • φn) :
    moranI G.walkMatrix φn = -1 ↔
      ∃ C : G.ConnectedComponent, (G.induce C.supp).IsBipartite := by
  rw [moranI_walkMatrix_eq_adjMatrix_of_isRegularOfDegree hreg hd φn,
    moranI_adjMatrix_of_eigenvector_of_isRegularOfDegree hreg hmn hnen hen,
    adjEigenvalues_last_div_eq_neg_one_iff_of_isRegularOfDegree hreg hd]
/-- On connected `d`-regular `G` (`0 < d`), `moranI P φ_n = -1 ↔ G.IsBipartite`. -/
theorem moranI_walkMatrix_last_eq_neg_one_iff_isBipartite_of_isRegularOfDegree (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {φn : V → ℝ}
    (hmn : φn ∈ meanZeroSubspace V) (hnen : φn ≠ 0) (hen : G.adjMatrix ℝ *ᵥ φn =
      G.adjEigenvalues
        ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hG.nonempty) zero_lt_one⟩ • φn) :
    moranI G.walkMatrix φn = -1 ↔ G.IsBipartite := by
  rw [moranI_walkMatrix_eq_adjMatrix_of_isRegularOfDegree hreg hd φn,
    moranI_adjMatrix_last_eq_neg_one_iff_isBipartite_of_isRegularOfDegree hG hreg hd hmn hnen hen]
end RegularGraphBounds

end Papers.arxiv_2112_10708
