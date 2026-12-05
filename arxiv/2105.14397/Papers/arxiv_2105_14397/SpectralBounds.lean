module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ferguson and Francois G. Meyer,
   "On the Number of Edges of the Frechet Mean and Median Graphs", arXiv:2105.14397,
   https://arxiv.org/abs/2105.14397. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_14397.Distances

import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum

/-!
# Spectral Fréchet Graph Bounds, Realizable Spectra, and Sample Mean Spectrum

This module formalizes the spectral-domain geometry and edge-count upper bounds for sample Fréchet
mean and median simple graphs computed under the adjacency spectral pseudometric from Daniel
Ferguson and François G. Meyer, *On the Number of Edges of the Fréchet Mean and Median Graphs*
(`arXiv:2105.14397`, §§3, 4.4–4.6).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2105_14397`:

- **Realizable adjacency spectra and non-convexity**:
  `realizableSpectra`, `realizableSpectra_def`, `mem_realizableSpectra_iff`,
  `adjEigenvec_mem_realizableSpectra`, `zero_mem_realizableSpectra`,
  `not_convex_realizableSpectra_fin_two`, `isSpectralFrechetMean_iff_sq_dist_le`,
  `isSpectralFrechetMedian_iff_dist_le`.
- **Sample mean spectrum and edge-mean lower bound**:
  `sampleMeanSpectrum`, `sampleMeanSpectrum_def`, `sampleMeanSpectrum_bot`,
  `half_norm_sq_sampleMeanSpectrum_le_sampleEdgeMean`, `norm_sampleMeanSpectrum_le_sqrt`.
- **Sample spectral norm witness and counterexample to uncentered norm bound**:
  `exists_norm_adjEigenvec_le_sqrt_two_mul_sampleEdgeMean`, `threeK2FinSix`,
  `threeK2FinSix_def`, `threeK2FinSixIso`, `k3SumBotFinSix`, `k3SumBotFinSix_def`,
  `k3SumBotFinSixIso`, `norm_sq_adjEigenvec_threeK2FinSix`,
  `norm_sq_adjEigenvec_k3SumBotFinSix`, `norm_sq_sampleMeanSpectrum_threeK2_k3SumBot`,
  `centerofmass_counterexample`.
- **Spectral Fréchet mean norm bounds**:
  `norm_adjEigenvec_sub_sampleMeanSpectrum_le_of_isSpectralFrechetMean`,
  `norm_adjEigenvec_le_two_mul_sqrt_of_isSpectralFrechetMean`,
  `norm_adjEigenvec_le_three_mul_sqrt_of_isSpectralFrechetMean`.
- **Spectral Fréchet median norm bounds**:
  `norm_adjEigenvec_le_two_mul_sqrt_of_isSpectralFrechetMedian`,
  `norm_adjEigenvec_le_three_mul_sqrt_of_isSpectralFrechetMedian`.
- **Spectral Fréchet mean and median edge-count bounds**:
  `card_edgeFinset_le_four_mul_sampleEdgeMean_of_isSpectralFrechetMean`,
  `card_edgeFinset_le_four_mul_sampleEdgeMean_of_isSpectralFrechetMedian`,
  `max_card_edgeFinset_le_nine_mul_sampleEdgeMean_of_isSpectralFrechet`,
  `max_card_edgeFinset_lt_nine_mul_sampleEdgeMean_of_isSpectralFrechet`.

## Source correspondence

Corresponds to `arXiv:2105.14397` (`sparsity.tex`, §3, §§4.4–4.6):
- `\label{realisable}`, `\label{def-mean-spectral}`, `\label{def-median-spectral}`:
  `realizableSpectra`, `not_convex_realizableSpectra_fin_two`,
  `isSpectralFrechetMean_iff_sq_dist_le`, `isSpectralFrechetMedian_iff_dist_le`.
- `\label{mean-spectrum-mean-edges}`: `sampleMeanSpectrum`,
  `half_norm_sq_sampleMeanSpectrum_le_sampleEdgeMean`, `norm_sampleMeanSpectrum_le_sqrt`.
- `\label{centerofmass}` and `\label{k0_minf}`:
  `exists_norm_adjEigenvec_le_sqrt_two_mul_sampleEdgeMean`, `centerofmass_counterexample`.
- `\label{spectral-mean}`:
  `norm_adjEigenvec_sub_sampleMeanSpectrum_le_of_isSpectralFrechetMean`,
  `norm_adjEigenvec_le_two_mul_sqrt_of_isSpectralFrechetMean`,
  `norm_adjEigenvec_le_three_mul_sqrt_of_isSpectralFrechetMean`.
- `\label{spectral-median}`: `norm_adjEigenvec_le_two_mul_sqrt_of_isSpectralFrechetMedian`,
  `norm_adjEigenvec_le_three_mul_sqrt_of_isSpectralFrechetMedian`.
- `\label{frechet-edge-spectral}` and `\label{bound_spectral}`:
  `card_edgeFinset_le_four_mul_sampleEdgeMean_of_isSpectralFrechetMean`,
  `card_edgeFinset_le_four_mul_sampleEdgeMean_of_isSpectralFrechetMedian`,
  `max_card_edgeFinset_le_nine_mul_sampleEdgeMean_of_isSpectralFrechet`,
  `max_card_edgeFinset_lt_nine_mul_sampleEdgeMean_of_isSpectralFrechet`.

## Formalization Notes

1. `\label{centerofmass}` (`arXiv:2105.14397`, `sparsity.tex`, lines 802–808) states that every
   graph sample contains an index `k₀` satisfying
   `‖λ(A^(k₀))‖ ≤ ‖sampleMeanSpectrum sample‖`. On `Fin 6`, the two-graph sample consisting of
   `threeK2FinSix` (isomorphic to `K₂ ⊕ K₂ ⊕ K₂`, spectrum `[1, 1, 1, -1, -1, -1]`) and
   `k3SumBotFinSix` (isomorphic to `K₃ ⊕ K̄₃`, spectrum `[2, 0, 0, 0, -1, -1]`) satisfies
   `‖λ(G₀)‖² = ‖λ(G₁)‖² = 6` whereas `‖sampleMeanSpectrum ![G₀, G₁]‖² = 5`, so strict reversal
   holds for both sample indices (`centerofmass_counterexample`). The downstream estimate
   `\label{k0_minf}` (`∃ k₀, ‖λ(A^(k₀))‖ ≤ √(2 * sampleEdgeMean sample)`) used in
   `\label{spectral-mean}` and `\label{spectral-median}` holds unconditionally via edge-count
   averaging (`exists_norm_adjEigenvec_le_sqrt_two_mul_sampleEdgeMean`), and comparing against `⊥`
   sharpens the spectral norm bound from `3 √(2 * sampleEdgeMean sample)` to
   `2 √(2 * sampleEdgeMean sample)`.
2. `\label{bound_spectral}` (`arXiv:2105.14397`, `sparsity.tex`, lines 335–339) states strict
   inequality `< 9 * sampleEdgeMean sample`, whereas `\label{frechet-edge-spectral}` (lines
   929–938) states `≤ 9 * sampleEdgeMean sample`. At `sampleEdgeMean sample = 0` both sides equal
   `0`; for `0 < sampleEdgeMean sample`, the sharpened `4 * sampleEdgeMean sample` bound yields
   strict inequality (`max_card_edgeFinset_lt_nine_mul_sampleEdgeMean_of_isSpectralFrechet`).
-/

public section

namespace Papers.arxiv_2105_14397

open SimpleGraph
open scoped Polynomial RealInnerProductSpace

/-! ### 1. Realizable Adjacency Spectra and Spectral Fréchet Minimizers -/

section RealizableSpectra

/-- The subset `Λ ⊆ ℝ^{|V|}` of ordered real eigenvalue vectors in
`EuclideanSpace ℝ (Fin (Fintype.card V))` realizable as `adjEigenvec G` for some simple graph `G`
on `V`. -/
noncomputable def realizableSpectra (V : Type*) [Fintype V] [DecidableEq V] :
    Set (EuclideanSpace ℝ (Fin (Fintype.card V))) :=
  Set.range adjEigenvec

/-- Definitional expansion of `realizableSpectra`. -/
theorem realizableSpectra_def (V : Type*) [Fintype V] [DecidableEq V] :
    realizableSpectra V = Set.range (adjEigenvec (V := V)) := by
  rfl

@[simp, grind =]
theorem mem_realizableSpectra_iff {V : Type*} [Fintype V] [DecidableEq V]
    {v : EuclideanSpace ℝ (Fin (Fintype.card V))} :
    v ∈ realizableSpectra V ↔ ∃ G : SimpleGraph V, adjEigenvec G = v := by
  exact Iff.rfl

/-- Every simple graph's ordered adjacency eigenvalue vector belongs to `realizableSpectra V`. -/
theorem adjEigenvec_mem_realizableSpectra {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    adjEigenvec G ∈ realizableSpectra V := by
  exact ⟨G, rfl⟩

/-- The zero vector belongs to `realizableSpectra V`, realized by the edgeless graph `⊥`. -/
theorem zero_mem_realizableSpectra (V : Type*) [Fintype V] [DecidableEq V] :
    (0 : EuclideanSpace ℝ (Fin (Fintype.card V))) ∈ realizableSpectra V := by
  exact ⟨⊥, adjEigenvec_bot⟩

/-- The set `realizableSpectra (Fin 2)` of realizable adjacency spectra on two vertices is not
convex over `ℝ`: the midpoint of the spectra of `⊥` and `⊤` has squared Euclidean norm `1 / 2`,
whereas every simple graph `G` on `Fin 2` satisfies `‖adjEigenvec G‖ ^ 2 = 2 * #G.edgeFinset`. -/
theorem not_convex_realizableSpectra_fin_two :
    ¬ Convex ℝ (realizableSpectra (Fin 2)) := by
  intro hconv
  have hmem :
      (1 / 2 : ℝ) • adjEigenvec (⊥ : SimpleGraph (Fin 2)) +
        (1 / 2 : ℝ) • adjEigenvec (⊤ : SimpleGraph (Fin 2)) ∈ realizableSpectra (Fin 2) :=
    hconv (adjEigenvec_mem_realizableSpectra ⊥) (adjEigenvec_mem_realizableSpectra ⊤)
      (by norm_num) (by norm_num) (by norm_num)
  rw [adjEigenvec_bot, smul_zero, zero_add, mem_realizableSpectra_iff] at hmem
  obtain ⟨G, hG⟩ := hmem
  classical
  have hG_sq : ‖adjEigenvec G‖ ^ 2 = 2 * (G.edgeFinset.card : ℝ) :=
    (two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec G).symm
  have htop_card : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have htop_sq : ‖adjEigenvec (⊤ : SimpleGraph (Fin 2))‖ ^ 2 = 2 := by
    rw [← two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec (⊤ : SimpleGraph (Fin 2)), htop_card]
    norm_num
  have hmid_sq : ‖(1 / 2 : ℝ) • adjEigenvec (⊤ : SimpleGraph (Fin 2))‖ ^ 2 = 1 / 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), htop_sq]
    norm_num
  have hfour : 4 * (G.edgeFinset.card : ℝ) = 1 := by
    rw [hG] at hG_sq
    linarith
  have hnat : 4 * G.edgeFinset.card = 1 := by exact_mod_cast hfour
  omega

/-- Spectral-domain characterization of sample Fréchet mean graphs: `M` is a sample Fréchet mean
under `adjSpectralDist` if and only if `adjEigenvec M` minimizes
`∑ k, ‖v - adjEigenvec (sample k)‖ ^ 2` over all `v ∈ realizableSpectra V`. -/
theorem isSpectralFrechetMean_iff_sq_dist_le {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V} :
    IsSampleFrechetMean adjSpectralDist sample M ↔
      ∀ v ∈ realizableSpectra V,
        ∑ k : ι, ‖adjEigenvec M - adjEigenvec (sample k)‖ ^ 2 ≤
          ∑ k : ι, ‖v - adjEigenvec (sample k)‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · simp [isSampleFrechetMean_iff, sampleFrechetFun_def]
  · rw [isSampleFrechetMean_iff_sum_le]
    simp_rw [adjSpectralDist_eq_norm_sub]
    refine ⟨fun h v hv ↦ ?_, fun h G ↦ h (adjEigenvec G) (adjEigenvec_mem_realizableSpectra G)⟩
    obtain ⟨G, rfl⟩ := mem_realizableSpectra_iff.mp hv
    exact h G

/-- Spectral-domain characterization of sample Fréchet median graphs: `M` is a sample Fréchet
median under `adjSpectralDist` if and only if `adjEigenvec M` minimizes
`∑ k, ‖v - adjEigenvec (sample k)‖` over all `v ∈ realizableSpectra V`. -/
theorem isSpectralFrechetMedian_iff_dist_le {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V} :
    IsSampleFrechetMedian adjSpectralDist sample M ↔
      ∀ v ∈ realizableSpectra V,
        ∑ k : ι, ‖adjEigenvec M - adjEigenvec (sample k)‖ ≤
          ∑ k : ι, ‖v - adjEigenvec (sample k)‖ := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · simp [isSampleFrechetMedian_iff, sampleFrechetFun_def]
  · rw [isSampleFrechetMedian_iff_sum_le]
    simp_rw [adjSpectralDist_eq_norm_sub]
    refine ⟨fun h v hv ↦ ?_, fun h G ↦ h (adjEigenvec G) (adjEigenvec_mem_realizableSpectra G)⟩
    obtain ⟨G, rfl⟩ := mem_realizableSpectra_iff.mp hv
    exact h G

end RealizableSpectra

/-! ### 2. Sample Mean Spectrum and Edge-Mean Lower Bound -/

section SampleMeanSpectrum

/-- The sample mean spectrum `(Fintype.card ι : ℝ)⁻¹ • ∑ k, adjEigenvec (sample k)` of a finite
sample of simple graphs `sample : ι → SimpleGraph V`. -/
noncomputable def sampleMeanSpectrum {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (sample : ι → SimpleGraph V) : EuclideanSpace ℝ (Fin (Fintype.card V)) :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ k : ι, adjEigenvec (sample k)

/-- Definitional expansion of `sampleMeanSpectrum`. -/
theorem sampleMeanSpectrum_def {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (sample : ι → SimpleGraph V) :
    sampleMeanSpectrum sample =
      (Fintype.card ι : ℝ)⁻¹ • ∑ k : ι, adjEigenvec (sample k) := by
  rfl

/-- The sample mean spectrum of an identically edgeless sample is `0`. -/
@[simp]
theorem sampleMeanSpectrum_bot {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] :
    sampleMeanSpectrum (fun _ : ι ↦ (⊥ : SimpleGraph V)) = 0 := by
  simp [sampleMeanSpectrum_def]

private lemma sum_adjEigenvec_eq_card_smul_sampleMeanSpectrum {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] [Nonempty ι] (sample : ι → SimpleGraph V) :
    ∑ k : ι, adjEigenvec (sample k) =
      (Fintype.card ι : ℝ) • sampleMeanSpectrum sample := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sampleMeanSpectrum_def, smul_smul, mul_inv_cancel₀ hN, one_smul]

private lemma sum_norm_sub_adjEigenvec_sq_eq {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι] (sample : ι → SimpleGraph V)
    (v : EuclideanSpace ℝ (Fin (Fintype.card V))) :
    ∑ k : ι, ‖v - adjEigenvec (sample k)‖ ^ 2 =
      (Fintype.card ι : ℝ) * ‖v - sampleMeanSpectrum sample‖ ^ 2 +
        ∑ k : ι, ‖adjEigenvec (sample k) - sampleMeanSpectrum sample‖ ^ 2 := by
  set μ := sampleMeanSpectrum sample
  have hsum_zero : ∑ k : ι, (μ - adjEigenvec (sample k)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, sum_adjEigenvec_eq_card_smul_sampleMeanSpectrum, sub_self]
  have hterm (k : ι) :
      ‖v - adjEigenvec (sample k)‖ ^ 2 =
        ‖v - μ‖ ^ 2 + 2 * ⟪v - μ, μ - adjEigenvec (sample k)⟫ +
          ‖adjEigenvec (sample k) - μ‖ ^ 2 := by
    have hsplit : v - adjEigenvec (sample k) = (v - μ) + (μ - adjEigenvec (sample k)) := by
      abel
    rw [hsplit, @norm_add_sq_real, norm_sub_rev μ (adjEigenvec (sample k))]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, hsum_zero,
    inner_zero_right, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Half the squared Euclidean norm of `sampleMeanSpectrum sample` is bounded above by the sample
mean number of edges `sampleEdgeMean sample`. -/
theorem half_norm_sq_sampleMeanSpectrum_le_sampleEdgeMean {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] (sample : ι → SimpleGraph V) :
    ‖sampleMeanSpectrum sample‖ ^ 2 / 2 ≤ sampleEdgeMean sample := by
  classical
  rcases isEmpty_or_nonempty ι with hemp | hne
  · simp [sampleMeanSpectrum_def, sampleEdgeMean_def]
  · have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hvar := sum_norm_sub_adjEigenvec_sq_eq sample 0
    simp only [zero_sub, norm_neg] at hvar
    have hnonneg :
        0 ≤ ∑ k : ι, ‖adjEigenvec (sample k) - sampleMeanSpectrum sample‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_edges :
        ∑ k : ι, ‖adjEigenvec (sample k)‖ ^ 2 =
          2 * ((Fintype.card ι : ℝ) * sampleEdgeMean sample) := by
      simp_rw [← two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec, ← Finset.mul_sum,
        sampleEdgeMean_def, mul_inv_cancel_left₀ hN.ne']
    have hmul :
        (Fintype.card ι : ℝ) * ‖sampleMeanSpectrum sample‖ ^ 2 ≤
          2 * ((Fintype.card ι : ℝ) * sampleEdgeMean sample) := by
      linarith
    have hsq : ‖sampleMeanSpectrum sample‖ ^ 2 ≤ 2 * sampleEdgeMean sample :=
      le_of_mul_le_mul_left (by linarith) hN
    linarith

/-- The Euclidean norm of `sampleMeanSpectrum sample` is at most
`√(2 * sampleEdgeMean sample)`. -/
theorem norm_sampleMeanSpectrum_le_sqrt {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (sample : ι → SimpleGraph V) :
    ‖sampleMeanSpectrum sample‖ ≤ Real.sqrt (2 * sampleEdgeMean sample) := by
  have h := half_norm_sq_sampleMeanSpectrum_le_sampleEdgeMean sample
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

end SampleMeanSpectrum

/-! ### 3. Sample Norm Witness and Counterexample to Uncentered Norm Bound -/

section CenterOfMass

/-- In any nonempty finite sample of simple graphs, at least one sampled graph `sample k₀`
satisfies `‖adjEigenvec (sample k₀)‖ ≤ √(2 * sampleEdgeMean sample)`. -/
theorem exists_norm_adjEigenvec_le_sqrt_two_mul_sampleEdgeMean {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] [Nonempty ι] (sample : ι → SimpleGraph V) :
    ∃ k₀ : ι, ‖adjEigenvec (sample k₀)‖ ≤ Real.sqrt (2 * sampleEdgeMean sample) := by
  classical
  obtain ⟨k₀, hk₀⟩ := exists_card_edgeFinset_le_sampleEdgeMean sample
  refine ⟨k₀, ?_⟩
  have hsq : ‖adjEigenvec (sample k₀)‖ ^ 2 ≤ 2 * sampleEdgeMean sample := by
    linarith [two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec (sample k₀)]
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma prod_map_X_sub_C_ne_zero :
    ∀ l : List ℝ, (l.map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod ≠ 0
  | [] => by simp
  | a :: tl => by
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (prod_map_X_sub_C_ne_zero tl)

private lemma roots_prod_map_X_sub_C :
    ∀ l : List ℝ,
      ((l.map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod).roots = (l : Multiset ℝ)
  | [] => by simp
  | a :: tl => by
      simp only [List.map_cons, List.prod_cons]
      have hne :
          (Polynomial.X - Polynomial.C a) *
              (tl.map fun b : ℝ ↦ Polynomial.X - Polynomial.C b).prod ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (prod_map_X_sub_C_ne_zero tl)
      rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, roots_prod_map_X_sub_C tl]
      simp

private lemma pairwise_ge_ofFn_of_antitone {n : ℕ} {f : Fin n → ℝ} (hf : Antitone f) :
    (List.ofFn f).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact hf (Fin.mk_le_mk.mpr hij.le)

private lemma adjEigenvalues_eq_of_charpoly_eq_prod {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {v : Fin n → ℝ} (hv : Antitone v)
    (hchar : (G.adjMatrix ℝ).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (v i))) :
    ∀ i : Fin (Fintype.card (Fin n)),
      G.adjEigenvalues i = v (i.cast (Fintype.card_fin n)) := by
  let w : Fin n → ℝ := fun i ↦ G.adjEigenvalues (i.cast (Fintype.card_fin n).symm)
  have hw_anti : Antitone w := fun i j hij ↦
    G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr hij)
  have hprod_w :
      (G.adjMatrix ℝ).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (w i)) := by
    rw [G.charpoly_adjMatrix_real_eq_prod]
    refine Fintype.prod_equiv (finCongr (Fintype.card_fin n)) _ _ fun i ↦ ?_
    congr 2
  have hlist_prod :
      ((List.ofFn w).map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod =
        ((List.ofFn v).map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod := by
    have heq := hprod_w.symm.trans hchar
    rw [Fin.prod_univ_def, Fin.prod_univ_def] at heq
    simpa only [List.ofFn_eq_map, List.map_map, Function.comp_def] using heq
  have hroots : ((List.ofFn w : List ℝ) : Multiset ℝ) = (List.ofFn v : Multiset ℝ) := by
    rw [← roots_prod_map_X_sub_C (List.ofFn w), ← roots_prod_map_X_sub_C (List.ofFn v),
      hlist_prod]
  have hperm : (List.ofFn w).Perm (List.ofFn v) := Multiset.coe_eq_coe.mp hroots
  have heq : List.ofFn w = List.ofFn v :=
    hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
      (pairwise_ge_ofFn_of_antitone hw_anti) (pairwise_ge_ofFn_of_antitone hv)
  intro i
  let j : Fin n := i.cast (Fintype.card_fin n)
  have hget := congrArg (fun l : List ℝ ↦ l[j.val]?) heq
  simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq] at hget
  have h1 : G.adjEigenvalues i = w j := congrArg G.adjEigenvalues (Fin.ext rfl)
  have h2 : v ⟨j.val, j.isLt⟩ = v j := congrArg v (Fin.ext rfl)
  exact h1.trans (hget.trans h2)

/-- Concrete simple graph on `Fin 6` isomorphic to the disjoint union `K₂ ⊕ K₂ ⊕ K₂` of three
edges, with ordered adjacency spectrum `[1, 1, 1, -1, -1, -1]`. -/
def threeK2FinSix : SimpleGraph (Fin 6) :=
  ((⊤ : SimpleGraph (Fin 2)) ⊕g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)))).map
    ((Equiv.sumCongr (Equiv.refl (Fin 2)) (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).trans
      (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6)).toEmbedding

/-- Definitional expansion of `threeK2FinSix`. -/
theorem threeK2FinSix_def :
    threeK2FinSix =
      ((⊤ : SimpleGraph (Fin 2)) ⊕g
        ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)))).map
          ((Equiv.sumCongr (Equiv.refl (Fin 2)) (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).trans
            (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6)).toEmbedding := by
  rfl

/-- Explicit graph isomorphism `(K₂ ⊕ (K₂ ⊕ K₂)) ≃g threeK2FinSix`. -/
def threeK2FinSixIso :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2)))) ≃g
      threeK2FinSix :=
  Iso.map
    ((Equiv.sumCongr (Equiv.refl (Fin 2)) (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).trans
      (finSumFinEquiv : Fin 2 ⊕ Fin 4 ≃ Fin 6)) _

/-- Concrete simple graph on `Fin 6` isomorphic to the disjoint union `K₃ ⊕ K̄₃` of a triangle and
three isolated vertices, with ordered adjacency spectrum `[2, 0, 0, 0, -1, -1]`. -/
def k3SumBotFinSix : SimpleGraph (Fin 6) :=
  ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 3))).map
    (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).toEmbedding

/-- Definitional expansion of `k3SumBotFinSix`. -/
theorem k3SumBotFinSix_def :
    k3SumBotFinSix =
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 3))).map
        (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).toEmbedding := by
  rfl

/-- Explicit graph isomorphism `(K₃ ⊕ K̄₃) ≃g k3SumBotFinSix`. -/
def k3SumBotFinSixIso :
    ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 3))) ≃g k3SumBotFinSix :=
  Iso.map (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) _

private lemma ofLp_adjEigenvec_threeK2FinSix (i : Fin (Fintype.card (Fin 6))) :
    (adjEigenvec threeK2FinSix).ofLp i =
      (![(1 : ℝ), 1, 1, -1, -1, -1] : Fin 6 → ℝ) (i.cast (Fintype.card_fin 6)) := by
  classical
  let v₀ : Fin 6 → ℝ := ![(1 : ℝ), 1, 1, -1, -1, -1]
  have hv₀ : Antitone v₀ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [v₀] at hab ⊢
  have hchar :
      (threeK2FinSix.adjMatrix ℝ).charpoly =
        ∏ j : Fin 6, (Polynomial.X - Polynomial.C (v₀ j)) := by
    rw [← threeK2FinSixIso.charpoly_adjMatrix_eq ℝ, charpoly_adjMatrix_sum,
      charpoly_adjMatrix_sum, charpoly_adjMatrix_top ℝ, Fintype.card_fin 2, Fin.prod_univ_six]
    change _ =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) *
        (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C (-1))
    simp only [map_one, map_neg]
    norm_num
    ring
  rw [ofLp_adjEigenvec]
  exact adjEigenvalues_eq_of_charpoly_eq_prod threeK2FinSix hv₀ hchar i

private lemma ofLp_adjEigenvec_k3SumBotFinSix (i : Fin (Fintype.card (Fin 6))) :
    (adjEigenvec k3SumBotFinSix).ofLp i =
      (![(2 : ℝ), 0, 0, 0, -1, -1] : Fin 6 → ℝ) (i.cast (Fintype.card_fin 6)) := by
  classical
  let v₁ : Fin 6 → ℝ := ![(2 : ℝ), 0, 0, 0, -1, -1]
  have hv₁ : Antitone v₁ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [v₁] at hab ⊢ <;> norm_num
  have hchar :
      (k3SumBotFinSix.adjMatrix ℝ).charpoly =
        ∏ j : Fin 6, (Polynomial.X - Polynomial.C (v₁ j)) := by
    rw [← k3SumBotFinSixIso.charpoly_adjMatrix_eq ℝ, charpoly_adjMatrix_sum,
      charpoly_adjMatrix_top ℝ, charpoly_adjMatrix_bot ℝ, Fintype.card_fin 3, Fin.prod_univ_six]
    change _ =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 0) *
        (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 0) *
        (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C (-1))
    simp only [map_ofNat, map_zero, map_neg, map_one]
    norm_num
    ring
  rw [ofLp_adjEigenvec]
  exact adjEigenvalues_eq_of_charpoly_eq_prod k3SumBotFinSix hv₁ hchar i

/-- The squared Euclidean norm of `adjEigenvec threeK2FinSix` equals `6`. -/
theorem norm_sq_adjEigenvec_threeK2FinSix :
    ‖adjEigenvec threeK2FinSix‖ ^ 2 = 6 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum := Fintype.sum_equiv (finCongr (Fintype.card_fin 6))
    (fun i : Fin (Fintype.card (Fin 6)) ↦ ‖(adjEigenvec threeK2FinSix).ofLp i‖ ^ 2)
    (fun j : Fin 6 ↦ ‖(![(1 : ℝ), 1, 1, -1, -1, -1] : Fin 6 → ℝ) j‖ ^ 2)
    (fun i ↦ by rw [ofLp_adjEigenvec_threeK2FinSix i]; rfl)
  rw [hsum, Fin.sum_univ_six]
  norm_num

/-- The squared Euclidean norm of `adjEigenvec k3SumBotFinSix` equals `6`. -/
theorem norm_sq_adjEigenvec_k3SumBotFinSix :
    ‖adjEigenvec k3SumBotFinSix‖ ^ 2 = 6 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum := Fintype.sum_equiv (finCongr (Fintype.card_fin 6))
    (fun i : Fin (Fintype.card (Fin 6)) ↦ ‖(adjEigenvec k3SumBotFinSix).ofLp i‖ ^ 2)
    (fun j : Fin 6 ↦ ‖(![(2 : ℝ), 0, 0, 0, -1, -1] : Fin 6 → ℝ) j‖ ^ 2)
    (fun i ↦ by rw [ofLp_adjEigenvec_k3SumBotFinSix i]; rfl)
  rw [hsum, Fin.sum_univ_six]
  norm_num

/-- The squared Euclidean norm of the sample mean spectrum of `![threeK2FinSix, k3SumBotFinSix]`
equals `5` (`(3/2)² + (1/2)² + (1/2)² + (-1/2)² + (-1)² + (-1)² = 5`). -/
theorem norm_sq_sampleMeanSpectrum_threeK2_k3SumBot :
    ‖sampleMeanSpectrum ![threeK2FinSix, k3SumBotFinSix]‖ ^ 2 = 5 := by
  rw [sampleMeanSpectrum_def, Fintype.card_fin 2, Fin.sum_univ_two]
  change ‖(2 : ℝ)⁻¹ • (adjEigenvec threeK2FinSix + adjEigenvec k3SumBotFinSix)‖ ^ 2 = 5
  rw [EuclideanSpace.norm_sq_eq]
  have hsum := Fintype.sum_equiv (finCongr (Fintype.card_fin 6))
    (fun i : Fin (Fintype.card (Fin 6)) ↦
      ‖((2 : ℝ)⁻¹ • (adjEigenvec threeK2FinSix + adjEigenvec k3SumBotFinSix)).ofLp i‖ ^ 2)
    (fun j : Fin 6 ↦
      ‖(2 : ℝ)⁻¹ *
        ((![(1 : ℝ), 1, 1, -1, -1, -1] : Fin 6 → ℝ) j +
          (![(2 : ℝ), 0, 0, 0, -1, -1] : Fin 6 → ℝ) j)‖ ^ 2)
    (fun i ↦ by
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        ofLp_adjEigenvec_threeK2FinSix i, ofLp_adjEigenvec_k3SumBotFinSix i, finCongr_apply])
  rw [hsum, Fin.sum_univ_six]
  norm_num

/-- Counterexample showing that a finite sample of simple graphs on `Fin 6` can satisfy
`‖sampleMeanSpectrum sample‖ < ‖adjEigenvec (sample k)‖` simultaneously for every sample index
`k`: for `sample = ![threeK2FinSix, k3SumBotFinSix]`, both sampled graphs have spectral norm `√6`
while their sample mean spectrum has norm `√5`. -/
theorem centerofmass_counterexample :
    ∃ sample : Fin 2 → SimpleGraph (Fin 6),
      ∀ k : Fin 2, ‖sampleMeanSpectrum sample‖ < ‖adjEigenvec (sample k)‖ := by
  refine ⟨![threeK2FinSix, k3SumBotFinSix], fun k ↦ ?_⟩
  have hmean_sq := norm_sq_sampleMeanSpectrum_threeK2_k3SumBot
  fin_cases k
  · change ‖sampleMeanSpectrum ![threeK2FinSix, k3SumBotFinSix]‖ < ‖adjEigenvec threeK2FinSix‖
    have hk_sq := norm_sq_adjEigenvec_threeK2FinSix
    nlinarith [norm_nonneg (sampleMeanSpectrum ![threeK2FinSix, k3SumBotFinSix]),
      norm_nonneg (adjEigenvec threeK2FinSix)]
  · change ‖sampleMeanSpectrum ![threeK2FinSix, k3SumBotFinSix]‖ < ‖adjEigenvec k3SumBotFinSix‖
    have hk_sq := norm_sq_adjEigenvec_k3SumBotFinSix
    nlinarith [norm_nonneg (sampleMeanSpectrum ![threeK2FinSix, k3SumBotFinSix]),
      norm_nonneg (adjEigenvec k3SumBotFinSix)]

end CenterOfMass

/-! ### 4. Spectral Norm Bounds for Sample Fréchet Mean Graphs -/

section SpectralMeanBounds

/-- Every sample Fréchet mean graph `M` under `adjSpectralDist` has ordered eigenvalue vector
at least as close to `sampleMeanSpectrum sample` in Euclidean norm as any competing simple graph
`H` on `V`. -/
theorem norm_adjEigenvec_sub_sampleMeanSpectrum_le_of_isSpectralFrechetMean {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V}
    {M : SimpleGraph V} (hM : IsSampleFrechetMean adjSpectralDist sample M)
    (H : SimpleGraph V) :
    ‖adjEigenvec M - sampleMeanSpectrum sample‖ ≤
      ‖adjEigenvec H - sampleMeanSpectrum sample‖ := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := isSpectralFrechetMean_iff_sq_dist_le.mp hM (adjEigenvec H)
    (adjEigenvec_mem_realizableSpectra H)
  rw [sum_norm_sub_adjEigenvec_sq_eq sample (adjEigenvec M),
    sum_norm_sub_adjEigenvec_sq_eq sample (adjEigenvec H)] at hsum
  have hsq :
      ‖adjEigenvec M - sampleMeanSpectrum sample‖ ^ 2 ≤
        ‖adjEigenvec H - sampleMeanSpectrum sample‖ ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hN
  rw [← Real.sqrt_sq (norm_nonneg (adjEigenvec M - sampleMeanSpectrum sample)),
    ← Real.sqrt_sq (norm_nonneg (adjEigenvec H - sampleMeanSpectrum sample))]
  exact Real.sqrt_le_sqrt hsq

/-- Sharpened spectral norm bound for sample Fréchet mean graphs: comparing `M` against the
edgeless graph `⊥` yields
`‖adjEigenvec M‖ ^ 2 ≤ 2 * ⟪adjEigenvec M, sampleMeanSpectrum sample⟫` and hence
`‖adjEigenvec M‖ ≤ 2 * √(2 * sampleEdgeMean sample)`. -/
theorem norm_adjEigenvec_le_two_mul_sqrt_of_isSpectralFrechetMean {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V}
    (hM : IsSampleFrechetMean adjSpectralDist sample M) :
    ‖adjEigenvec M‖ ≤ 2 * Real.sqrt (2 * sampleEdgeMean sample) := by
  have hbot := norm_adjEigenvec_sub_sampleMeanSpectrum_le_of_isSpectralFrechetMean hM ⊥
  rw [adjEigenvec_bot, zero_sub, norm_neg] at hbot
  have hsq_le :
      ‖adjEigenvec M - sampleMeanSpectrum sample‖ ^ 2 ≤
        ‖sampleMeanSpectrum sample‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbot 2
  rw [@norm_sub_sq_real] at hsq_le
  have hinner : ‖adjEigenvec M‖ ^ 2 ≤ 2 * ⟪adjEigenvec M, sampleMeanSpectrum sample⟫ := by
    linarith
  have hcs :
      ⟪adjEigenvec M, sampleMeanSpectrum sample⟫ ≤
        ‖adjEigenvec M‖ * ‖sampleMeanSpectrum sample‖ :=
    real_inner_le_norm (adjEigenvec M) (sampleMeanSpectrum sample)
  have htwo_mean : ‖adjEigenvec M‖ ≤ 2 * ‖sampleMeanSpectrum sample‖ := by
    by_cases h0 : ‖adjEigenvec M‖ = 0
    · linarith [norm_nonneg (sampleMeanSpectrum sample)]
    · have hpos : 0 < ‖adjEigenvec M‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  linarith [norm_sampleMeanSpectrum_le_sqrt sample]

/-- Spectral norm bound for sample Fréchet mean graphs (`3 √(2 * sampleEdgeMean sample)`): for a
nonempty sample `sample` and any sample Fréchet mean `M` under `adjSpectralDist`, choosing `k₀`
from `exists_norm_adjEigenvec_le_sqrt_two_mul_sampleEdgeMean` yields
`‖adjEigenvec M - sampleMeanSpectrum sample‖ ≤`
`‖adjEigenvec (sample k₀) - sampleMeanSpectrum sample‖`
and hence `‖adjEigenvec M‖ ≤ 3 * √(2 * sampleEdgeMean sample)`. -/
theorem norm_adjEigenvec_le_three_mul_sqrt_of_isSpectralFrechetMean {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V}
    (hM : IsSampleFrechetMean adjSpectralDist sample M) :
    ‖adjEigenvec M‖ ≤ 3 * Real.sqrt (2 * sampleEdgeMean sample) := by
  obtain ⟨k₀, hk₀⟩ := exists_norm_adjEigenvec_le_sqrt_two_mul_sampleEdgeMean sample
  have hk₀_step :
      ‖adjEigenvec M - sampleMeanSpectrum sample‖ ≤
        ‖adjEigenvec (sample k₀) - sampleMeanSpectrum sample‖ :=
    norm_adjEigenvec_sub_sampleMeanSpectrum_le_of_isSpectralFrechetMean hM (sample k₀)
  have htri₁ :
      ‖adjEigenvec M‖ ≤
        ‖adjEigenvec M - sampleMeanSpectrum sample‖ + ‖sampleMeanSpectrum sample‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (adjEigenvec M - sampleMeanSpectrum sample) (sampleMeanSpectrum sample)
  have htri₂ :
      ‖adjEigenvec (sample k₀) - sampleMeanSpectrum sample‖ ≤
        ‖adjEigenvec (sample k₀)‖ + ‖sampleMeanSpectrum sample‖ :=
    norm_sub_le (adjEigenvec (sample k₀)) (sampleMeanSpectrum sample)
  have hmean := norm_sampleMeanSpectrum_le_sqrt sample
  linarith

end SpectralMeanBounds

/-! ### 5. Spectral Norm Bounds for Sample Fréchet Median Graphs -/

section SpectralMedianBounds

private lemma inv_card_mul_sum_norm_adjEigenvec_le_sqrt {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι] (sample : ι → SimpleGraph V) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, ‖adjEigenvec (sample k)‖ ≤
      Real.sqrt (2 * sampleEdgeMean sample) := by
  classical
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set m : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, ‖adjEigenvec (sample k)‖
  have hm_nonneg : 0 ≤ m :=
    mul_nonneg (inv_nonneg.mpr hN.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hsum_norm : ∑ k : ι, ‖adjEigenvec (sample k)‖ = (Fintype.card ι : ℝ) * m := by
    simp only [m, mul_inv_cancel_left₀ hN.ne']
  have hvar_nonneg : 0 ≤ ∑ k : ι, (‖adjEigenvec (sample k)‖ - m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp :
      ∑ k : ι, (‖adjEigenvec (sample k)‖ - m) ^ 2 =
        (∑ k : ι, ‖adjEigenvec (sample k)‖ ^ 2) - (Fintype.card ι : ℝ) * m ^ 2 := by
    have hterm (k : ι) :
        (‖adjEigenvec (sample k)‖ - m) ^ 2 =
          ‖adjEigenvec (sample k)‖ ^ 2 - 2 * m * ‖adjEigenvec (sample k)‖ + m ^ 2 := by
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_norm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsum_edges :
      ∑ k : ι, ‖adjEigenvec (sample k)‖ ^ 2 =
        2 * ((Fintype.card ι : ℝ) * sampleEdgeMean sample) := by
    simp_rw [← two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec, ← Finset.mul_sum,
      sampleEdgeMean_def, mul_inv_cancel_left₀ hN.ne']
  have hmul :
      (Fintype.card ι : ℝ) * m ^ 2 ≤ (Fintype.card ι : ℝ) * (2 * sampleEdgeMean sample) := by
    linarith
  have hsq : m ^ 2 ≤ 2 * sampleEdgeMean sample := le_of_mul_le_mul_left hmul hN
  rw [← Real.sqrt_sq hm_nonneg]
  exact Real.sqrt_le_sqrt hsq

/-- Sharpened spectral norm bound for sample Fréchet median graphs: comparing `M` against `⊥` via
the triangle inequality and Cauchy–Schwarz yields
`‖adjEigenvec M‖ ≤ 2 * √(2 * sampleEdgeMean sample)`. -/
theorem norm_adjEigenvec_le_two_mul_sqrt_of_isSpectralFrechetMedian {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V}
    (hM : IsSampleFrechetMedian adjSpectralDist sample M) :
    ‖adjEigenvec M‖ ≤ 2 * Real.sqrt (2 * sampleEdgeMean sample) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hbot := isSpectralFrechetMedian_iff_dist_le.mp hM 0 (zero_mem_realizableSpectra V)
  simp only [zero_sub, norm_neg] at hbot
  have htri_sum :
      (Fintype.card ι : ℝ) * ‖adjEigenvec M‖ - ∑ k : ι, ‖adjEigenvec (sample k)‖ ≤
        ∑ k : ι, ‖adjEigenvec M - adjEigenvec (sample k)‖ := by
    have hpoint (k : ι) :
        ‖adjEigenvec M‖ - ‖adjEigenvec (sample k)‖ ≤
          ‖adjEigenvec M - adjEigenvec (sample k)‖ := by
      have h := norm_add_le (adjEigenvec M - adjEigenvec (sample k)) (adjEigenvec (sample k))
      rw [sub_add_cancel] at h
      linarith
    calc
      (Fintype.card ι : ℝ) * ‖adjEigenvec M‖ - ∑ k : ι, ‖adjEigenvec (sample k)‖
          = ∑ k : ι, (‖adjEigenvec M‖ - ‖adjEigenvec (sample k)‖) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ k : ι, ‖adjEigenvec M - adjEigenvec (sample k)‖ :=
            Finset.sum_le_sum fun k _ ↦ hpoint k
  have hle_avg :
      ‖adjEigenvec M‖ ≤
        2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, ‖adjEigenvec (sample k)‖) := by
    have hmul :
        (Fintype.card ι : ℝ) * ‖adjEigenvec M‖ ≤ 2 * ∑ k : ι, ‖adjEigenvec (sample k)‖ := by
      linarith
    have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hN.le)
    rw [inv_mul_cancel_left₀ hN.ne'] at hinv
    linarith
  linarith [inv_card_mul_sum_norm_adjEigenvec_le_sqrt sample]

/-- Spectral norm bound for sample Fréchet median graphs (`3 √(2 * sampleEdgeMean sample)`): for a
nonempty sample `sample` and any sample Fréchet median `M` under `adjSpectralDist`, convexity of
`x ↦ ‖adjEigenvec M - x‖` together with `exists_norm_adjEigenvec_le_sqrt_two_mul_sampleEdgeMean`
yields `‖adjEigenvec M‖ ≤ 3 * √(2 * sampleEdgeMean sample)`. -/
theorem norm_adjEigenvec_le_three_mul_sqrt_of_isSpectralFrechetMedian {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V}
    (hM : IsSampleFrechetMedian adjSpectralDist sample M) :
    ‖adjEigenvec M‖ ≤ 3 * Real.sqrt (2 * sampleEdgeMean sample) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨k₀, hk₀⟩ := exists_norm_adjEigenvec_le_sqrt_two_mul_sampleEdgeMean sample
  have hconv_eq :
      adjEigenvec M - sampleMeanSpectrum sample =
        (Fintype.card ι : ℝ)⁻¹ • ∑ k : ι, (adjEigenvec M - adjEigenvec (sample k)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hN.ne', one_smul,
      ← sampleMeanSpectrum_def]
  have hPhi :
      ‖adjEigenvec M - sampleMeanSpectrum sample‖ ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, ‖adjEigenvec M - adjEigenvec (sample k)‖ := by
    rw [hconv_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)
  have hmed_k₀ :
      (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, ‖adjEigenvec M - adjEigenvec (sample k)‖ ≤
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ k : ι, ‖adjEigenvec (sample k₀) - adjEigenvec (sample k)‖ :=
    mul_le_mul_of_nonneg_left
      (isSpectralFrechetMedian_iff_dist_le.mp hM (adjEigenvec (sample k₀))
        (adjEigenvec_mem_realizableSpectra (sample k₀)))
      (inv_nonneg.mpr hN.le)
  have hA43 :
      (Fintype.card ι : ℝ)⁻¹ *
          ∑ k : ι, ‖adjEigenvec (sample k₀) - adjEigenvec (sample k)‖ ≤
        ‖adjEigenvec (sample k₀)‖ +
          (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, ‖adjEigenvec (sample k)‖ := by
    have hsum_le :
        ∑ k : ι, ‖adjEigenvec (sample k₀) - adjEigenvec (sample k)‖ ≤
          (Fintype.card ι : ℝ) * ‖adjEigenvec (sample k₀)‖ +
            ∑ k : ι, ‖adjEigenvec (sample k)‖ := by
      calc
        ∑ k : ι, ‖adjEigenvec (sample k₀) - adjEigenvec (sample k)‖
            ≤ ∑ k : ι, (‖adjEigenvec (sample k₀)‖ + ‖adjEigenvec (sample k)‖) :=
              Finset.sum_le_sum fun k _ ↦
                norm_sub_le (adjEigenvec (sample k₀)) (adjEigenvec (sample k))
        _ = (Fintype.card ι : ℝ) * ‖adjEigenvec (sample k₀)‖ +
              ∑ k : ι, ‖adjEigenvec (sample k)‖ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hinv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN.le)
    rwa [mul_add, inv_mul_cancel_left₀ hN.ne'] at hinv
  have htri :
      ‖adjEigenvec M‖ ≤
        ‖adjEigenvec M - sampleMeanSpectrum sample‖ + ‖sampleMeanSpectrum sample‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (adjEigenvec M - sampleMeanSpectrum sample) (sampleMeanSpectrum sample)
  linarith [inv_card_mul_sum_norm_adjEigenvec_le_sqrt sample,
    norm_sampleMeanSpectrum_le_sqrt sample]

end SpectralMedianBounds

/-! ### 6. Edge-Count Bounds for Spectral Fréchet Mean and Median Graphs -/

section SpectralEdgeBounds

/-- Every sample Fréchet mean graph `M` computed under `adjSpectralDist` for a nonempty finite
sample has at most `4 * sampleEdgeMean sample` edges. -/
theorem card_edgeFinset_le_four_mul_sampleEdgeMean_of_isSpectralFrechetMean {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V}
    {M : SimpleGraph V} [Fintype M.edgeSet]
    (hM : IsSampleFrechetMean adjSpectralDist sample M) :
    (M.edgeFinset.card : ℝ) ≤ 4 * sampleEdgeMean sample := by
  have hnorm := norm_adjEigenvec_le_two_mul_sqrt_of_isSpectralFrechetMean hM
  have hsq : ‖adjEigenvec M‖ ^ 2 ≤ 8 * sampleEdgeMean sample := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (sampleEdgeMean_nonneg sample))] at hpow
    linarith
  rw [card_edgeFinset_eq_half_norm_sq_adjEigenvec]
  linarith

/-- Every sample Fréchet median graph `M` computed under `adjSpectralDist` for a nonempty finite
sample has at most `4 * sampleEdgeMean sample` edges. -/
theorem card_edgeFinset_le_four_mul_sampleEdgeMean_of_isSpectralFrechetMedian {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V}
    {M : SimpleGraph V} [Fintype M.edgeSet]
    (hM : IsSampleFrechetMedian adjSpectralDist sample M) :
    (M.edgeFinset.card : ℝ) ≤ 4 * sampleEdgeMean sample := by
  have hnorm := norm_adjEigenvec_le_two_mul_sqrt_of_isSpectralFrechetMedian hM
  have hsq : ‖adjEigenvec M‖ ^ 2 ≤ 8 * sampleEdgeMean sample := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two (sampleEdgeMean_nonneg sample))] at hpow
    linarith
  rw [card_edgeFinset_eq_half_norm_sq_adjEigenvec]
  linarith

/-- For any nonempty finite sample of simple graphs, the maximum edge count of a sample Fréchet
mean graph `M_mean` and a sample Fréchet median graph `M_med` under `adjSpectralDist` is at most
`9 * sampleEdgeMean sample`. -/
theorem max_card_edgeFinset_le_nine_mul_sampleEdgeMean_of_isSpectralFrechet {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V}
    {M_mean M_med : SimpleGraph V} [Fintype M_mean.edgeSet] [Fintype M_med.edgeSet]
    (hmean : IsSampleFrechetMean adjSpectralDist sample M_mean)
    (hmed : IsSampleFrechetMedian adjSpectralDist sample M_med) :
    max (M_mean.edgeFinset.card : ℝ) (M_med.edgeFinset.card : ℝ) ≤
      9 * sampleEdgeMean sample := by
  have h1 := card_edgeFinset_le_four_mul_sampleEdgeMean_of_isSpectralFrechetMean hmean
  have h2 := card_edgeFinset_le_four_mul_sampleEdgeMean_of_isSpectralFrechetMedian hmed
  have he := sampleEdgeMean_nonneg sample
  exact max_le (by linarith) (by linarith)

/-- Whenever `0 < sampleEdgeMean sample`, the maximum edge count of a sample Fréchet mean graph
`M_mean` and a sample Fréchet median graph `M_med` under `adjSpectralDist` is strictly less than
`9 * sampleEdgeMean sample`. -/
theorem max_card_edgeFinset_lt_nine_mul_sampleEdgeMean_of_isSpectralFrechet {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V}
    {M_mean M_med : SimpleGraph V} [Fintype M_mean.edgeSet] [Fintype M_med.edgeSet]
    (hmean : IsSampleFrechetMean adjSpectralDist sample M_mean)
    (hmed : IsSampleFrechetMedian adjSpectralDist sample M_med)
    (hpos : 0 < sampleEdgeMean sample) :
    max (M_mean.edgeFinset.card : ℝ) (M_med.edgeFinset.card : ℝ) <
      9 * sampleEdgeMean sample := by
  have h1 := card_edgeFinset_le_four_mul_sampleEdgeMean_of_isSpectralFrechetMean hmean
  have h2 := card_edgeFinset_le_four_mul_sampleEdgeMean_of_isSpectralFrechetMedian hmed
  exact max_lt (by linarith) (by linarith)

end SpectralEdgeBounds

end Papers.arxiv_2105_14397
