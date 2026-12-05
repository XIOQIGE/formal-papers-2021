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

public import PaperLib.Combinatorics.SimpleGraph.Threshold
public import Papers.arxiv_2105_14397.HammingBounds
public import Papers.arxiv_2105_14397.SpectralBounds

import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum

/-!
# Edge-Count Bounds and Asymptotic Sparsity of Sample Fréchet Mean and Median Graphs

This module formalizes the main edge-count bounds and asymptotic sparsity results for sample
Fréchet mean and median simple graphs computed under the graph Hamming distance and the adjacency
spectral pseudometric from Daniel Ferguson and François G. Meyer, *On the Number of Edges of the
Fréchet Mean and Median Graphs* (`arXiv:2105.14397`, §3), together with explicit counterexamples
for the boundary equality and lower-density regimes and a joint non-vacuity witness on `Fin 4`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2105_14397`:

- **Main edge-count bounds (Hamming and spectral)**:
  `theorem1_hamming_bounds`, `theorem1_hamming_mean_sharp`,
  `theorem1_hamming_mean_strict_of_pos_var`, `theorem1_spectral_bounds`,
  `theorem1_spectral_bounds_strict_of_pos_mean`, `theorem1_bounds`.
- **Upper-sparsity preservation (`o(n ^ 2)`)**:
  `sparsity_upper_uniform`, `sparsity_upper_of_asymptoticallyMuchSmaller`.
- **Pairwise edge-disjoint sparse family refuting lower-density (`ω(n)`) inheritance**:
  `disjointSparseSample`, `disjointSparseSample_def`, `disjointSparseSample_adj_iff`,
  `instDecidableRelDisjointSparseSample`, `card_edgeFinset_disjointSparseSample`,
  `asymptoticallyMuchSmaller_disjointSparseSample`,
  `asymptoticallyMuchLarger_disjointSparseSample`,
  `unique_hammingFrechetMedian_disjointSparseSample`,
  `unique_hammingFrechetMean_disjointSparseSample`,
  `exists_hamming_frechet_disjointSparseSample`, `sparsity_lower_hamming_counterexample`.
- **Algebraic step counterexample and joint intended-domain non-vacuity witness**:
  `lemma5_step_counterexample`, `theorem1_joint_nonvacuity_witness`.

## Source correspondence

Corresponds to `arXiv:2105.14397` (`sparsity.tex`, §3):
- `\label{theorem1}`, `\label{bound_hamming}`, `\label{bound_spectral}`:
  `theorem1_hamming_bounds`, `theorem1_hamming_mean_sharp`,
  `theorem1_hamming_mean_strict_of_pos_var`, `theorem1_spectral_bounds`,
  `theorem1_spectral_bounds_strict_of_pos_mean`, `theorem1_bounds`,
  `theorem1_joint_nonvacuity_witness`.
- `\label{sparsity}`:
  `sparsity_upper_of_asymptoticallyMuchSmaller`, `sparsity_upper_uniform`,
  `disjointSparseSample`, `card_edgeFinset_disjointSparseSample`,
  `asymptoticallyMuchSmaller_disjointSparseSample`,
  `asymptoticallyMuchLarger_disjointSparseSample`,
  `unique_hammingFrechetMedian_disjointSparseSample`,
  `unique_hammingFrechetMean_disjointSparseSample`,
  `exists_hamming_frechet_disjointSparseSample`, `sparsity_lower_hamming_counterexample`.

## Formalization Notes

In `arXiv:2105.14397` (`sparsity.tex`):
1. **Boundary equality cases in `\label{bound_hamming}` and `\label{bound_spectral}` and algebraic
   step in `\label{lemma5}`**:
   - `\label{bound_hamming}` (`sparsity.tex`, lines 328–333) states strict inequalities
     `e_{\hat{\mu}} < 2 \bar{e}_N + \sigma_N(e) / \sqrt{2}` and `e_{\hat{m}} < 2 \bar{e}_N`
     (whereas `\label{bound-mbar}` and `\label{bound-lemma5}` state `e_{\hat{m}} \le 2 \bar{e}_N`).
     Both bounds hold unconditionally with `\le` (`theorem1_hamming_bounds`, alongside the variance-
     free bound `e_{\hat{\mu}} \le 2 \bar{e}_N` in `theorem1_hamming_mean_sharp`), while equality
     in both bounds is attained on non-edgeless samples with `\sigma_N(e) = 0`
     (`exists_hamming_mean_and_median_attaining_bounds`), and strict inequality for `e_{\hat{\mu}}`
     holds whenever `0 < \sigma_N^2(e)` (`theorem1_hamming_mean_strict_of_pos_var`). In addition,
     line 727 in the proof of `\label{lemma5}` writes
     `\sqrt{2 \bar{e}_N^2 + \sigma_N^2(e)} \le (\sqrt{2} \bar{e}_N + \sigma_N(e)) / \sqrt{2}`,
     which reverses the root-mean-square / arithmetic-mean inequality whenever
     `\sigma_N(e) \ne \sqrt{2} \bar{e}_N` (`lemma5_step_counterexample`).
   - `\label{bound_spectral}` (`sparsity.tex`, lines 334–339) states strict inequalities
     `e_{\hat{\mu}} < 9 \bar{e}_N` and `e_{\hat{m}} < 9 \bar{e}_N` (whereas
     `\label{frechet-edge-spectral}` states `\le 9 \bar{e}_N`). Unconditionally `\le 9 \bar{e}_N`
     holds (`theorem1_spectral_bounds`, with equality at `\bar{e}_N = 0`), while strict
     `< 9 \bar{e}_N` holds whenever `0 < \bar{e}_N` (`theorem1_spectral_bounds_strict_of_pos_mean`).
2. **Lower-density (`\omega(n)`) clause of `\label{sparsity}` (`sparsity.tex`, lines 360–372)**:
   `\label{sparsity}` defines sparsity by the two-sided asymptotic condition
   `e(A^{(k)}) = o(n^2)` and `e(A^{(k)}) = \omega(n)`, asserting that sample Fréchet mean and
   median graphs inherit both clauses from `\label{theorem1}`. Because `\label{theorem1}` supplies
   only upper bounds on edge counts, the `o(n^2)` upper-sparsity bound transfers unconditionally
   (`sparsity_upper_of_asymptoticallyMuchSmaller`, `sparsity_upper_uniform`), whereas `\omega(n)`
   lower-density inheritance fails in general: for the 3-graph pairwise edge-disjoint bipartite
   family `disjointSparseSample n : Fin 3 → SimpleGraph (Fin n)`, each sampled graph has
   `(n - 3 \lfloor\sqrt{n}\rfloor) \lfloor\sqrt{n}\rfloor` edges (`o(n^2)` and `\omega(n)`), yet
   the edgeless graph `⊥` (with `0` edges, hence not `\omega(n)`) is the unique sample Hamming
   Fréchet median for all `n` and the unique sample Hamming Fréchet mean for all `n ≥ 16`
   (`sparsity_lower_hamming_counterexample`).
-/

public section

namespace Papers.arxiv_2105_14397

open Filter Topology SimpleGraph
open scoped Polynomial

/-! ### 1. Edge-Count Bounds for Sample Fréchet Mean and Median Graphs -/

section Theorem1Bounds

/-- For any nonempty finite sample `sample : ι → SimpleGraph V` on a finite vertex type `V`, every
sample Hamming Fréchet mean `M_mean` and sample Hamming Fréchet median `M_med` satisfy
`#M_mean.edgeFinset ≤ 2 * sampleEdgeMean sample + sampleEdgeStd sample / √2` and
`#M_med.edgeFinset ≤ 2 * sampleEdgeMean sample`. -/
theorem theorem1_hamming_bounds {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    {sample : ι → SimpleGraph V} {M_mean M_med : SimpleGraph V}
    [Fintype M_mean.edgeSet] [Fintype M_med.edgeSet]
    (hmean : IsSampleFrechetMean graphHammingDistReal sample M_mean)
    (hmed : IsSampleFrechetMedian graphHammingDistReal sample M_med) :
    (M_mean.edgeFinset.card : ℝ) ≤
        2 * sampleEdgeMean sample + sampleEdgeStd sample / Real.sqrt 2 ∧
      (M_med.edgeFinset.card : ℝ) ≤ 2 * sampleEdgeMean sample :=
  ⟨card_edgeFinset_le_hamming_bound_of_isHammingFrechetMean hmean,
    card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMedian hmed⟩

/-- Sharpened variance-free Hamming Fréchet mean bound: for any nonempty finite sample
`sample : ι → SimpleGraph V` on a finite vertex type `V`, every sample Hamming Fréchet mean
`M_mean` satisfies `#M_mean.edgeFinset ≤ 2 * sampleEdgeMean sample`. -/
theorem theorem1_hamming_mean_sharp {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    {sample : ι → SimpleGraph V} {M_mean : SimpleGraph V} [Fintype M_mean.edgeSet]
    (hmean : IsSampleFrechetMean graphHammingDistReal sample M_mean) :
    (M_mean.edgeFinset.card : ℝ) ≤ 2 * sampleEdgeMean sample :=
  card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMean hmean

/-- When the sample edge variance `sampleEdgeVar sample` is strictly positive, every sample Hamming
Fréchet mean `M_mean` satisfies the strict inequality
`#M_mean.edgeFinset < 2 * sampleEdgeMean sample + sampleEdgeStd sample / √2`. -/
theorem theorem1_hamming_mean_strict_of_pos_var {V ι : Type*} [Fintype V] [Fintype ι]
    [Nonempty ι] {sample : ι → SimpleGraph V} {M_mean : SimpleGraph V} [Fintype M_mean.edgeSet]
    (hmean : IsSampleFrechetMean graphHammingDistReal sample M_mean)
    (hvar : 0 < sampleEdgeVar sample) :
    (M_mean.edgeFinset.card : ℝ) <
      2 * sampleEdgeMean sample + sampleEdgeStd sample / Real.sqrt 2 :=
  card_edgeFinset_lt_hamming_bound_of_isHammingFrechetMean_of_pos_var hmean hvar

/-- For any nonempty finite sample `sample : ι → SimpleGraph V` on a finite vertex type `V`, every
sample Fréchet mean `M_mean` and sample Fréchet median `M_med` computed under `adjSpectralDist`
satisfy `#M_mean.edgeFinset ≤ 9 * sampleEdgeMean sample` and
`#M_med.edgeFinset ≤ 9 * sampleEdgeMean sample`. -/
theorem theorem1_spectral_bounds {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    [Nonempty ι] {sample : ι → SimpleGraph V} {M_mean M_med : SimpleGraph V}
    [Fintype M_mean.edgeSet] [Fintype M_med.edgeSet]
    (hmean : IsSampleFrechetMean adjSpectralDist sample M_mean)
    (hmed : IsSampleFrechetMedian adjSpectralDist sample M_med) :
    (M_mean.edgeFinset.card : ℝ) ≤ 9 * sampleEdgeMean sample ∧
      (M_med.edgeFinset.card : ℝ) ≤ 9 * sampleEdgeMean sample :=
  max_le_iff.mp (max_card_edgeFinset_le_nine_mul_sampleEdgeMean_of_isSpectralFrechet hmean hmed)

/-- Whenever `0 < sampleEdgeMean sample`, every sample Fréchet mean `M_mean` and sample Fréchet
median `M_med` computed under `adjSpectralDist` satisfy the strict inequalities
`#M_mean.edgeFinset < 9 * sampleEdgeMean sample` and
`#M_med.edgeFinset < 9 * sampleEdgeMean sample`. -/
theorem theorem1_spectral_bounds_strict_of_pos_mean {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M_mean M_med : SimpleGraph V}
    [Fintype M_mean.edgeSet] [Fintype M_med.edgeSet]
    (hmean : IsSampleFrechetMean adjSpectralDist sample M_mean)
    (hmed : IsSampleFrechetMedian adjSpectralDist sample M_med)
    (hpos : 0 < sampleEdgeMean sample) :
    (M_mean.edgeFinset.card : ℝ) < 9 * sampleEdgeMean sample ∧
      (M_med.edgeFinset.card : ℝ) < 9 * sampleEdgeMean sample :=
  max_lt_iff.mp
    (max_card_edgeFinset_lt_nine_mul_sampleEdgeMean_of_isSpectralFrechet hmean hmed hpos)

/-- Combined edge-count upper bounds for sample Fréchet mean and median simple graphs computed
under both the graph Hamming distance (`M_hamMean`, `M_hamMed`) and the adjacency spectral
pseudometric (`M_specMean`, `M_specMed`). -/
theorem theorem1_bounds {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    {sample : ι → SimpleGraph V}
    {M_hamMean M_hamMed M_specMean M_specMed : SimpleGraph V}
    [Fintype M_hamMean.edgeSet] [Fintype M_hamMed.edgeSet]
    [Fintype M_specMean.edgeSet] [Fintype M_specMed.edgeSet]
    (hhamMean : IsSampleFrechetMean graphHammingDistReal sample M_hamMean)
    (hhamMed : IsSampleFrechetMedian graphHammingDistReal sample M_hamMed)
    (hspecMean : IsSampleFrechetMean adjSpectralDist sample M_specMean)
    (hspecMed : IsSampleFrechetMedian adjSpectralDist sample M_specMed) :
    (M_hamMean.edgeFinset.card : ℝ) ≤
        2 * sampleEdgeMean sample + sampleEdgeStd sample / Real.sqrt 2 ∧
      (M_hamMed.edgeFinset.card : ℝ) ≤ 2 * sampleEdgeMean sample ∧
      (M_specMean.edgeFinset.card : ℝ) ≤ 9 * sampleEdgeMean sample ∧
      (M_specMed.edgeFinset.card : ℝ) ≤ 9 * sampleEdgeMean sample := by
  have hham := theorem1_hamming_bounds hhamMean hhamMed
  have hspec := theorem1_spectral_bounds hspecMean hspecMed
  exact ⟨hham.1, hham.2, hspec.1, hspec.2⟩

end Theorem1Bounds

/-! ### 2. Upper-Sparsity Preservation (`o(n ^ 2)`) for Sample Fréchet Means and Medians -/

section UpperSparsity

private lemma asymptoticallyMuchSmaller_of_eventually_le {f δ γ : ℕ → ℝ} {c : ℝ}
    (hδ : ProbabilityTheory.AsymptoticallyMuchSmaller δ γ)
    (hγ_nonneg : ∀ᶠ n in atTop, 0 ≤ γ n)
    (hf_nonneg : ∀ᶠ n in atTop, 0 ≤ f n)
    (hle : ∀ᶠ n in atTop, f n ≤ c * δ n) :
    ProbabilityTheory.AsymptoticallyMuchSmaller f γ := by
  have hcδ := hδ.const_mul_left c
  rw [ProbabilityTheory.asymptoticallyMuchSmaller_iff] at hcδ ⊢
  refine ⟨hcδ.1, squeeze_zero' ?_ ?_ hcδ.2⟩
  · filter_upwards [hf_nonneg, hγ_nonneg] with n hfn hγn
    exact div_nonneg hfn hγn
  · filter_upwards [hle, hγ_nonneg] with n hlen hγn
    exact div_le_div_of_nonneg_right hlen hγn

/-- Uniform upper-sparsity transfer across varying nonempty finite sample index types `ι n`: if an
envelope `B : ℕ → ℝ` satisfies `B ≪ n ^ 2` and eventually bounds every sampled edge count
`#(sample n k).edgeFinset ≤ B n`, then any sequences `M_hamMean`, `M_hamMed`, `M_specMean`, and
`M_specMed` that are eventually sample Fréchet means and medians under `graphHammingDistReal` and
`adjSpectralDist` also satisfy `#(M n).edgeFinset ≪ n ^ 2`. -/
theorem sparsity_upper_uniform {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (sample : (n : ℕ) → ι n → SimpleGraph (Fin n)) [∀ n k, Fintype (sample n k).edgeSet]
    {B : ℕ → ℝ} (hB : ProbabilityTheory.AsymptoticallyMuchSmaller B (fun n ↦ (n : ℝ) ^ 2))
    (hbound : ∀ᶠ n in atTop, ∀ k : ι n, ((sample n k).edgeFinset.card : ℝ) ≤ B n)
    {M_hamMean M_hamMed M_specMean M_specMed : (n : ℕ) → SimpleGraph (Fin n)}
    [∀ n, Fintype (M_hamMean n).edgeSet] [∀ n, Fintype (M_hamMed n).edgeSet]
    [∀ n, Fintype (M_specMean n).edgeSet] [∀ n, Fintype (M_specMed n).edgeSet]
    (hhamMean : ∀ᶠ n in atTop, IsSampleFrechetMean graphHammingDistReal (sample n) (M_hamMean n))
    (hhamMed : ∀ᶠ n in atTop, IsSampleFrechetMedian graphHammingDistReal (sample n) (M_hamMed n))
    (hspecMean : ∀ᶠ n in atTop, IsSampleFrechetMean adjSpectralDist (sample n) (M_specMean n))
    (hspecMed : ∀ᶠ n in atTop, IsSampleFrechetMedian adjSpectralDist (sample n) (M_specMed n)) :
    ProbabilityTheory.AsymptoticallyMuchSmaller
        (fun n ↦ ((M_hamMean n).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ) ^ 2) ∧
      ProbabilityTheory.AsymptoticallyMuchSmaller
        (fun n ↦ ((M_hamMed n).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ) ^ 2) ∧
      ProbabilityTheory.AsymptoticallyMuchSmaller
        (fun n ↦ ((M_specMean n).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ) ^ 2) ∧
      ProbabilityTheory.AsymptoticallyMuchSmaller
        (fun n ↦ ((M_specMed n).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ) ^ 2) := by
  have hγ_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) ^ 2 :=
    Eventually.of_forall fun _ ↦ sq_nonneg _
  have hB_nonneg : ∀ᶠ n in atTop, 0 ≤ B n := by
    filter_upwards [hbound] with n hn
    obtain ⟨k₀⟩ := (inferInstance : Nonempty (ι n))
    exact (Nat.cast_nonneg _).trans (hn k₀)
  have hmean_le : ∀ᶠ n in atTop, sampleEdgeMean (sample n) ≤ B n := by
    filter_upwards [hbound] with n hn
    exact sampleEdgeMean_le_of_forall_le (sample n) hn
  have hstd_le : ∀ᶠ n in atTop, sampleEdgeStd (sample n) ≤ B n := by
    filter_upwards [hbound, hB_nonneg] with n hn hBn
    exact sampleEdgeStd_le_of_forall_le (sample n) hBn hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine asymptoticallyMuchSmaller_of_eventually_le (c := 2 + (Real.sqrt 2)⁻¹) hB hγ_nonneg
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) ?_
    filter_upwards [hhamMean, hmean_le, hstd_le] with n hM hm hs
    have hb := card_edgeFinset_le_hamming_bound_of_isHammingFrechetMean hM
    have hs_div : sampleEdgeStd (sample n) / Real.sqrt 2 ≤ B n / Real.sqrt 2 :=
      div_le_div_of_nonneg_right hs (Real.sqrt_nonneg 2)
    have hrew : (2 + (Real.sqrt 2)⁻¹) * B n = 2 * B n + B n / Real.sqrt 2 := by
      rw [div_eq_mul_inv]
      ring
    linarith
  · refine asymptoticallyMuchSmaller_of_eventually_le (c := 2) hB hγ_nonneg
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) ?_
    filter_upwards [hhamMed, hmean_le] with n hM hm
    linarith [card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMedian hM]
  · refine asymptoticallyMuchSmaller_of_eventually_le (c := 9) hB hγ_nonneg
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) ?_
    filter_upwards [hspecMean, hspecMed, hmean_le] with n hM hMed hm
    linarith [(theorem1_spectral_bounds hM hMed).1]
  · refine asymptoticallyMuchSmaller_of_eventually_le (c := 9) hB hγ_nonneg
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) ?_
    filter_upwards [hspecMean, hspecMed, hmean_le] with n hMean hM hm
    linarith [(theorem1_spectral_bounds hMean hM).2]

/-- Fixed-sample-size upper-sparsity preservation: for a nonempty finite index type `ι`, if each
graph sequence `n ↦ sample n k` (`k : ι`) satisfies `#(sample n k).edgeFinset ≪ n ^ 2`, then any
sequences `M_hamMean`, `M_hamMed`, `M_specMean`, and `M_specMed` that are eventually sample Fréchet
means and medians under `graphHammingDistReal` and `adjSpectralDist` also satisfy
`#(M n).edgeFinset ≪ n ^ 2`. -/
theorem sparsity_upper_of_asymptoticallyMuchSmaller {ι : Type*} [Fintype ι] [Nonempty ι]
    (sample : (n : ℕ) → ι → SimpleGraph (Fin n)) [∀ n k, Fintype (sample n k).edgeSet]
    (hsparse : ∀ k : ι, ProbabilityTheory.AsymptoticallyMuchSmaller
      (fun n ↦ ((sample n k).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ) ^ 2))
    {M_hamMean M_hamMed M_specMean M_specMed : (n : ℕ) → SimpleGraph (Fin n)}
    [∀ n, Fintype (M_hamMean n).edgeSet] [∀ n, Fintype (M_hamMed n).edgeSet]
    [∀ n, Fintype (M_specMean n).edgeSet] [∀ n, Fintype (M_specMed n).edgeSet]
    (hhamMean : ∀ᶠ n in atTop, IsSampleFrechetMean graphHammingDistReal (sample n) (M_hamMean n))
    (hhamMed : ∀ᶠ n in atTop, IsSampleFrechetMedian graphHammingDistReal (sample n) (M_hamMed n))
    (hspecMean : ∀ᶠ n in atTop, IsSampleFrechetMean adjSpectralDist (sample n) (M_specMean n))
    (hspecMed : ∀ᶠ n in atTop, IsSampleFrechetMedian adjSpectralDist (sample n) (M_specMed n)) :
    ProbabilityTheory.AsymptoticallyMuchSmaller
        (fun n ↦ ((M_hamMean n).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ) ^ 2) ∧
      ProbabilityTheory.AsymptoticallyMuchSmaller
        (fun n ↦ ((M_hamMed n).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ) ^ 2) ∧
      ProbabilityTheory.AsymptoticallyMuchSmaller
        (fun n ↦ ((M_specMean n).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ) ^ 2) ∧
      ProbabilityTheory.AsymptoticallyMuchSmaller
        (fun n ↦ ((M_specMed n).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ) ^ 2) := by
  let B : ℕ → ℝ := fun n ↦ ∑ j : ι, ((sample n j).edgeFinset.card : ℝ)
  have hB : ProbabilityTheory.AsymptoticallyMuchSmaller B (fun n ↦ (n : ℝ) ^ 2) := by
    obtain ⟨k₀⟩ := (inferInstance : Nonempty ι)
    rw [ProbabilityTheory.asymptoticallyMuchSmaller_iff]
    refine ⟨(ProbabilityTheory.asymptoticallyMuchSmaller_iff.mp (hsparse k₀)).1, ?_⟩
    have hsum_tendsto :
        ∀ s : Finset ι,
          Tendsto (fun n ↦ ∑ j ∈ s, ((sample n j).edgeFinset.card : ℝ) / (n : ℝ) ^ 2)
            atTop (𝓝 0) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hjs ih =>
        simp_rw [Finset.sum_insert hjs]
        simpa only [add_zero] using
          ((ProbabilityTheory.asymptoticallyMuchSmaller_iff.mp (hsparse j)).2).add ih
    exact (hsum_tendsto Finset.univ).congr fun n ↦ (Finset.sum_div _ _ _).symm
  have hbound : ∀ᶠ n in atTop, ∀ k : ι, ((sample n k).edgeFinset.card : ℝ) ≤ B n :=
    Eventually.of_forall fun n k ↦
      Finset.single_le_sum (f := fun j : ι ↦ ((sample n j).edgeFinset.card : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ k)
  exact sparsity_upper_uniform (ι := fun _ ↦ ι) sample hB hbound hhamMean hhamMed hspecMean
    hspecMed

end UpperSparsity

/-! ### 3. Disjoint-Sample Counterexample to Lower-Sparsity (`ω(n)`) Inheritance -/

section DisjointSparseCounterexample

/-- Three-element family of pairwise edge-disjoint complete bipartite simple graphs on `Fin n`:
for `k : Fin 3`, `disjointSparseSample n k` connects every vertex in
`{u : Fin n | 3 * Nat.sqrt n ≤ u.val}` to every vertex in
`{v : Fin n | k.val * Nat.sqrt n ≤ v.val ∧ v.val < (k.val + 1) * Nat.sqrt n}`. -/
def disjointSparseSample (n : ℕ) (k : Fin 3) : SimpleGraph (Fin n) where
  Adj u v :=
    (3 * Nat.sqrt n ≤ u.val ∧ k.val * Nat.sqrt n ≤ v.val ∧ v.val < (k.val + 1) * Nat.sqrt n) ∨
      (3 * Nat.sqrt n ≤ v.val ∧ k.val * Nat.sqrt n ≤ u.val ∧ u.val < (k.val + 1) * Nat.sqrt n)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    have hk : (k.val + 1) * Nat.sqrt n ≤ 3 * Nat.sqrt n := Nat.mul_le_mul_right _ (by omega)
    rcases h with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega⟩

/-- Definitional expansion of `disjointSparseSample`. -/
theorem disjointSparseSample_def (n : ℕ) (k : Fin 3) :
    disjointSparseSample n k =
      { Adj := fun u v ↦
          (3 * Nat.sqrt n ≤ u.val ∧ k.val * Nat.sqrt n ≤ v.val ∧ v.val < (k.val + 1) * Nat.sqrt n) ∨
            (3 * Nat.sqrt n ≤ v.val ∧ k.val * Nat.sqrt n ≤ u.val ∧ u.val < (k.val + 1) * Nat.sqrt n)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ by
          have hk := Nat.mul_le_mul_right (Nat.sqrt n) (by omega : k.val + 1 ≤ 3)
          rcases h with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega⟩ } := by
  rfl

@[simp, grind =]
theorem disjointSparseSample_adj_iff (n : ℕ) (k : Fin 3) (u v : Fin n) :
    (disjointSparseSample n k).Adj u v ↔
      (3 * Nat.sqrt n ≤ u.val ∧ k.val * Nat.sqrt n ≤ v.val ∧ v.val < (k.val + 1) * Nat.sqrt n) ∨
        (3 * Nat.sqrt n ≤ v.val ∧ k.val * Nat.sqrt n ≤ u.val ∧
          u.val < (k.val + 1) * Nat.sqrt n) := by
  exact Iff.rfl

/-- Decidable adjacency relation on `disjointSparseSample n k`. -/
instance instDecidableRelDisjointSparseSample (n : ℕ) (k : Fin 3) :
    DecidableRel (disjointSparseSample n k).Adj := fun u v ↦
  decidable_of_iff _ (disjointSparseSample_adj_iff n k u v).symm

private lemma eq_of_disjointSparseSample_adj {n : ℕ} {k₁ k₂ : Fin 3} {u v : Fin n}
    (h₁ : (disjointSparseSample n k₁).Adj u v) (h₂ : (disjointSparseSample n k₂).Adj u v) :
    k₁ = k₂ := by
  have hk₁ := Nat.mul_le_mul_right (Nat.sqrt n) (by omega : k₁.val + 1 ≤ 3)
  have hk₂ := Nat.mul_le_mul_right (Nat.sqrt n) (by omega : k₂.val + 1 ≤ 3)
  have hinterval {w : Fin n} {a b : Fin 3}
      (ha : a.val * Nat.sqrt n ≤ w.val ∧ w.val < (a.val + 1) * Nat.sqrt n)
      (hb : b.val * Nat.sqrt n ≤ w.val ∧ w.val < (b.val + 1) * Nat.sqrt n) : a = b := by
    by_contra hab
    rcases Nat.lt_or_gt_of_ne (fun h ↦ hab (Fin.ext h)) with hlt | hgt
    · have hle := Nat.mul_le_mul_right (Nat.sqrt n) (by omega : a.val + 1 ≤ b.val); omega
    · have hle := Nat.mul_le_mul_right (Nat.sqrt n) (by omega : b.val + 1 ≤ a.val); omega
  rcases h₁ with ⟨hu₁, hv₁⟩ | ⟨hv₁, hu₁⟩ <;> rcases h₂ with ⟨hu₂, hv₂⟩ | ⟨hv₂, hu₂⟩
  · exact hinterval hv₁ hv₂
  · omega
  · omega
  · exact hinterval hu₁ hu₂

private lemma pairwise_disjoint_edgeFinset_disjointSparseSample (n : ℕ) :
    Pairwise fun k₁ k₂ : Fin 3 ↦
      Disjoint (disjointSparseSample n k₁).edgeFinset (disjointSparseSample n k₂).edgeFinset := by
  intro k₁ k₂ hne; rw [Finset.disjoint_left]; intro e he₁ he₂
  induction e using Sym2.ind with
  | _ u v => exact hne (eq_of_disjointSparseSample_adj (by simpa using he₁) (by simpa using he₂))

private lemma edgeVoteCount_disjointSparseSample_le_one (n : ℕ) (u v : Fin n) :
    edgeVoteCount (disjointSparseSample n) u v ≤ 1 := by
  rw [edgeVoteCount_def]
  refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
  exact eq_of_disjointSparseSample_adj (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2

private lemma card_filter_Ico_fin {n a b : ℕ} (hb : b ≤ n) (hab : a ≤ b) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b).card = b - a := by
  rw [← Finset.card_fin (b - a)]
  refine Finset.card_bij
    (fun (i : Fin n) hi ↦ (⟨i.val - a, by
      have h := (Finset.mem_filter.mp hi).2
      omega⟩ : Fin (b - a)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
    (fun t _ ↦ ⟨⟨a + t.val, by omega⟩, ?_, ?_⟩)
  · have h₁ := (Finset.mem_filter.mp hi₁).2
    have h₂ := (Finset.mem_filter.mp hi₂).2
    have hv : i₁.val - a = i₂.val - a := congrArg Fin.val h
    exact Fin.ext (by omega)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    exact ⟨by omega, by omega⟩
  · exact Fin.ext (by dsimp only; omega)

/-- Exact edge count of `disjointSparseSample n k`: for every `n : ℕ` and `k : Fin 3`,
`#(disjointSparseSample n k).edgeFinset = (n - 3 * Nat.sqrt n) * Nat.sqrt n`. -/
theorem card_edgeFinset_disjointSparseSample (n : ℕ) (k : Fin 3) :
    (disjointSparseSample n k).edgeFinset.card = (n - 3 * Nat.sqrt n) * Nat.sqrt n := by
  let s := Nat.sqrt n
  have hk : (k.val + 1) * s ≤ 3 * s := Nat.mul_le_mul_right s (by omega)
  have hsum :
      (disjointSparseSample n k).edgeFinset.card =
        ∑ i : Fin n, ∑ j : Fin n with i < j, (disjointSparseSample n k).adjMatrix ℕ i j := by
    simpa only [Nat.cast_id] using
      card_edgeFinset_eq_sum_lt_adjMatrix (disjointSparseSample n k) ℕ
  have hiff (i j : Fin n) :
      (i < j ∧ (disjointSparseSample n k).Adj i j) ↔
        (k.val * s ≤ i.val ∧ i.val < (k.val + 1) * s) ∧ 3 * s ≤ j.val := by
    rw [Fin.lt_def, disjointSparseSample_adj_iff]
    change (i.val < j.val ∧
        ((3 * s ≤ i.val ∧ k.val * s ≤ j.val ∧ j.val < (k.val + 1) * s) ∨
          (3 * s ≤ j.val ∧ k.val * s ≤ i.val ∧ i.val < (k.val + 1) * s))) ↔ _
    constructor
    · rintro ⟨hij, ⟨h1, _, h3⟩ | ⟨h1, h2, h3⟩⟩
      · omega
      · exact ⟨⟨h2, h3⟩, h1⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by omega, Or.inr ⟨h3, h1, h2⟩⟩
  have hprod :
      (∑ i : Fin n, ∑ j : Fin n with i < j, (disjointSparseSample n k).adjMatrix ℕ i j) =
        (Finset.univ.filter fun i : Fin n ↦ k.val * s ≤ i.val ∧ i.val < (k.val + 1) * s).card *
          (Finset.univ.filter fun j : Fin n ↦ 3 * s ≤ j.val).card := by
    simp_rw [Finset.sum_filter, adjMatrix_apply, ← ite_and, hiff]
    have hmul (i j : Fin n) :
        (if (k.val * s ≤ i.val ∧ i.val < (k.val + 1) * s) ∧ 3 * s ≤ j.val then 1 else 0) =
          (if k.val * s ≤ i.val ∧ i.val < (k.val + 1) * s then 1 else 0) *
            (if 3 * s ≤ j.val then 1 else 0) := by
      split_ifs <;> simp_all
    simp_rw [hmul, ← Finset.mul_sum, ← Finset.sum_mul, Finset.card_filter]
  rw [hsum, hprod]
  by_cases hlt : 3 * s < n
  · have hc₁ :
        (Finset.univ.filter fun i : Fin n ↦ k.val * s ≤ i.val ∧ i.val < (k.val + 1) * s).card =
          s := by
      rw [card_filter_Ico_fin (by omega) (Nat.mul_le_mul_right s (by omega))]
      have hadd : (k.val + 1) * s = k.val * s + s := by ring
      omega
    have hc₂ : (Finset.univ.filter fun j : Fin n ↦ 3 * s ≤ j.val).card = n - 3 * s := by
      have hfilt :
          (Finset.univ.filter fun j : Fin n ↦ 3 * s ≤ j.val) =
            Finset.univ.filter (fun j : Fin n ↦ 3 * s ≤ j.val ∧ j.val < n) := by
        ext j
        simp
      rw [hfilt, card_filter_Ico_fin le_rfl (by omega)]
    rw [hc₁, hc₂, Nat.mul_comm]
  · have hc₂ : (Finset.univ.filter fun j : Fin n ↦ 3 * s ≤ j.val).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      have hj := j.isLt
      omega
    have hsub : n - 3 * s = 0 := by omega
    rw [hc₂, hsub, mul_zero, zero_mul]

private lemma tendsto_inv_nat_sqrt_atTop :
    Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop.mpr fun B ↦ ?_)
  obtain ⟨M, hM⟩ := exists_nat_ge B
  refine eventually_atTop.mpr ⟨M * M, fun n hn ↦ hM.trans ?_⟩
  exact_mod_cast (Nat.sqrt_eq M).symm.le.trans (Nat.sqrt_le_sqrt hn)

/-- Each member sequence `n ↦ disjointSparseSample n k` (`k : Fin 3`) satisfies the upper-sparsity
condition `#(disjointSparseSample n k).edgeFinset ≪ n ^ 2`. -/
theorem asymptoticallyMuchSmaller_disjointSparseSample (k : Fin 3) :
    ProbabilityTheory.AsymptoticallyMuchSmaller
      (fun n ↦ ((disjointSparseSample n k).edgeFinset.card : ℝ))
      (fun n ↦ (n : ℝ) ^ 2) := by
  rw [ProbabilityTheory.asymptoticallyMuchSmaller_iff]
  refine ⟨(eventually_ge_atTop 1).mono fun n hn ↦ by positivity, ?_⟩
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_
    tendsto_inv_nat_sqrt_atTop
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [card_edgeFinset_disjointSparseSample]
  have hs_pos : 1 ≤ Nat.sqrt n := by
    simpa only [Nat.sqrt_eq 1] using Nat.sqrt_le_sqrt hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsR_pos : (0 : ℝ) < Nat.sqrt n := by positivity
  have hle_mul :
      (((n - 3 * Nat.sqrt n) * Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) * (Nat.sqrt n : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (Nat.sqrt n) (Nat.sub_le n (3 * Nat.sqrt n))
  have hsq_le : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.sqrt_le n
  calc
    (((n - 3 * Nat.sqrt n) * Nat.sqrt n : ℕ) : ℝ) / (n : ℝ) ^ 2
        ≤ ((n : ℝ) * (Nat.sqrt n : ℝ)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hle_mul (sq_nonneg _)
    _ = (Nat.sqrt n : ℝ) / (n : ℝ) := by
          rw [sq, mul_div_mul_left _ _ hn_pos.ne']
    _ ≤ (Nat.sqrt n : ℝ)⁻¹ := by
          rw [← one_div, div_le_div_iff₀ hn_pos hsR_pos]
          linarith

/-- Each member sequence `n ↦ disjointSparseSample n k` (`k : Fin 3`) satisfies the lower-density
condition `#(disjointSparseSample n k).edgeFinset ≫ n`. -/
theorem asymptoticallyMuchLarger_disjointSparseSample (k : Fin 3) :
    ProbabilityTheory.AsymptoticallyMuchLarger
      (fun n ↦ ((disjointSparseSample n k).edgeFinset.card : ℝ))
      (fun n ↦ (n : ℝ)) := by
  rw [ProbabilityTheory.asymptoticallyMuchLarger_iff]
  have hpos_tail :
      ∀ᶠ n in atTop, 0 < ((disjointSparseSample n k).edgeFinset.card : ℝ) := by
    filter_upwards [eventually_ge_atTop 16] with n hn
    rw [card_edgeFinset_disjointSparseSample]
    have hs4 : 4 ≤ Nat.sqrt n := by
      simpa only [Nat.sqrt_eq 4] using Nat.sqrt_le_sqrt hn
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h4s : 4 * Nat.sqrt n ≤ n := by nlinarith
    have hmul_pos : 0 < (n - 3 * Nat.sqrt n) * Nat.sqrt n :=
      Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hmul_pos
  refine ⟨hpos_tail.mono fun _ h ↦ h.ne', ?_⟩
  have htwo_inv : Tendsto (fun n : ℕ ↦ 2 * (Nat.sqrt n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_inv_nat_sqrt_atTop
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    htwo_inv
  filter_upwards [eventually_ge_atTop 36] with n hn
  rw [card_edgeFinset_disjointSparseSample]
  let s := Nat.sqrt n
  have hs6 : 6 ≤ s := by
    simpa only [s, Nat.sqrt_eq 6] using Nat.sqrt_le_sqrt hn
  have hsq : s * s ≤ n := Nat.sqrt_le n
  have h6s : 6 * s ≤ n := by nlinarith
  have hm_pos_nat : 0 < (n - 3 * s) * s := Nat.mul_pos (by omega) (by omega)
  have hm_pos : (0 : ℝ) < (((n - 3 * s) * s : ℕ) : ℝ) := by exact_mod_cast hm_pos_nat
  have hs_pos : (0 : ℝ) < s := by positivity
  have hnat_bound : n * s ≤ 2 * ((n - 3 * s) * s) := by
    have hn2 : n ≤ 2 * (n - 3 * s) := by omega
    calc
      n * s ≤ 2 * (n - 3 * s) * s := Nat.mul_le_mul_right s hn2
      _ = 2 * ((n - 3 * s) * s) := Nat.mul_assoc 2 (n - 3 * s) s
  have hreal_bound : (n : ℝ) * (s : ℝ) ≤ 2 * (((n - 3 * s) * s : ℕ) : ℝ) := by
    exact_mod_cast hnat_bound
  rw [show 2 * (s : ℝ)⁻¹ = 2 / (s : ℝ) from (div_eq_mul_inv 2 (s : ℝ)).symm,
    div_le_div_iff₀ hm_pos hs_pos]
  exact hreal_bound

/-- For every `n : ℕ`, the edgeless graph `⊥` is the unique sample Hamming Fréchet median of
`disjointSparseSample n`. -/
theorem unique_hammingFrechetMedian_disjointSparseSample (n : ℕ) (M : SimpleGraph (Fin n)) :
    IsSampleFrechetMedian graphHammingDistReal (disjointSparseSample n) M ↔ M = ⊥ := by
  rw [isHammingFrechetMedian_iff, Fintype.card_fin]
  constructor
  · intro h
    ext u v
    simp only [bot_adj, iff_false]
    by_cases huv : u = v
    · subst huv
      exact M.loopless.irrefl u
    · have hv := edgeVoteCount_disjointSparseSample_le_one n u v
      exact (h u v huv).1 (by omega)
  · rintro rfl u v _
    have hv := edgeVoteCount_disjointSparseSample_le_one n u v
    simp only [bot_adj]
    exact ⟨fun _ ↦ id, fun hgt ↦ by omega⟩

/-- For every `n ≥ 16`, the edgeless graph `⊥` is the unique sample Hamming Fréchet mean of
`disjointSparseSample n`. -/
theorem unique_hammingFrechetMean_disjointSparseSample {n : ℕ} (hn : 16 ≤ n)
    (M : SimpleGraph (Fin n)) :
    IsSampleFrechetMean graphHammingDistReal (disjointSparseSample n) M ↔ M = ⊥ := by
  classical
  let s := Nat.sqrt n
  let mNat : ℕ := (n - 3 * s) * s
  let m : ℝ := (mNat : ℝ)
  have hs4 : 4 ≤ s := by
    simpa only [s, Nat.sqrt_eq 4] using Nat.sqrt_le_sqrt hn
  have hsq : s * s ≤ n := Nat.sqrt_le n
  have h4s : 4 * s ≤ n := by nlinarith
  have hm_pos : 0 < m :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hbot_sum :
      ∑ k : Fin 3, graphHammingDistReal ⊥ (disjointSparseSample n k) ^ 2 = 3 * m ^ 2 := by
    have hterm (k : Fin 3) : graphHammingDistReal ⊥ (disjointSparseSample n k) = m := by
      rw [graphHammingDistReal_def, graphHammingDist_bot_left,
        card_edgeFinset_disjointSparseSample]
    simp_rw [hterm, Fin.sum_univ_three]
    ring
  have hdiff_bound (G : SimpleGraph (Fin n)) :
      6 * m * (G.edgeFinset.card : ℝ) ≤
        3 * ((∑ k : Fin 3, graphHammingDistReal G (disjointSparseSample n k) ^ 2) -
          3 * m ^ 2) := by
    let I (k : Fin 3) : Finset (Sym2 (Fin n)) :=
      G.edgeFinset ∩ (disjointSparseSample n k).edgeFinset
    have hdisj : Pairwise fun k₁ k₂ : Fin 3 ↦ Disjoint (I k₁) (I k₂) := fun k₁ k₂ hne ↦
      (pairwise_disjoint_edgeFinset_disjointSparseSample n hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hdisj01 : Disjoint (I 0) (I 1) := hdisj (by decide)
    have hdisj012 : Disjoint (I 0 ∪ I 1) (I 2) :=
      Finset.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩
    have hsub : (I 0 ∪ I 1) ∪ I 2 ⊆ G.edgeFinset :=
      Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
        Finset.inter_subset_left
    have hsum_nat : (I 0).card + (I 1).card + (I 2).card ≤ G.edgeFinset.card := by
      rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012]
      exact Finset.card_le_card hsub
    let r : ℝ := (G.edgeFinset.card : ℝ)
    let r₀ : ℝ := ((I 0).card : ℝ)
    let r₁ : ℝ := ((I 1).card : ℝ)
    let r₂ : ℝ := ((I 2).card : ℝ)
    have ht_le : r₀ + r₁ + r₂ ≤ r := by
      dsimp only [r₀, r₁, r₂, r]
      exact_mod_cast hsum_nat
    have hd (k : Fin 3) :
        graphHammingDistReal G (disjointSparseSample n k) = r + m - 2 * ((I k).card : ℝ) := by
      have heq := graphHammingDistReal_eq_sub G (disjointSparseSample n k)
      have hc : ((disjointSparseSample n k).edgeFinset.card : ℝ) = m := by
        rw [card_edgeFinset_disjointSparseSample]
      simpa only [r, I, hc] using heq
    have hsum_G :
        ∑ k : Fin 3, graphHammingDistReal G (disjointSparseSample n k) ^ 2 =
          (r + m - 2 * r₀) ^ 2 + (r + m - 2 * r₁) ^ 2 + (r + m - 2 * r₂) ^ 2 := by
      rw [Fin.sum_univ_three, hd 0, hd 1, hd 2]
    have hid :
        3 * ((r + m - 2 * r₀) ^ 2 + (r + m - 2 * r₁) ^ 2 + (r + m - 2 * r₂) ^ 2 - 3 * m ^ 2) =
          6 * m * r +
            4 * ((r₀ - r₁) ^ 2 + (r₁ - r₂) ^ 2 + (r₂ - r₀) ^ 2) +
            (3 * r - 2 * (r₀ + r₁ + r₂)) ^ 2 +
            12 * m * (r - (r₀ + r₁ + r₂)) := by
      ring
    have hnonneg_tail : 0 ≤ 12 * m * (r - (r₀ + r₁ + r₂)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr ht_le)
    rw [hsum_G]
    linarith [sq_nonneg (r₀ - r₁), sq_nonneg (r₁ - r₂), sq_nonneg (r₂ - r₀),
      sq_nonneg (3 * r - 2 * (r₀ + r₁ + r₂))]
  rw [isSampleFrechetMean_iff_sum_le]
  constructor
  · intro hmin
    have hle := hmin ⊥
    rw [hbot_sum] at hle
    have hcard_le : 6 * m * (M.edgeFinset.card : ℝ) ≤ 0 := by
      linarith [hdiff_bound M]
    have hcard_nonpos : (M.edgeFinset.card : ℝ) ≤ 0 := by nlinarith
    have hcard_zero : M.edgeFinset.card = 0 := by
      have hnonneg : (0 : ℝ) ≤ M.edgeFinset.card := Nat.cast_nonneg _
      exact_mod_cast le_antisymm hcard_nonpos hnonneg
    exact edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hcard_zero)
  · rintro rfl G
    rw [hbot_sum]
    have h0 : 0 ≤ 6 * m * (G.edgeFinset.card : ℝ) :=
      mul_nonneg (by positivity) (Nat.cast_nonneg _)
    linarith [hdiff_bound G]

/-- Existence of sample Hamming Fréchet mean and median sequences for `disjointSparseSample`:
the constant edgeless sequence `fun _ ↦ ⊥` is a sample Hamming Fréchet median for all `n` and
a sample Hamming Fréchet mean for all `n ≥ 16`. -/
theorem exists_hamming_frechet_disjointSparseSample :
    ∃ M_mean M_med : (n : ℕ) → SimpleGraph (Fin n),
      (∀ᶠ n in atTop,
        IsSampleFrechetMean graphHammingDistReal (disjointSparseSample n) (M_mean n)) ∧
      (∀ᶠ n in atTop,
        IsSampleFrechetMedian graphHammingDistReal (disjointSparseSample n) (M_med n)) :=
  ⟨fun _ ↦ ⊥, fun _ ↦ ⊥,
    (eventually_ge_atTop 16).mono fun _ hn ↦
      (unique_hammingFrechetMean_disjointSparseSample hn ⊥).mpr rfl,
    Eventually.of_forall fun n ↦
      (unique_hammingFrechetMedian_disjointSparseSample n ⊥).mpr rfl⟩

/-- Counterexample showing that the lower-density condition `ω(n)` is not preserved in general by
sample Hamming Fréchet means or medians of sparse graph samples: every sequence in
`disjointSparseSample` satisfies both `#(disjointSparseSample n k).edgeFinset ≪ n ^ 2` and
`#(disjointSparseSample n k).edgeFinset ≫ n`, sample Hamming Fréchet mean and median sequences
exist (`exists_hamming_frechet_disjointSparseSample`), and any sequences `M_mean` and `M_med`
that are eventually sample Hamming Fréchet means and medians are eventually equal to `⊥`, so
neither edge count sequence satisfies `≫ n`. -/
theorem sparsity_lower_hamming_counterexample :
    (∀ k : Fin 3,
      ProbabilityTheory.AsymptoticallyMuchSmaller
        (fun n ↦ ((disjointSparseSample n k).edgeFinset.card : ℝ))
        (fun n ↦ (n : ℝ) ^ 2) ∧
      ProbabilityTheory.AsymptoticallyMuchLarger
        (fun n ↦ ((disjointSparseSample n k).edgeFinset.card : ℝ))
        (fun n ↦ (n : ℝ))) ∧
    (∃ M_mean M_med : (n : ℕ) → SimpleGraph (Fin n),
      (∀ᶠ n in atTop,
        IsSampleFrechetMean graphHammingDistReal (disjointSparseSample n) (M_mean n)) ∧
      (∀ᶠ n in atTop,
        IsSampleFrechetMedian graphHammingDistReal (disjointSparseSample n) (M_med n))) ∧
    ∀ (M_mean M_med : (n : ℕ) → SimpleGraph (Fin n))
      [∀ n, Fintype (M_mean n).edgeSet] [∀ n, Fintype (M_med n).edgeSet],
      (∀ᶠ n in atTop,
        IsSampleFrechetMean graphHammingDistReal (disjointSparseSample n) (M_mean n)) →
      (∀ᶠ n in atTop,
        IsSampleFrechetMedian graphHammingDistReal (disjointSparseSample n) (M_med n)) →
      (∀ᶠ n in atTop, M_mean n = ⊥) ∧
      (∀ᶠ n in atTop, M_med n = ⊥) ∧
      ¬ ProbabilityTheory.AsymptoticallyMuchLarger
          (fun n ↦ ((M_mean n).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ)) ∧
      ¬ ProbabilityTheory.AsymptoticallyMuchLarger
          (fun n ↦ ((M_med n).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ)) := by
  refine ⟨fun k ↦ ⟨asymptoticallyMuchSmaller_disjointSparseSample k,
    asymptoticallyMuchLarger_disjointSparseSample k⟩,
    exists_hamming_frechet_disjointSparseSample, ?_⟩
  intro M_mean M_med _ _ hmean hmed
  have hmean_bot : ∀ᶠ n in atTop, M_mean n = ⊥ := by
    filter_upwards [eventually_ge_atTop 16, hmean] with n hn hM
    exact (unique_hammingFrechetMean_disjointSparseSample hn (M_mean n)).mp hM
  have hmed_bot : ∀ᶠ n in atTop, M_med n = ⊥ := by
    filter_upwards [hmed] with n hM
    exact (unique_hammingFrechetMedian_disjointSparseSample n (M_med n)).mp hM
  have hnot_large (M : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, Fintype (M n).edgeSet]
      (hbot : ∀ᶠ n in atTop, M n = ⊥) :
      ¬ ProbabilityTheory.AsymptoticallyMuchLarger
          (fun n ↦ ((M n).edgeFinset.card : ℝ)) (fun n ↦ (n : ℝ)) := by
    intro hlarge
    have hev : (fun n ↦ ((M n).edgeFinset.card : ℝ)) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hbot] with n hn
      have hcard : (M n).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, edgeFinset_eq_empty]
        exact hn
      simp [hcard]
    exact ProbabilityTheory.not_asymptoticallyMuchLarger_zero (fun n ↦ (n : ℝ))
      (hlarge.congr hev .rfl)
  exact ⟨hmean_bot, hmed_bot, hnot_large M_mean hmean_bot, hnot_large M_med hmed_bot⟩

end DisjointSparseCounterexample

/-! ### 4. Algebraic Step Counterexample and Joint Non-Vacuity Witness -/

section CounterexampleAndNonVacuity

/-- Concrete two-graph sample on `Fin 2` (`sample = fun _ ↦ ⊤`) with `0 < sampleEdgeMean sample`
and `sampleEdgeVar sample = 0` for which `sampleEdgeMean sample + sampleEdgeStd sample / √2` is
strictly less than `√(2 * sampleEdgeMean sample ^ 2 + sampleEdgeVar sample)`. -/
theorem lemma5_step_counterexample :
    ∃ sample : Fin 2 → SimpleGraph (Fin 2),
      0 < sampleEdgeMean sample ∧
        sampleEdgeVar sample = 0 ∧
        sampleEdgeMean sample + sampleEdgeStd sample / Real.sqrt 2 <
          Real.sqrt (2 * sampleEdgeMean sample ^ 2 + sampleEdgeVar sample) := by
  let sample : Fin 2 → SimpleGraph (Fin 2) := fun _ ↦ ⊤
  have htop : ((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ) = 1 := by
    rw [card_edgeFinset_top_fin 2]; norm_num
  have hmean : sampleEdgeMean sample = 1 := by
    rw [sampleEdgeMean_def, Fintype.card_fin, Fin.sum_univ_two, htop]; norm_num
  have hvar : sampleEdgeVar sample = 0 := by
    rw [sampleEdgeVar_def, hmean, Fintype.card_fin, Fin.sum_univ_two, htop]; norm_num
  have hstd : sampleEdgeStd sample = 0 := by rw [sampleEdgeStd_def, hvar, Real.sqrt_zero]
  refine ⟨sample, by linarith, hvar, ?_⟩
  rw [hmean, hvar, hstd]
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa using hlt

private lemma prod_map_X_sub_C_ne_zero_local :
    ∀ l : List ℝ, (l.map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod ≠ 0
  | [] => by simp
  | a :: tl => by
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (prod_map_X_sub_C_ne_zero_local tl)

private lemma roots_prod_map_X_sub_C_local :
    ∀ l : List ℝ, ((l.map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod).roots = (l : Multiset ℝ)
  | [] => by simp
  | a :: tl => by
      simp only [List.map_cons, List.prod_cons]
      have hne := mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (prod_map_X_sub_C_ne_zero_local tl)
      rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, roots_prod_map_X_sub_C_local tl]
      simp

private lemma adjEigenvalues_eq_of_charpoly_fin4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    {v : Fin 4 → ℝ} (hv : Antitone v)
    (hchar : (G.adjMatrix ℝ).charpoly = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (v i)))
    (i : Fin (Fintype.card (Fin 4))) : G.adjEigenvalues i = v (i.cast (Fintype.card_fin 4)) := by
  let w : Fin 4 → ℝ := fun k ↦ G.adjEigenvalues (k.cast (Fintype.card_fin 4).symm)
  have hw_anti : Antitone w := fun _ _ hij ↦ G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr hij)
  have hprod_w : (G.adjMatrix ℝ).charpoly = ∏ k : Fin 4, (Polynomial.X - Polynomial.C (w k)) := by
    rw [G.charpoly_adjMatrix_real_eq_prod]
    exact Fintype.prod_equiv (finCongr (Fintype.card_fin 4)) _ _ fun _ ↦ by congr 2
  have hlist_prod : ((List.ofFn w).map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod =
      ((List.ofFn v).map fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod := by
    have heq := hprod_w.symm.trans hchar
    rw [Fin.prod_univ_def, Fin.prod_univ_def] at heq
    simpa only [List.ofFn_eq_map, List.map_map, Function.comp_def] using heq
  have hroots : ((List.ofFn w : List ℝ) : Multiset ℝ) = (List.ofFn v : Multiset ℝ) := by
    rw [← roots_prod_map_X_sub_C_local (List.ofFn w),
      ← roots_prod_map_X_sub_C_local (List.ofFn v), hlist_prod]
  have hpair {f : Fin 4 → ℝ} (hf : Antitone f) : (List.ofFn f).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b _ _ hab; simp only [List.getElem_ofFn]; exact hf (Fin.mk_le_mk.mpr hab.le)
  have heq : List.ofFn w = List.ofFn v := (Multiset.coe_eq_coe.mp hroots).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) (hpair hw_anti) (hpair hv)
  let j : Fin 4 := i.cast (Fintype.card_fin 4)
  have hget := congrArg (fun l : List ℝ ↦ l[j.val]?) heq
  simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq] at hget
  exact (congrArg G.adjEigenvalues (Fin.ext rfl)).trans (hget.trans (congrArg v (Fin.ext rfl)))

private def witnessK2Bot2Fin4 : SimpleGraph (Fin 4) :=
  ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))).map
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).toEmbedding

private def witnessK3Bot1Fin4 : SimpleGraph (Fin 4) :=
  ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))).map
    (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4).toEmbedding

private lemma witnessFin4_spectral_facts :
    ‖adjEigenvec witnessK2Bot2Fin4‖ ^ 2 = 2 ∧
      ‖adjEigenvec witnessK3Bot1Fin4‖ ^ 2 = 6 ∧
      adjSpectralDist witnessK2Bot2Fin4 witnessK3Bot1Fin4 ^ 2 = 2 := by
  classical
  let iso₀ : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))) ≃g witnessK2Bot2Fin4 :=
    Iso.map (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) _
  let iso₁ : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))) ≃g witnessK3Bot1Fin4 :=
    Iso.map (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4) _
  let u₀ : Fin 4 → ℝ := ![(1 : ℝ), 0, 0, -1]
  let u₁ : Fin 4 → ℝ := ![(2 : ℝ), 0, -1, -1]
  have hv₀ (i : Fin (Fintype.card (Fin 4))) :
      (adjEigenvec witnessK2Bot2Fin4).ofLp i = u₀ (i.cast (Fintype.card_fin 4)) := by
    have hu₀ : Antitone u₀ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [u₀] at hab ⊢
    have hchar : (witnessK2Bot2Fin4.adjMatrix ℝ).charpoly =
        ∏ j : Fin 4, (Polynomial.X - Polynomial.C (u₀ j)) := by
      rw [← iso₀.charpoly_adjMatrix_eq ℝ, charpoly_adjMatrix_sum, charpoly_adjMatrix_top ℝ,
        charpoly_adjMatrix_bot ℝ, Fintype.card_fin 2, Fin.prod_univ_four]
      change _ = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 0) *
        (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C (-1))
      simp only [map_one, map_zero, map_neg]; norm_num; ring
    rw [ofLp_adjEigenvec]
    exact adjEigenvalues_eq_of_charpoly_fin4 witnessK2Bot2Fin4 hu₀ hchar i
  have hv₁ (i : Fin (Fintype.card (Fin 4))) :
      (adjEigenvec witnessK3Bot1Fin4).ofLp i = u₁ (i.cast (Fintype.card_fin 4)) := by
    have hu₁ : Antitone u₁ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp [u₁] at hab ⊢ <;> norm_num
    have hchar : (witnessK3Bot1Fin4.adjMatrix ℝ).charpoly =
        ∏ j : Fin 4, (Polynomial.X - Polynomial.C (u₁ j)) := by
      rw [← iso₁.charpoly_adjMatrix_eq ℝ, charpoly_adjMatrix_sum, charpoly_adjMatrix_top ℝ,
        charpoly_adjMatrix_bot ℝ, Fintype.card_fin 3, Fintype.card_fin 1, Fin.prod_univ_four]
      change _ = (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 0) *
        (Polynomial.X - Polynomial.C (-1)) * (Polynomial.X - Polynomial.C (-1))
      simp only [map_ofNat, map_zero, map_neg, map_one]; norm_num; ring
    rw [ofLp_adjEigenvec]
    exact adjEigenvalues_eq_of_charpoly_fin4 witnessK3Bot1Fin4 hu₁ hchar i
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fintype.sum_equiv (finCongr (Fintype.card_fin 4)) _
      (fun j : Fin 4 ↦ ‖u₀ j‖ ^ 2) (fun i ↦ by rw [hv₀ i]; rfl), Fin.sum_univ_four]
    norm_num [u₀]
  · rw [EuclideanSpace.norm_sq_eq, Fintype.sum_equiv (finCongr (Fintype.card_fin 4)) _
      (fun j : Fin 4 ↦ ‖u₁ j‖ ^ 2) (fun i ↦ by rw [hv₁ i]; rfl), Fin.sum_univ_four]
    norm_num [u₁]
  · rw [adjSpectralDist_eq_norm_sub, EuclideanSpace.norm_sq_eq,
      Fintype.sum_equiv (finCongr (Fintype.card_fin 4)) _
        (fun j : Fin 4 ↦ ‖u₀ j - u₁ j‖ ^ 2)
        (fun i ↦ by simp only [WithLp.ofLp_sub, Pi.sub_apply, hv₀ i, hv₁ i]; rfl),
      Fin.sum_univ_four]
    norm_num [u₀, u₁]

/-- Joint intended-domain non-vacuity witness on `Fin 4`: there exists a two-graph sample
`sample : Fin 2 → SimpleGraph (Fin 4)` of non-degenerate simple graphs (`sample k ≠ ⊥` and
`sample k ≠ ⊤`) with `0 < sampleEdgeMean sample` and `0 < sampleEdgeVar sample`, together with
non-edgeless sample Fréchet means and medians `M_hamMean`, `M_hamMed`, `M_specMean`, and
`M_specMed` under `graphHammingDistReal` and `adjSpectralDist` simultaneously satisfying both
`theorem1_bounds` and the strict Hamming and spectral edge-count bounds. -/
theorem theorem1_joint_nonvacuity_witness :
    ∃ (sample : Fin 2 → SimpleGraph (Fin 4))
        (M_hamMean M_hamMed M_specMean M_specMed : SimpleGraph (Fin 4))
        (_ : Fintype M_hamMean.edgeSet) (_ : Fintype M_hamMed.edgeSet)
        (_ : Fintype M_specMean.edgeSet) (_ : Fintype M_specMed.edgeSet),
      (∀ k : Fin 2, sample k ≠ ⊥ ∧ sample k ≠ ⊤) ∧
      0 < sampleEdgeMean sample ∧
      0 < sampleEdgeVar sample ∧
      IsSampleFrechetMean graphHammingDistReal sample M_hamMean ∧
      IsSampleFrechetMedian graphHammingDistReal sample M_hamMed ∧
      IsSampleFrechetMean adjSpectralDist sample M_specMean ∧
      IsSampleFrechetMedian adjSpectralDist sample M_specMed ∧
      M_hamMean ≠ ⊥ ∧ M_hamMed ≠ ⊥ ∧ M_specMean ≠ ⊥ ∧ M_specMed ≠ ⊥ ∧
      (M_hamMean.edgeFinset.card : ℝ) ≤ 2 * sampleEdgeMean sample ∧
      (M_hamMean.edgeFinset.card : ℝ) <
        2 * sampleEdgeMean sample + sampleEdgeStd sample / Real.sqrt 2 ∧
      (M_hamMed.edgeFinset.card : ℝ) ≤ 2 * sampleEdgeMean sample ∧
      (M_specMean.edgeFinset.card : ℝ) < 9 * sampleEdgeMean sample ∧
      (M_specMed.edgeFinset.card : ℝ) < 9 * sampleEdgeMean sample := by
  classical
  let G₀ : SimpleGraph (Fin 4) := witnessK2Bot2Fin4
  let G₁ : SimpleGraph (Fin 4) := witnessK3Bot1Fin4
  let sample : Fin 2 → SimpleGraph (Fin 4) := ![G₀, G₁]
  let iso₀ : ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 2))) ≃g G₀ :=
    Iso.map (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) _
  let iso₁ : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))) ≃g G₁ :=
    Iso.map (finSumFinEquiv : Fin 3 ⊕ Fin 1 ≃ Fin 4) _
  obtain ⟨hnorm₀, hnorm₁, hdist₀₁_sq⟩ := witnessFin4_spectral_facts
  have he₀ : (G₀.edgeFinset.card : ℝ) = 1 := by
    linarith [two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec G₀]
  have he₁ : (G₁.edgeFinset.card : ℝ) = 3 := by
    linarith [two_mul_card_edgeFinset_eq_norm_sq_adjEigenvec G₁]
  have hmean : sampleEdgeMean sample = 2 := by
    rw [sampleEdgeMean_def, Fintype.card_fin, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * ((G₀.edgeFinset.card : ℝ) + (G₁.edgeFinset.card : ℝ)) = 2
    linarith
  have hvar : sampleEdgeVar sample = 1 := by
    rw [sampleEdgeVar_def, hmean, Fintype.card_fin, Fin.sum_univ_two]
    change (2 : ℝ)⁻¹ * ((G₀.edgeFinset.card : ℝ) ^ 2 + (G₁.edgeFinset.card : ℝ) ^ 2) - 2 ^ 2 = 1
    rw [he₀, he₁]; norm_num
  have hmean_pos : 0 < sampleEdgeMean sample := by linarith
  have hvar_pos : 0 < sampleEdgeVar sample := by linarith
  have hadj₀_01 : G₀.Adj 0 1 := by
    change G₀.Adj (iso₀ (Sum.inl 0)) (iso₀ (Sum.inl 1))
    exact iso₀.map_adj_iff.mpr (by simp)
  have hnot₀_03 : ¬ G₀.Adj 0 3 := by
    change ¬ G₀.Adj (iso₀ (Sum.inl 0)) (iso₀ (Sum.inr 1))
    rw [iso₀.map_adj_iff]; simp
  have hadj₁_01 : G₁.Adj 0 1 := by
    change G₁.Adj (iso₁ (Sum.inl 0)) (iso₁ (Sum.inl 1))
    exact iso₁.map_adj_iff.mpr (by simp)
  have hnot₁_03 : ¬ G₁.Adj 0 3 := by
    change ¬ G₁.Adj (iso₁ (Sum.inl 0)) (iso₁ (Sum.inr 0))
    rw [iso₁.map_adj_iff]; simp
  have hsample_nontriv : ∀ k : Fin 2, sample k ≠ ⊥ ∧ sample k ≠ ⊤ := by
    intro k; fin_cases k
    · change G₀ ≠ ⊥ ∧ G₀ ≠ ⊤
      exact ⟨fun h ↦ by rw [h] at hadj₀_01; exact absurd hadj₀_01 (by simp),
        fun h ↦ hnot₀_03 (by rw [h]; decide)⟩
    · change G₁ ≠ ⊥ ∧ G₁ ≠ ⊤
      exact ⟨fun h ↦ by rw [h] at hadj₁_01; exact absurd hadj₁_01 (by simp),
        fun h ↦ hnot₁_03 (by rw [h]; decide)⟩
  obtain ⟨M_hamMean, hM_hamMean⟩ := exists_isSampleFrechetMean graphHammingDistReal sample
  obtain ⟨M_hamMed, hM_hamMed⟩ := exists_isSampleFrechetMedian graphHammingDistReal sample
  obtain ⟨M_specMean, hM_specMean⟩ := exists_isSampleFrechetMean adjSpectralDist sample
  obtain ⟨M_specMed, hM_specMed⟩ := exists_isSampleFrechetMedian adjSpectralDist sample
  have hhamMean_ne_bot : M_hamMean ≠ ⊥ := by
    intro hbot
    have hle := isSampleFrechetMean_iff_sum_le.mp hM_hamMean G₀
    rw [hbot, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    change graphHammingDistReal ⊥ G₀ ^ 2 + graphHammingDistReal ⊥ G₁ ^ 2 ≤
        graphHammingDistReal G₀ G₀ ^ 2 + graphHammingDistReal G₀ G₁ ^ 2 at hle
    have hd_bot₀ : graphHammingDistReal ⊥ G₀ = 1 := by
      rw [graphHammingDistReal_def, graphHammingDist_bot_left, he₀]
    have hd_bot₁ : graphHammingDistReal ⊥ G₁ = 3 := by
      rw [graphHammingDistReal_def, graphHammingDist_bot_left, he₁]
    have hsub₀₁ : graphHammingDistReal G₀ G₁ = 2 := by
      have heq := graphHammingDistReal_eq_sub G₀ G₁
      have hinter_pos : 1 ≤ (G₀.edgeFinset ∩ G₁.edgeFinset).card :=
        Finset.one_le_card.mpr ⟨s(0, 1), Finset.mem_inter.mpr
          ⟨by simpa using hadj₀_01, by simpa using hadj₁_01⟩⟩
      have hinter_le : (G₀.edgeFinset ∩ G₁.edgeFinset).card ≤ G₀.edgeFinset.card :=
        Finset.card_le_card Finset.inter_subset_left
      have h1 : (1 : ℝ) ≤ ((G₀.edgeFinset ∩ G₁.edgeFinset).card : ℝ) := by
        exact_mod_cast hinter_pos
      have h2 : ((G₀.edgeFinset ∩ G₁.edgeFinset).card : ℝ) ≤ (G₀.edgeFinset.card : ℝ) := by
        exact_mod_cast hinter_le
      linarith
    rw [hd_bot₀, hd_bot₁, graphHammingDistReal_self, hsub₀₁] at hle
    norm_num at hle
  have hhamMed_ne_bot : M_hamMed ≠ ⊥ := by
    intro hbot
    have hvote : edgeVoteCount sample 0 1 = 2 := by
      rw [edgeVoteCount_def]
      have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ (sample k).Adj 0 1) = Finset.univ := by
        ext k; fin_cases k <;> simp [sample, hadj₀_01, hadj₁_01]
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    have hadj := (isHammingFrechetMedian_iff.mp hM_hamMed 0 1 (by decide)).2
      (by rw [Fintype.card_fin, hvote]; omega)
    rw [hbot] at hadj
    exact absurd hadj (by simp)
  have hspecMean_ne_bot : M_specMean ≠ ⊥ := by
    intro hbot
    have hle := isSampleFrechetMean_iff_sum_le.mp hM_specMean G₀
    rw [hbot, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    change adjSpectralDist ⊥ G₀ ^ 2 + adjSpectralDist ⊥ G₁ ^ 2 ≤
        adjSpectralDist G₀ G₀ ^ 2 + adjSpectralDist G₀ G₁ ^ 2 at hle
    rw [adjSpectralDist_bot_left, adjSpectralDist_bot_left, he₀, he₁, adjSpectralDist_self,
      hdist₀₁_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hle
    norm_num at hle
  have hspecMed_ne_bot : M_specMed ≠ ⊥ := by
    intro hbot
    have hle := isSampleFrechetMedian_iff_sum_le.mp hM_specMed G₀
    rw [hbot, Fin.sum_univ_two, Fin.sum_univ_two] at hle
    change adjSpectralDist ⊥ G₀ + adjSpectralDist ⊥ G₁ ≤
        adjSpectralDist G₀ G₀ + adjSpectralDist G₀ G₁ at hle
    have hd₀₁ : adjSpectralDist G₀ G₁ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (adjSpectralDist_nonneg G₀ G₁), hdist₀₁_sq]
    rw [adjSpectralDist_bot_left, adjSpectralDist_bot_left, he₀, he₁, adjSpectralDist_self,
      hd₀₁] at hle
    norm_num at hle
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)]
  have hspec_strict :=
    theorem1_spectral_bounds_strict_of_pos_mean hM_specMean hM_specMed hmean_pos
  exact ⟨sample, M_hamMean, M_hamMed, M_specMean, M_specMed, inferInstance, inferInstance,
    inferInstance, inferInstance, hsample_nontriv, hmean_pos, hvar_pos, hM_hamMean, hM_hamMed,
    hM_specMean, hM_specMed, hhamMean_ne_bot, hhamMed_ne_bot, hspecMean_ne_bot, hspecMed_ne_bot,
    theorem1_hamming_mean_sharp hM_hamMean,
    theorem1_hamming_mean_strict_of_pos_var hM_hamMean hvar_pos,
    (theorem1_hamming_bounds hM_hamMean hM_hamMed).2, hspec_strict.1, hspec_strict.2⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2105_14397
