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

/-!
# Hamming-Distance Fréchet Medians, Means, and Edge-Count Bounds

This module formalizes the Hamming-distance sample Fréchet median characterization, asymptotic
tightness construction, Fréchet dispersion bounds, and sample Fréchet mean and median edge-count
upper bounds for simple graphs on a finite vertex set from Daniel Ferguson and François G. Meyer,
*On the Number of Edges of the Fréchet Mean and Median Graphs* (`arXiv:2105.14397`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2105_14397`:

- **Edge vote counts and majority-rule graphs**:
  `edgeVoteCount`, `edgeVoteCount_def`, `edgeVoteCount_comm`, `edgeVoteCount_self`,
  `edgeVoteCount_le_card`, `sym2VoteCount`, `sym2VoteCount_def`, `sym2VoteCount_mk`,
  `sym2VoteCount_of_isDiag`, `sum_edgeFinset_card_eq_sum_sym2VoteCount`,
  `sum_edgeFinset_card_eq_sum_nonDiag_sym2VoteCount`,
  `sum_card_inter_edgeFinset_eq_sum_sym2VoteCount`, `sum_graphHammingDistReal_eq`,
  `majorityRuleGraph`, `majorityRuleGraph_def`, `majorityRuleGraph_adj_iff`,
  `strictMajorityRuleGraph`, `strictMajorityRuleGraph_def`, `strictMajorityRuleGraph_adj_iff`,
  `isHammingFrechetMedian_iff`, `isHammingFrechetMedian_majorityRuleGraph`,
  `isHammingFrechetMedian_strictMajorityRuleGraph`.
- **Hamming Fréchet median edge bound and asymptotic tightness**:
  `card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMedian`, `tightMedianSample`,
  `tightMedianSample_def`, `tightMedianSample_apply`, `edgeVoteCount_tightMedianSample`,
  `unique_isHammingFrechetMedian_tightMedianSample`,
  `not_isHammingFrechetMedian_bot_tightMedianSample`, `card_edgeFinset_top_fin`,
  `sampleEdgeMean_tightMedianSample`, `tendsto_two_mul_sampleEdgeMean_tightMedianSample`.
- **Hamming Fréchet dispersion lower and upper bounds**:
  `sq_sub_sampleEdgeMean_add_var_le_sampleFrechetFun`,
  `sq_sub_sampleEdgeMean_le_sampleFrechetFun`,
  `sq_sub_sampleEdgeMean_lt_sampleFrechetFun_of_pos_var`,
  `sampleFrechetFun_two_le_of_isHammingFrechetMedian`.
- **Hamming Fréchet mean edge-count bounds and boundary witnesses**:
  `sq_sub_sampleEdgeMean_le_two_mul_sq_add_var_of_isHammingFrechetMean`,
  `sq_sub_sampleEdgeMean_lt_two_mul_sq_add_var_of_pos_var`, `sampleFrechetFun_two_bot`,
  `card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMean`,
  `card_edgeFinset_le_hamming_bound_of_isHammingFrechetMean`,
  `card_edgeFinset_lt_hamming_bound_of_isHammingFrechetMean_of_pos_var`,
  `exists_isHammingFrechetMedian_ne_majorityRuleGraph`,
  `exists_hamming_mean_and_median_attaining_bounds`.

## Source correspondence

Corresponds to `arXiv:2105.14397` (`sparsity.tex`, §3 and §§4.1–4.3):
- `\label{median-hamming}` and `\label{majority-rule}`: `edgeVoteCount`, `sym2VoteCount`,
  `majorityRuleGraph`, `strictMajorityRuleGraph`, `isHammingFrechetMedian_iff`,
  `isHammingFrechetMedian_majorityRuleGraph`, `isHammingFrechetMedian_strictMajorityRuleGraph`.
- `\label{lemma2}` and `\label{bound-mbar}`:
  `sum_edgeFinset_card_eq_sum_sym2VoteCount`,
  `sum_edgeFinset_card_eq_sum_nonDiag_sym2VoteCount`,
  `card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMedian`.
- `\label{the_bound_is_tight}`: `tightMedianSample`,
  `unique_isHammingFrechetMedian_tightMedianSample`, `card_edgeFinset_top_fin`,
  `sampleEdgeMean_tightMedianSample`, `tendsto_two_mul_sampleEdgeMean_tightMedianSample`.
- `\label{mean-hamming}`, `\label{lemma3}`, and `\label{lower-bound-frechet}`:
  `sq_sub_sampleEdgeMean_add_var_le_sampleFrechetFun`,
  `sq_sub_sampleEdgeMean_le_sampleFrechetFun`,
  `sq_sub_sampleEdgeMean_lt_sampleFrechetFun_of_pos_var`.
- `\label{lemma4}` and `\label{frechet-of-median}`:
  `sampleFrechetFun_two_le_of_isHammingFrechetMedian`.
- `\label{frechet-hamming}`, `\label{lemma5}`, `\label{bound-lemma5}`, and the Hamming half
  `\label{bound_hamming}` of `\label{theorem1}`:
  `sq_sub_sampleEdgeMean_le_two_mul_sq_add_var_of_isHammingFrechetMean`,
  `sq_sub_sampleEdgeMean_lt_two_mul_sq_add_var_of_pos_var`,
  `card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMean`,
  `card_edgeFinset_le_hamming_bound_of_isHammingFrechetMean`,
  `card_edgeFinset_lt_hamming_bound_of_isHammingFrechetMean_of_pos_var`.

## Formalization Notes

In `arXiv:2105.14397` (`sparsity.tex`):
1. **Tie-breaking in `\label{majority-rule}` (§4.1, Lemma 1)**: Equation (12) assigns entry `1`
   whenever `∑_k a^{(k)}_{ij} ≥ N / 2` (and leaves `i ≠ j` implicit on the diagonal). When `N` is
   even and an unordered vertex pair receives exactly `N / 2` votes, both `0` and `1` achieve the
   same coordinatewise Hamming sum (`isHammingFrechetMedian_iff`), so both `majorityRuleGraph` and
   `strictMajorityRuleGraph` are valid sample medians and a sample median need not equal
   `majorityRuleGraph` (`exists_isHammingFrechetMedian_ne_majorityRuleGraph`).
2. **Equality cases in strict inequalities (`\label{bound_hamming}`, `\label{lemma3}`,
   `\label{lemma5}`) and final step of `\label{lemma5}`**:
   - In Lemma 4 (labeled `\label{lemma3}`, equation (19) `\label{lower-bound-frechet}`), averaging
     `(e_M - e(A^{(k)})) ^ 2` gives the exact identity `(e_M - \bar{e}_N) ^ 2 + \sigma_N ^ 2(e)`,
     so `≤` holds unconditionally (`sq_sub_sampleEdgeMean_le_sampleFrechetFun`) while strict `<`
     requires `\sigma_N ^ 2(e) > 0` (`sq_sub_sampleEdgeMean_lt_sampleFrechetFun_of_pos_var`).
   - In Lemma 6 (labeled `\label{lemma5}`, equation (36) `\label{bound-lemma5}`) and Theorem 1
     (`\label{theorem1}`, equation (9) `\label{bound_hamming}`), both
     `e_{\hat{\mu}} ≤ 2 \bar{e}_N + \sigma_N(e) / \sqrt{2}` and `e_{\hat{m}} ≤ 2 \bar{e}_N` can
     hold with equality on non-edgeless samples when `\sigma_N(e) = 0`
     (`exists_hamming_mean_and_median_attaining_bounds`, on `Fin 3` with `N = 2`, `\bar{e}_2 = 1`,
     and `\sigma_2(e) = 0`). Moreover, equation (38) (line 727) in the proof of Lemma 6
     (`\label{lemma5}`) writes
     `√(2 \bar{e}_N ^ 2 + \sigma_N ^ 2(e)) ≤ (√2 \bar{e}_N + \sigma_N(e)) / √2`, which reverses the
     root-mean-square / arithmetic-mean inequality whenever `\sigma_N(e) ≠ √2 \bar{e}_N`. Comparing
     `\hat{F}_2` at a sample Fréchet mean directly against the edgeless graph `⊥`
     (`sampleFrechetFun_two_bot`) yields the stronger deterministic bound
     `e_{\hat{\mu}} ≤ 2 \bar{e}_N`
     (`card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMean`), from which
     `e_{\hat{\mu}} ≤ 2 \bar{e}_N + \sigma_N(e) / \sqrt{2}` (and `<` whenever `\sigma_N ^ 2(e) > 0`)
     follows immediately.
-/

public section

namespace Papers.arxiv_2105_14397

open SimpleGraph

/-! ### 1. Edge Vote Counts, Double Counting, and Majority-Rule Characterization -/

section VoteCountsAndMajorityRule

/-- The number of sample indices `k : ι` for which `(sample k).Adj u v` holds. -/
noncomputable def edgeVoteCount {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V)
    (u v : V) : ℕ :=
  let _inst : DecidablePred (fun k : ι ↦ (sample k).Adj u v) :=
    Classical.decPred (fun k : ι ↦ (sample k).Adj u v)
  (Finset.univ.filter fun k : ι ↦ (sample k).Adj u v).card

/-- Expansion of `edgeVoteCount` as the cardinality of the filter of sample indices
where `(sample k).Adj u v` holds. -/
theorem edgeVoteCount_def {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V) (u v : V)
    [DecidablePred fun k : ι ↦ (sample k).Adj u v] :
    edgeVoteCount sample u v = (Finset.univ.filter fun k : ι ↦ (sample k).Adj u v).card := by
  dsimp only [edgeVoteCount]
  congr 1
  ext k
  simp

/-- Symmetry of `edgeVoteCount` in its two vertex arguments. -/
theorem edgeVoteCount_comm {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V) (u v : V) :
    edgeVoteCount sample u v = edgeVoteCount sample v u := by
  classical
  rw [edgeVoteCount_def, edgeVoteCount_def]
  congr 1
  ext k
  simp [adj_comm]

@[simp]
theorem edgeVoteCount_self {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V) (u : V) :
    edgeVoteCount sample u u = 0 := by
  classical
  rw [edgeVoteCount_def]
  simp

/-- The vote count of any vertex pair `(u, v)` is at most the sample size `Fintype.card ι`. -/
theorem edgeVoteCount_le_card {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V) (u v : V) :
    edgeVoteCount sample u v ≤ Fintype.card ι := by
  classical
  rw [edgeVoteCount_def]
  exact Finset.card_filter_le _ _

/-- The number of sample indices `k : ι` for which the unordered pair `e : Sym2 V` belongs to
`(sample k).edgeSet`. -/
noncomputable def sym2VoteCount {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V)
    (e : Sym2 V) : ℕ :=
  let _inst : DecidablePred (fun k : ι ↦ e ∈ (sample k).edgeSet) :=
    Classical.decPred (fun k : ι ↦ e ∈ (sample k).edgeSet)
  (Finset.univ.filter fun k : ι ↦ e ∈ (sample k).edgeSet).card

/-- Expansion of `sym2VoteCount` as the cardinality of the filter of sample indices `k`
with `e ∈ (sample k).edgeSet`. -/
theorem sym2VoteCount_def {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V) (e : Sym2 V)
    [DecidablePred fun k : ι ↦ e ∈ (sample k).edgeSet] :
    sym2VoteCount sample e = (Finset.univ.filter fun k : ι ↦ e ∈ (sample k).edgeSet).card := by
  dsimp only [sym2VoteCount]
  congr 1
  ext k
  simp

@[simp, grind =]
theorem sym2VoteCount_mk {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V) (u v : V) :
    sym2VoteCount sample s(u, v) = edgeVoteCount sample u v := by
  rfl

/-- Diagonal elements of `Sym2 V` receive zero votes in any sample of simple graphs. -/
theorem sym2VoteCount_of_isDiag {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V)
    {e : Sym2 V} (he : e.IsDiag) :
    sym2VoteCount sample e = 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    obtain rfl : u = v := Sym2.mk_isDiag_iff.mp he
    exact edgeVoteCount_self sample u

private lemma card_edgeFinset_congr_local {V : Type*} (G : SimpleGraph V)
    (i₁ i₂ : Fintype G.edgeSet) :
    (@edgeFinset V G i₁).card = (@edgeFinset V G i₂).card := by
  congr 1
  ext e
  simp

private lemma card_edgeFinset_eq_of_eq {V : Type*} {G H : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (h : G = H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  subst h
  exact card_edgeFinset_congr_local G _ _

/-- For any finite simple graph `G` and finite sample `sample : ι → SimpleGraph V`, summing the
common-edge counts `#(G.edgeFinset ∩ (sample k).edgeFinset)` across `k : ι` equals summing
`sym2VoteCount sample e` over `e ∈ G.edgeFinset`. -/
theorem sum_card_inter_edgeFinset_eq_sum_sym2VoteCount {V ι : Type*} [DecidableEq V]
    [Fintype ι] (sample : ι → SimpleGraph V) (G : SimpleGraph V) [Fintype G.edgeSet]
    [∀ k, Fintype (sample k).edgeSet] :
    ∑ k : ι, (G.edgeFinset ∩ (sample k).edgeFinset).card =
      ∑ e ∈ G.edgeFinset, sym2VoteCount sample e := by
  classical
  have hterm (k : ι) :
      (G.edgeFinset ∩ (sample k).edgeFinset).card =
        ∑ e ∈ G.edgeFinset, if e ∈ (sample k).edgeSet then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext e
    simp
  have hvote (e : Sym2 V) :
      sym2VoteCount sample e = ∑ k : ι, if e ∈ (sample k).edgeSet then 1 else 0 := by
    rw [sym2VoteCount_def, Finset.card_filter]
  simp_rw [hterm, hvote]
  exact Finset.sum_comm

/-- Double-counting identity equating the total number of edges across `sample : ι → SimpleGraph V`
to the sum of unordered-pair vote counts `sym2VoteCount sample e` over `Sym2 V`. -/
theorem sum_edgeFinset_card_eq_sum_sym2VoteCount {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) [∀ k, Fintype (sample k).edgeSet] :
    ∑ k : ι, (sample k).edgeFinset.card = ∑ e : Sym2 V, sym2VoteCount sample e := by
  classical
  have hterm (k : ι) :
      (sample k).edgeFinset.card =
        ∑ e : Sym2 V, if e ∈ (sample k).edgeSet then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext e
    simp
  have hvote (e : Sym2 V) :
      sym2VoteCount sample e = ∑ k : ι, if e ∈ (sample k).edgeSet then 1 else 0 := by
    rw [sym2VoteCount_def, Finset.card_filter]
  simp_rw [hterm, hvote]
  exact Finset.sum_comm

/-- Double-counting identity equating the total number of edges across `sample : ι → SimpleGraph V`
to the sum of `sym2VoteCount sample e` over all non-diagonal pairs `e : Sym2 V` (`¬ e.IsDiag`). -/
theorem sum_edgeFinset_card_eq_sum_nonDiag_sym2VoteCount {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] (sample : ι → SimpleGraph V) [∀ k, Fintype (sample k).edgeSet] :
    ∑ k : ι, (sample k).edgeFinset.card =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag), sym2VoteCount sample e := by
  rw [sum_edgeFinset_card_eq_sum_sym2VoteCount,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Sym2 V ↦ ¬ e.IsDiag)]
  have hdiag :
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ ¬ e.IsDiag), sym2VoteCount sample e = 0 :=
    Finset.sum_eq_zero fun e he ↦
      sym2VoteCount_of_isDiag sample (not_not.mp (Finset.mem_filter.mp he).2)
  rw [hdiag, add_zero]

/-- Exact edge-wise decomposition of the total real Hamming distance from a simple graph `G` to a
finite sample `sample : ι → SimpleGraph V`. -/
theorem sum_graphHammingDistReal_eq {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) (G : SimpleGraph V) [Fintype G.edgeSet]
    [∀ k, Fintype (sample k).edgeSet] :
    ∑ k : ι, graphHammingDistReal G (sample k) =
      (∑ k : ι, ((sample k).edgeFinset.card : ℝ)) +
        ∑ e ∈ G.edgeFinset, ((Fintype.card ι : ℝ) - 2 * (sym2VoteCount sample e : ℝ)) := by
  let _instV : DecidableEq V := Classical.decEq V
  have hsub (k : ι) :
      graphHammingDistReal G (sample k) =
        (G.edgeFinset.card : ℝ) + ((sample k).edgeFinset.card : ℝ) -
          2 * ((G.edgeFinset ∩ (sample k).edgeFinset).card : ℝ) := by
    convert @graphHammingDistReal_eq_sub V _ _instV G (sample k)
      (Classical.decRel G.Adj) (Classical.decRel (sample k).Adj)
  have hinter :
      ∑ k : ι, ((G.edgeFinset ∩ (sample k).edgeFinset).card : ℝ) =
        ∑ e ∈ G.edgeFinset, (sym2VoteCount sample e : ℝ) := by
    exact_mod_cast sum_card_inter_edgeFinset_eq_sum_sym2VoteCount sample G
  simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hinter]
  ring

/-- The weak majority-rule graph on `V` associated with `sample : ι → SimpleGraph V`, in which
distinct vertices `u ≠ v` are adjacent if and only if
`Fintype.card ι ≤ 2 * edgeVoteCount sample u v`. -/
def majorityRuleGraph {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ Fintype.card ι ≤ 2 * edgeVoteCount sample u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [edgeVoteCount_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `majorityRuleGraph`. -/
theorem majorityRuleGraph_def {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V) :
    majorityRuleGraph sample =
      { Adj := fun u v ↦ u ≠ v ∧ Fintype.card ι ≤ 2 * edgeVoteCount sample u v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [edgeVoteCount_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

@[simp, grind =]
theorem majorityRuleGraph_adj_iff {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V)
    (u v : V) :
    (majorityRuleGraph sample).Adj u v ↔
      u ≠ v ∧ Fintype.card ι ≤ 2 * edgeVoteCount sample u v := by
  rfl

/-- The strict majority-rule graph on `V` associated with `sample : ι → SimpleGraph V`, in which
distinct vertices `u ≠ v` are adjacent if and only if
`Fintype.card ι < 2 * edgeVoteCount sample u v`. -/
def strictMajorityRuleGraph {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ Fintype.card ι < 2 * edgeVoteCount sample u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [edgeVoteCount_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `strictMajorityRuleGraph`. -/
theorem strictMajorityRuleGraph_def {V ι : Type*} [Fintype ι] (sample : ι → SimpleGraph V) :
    strictMajorityRuleGraph sample =
      { Adj := fun u v ↦ u ≠ v ∧ Fintype.card ι < 2 * edgeVoteCount sample u v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [edgeVoteCount_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

@[simp, grind =]
theorem strictMajorityRuleGraph_adj_iff {V ι : Type*} [Fintype ι]
    (sample : ι → SimpleGraph V) (u v : V) :
    (strictMajorityRuleGraph sample).Adj u v ↔
      u ≠ v ∧ Fintype.card ι < 2 * edgeVoteCount sample u v := by
  rfl

/-- Complete characterization of sample Hamming Fréchet medians: on a finite vertex set `V` and
nonempty finite sample `sample : ι → SimpleGraph V`, a simple graph `M` minimizes the sample
Hamming Fréchet objective of order `1` if and only if `M` excludes every pair `u ≠ v` receiving
strictly fewer than half the votes (`2 * edgeVoteCount sample u v < Fintype.card ι`) and includes
every pair `u ≠ v` receiving strictly more than half the votes
(`Fintype.card ι < 2 * edgeVoteCount sample u v`). -/
theorem isHammingFrechetMedian_iff {V ι : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    {sample : ι → SimpleGraph V} {M : SimpleGraph V} :
    IsSampleFrechetMedian graphHammingDistReal sample M ↔
      ∀ u v : V, u ≠ v →
        (2 * edgeVoteCount sample u v < Fintype.card ι → ¬ M.Adj u v) ∧
          (Fintype.card ι < 2 * edgeVoteCount sample u v → M.Adj u v) := by
  classical
  let w : Sym2 V → ℝ := fun e ↦ (Fintype.card ι : ℝ) - 2 * (sym2VoteCount sample e : ℝ)
  rw [isSampleFrechetMedian_iff_sum_le]
  constructor
  · intro hmin u v huv
    let e₀ : Sym2 V := s(u, v)
    have he₀_nd : ¬ e₀.IsDiag := Sym2.mk_isDiag_iff.not.mpr huv
    have hw_e₀ : w e₀ = (Fintype.card ι : ℝ) - 2 * (edgeVoteCount sample u v : ℝ) := by
      simp [w, e₀]
    constructor
    · intro hlt hadj
      have he₀_mem : e₀ ∈ M.edgeFinset := by simpa [e₀] using hadj
      let G : SimpleGraph V := fromEdgeSet (M.edgeFinset.erase e₀ : Set (Sym2 V))
      have hG_edges : G.edgeFinset = M.edgeFinset.erase e₀ := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [G, mem_edgeFinset, mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe,
            Finset.mem_erase, ne_eq]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, M.ne_of_adj (by simpa using h.2)⟩⟩
      have hle := hmin G
      rw [sum_graphHammingDistReal_eq sample M, sum_graphHammingDistReal_eq sample G, hG_edges,
        ← Finset.add_sum_erase _ _ he₀_mem] at hle
      have hw_pos : 0 < w e₀ := by
        rw [hw_e₀]
        have hltR : (2 : ℝ) * (edgeVoteCount sample u v : ℝ) < (Fintype.card ι : ℝ) := by
          exact_mod_cast hlt
        linarith
      linarith
    · intro hgt
      by_contra hnotadj
      have he₀_nmem : e₀ ∉ M.edgeFinset := by simpa [e₀] using hnotadj
      let G : SimpleGraph V := fromEdgeSet (insert e₀ M.edgeFinset : Finset (Sym2 V))
      have hG_edges : G.edgeFinset = insert e₀ M.edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [G, mem_edgeFinset, mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe,
            Finset.mem_insert]
          refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
          rcases h with heq | hmem
          · intro hab
            subst hab
            exact he₀_nd (heq ▸ Sym2.mk_isDiag_iff.mpr rfl)
          · exact M.ne_of_adj (by simpa using hmem)
      have hle := hmin G
      rw [sum_graphHammingDistReal_eq sample M, sum_graphHammingDistReal_eq sample G, hG_edges,
        Finset.sum_insert he₀_nmem] at hle
      have hw_neg : w e₀ < 0 := by
        rw [hw_e₀]
        have hgtR : (Fintype.card ι : ℝ) < (2 : ℝ) * (edgeVoteCount sample u v : ℝ) := by
          exact_mod_cast hgt
        linarith
      linarith
  · intro hcond G
    rw [sum_graphHammingDistReal_eq sample M, sum_graphHammingDistReal_eq sample G]
    refine add_le_add_right ?_ _
    have hM_le : ∀ e ∈ M.edgeFinset \ G.edgeFinset, w e ≤ 0 := by
      intro e he
      have heM : e ∈ M.edgeFinset := (Finset.mem_sdiff.mp he).1
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : M.Adj u v := by simpa using heM
        have huv : u ≠ v := M.ne_of_adj hadj
        have hge : Fintype.card ι ≤ 2 * edgeVoteCount sample u v := by
          by_contra! hlt
          exact (hcond u v huv).1 hlt hadj
        have hgeR : (Fintype.card ι : ℝ) ≤ 2 * (edgeVoteCount sample u v : ℝ) := by
          exact_mod_cast hge
        simpa [w] using sub_nonpos.mpr hgeR
    have hG_nonneg : ∀ e ∈ G.edgeFinset \ M.edgeFinset, 0 ≤ w e := by
      intro e he
      obtain ⟨heG, heM⟩ := Finset.mem_sdiff.mp he
      induction e using Sym2.ind with
      | _ u v =>
        have hadjG : G.Adj u v := by simpa using heG
        have huv : u ≠ v := G.ne_of_adj hadjG
        have hnotM : ¬ M.Adj u v := fun h ↦ heM (by simpa using h)
        have hle : 2 * edgeVoteCount sample u v ≤ Fintype.card ι := by
          by_contra! hgt
          exact hnotM ((hcond u v huv).2 hgt)
        have hleR : 2 * (edgeVoteCount sample u v : ℝ) ≤ (Fintype.card ι : ℝ) := by
          exact_mod_cast hle
        simpa [w] using sub_nonneg.mpr hleR
    have hsplitM :
        ∑ e ∈ M.edgeFinset, w e =
          (∑ e ∈ M.edgeFinset \ G.edgeFinset, w e) +
            ∑ e ∈ M.edgeFinset ∩ G.edgeFinset, w e := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    have hsplitG :
        ∑ e ∈ G.edgeFinset, w e =
          (∑ e ∈ G.edgeFinset \ M.edgeFinset, w e) +
            ∑ e ∈ G.edgeFinset ∩ M.edgeFinset, w e := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    rw [Finset.inter_comm G.edgeFinset M.edgeFinset] at hsplitG
    have hs1 : ∑ e ∈ M.edgeFinset \ G.edgeFinset, w e ≤ 0 :=
      Finset.sum_nonpos hM_le
    have hs2 : 0 ≤ ∑ e ∈ G.edgeFinset \ M.edgeFinset, w e :=
      Finset.sum_nonneg hG_nonneg
    linarith

/-- For any nonempty finite sample `sample : ι → SimpleGraph V` on a finite vertex set `V`,
`majorityRuleGraph sample` is a sample Fréchet median under `graphHammingDistReal`. -/
theorem isHammingFrechetMedian_majorityRuleGraph {V ι : Type*} [Fintype V] [Fintype ι]
    [Nonempty ι] (sample : ι → SimpleGraph V) :
    IsSampleFrechetMedian graphHammingDistReal sample (majorityRuleGraph sample) := by
  rw [isHammingFrechetMedian_iff]
  intro u v huv
  rw [majorityRuleGraph_adj_iff]
  exact ⟨fun hlt hge ↦ by have h := hge.2; omega, fun hgt ↦ ⟨huv, le_of_lt hgt⟩⟩

/-- For any nonempty finite sample `sample : ι → SimpleGraph V` on a finite vertex set `V`,
`strictMajorityRuleGraph sample` is a sample Fréchet median under `graphHammingDistReal`. -/
theorem isHammingFrechetMedian_strictMajorityRuleGraph {V ι : Type*} [Fintype V] [Fintype ι]
    [Nonempty ι] (sample : ι → SimpleGraph V) :
    IsSampleFrechetMedian graphHammingDistReal sample (strictMajorityRuleGraph sample) := by
  rw [isHammingFrechetMedian_iff]
  intro u v huv
  rw [strictMajorityRuleGraph_adj_iff]
  exact ⟨fun hlt hgt ↦ by have h := hgt.2; omega, fun hgt ↦ ⟨huv, hgt⟩⟩

end VoteCountsAndMajorityRule

/-! ### 2. Median Edge-Count Upper Bound and Asymptotic Tightness Construction -/

section MedianBoundAndTightness

private lemma card_le_two_mul_sym2VoteCount_of_mem_median {V ι : Type*} [Fintype V] [Fintype ι]
    [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V} [Fintype M.edgeSet]
    (hM : IsSampleFrechetMedian graphHammingDistReal sample M) {e : Sym2 V}
    (he : e ∈ M.edgeFinset) :
    Fintype.card ι ≤ 2 * sym2VoteCount sample e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : M.Adj u v := by simpa using he
    have huv : u ≠ v := M.ne_of_adj hadj
    rw [sym2VoteCount_mk]
    by_contra! hlt
    exact ((isHammingFrechetMedian_iff.mp hM u v huv).1 hlt) hadj

/-- Every sample Hamming Fréchet median `M` of a nonempty finite sample `sample : ι → SimpleGraph V`
has at most `2 * sampleEdgeMean sample` edges. -/
theorem card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMedian {V ι : Type*}
    [Fintype V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V}
    [Fintype M.edgeSet] (hM : IsSampleFrechetMedian graphHammingDistReal sample M) :
    (M.edgeFinset.card : ℝ) ≤ 2 * sampleEdgeMean sample := by
  classical
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hnat :
      Fintype.card ι * M.edgeFinset.card ≤ 2 * ∑ k : ι, (sample k).edgeFinset.card := by
    calc
      Fintype.card ι * M.edgeFinset.card
          = ∑ _e ∈ M.edgeFinset, Fintype.card ι := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ M.edgeFinset, 2 * sym2VoteCount sample e :=
            Finset.sum_le_sum fun e he ↦ card_le_two_mul_sym2VoteCount_of_mem_median hM he
      _ = 2 * ∑ e ∈ M.edgeFinset, sym2VoteCount sample e := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ e : Sym2 V, sym2VoteCount sample e :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      _ = 2 * ∑ k : ι, (sample k).edgeFinset.card := by
            rw [← sum_edgeFinset_card_eq_sum_sym2VoteCount sample]
  have hreal :
      (Fintype.card ι : ℝ) * (M.edgeFinset.card : ℝ) ≤
        2 * ∑ k : ι, ((sample k).edgeFinset.card : ℝ) := by
    exact_mod_cast hnat
  rw [sampleEdgeMean_def]
  have hne : (Fintype.card ι : ℝ) ≠ 0 := hN_pos.ne'
  rw [← mul_le_mul_iff_right₀ hN_pos]
  calc
    (Fintype.card ι : ℝ) * (M.edgeFinset.card : ℝ)
        ≤ 2 * ∑ k : ι, ((sample k).edgeFinset.card : ℝ) := hreal
    _ = (Fintype.card ι : ℝ) *
          (2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, ((sample k).edgeFinset.card : ℝ))) := by
          field_simp [hne]

/-- The `2 * N`-element sample on `Fin n` consisting of `N + 1` copies of the complete graph `⊤`
followed by `N - 1` copies of the edgeless graph `⊥`, witnessing asymptotic tightness of the factor
`2` in `card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMedian`. -/
def tightMedianSample (n N : ℕ) : Fin (2 * N) → SimpleGraph (Fin n) :=
  fun k ↦ if k.val < N + 1 then ⊤ else ⊥

/-- Definitional expansion of `tightMedianSample`. -/
theorem tightMedianSample_def (n N : ℕ) :
    tightMedianSample n N = fun k : Fin (2 * N) ↦ if k.val < N + 1 then ⊤ else ⊥ := by
  rfl

@[simp, grind =]
theorem tightMedianSample_apply (n N : ℕ) (k : Fin (2 * N)) :
    tightMedianSample n N k = if k.val < N + 1 then ⊤ else ⊥ := by
  rfl

private lemma card_filter_val_lt {M m : ℕ} (hm : m ≤ M) :
    (Finset.univ.filter fun k : Fin M ↦ k.val < m).card = m := by
  have himg :
      Finset.univ.map (Fin.castLEEmb hm) = Finset.univ.filter (fun k : Fin M ↦ k.val < m) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩⟩
  rw [← himg, Finset.card_map, Finset.card_fin]

/-- For `1 ≤ N` and any distinct vertices `u ≠ v` in `Fin n`, `tightMedianSample n N` gives the
pair `(u, v)` exactly `N + 1` votes. -/
theorem edgeVoteCount_tightMedianSample {n N : ℕ} (hN : 1 ≤ N) {u v : Fin n} (huv : u ≠ v) :
    edgeVoteCount (tightMedianSample n N) u v = N + 1 := by
  classical
  rw [edgeVoteCount_def]
  have hfilt :
      (Finset.univ.filter fun k : Fin (2 * N) ↦ (tightMedianSample n N k).Adj u v) =
        Finset.univ.filter (fun k : Fin (2 * N) ↦ k.val < N + 1) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_filter]
    by_cases hk : k.val < N + 1 <;> simp [tightMedianSample_apply, hk, huv]
  rw [hfilt]
  exact card_filter_val_lt (by omega)

/-- For `1 ≤ N`, the complete graph `⊤` is the unique sample Hamming Fréchet median of
`tightMedianSample n N`. -/
theorem unique_isHammingFrechetMedian_tightMedianSample {n N : ℕ} (hN : 1 ≤ N)
    (M : SimpleGraph (Fin n)) :
    IsSampleFrechetMedian graphHammingDistReal (tightMedianSample n N) M ↔ M = ⊤ := by
  have hne : Nonempty (Fin (2 * N)) := ⟨⟨0, by omega⟩⟩
  rw [isHammingFrechetMedian_iff]
  simp only [Fintype.card_fin]
  constructor
  · intro h
    ext u v
    simp only [top_adj]
    refine ⟨M.ne_of_adj, fun huv ↦ ?_⟩
    have hvote := edgeVoteCount_tightMedianSample hN huv
    exact (h u v huv).2 (by omega)
  · rintro rfl u v huv
    have hvote := edgeVoteCount_tightMedianSample hN huv
    rw [top_adj]
    exact ⟨fun _ ↦ by omega, fun _ ↦ huv⟩

/-- For `1 ≤ N` and `2 ≤ n`, the edgeless graph `⊥` is not a sample Hamming Fréchet median of
`tightMedianSample n N`. -/
theorem not_isHammingFrechetMedian_bot_tightMedianSample {n N : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n) :
    ¬ IsSampleFrechetMedian graphHammingDistReal (tightMedianSample n N) ⊥ := by
  rw [unique_isHammingFrechetMedian_tightMedianSample hN]
  intro hbot
  have hadj : (⊤ : SimpleGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp
  rw [← hbot] at hadj
  exact absurd hadj (by simp)

/-- Real-valued edge count `n * (n - 1) / 2` of the complete graph `⊤` on `Fin n`. -/
theorem card_edgeFinset_top_fin (n : ℕ) :
    (((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  rcases n with _ | m
  · simp
  · have hdvd : 2 ∣ (m + 1) * m := (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hmul : (m + 1).choose 2 * 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.div_mul_cancel hdvd]
    have hmulR : (((m + 1).choose 2 : ℝ)) * 2 = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast hmul
    push_cast at hmulR ⊢
    linarith

/-- For `1 ≤ N`, the sample mean number of edges of `tightMedianSample n N` equals
`e_top / 2 + e_top / (2 * N)`, where `e_top = #(⊤ : SimpleGraph (Fin n)).edgeFinset`. -/
theorem sampleEdgeMean_tightMedianSample {n N : ℕ} (hN : 1 ≤ N) :
    sampleEdgeMean (tightMedianSample n N) =
      ((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ) / 2 +
        ((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ) / (2 * (N : ℝ)) := by
  classical
  let eTop : ℝ := ((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ)
  have hterm (k : Fin (2 * N)) :
      ((tightMedianSample n N k).edgeFinset.card : ℝ) = if k.val < N + 1 then eTop else 0 := by
    by_cases hk : k.val < N + 1
    · have heq : tightMedianSample n N k = ⊤ := by simp [tightMedianSample_apply, hk]
      simp only [hk, ↓reduceIte, eTop, Nat.cast_inj]
      exact card_edgeFinset_eq_of_eq heq
    · have heq : tightMedianSample n N k = ⊥ := by simp [tightMedianSample_apply, hk]
      simp only [hk, ↓reduceIte, Nat.cast_eq_zero]
      rw [card_edgeFinset_eq_of_eq heq, edgeFinset_bot, Finset.card_empty]
  rw [sampleEdgeMean_def, Fintype.card_fin]
  simp_rw [hterm, ← Finset.sum_filter]
  rw [Finset.sum_const, card_filter_val_lt (by omega), nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change ((2 * N : ℕ) : ℝ)⁻¹ * (((N + 1 : ℕ) : ℝ) * eTop) = eTop / 2 + eTop / (2 * (N : ℝ))
  push_cast
  field_simp [hN_ne]

/-- As `N → ∞`, `2 * sampleEdgeMean (tightMedianSample n N)` converges to the edge count
`#(⊤ : SimpleGraph (Fin n)).edgeFinset` of the unique sample Hamming Fréchet median `⊤`. -/
theorem tendsto_two_mul_sampleEdgeMean_tightMedianSample (n : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ 2 * sampleEdgeMean (tightMedianSample n N))
      Filter.atTop (nhds (((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ))) := by
  let eTop : ℝ := ((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ)
  have hev :
      (fun N : ℕ ↦ eTop + eTop * (N : ℝ)⁻¹) =ᶠ[Filter.atTop]
        fun N : ℕ ↦ 2 * sampleEdgeMean (tightMedianSample n N) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [sampleEdgeMean_tightMedianSample hN]
    change eTop + eTop * (N : ℝ)⁻¹ = 2 * (eTop / 2 + eTop / (2 * (N : ℝ)))
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN_ne]
  refine Filter.Tendsto.congr' hev ?_
  have hinv : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [eTop] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)

end MedianBoundAndTightness

/-! ### 3. Hamming Fréchet Dispersion Bounds (Mean Lower Bound and Median Upper Bound) -/

section HammingDispersionBounds

/-- Exact bias-variance lower bound on the order-`2` Hamming sample Fréchet objective: for any
finite simple graph `M` and nonempty finite sample `sample : ι → SimpleGraph V`,
`(#M.edgeFinset - sampleEdgeMean sample) ^ 2 + sampleEdgeVar sample` is bounded above by
`sampleFrechetFun graphHammingDistReal 2 sample M`. -/
theorem sq_sub_sampleEdgeMean_add_var_le_sampleFrechetFun {V ι : Type*} [Fintype V]
    [Fintype ι] [Nonempty ι] (sample : ι → SimpleGraph V) (M : SimpleGraph V)
    [Fintype M.edgeSet] :
    ((M.edgeFinset.card : ℝ) - sampleEdgeMean sample) ^ 2 + sampleEdgeVar sample ≤
      sampleFrechetFun graphHammingDistReal 2 sample M := by
  classical
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpt (k : ι) :
      ((M.edgeFinset.card : ℝ) - ((sample k).edgeFinset.card : ℝ)) ^ 2 ≤
        graphHammingDistReal M (sample k) ^ 2 := by
    have habs := abs_sub_card_edgeFinset_le_graphHammingDistReal M (sample k)
    rw [card_edgeFinset_congr_local M _ _] at habs
    calc
      ((M.edgeFinset.card : ℝ) - ((sample k).edgeFinset.card : ℝ)) ^ 2
          = |(M.edgeFinset.card : ℝ) - ((sample k).edgeFinset.card : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ graphHammingDistReal M (sample k) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsum_le :
      (Fintype.card ι : ℝ)⁻¹ *
          ∑ k : ι, ((M.edgeFinset.card : ℝ) - ((sample k).edgeFinset.card : ℝ)) ^ 2 ≤
        sampleFrechetFun graphHammingDistReal 2 sample M := by
    rw [sampleFrechetFun_two]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt k)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hid :
      ((M.edgeFinset.card : ℝ) - sampleEdgeMean sample) ^ 2 + sampleEdgeVar sample =
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ k : ι, ((M.edgeFinset.card : ℝ) - ((sample k).edgeFinset.card : ℝ)) ^ 2 := by
    have hsq (k : ι) :
        ((M.edgeFinset.card : ℝ) - ((sample k).edgeFinset.card : ℝ)) ^ 2 =
          (M.edgeFinset.card : ℝ) ^ 2 -
            2 * (M.edgeFinset.card : ℝ) * ((sample k).edgeFinset.card : ℝ) +
              ((sample k).edgeFinset.card : ℝ) ^ 2 := by
      ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [sampleEdgeVar_def, sampleEdgeMean_def]
    field_simp [hN_ne]
    ring
  linarith

/-- For any finite simple graph `M` and nonempty finite sample `sample : ι → SimpleGraph V`,
`(#M.edgeFinset - sampleEdgeMean sample) ^ 2 ≤ sampleFrechetFun graphHammingDistReal 2 sample M`. -/
theorem sq_sub_sampleEdgeMean_le_sampleFrechetFun {V ι : Type*} [Fintype V] [Fintype ι]
    [Nonempty ι] (sample : ι → SimpleGraph V) (M : SimpleGraph V) [Fintype M.edgeSet] :
    ((M.edgeFinset.card : ℝ) - sampleEdgeMean sample) ^ 2 ≤
      sampleFrechetFun graphHammingDistReal 2 sample M := by
  linarith [sq_sub_sampleEdgeMean_add_var_le_sampleFrechetFun sample M,
    sampleEdgeVar_nonneg sample]

/-- When the sample edge variance `sampleEdgeVar sample` is strictly positive, the lower bound
`(#M.edgeFinset - sampleEdgeMean sample) ^ 2 < sampleFrechetFun graphHammingDistReal 2 sample M`
holds strictly for every simple graph `M`. -/
theorem sq_sub_sampleEdgeMean_lt_sampleFrechetFun_of_pos_var {V ι : Type*} [Fintype V]
    [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} (M : SimpleGraph V)
    [Fintype M.edgeSet] (hvar : 0 < sampleEdgeVar sample) :
    ((M.edgeFinset.card : ℝ) - sampleEdgeMean sample) ^ 2 <
      sampleFrechetFun graphHammingDistReal 2 sample M := by
  linarith [sq_sub_sampleEdgeMean_add_var_le_sampleFrechetFun sample M]

/-- For any sample Hamming Fréchet median `M` of a nonempty finite sample
`sample : ι → SimpleGraph V`, the order-`2` Hamming Fréchet objective at `M` is bounded above by
`2 * sampleEdgeMean sample ^ 2 + sampleEdgeVar sample`. -/
theorem sampleFrechetFun_two_le_of_isHammingFrechetMedian {V ι : Type*} [Fintype V]
    [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V}
    (hM : IsSampleFrechetMedian graphHammingDistReal sample M) :
    sampleFrechetFun graphHammingDistReal 2 sample M ≤
      2 * sampleEdgeMean sample ^ 2 + sampleEdgeVar sample := by
  classical
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := hN_pos.ne'
  let eM : ℝ := (M.edgeFinset.card : ℝ)
  have hpt (k : ι) :
      graphHammingDistReal M (sample k) ^ 2 ≤
        (eM + ((sample k).edgeFinset.card : ℝ)) ^ 2 -
          4 * eM * ((M.edgeFinset ∩ (sample k).edgeFinset).card : ℝ) := by
    let ek : ℝ := ((sample k).edgeFinset.card : ℝ)
    let ck : ℝ := ((M.edgeFinset ∩ (sample k).edgeFinset).card : ℝ)
    have hck_nonneg : 0 ≤ ck := Nat.cast_nonneg _
    have hck_le : ck ≤ ek :=
      Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
    have hd : graphHammingDistReal M (sample k) = eM + ek - 2 * ck :=
      graphHammingDistReal_eq_sub M (sample k)
    rw [hd]
    nlinarith
  have hsum_le :
      sampleFrechetFun graphHammingDistReal 2 sample M ≤
        (Fintype.card ι : ℝ)⁻¹ *
          ((∑ k : ι, (eM + ((sample k).edgeFinset.card : ℝ)) ^ 2) -
            4 * eM * ∑ k : ι, ((M.edgeFinset ∩ (sample k).edgeFinset).card : ℝ)) := by
    rw [sampleFrechetFun_two]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc
      ∑ k : ι, graphHammingDistReal M (sample k) ^ 2
          ≤ ∑ k : ι, ((eM + ((sample k).edgeFinset.card : ℝ)) ^ 2 -
              4 * eM * ((M.edgeFinset ∩ (sample k).edgeFinset).card : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ hpt k
      _ = (∑ k : ι, (eM + ((sample k).edgeFinset.card : ℝ)) ^ 2) -
            4 * eM * ∑ k : ι, ((M.edgeFinset ∩ (sample k).edgeFinset).card : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hinter_ge_nat :
      Fintype.card ι * M.edgeFinset.card ≤
        2 * ∑ k : ι, (M.edgeFinset ∩ (sample k).edgeFinset).card := by
    rw [sum_card_inter_edgeFinset_eq_sum_sym2VoteCount sample M, Finset.mul_sum]
    calc
      Fintype.card ι * M.edgeFinset.card
          = ∑ _e ∈ M.edgeFinset, Fintype.card ι := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ M.edgeFinset, 2 * sym2VoteCount sample e :=
            Finset.sum_le_sum fun e he ↦ card_le_two_mul_sym2VoteCount_of_mem_median hM he
  have hinter_ge :
      (Fintype.card ι : ℝ) * eM ≤
        2 * ∑ k : ι, ((M.edgeFinset ∩ (sample k).edgeFinset).card : ℝ) := by
    dsimp only [eM]
    exact_mod_cast hinter_ge_nat
  have heM_nonneg : 0 ≤ eM := Nat.cast_nonneg _
  have hmul_inter :
      2 * (Fintype.card ι : ℝ) * eM ^ 2 ≤
        4 * eM * ∑ k : ι, ((M.edgeFinset ∩ (sample k).edgeFinset).card : ℝ) := by
    nlinarith
  have hexp :
      (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, (eM + ((sample k).edgeFinset.card : ℝ)) ^ 2 =
        (eM + sampleEdgeMean sample) ^ 2 + sampleEdgeVar sample := by
    have hsq (k : ι) :
        (eM + ((sample k).edgeFinset.card : ℝ)) ^ 2 =
          eM ^ 2 + 2 * eM * ((sample k).edgeFinset.card : ℝ) +
            ((sample k).edgeFinset.card : ℝ) ^ 2 := by
      ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [sampleEdgeVar_def, sampleEdgeMean_def]
    field_simp [hN_ne]
    ring
  have hpen :
      2 * eM ^ 2 ≤
        (Fintype.card ι : ℝ)⁻¹ *
          (4 * eM * ∑ k : ι, ((M.edgeFinset ∩ (sample k).edgeFinset).card : ℝ)) := by
    rw [le_inv_mul_iff₀ hN_pos]
    linarith
  rw [mul_sub, hexp] at hsum_le
  have hquad :
      (eM + sampleEdgeMean sample) ^ 2 + sampleEdgeVar sample - 2 * eM ^ 2 =
        2 * sampleEdgeMean sample ^ 2 + sampleEdgeVar sample -
          (eM - sampleEdgeMean sample) ^ 2 := by
    ring
  linarith [sq_nonneg (eM - sampleEdgeMean sample)]

end HammingDispersionBounds

/-! ### 4. Hamming Fréchet Mean Edge-Count Bounds and Equality Witnesses -/

section HammingMeanBounds

/-- For any sample Hamming Fréchet mean `M` of a nonempty finite sample
`sample : ι → SimpleGraph V`, the squared edge deviation `(#M.edgeFinset - sampleEdgeMean sample)^2`
is at most `2 * sampleEdgeMean sample ^ 2 + sampleEdgeVar sample`. -/
theorem sq_sub_sampleEdgeMean_le_two_mul_sq_add_var_of_isHammingFrechetMean {V ι : Type*}
    [Fintype V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V}
    [Fintype M.edgeSet] (hM : IsSampleFrechetMean graphHammingDistReal sample M) :
    ((M.edgeFinset.card : ℝ) - sampleEdgeMean sample) ^ 2 ≤
      2 * sampleEdgeMean sample ^ 2 + sampleEdgeVar sample := by
  have h1 := sq_sub_sampleEdgeMean_le_sampleFrechetFun sample M
  have h2 := isSampleFrechetMean_iff.mp hM (majorityRuleGraph sample)
  have h3 := sampleFrechetFun_two_le_of_isHammingFrechetMedian
    (isHammingFrechetMedian_majorityRuleGraph sample)
  linarith

/-- When `0 < sampleEdgeVar sample`, any sample Hamming Fréchet mean `M` satisfies the strict
inequality
`(#M.edgeFinset - sampleEdgeMean sample)^2 < 2 * sampleEdgeMean sample ^ 2 + sampleEdgeVar sample`.
-/
theorem sq_sub_sampleEdgeMean_lt_two_mul_sq_add_var_of_pos_var {V ι : Type*} [Fintype V]
    [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V}
    [Fintype M.edgeSet] (hM : IsSampleFrechetMean graphHammingDistReal sample M)
    (hvar : 0 < sampleEdgeVar sample) :
    ((M.edgeFinset.card : ℝ) - sampleEdgeMean sample) ^ 2 <
      2 * sampleEdgeMean sample ^ 2 + sampleEdgeVar sample := by
  have h1 := sq_sub_sampleEdgeMean_lt_sampleFrechetFun_of_pos_var M hvar
  have h2 := isSampleFrechetMean_iff.mp hM (majorityRuleGraph sample)
  have h3 := sampleFrechetFun_two_le_of_isHammingFrechetMedian
    (isHammingFrechetMedian_majorityRuleGraph sample)
  linarith

/-- Evaluating the order-`2` Hamming sample Fréchet objective at the edgeless graph `⊥` yields
`sampleEdgeMean sample ^ 2 + sampleEdgeVar sample`. -/
theorem sampleFrechetFun_two_bot {V ι : Type*} [Fintype V] [Fintype ι]
    (sample : ι → SimpleGraph V) :
    sampleFrechetFun graphHammingDistReal 2 sample ⊥ =
      sampleEdgeMean sample ^ 2 + sampleEdgeVar sample := by
  classical
  rw [sampleFrechetFun_two, sampleEdgeVar_def]
  have hbot (k : ι) :
      graphHammingDistReal ⊥ (sample k) = ((sample k).edgeFinset.card : ℝ) := by
    rw [graphHammingDistReal_def, graphHammingDist_bot_left]
  simp_rw [hbot]
  ring

/-- Every sample Hamming Fréchet mean `M` of a nonempty finite sample `sample : ι → SimpleGraph V`
has at most `2 * sampleEdgeMean sample` edges (proved by comparing the Fréchet objective at `M`
against the edgeless graph `⊥`). -/
theorem card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMean {V ι : Type*}
    [Fintype V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V}
    [Fintype M.edgeSet] (hM : IsSampleFrechetMean graphHammingDistReal sample M) :
    (M.edgeFinset.card : ℝ) ≤ 2 * sampleEdgeMean sample := by
  have hlow := sq_sub_sampleEdgeMean_add_var_le_sampleFrechetFun sample M
  have hup :
      sampleFrechetFun graphHammingDistReal 2 sample M ≤
        sampleEdgeMean sample ^ 2 + sampleEdgeVar sample := by
    simpa only [sampleFrechetFun_two_bot] using isSampleFrechetMean_iff.mp hM ⊥
  have hsq : ((M.edgeFinset.card : ℝ) - sampleEdgeMean sample) ^ 2 ≤ sampleEdgeMean sample ^ 2 := by
    linarith
  by_contra! hgt
  nlinarith [sampleEdgeMean_nonneg sample]

/-- Every sample Hamming Fréchet mean `M` of a nonempty finite sample `sample : ι → SimpleGraph V`
satisfies `#M.edgeFinset ≤ 2 * sampleEdgeMean sample + sampleEdgeStd sample / √2`. -/
theorem card_edgeFinset_le_hamming_bound_of_isHammingFrechetMean {V ι : Type*} [Fintype V]
    [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V}
    [Fintype M.edgeSet] (hM : IsSampleFrechetMean graphHammingDistReal sample M) :
    (M.edgeFinset.card : ℝ) ≤
      2 * sampleEdgeMean sample + sampleEdgeStd sample / Real.sqrt 2 := by
  have hle := card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMean hM
  have hstd : 0 ≤ sampleEdgeStd sample / Real.sqrt 2 :=
    div_nonneg (sampleEdgeStd_nonneg sample) (Real.sqrt_nonneg 2)
  linarith

/-- When `0 < sampleEdgeVar sample`, every sample Hamming Fréchet mean `M` satisfies the strict
inequality `#M.edgeFinset < 2 * sampleEdgeMean sample + sampleEdgeStd sample / √2`. -/
theorem card_edgeFinset_lt_hamming_bound_of_isHammingFrechetMean_of_pos_var {V ι : Type*}
    [Fintype V] [Fintype ι] [Nonempty ι] {sample : ι → SimpleGraph V} {M : SimpleGraph V}
    [Fintype M.edgeSet] (hM : IsSampleFrechetMean graphHammingDistReal sample M)
    (hvar : 0 < sampleEdgeVar sample) :
    (M.edgeFinset.card : ℝ) <
      2 * sampleEdgeMean sample + sampleEdgeStd sample / Real.sqrt 2 := by
  have hle := card_edgeFinset_le_two_mul_sampleEdgeMean_of_isHammingFrechetMean hM
  have hstd_pos : 0 < sampleEdgeStd sample := by
    rw [sampleEdgeStd_def]
    exact Real.sqrt_pos.mpr hvar
  have hdiv_pos : 0 < sampleEdgeStd sample / Real.sqrt 2 :=
    div_pos hstd_pos (Real.sqrt_pos.mpr two_pos)
  linarith

end HammingMeanBounds

/-! ### 5. Non-Degenerate Boundary Witnesses on `Fin 3` (`N = 2`) -/

section BoundaryWitnesses

private def singleEdgeFin3 (a b : Fin 3) (hab : a ≠ b) : SimpleGraph (Fin 3) where
  Adj u v := s(u, v) = s(a, b)
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun _ h ↦ hab (Sym2.mk_isDiag_iff.mp (h ▸ Sym2.mk_isDiag_iff.mpr rfl))⟩

private instance instDecidableRelSingleEdgeFin3 (a b : Fin 3) (hab : a ≠ b) :
    DecidableRel (singleEdgeFin3 a b hab).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) = s(a, b)))

private def twoEdgeTieSample (k : Fin 2) : SimpleGraph (Fin 3) :=
  if k = 0 then singleEdgeFin3 0 1 (by decide) else singleEdgeFin3 1 2 (by decide)

private instance instDecidableRelTwoEdgeTieSample (k : Fin 2) :
    DecidableRel (twoEdgeTieSample k).Adj := by
  unfold twoEdgeTieSample
  split_ifs <;> infer_instance

private lemma sum_lt_fin3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → Fin 3 → M) :
    (∑ i : Fin 3, ∑ j : Fin 3 with i < j, f i j) = f 0 1 + f 0 2 + f 1 2 := by
  simp_rw [Finset.sum_filter, Fin.sum_univ_three]
  simp [add_assoc]

private lemma card_edgeFinset_fin3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] :
    G.edgeFinset.card =
      (if G.Adj 0 1 then 1 else 0) + (if G.Adj 0 2 then 1 else 0) +
        (if G.Adj 1 2 then 1 else 0) := by
  have h := card_edgeFinset_eq_sum_lt_adjMatrix G ℕ
  rw [sum_lt_fin3 (fun i j ↦ G.adjMatrix ℕ i j)] at h
  simpa only [Nat.cast_id, adjMatrix_apply] using h

private lemma graphHammingDistReal_fin3 (G H : SimpleGraph (Fin 3))
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    graphHammingDistReal G H =
      |G.adjMatrix ℝ 0 1 - H.adjMatrix ℝ 0 1| +
        |G.adjMatrix ℝ 0 2 - H.adjMatrix ℝ 0 2| +
        |G.adjMatrix ℝ 1 2 - H.adjMatrix ℝ 1 2| := by
  rw [graphHammingDistReal_eq_sum_lt, sum_lt_fin3]

private lemma card_edgeFinset_twoEdgeTieSample_zero :
    (twoEdgeTieSample 0).edgeFinset.card = 1 := by
  rw [card_edgeFinset_fin3]
  decide

private lemma card_edgeFinset_twoEdgeTieSample_one :
    (twoEdgeTieSample 1).edgeFinset.card = 1 := by
  rw [card_edgeFinset_fin3]
  decide

private lemma sampleEdgeMean_twoEdgeTieSample : sampleEdgeMean twoEdgeTieSample = 1 := by
  rw [sampleEdgeMean_def, Fintype.card_fin, Fin.sum_univ_two,
    card_edgeFinset_twoEdgeTieSample_zero, card_edgeFinset_twoEdgeTieSample_one]
  norm_num

/-- On `Fin 3` with sample size `N = 2`, there exists a sample with positive mean edge count and a
sample Hamming Fréchet median `M` distinct from `majorityRuleGraph sample`, witnessing tie
non-uniqueness of sample Hamming Fréchet medians. -/
theorem exists_isHammingFrechetMedian_ne_majorityRuleGraph :
    ∃ (sample : Fin 2 → SimpleGraph (Fin 3)) (M : SimpleGraph (Fin 3)),
      0 < sampleEdgeMean sample ∧
        IsSampleFrechetMedian graphHammingDistReal sample M ∧
        M ≠ majorityRuleGraph sample := by
  refine ⟨twoEdgeTieSample, ⊥, ?_, ?_, ?_⟩
  · rw [sampleEdgeMean_twoEdgeTieSample]
    exact zero_lt_one
  · have hbot_eq : strictMajorityRuleGraph twoEdgeTieSample = ⊥ := by
      ext u v
      simp only [strictMajorityRuleGraph_adj_iff, bot_adj, Fintype.card_fin, iff_false, not_and]
      intro _
      have hv : edgeVoteCount twoEdgeTieSample u v ≤ 1 := by
        rw [edgeVoteCount_def]
        fin_cases u <;> fin_cases v <;> decide
      omega
    rw [← hbot_eq]
    exact isHammingFrechetMedian_strictMajorityRuleGraph twoEdgeTieSample
  · intro heq
    have hadj : (majorityRuleGraph twoEdgeTieSample).Adj 0 1 := by
      rw [majorityRuleGraph_adj_iff, Fintype.card_fin]
      refine ⟨by decide, ?_⟩
      have hv : edgeVoteCount twoEdgeTieSample 0 1 = 1 := by
        rw [edgeVoteCount_def]
        decide
      omega
    rw [← heq] at hadj
    exact absurd hadj (by simp)

private def twoEdgePathFin3 : SimpleGraph (Fin 3) :=
  singleEdgeFin3 0 1 (by decide) ⊔ singleEdgeFin3 1 2 (by decide)

private instance instDecidableRelTwoEdgePathFin3 : DecidableRel twoEdgePathFin3.Adj := by
  unfold twoEdgePathFin3
  infer_instance

/-- On `Fin 3` with sample size `N = 2`, there exists a sample with `sampleEdgeMean sample = 1 > 0`
and `sampleEdgeVar sample = 0`, together with a graph `M` that is simultaneously a sample Hamming
Fréchet mean and median and attains equality in `#M.edgeFinset = 2 * sampleEdgeMean sample`,
`#M.edgeFinset = 2 * sampleEdgeMean sample + sampleEdgeStd sample / √2`, and
`(#M.edgeFinset - sampleEdgeMean sample) ^ 2 = sampleFrechetFun graphHammingDistReal 2 sample M`. -/
theorem exists_hamming_mean_and_median_attaining_bounds :
    ∃ (sample : Fin 2 → SimpleGraph (Fin 3)) (M : SimpleGraph (Fin 3))
        (_ : Fintype M.edgeSet),
      sampleEdgeMean sample = 1 ∧
        sampleEdgeVar sample = 0 ∧
        IsSampleFrechetMean graphHammingDistReal sample M ∧
        IsSampleFrechetMedian graphHammingDistReal sample M ∧
        (M.edgeFinset.card : ℝ) = 2 * sampleEdgeMean sample ∧
        (M.edgeFinset.card : ℝ) =
          2 * sampleEdgeMean sample + sampleEdgeStd sample / Real.sqrt 2 ∧
        ((M.edgeFinset.card : ℝ) - sampleEdgeMean sample) ^ 2 =
          sampleFrechetFun graphHammingDistReal 2 sample M := by
  have hM_card : twoEdgePathFin3.edgeFinset.card = 2 := by
    rw [card_edgeFinset_fin3]
    decide
  have hmean : sampleEdgeMean twoEdgeTieSample = 1 := sampleEdgeMean_twoEdgeTieSample
  have hvar : sampleEdgeVar twoEdgeTieSample = 0 := by
    rw [sampleEdgeVar_def, hmean, Fintype.card_fin, Fin.sum_univ_two,
      card_edgeFinset_twoEdgeTieSample_zero, card_edgeFinset_twoEdgeTieSample_one]
    norm_num
  have hstd : sampleEdgeStd twoEdgeTieSample = 0 := by
    rw [sampleEdgeStd_def, hvar, Real.sqrt_zero]
  have hd0 : graphHammingDistReal twoEdgePathFin3 (twoEdgeTieSample 0) = 1 := by
    rw [graphHammingDistReal_fin3]
    simp [twoEdgePathFin3, twoEdgeTieSample, singleEdgeFin3, adjMatrix_apply]
  have hd1 : graphHammingDistReal twoEdgePathFin3 (twoEdgeTieSample 1) = 1 := by
    rw [graphHammingDistReal_fin3]
    simp [twoEdgePathFin3, twoEdgeTieSample, singleEdgeFin3, adjMatrix_apply]
  have hd01 : graphHammingDistReal (twoEdgeTieSample 0) (twoEdgeTieSample 1) = 2 := by
    rw [graphHammingDistReal_fin3]
    simp [twoEdgeTieSample, singleEdgeFin3, adjMatrix_apply, one_add_one_eq_two]
  have hF2 : sampleFrechetFun graphHammingDistReal 2 twoEdgeTieSample twoEdgePathFin3 = 1 := by
    rw [sampleFrechetFun_two, Fintype.card_fin, Fin.sum_univ_two, hd0, hd1]
    norm_num
  refine ⟨twoEdgeTieSample, twoEdgePathFin3, inferInstance, hmean, hvar, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSampleFrechetMean_iff_sum_le]
    intro G
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hd0, hd1]
    have htri :
        2 ≤ graphHammingDistReal G (twoEdgeTieSample 0) +
              graphHammingDistReal G (twoEdgeTieSample 1) := by
      have h := graphHammingDistReal_triangle (twoEdgeTieSample 0) G (twoEdgeTieSample 1)
      rw [hd01, graphHammingDistReal_comm (twoEdgeTieSample 0) G] at h
      exact h
    nlinarith [sq_nonneg (graphHammingDistReal G (twoEdgeTieSample 0) -
      graphHammingDistReal G (twoEdgeTieSample 1))]
  · rw [isSampleFrechetMedian_iff_sum_le]
    intro G
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hd0, hd1]
    have htri := graphHammingDistReal_triangle (twoEdgeTieSample 0) G (twoEdgeTieSample 1)
    rw [hd01, graphHammingDistReal_comm (twoEdgeTieSample 0) G] at htri
    linarith
  · rw [hM_card, hmean]
    norm_num
  · rw [hM_card, hmean, hstd]
    norm_num
  · rw [hM_card, hmean, hF2]
    norm_num

end BoundaryWitnesses

end Papers.arxiv_2105_14397
