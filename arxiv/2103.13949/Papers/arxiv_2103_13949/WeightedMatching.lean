module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leili Rafiee Sevyeri, Robert M. Corless,
   "Approximate GCD in Lagrange bases", arXiv:2103.13949, https://arxiv.org/abs/2103.13949.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import PaperLib.Combinatorics.Optimization.HopcroftKarp.PhaseTheory
public import PaperLib.Combinatorics.SimpleGraph.DiamCritical

/-!
# Maximum Weight Matchings, Greedy $1/2$-Approximation, and Proximity Bipartite Graphs

This module formalizes the graph-theoretic matching framework, the greedy $1/2$-approximate
maximum weight matching algorithm, and the root-cluster proximity bipartite graph construction
used for approximate polynomial greatest common divisors in Lagrange bases, proved in Lean with
standard axioms, building directly on `SimpleGraph.IsMatchingFinset`,
`SimpleGraph.IsMaxCardMatching`, and `SimpleGraph.IsMaximalMatchingSet`.

## Main declarations

- **Edge matchings, MCM, MWM, and $\delta$-approximate MWM**:
  `Papers.arxiv_2103_13949.isMatchingFinset_insert`,
  `Papers.arxiv_2103_13949.matchingSubgraph`,
  `Papers.arxiv_2103_13949.isMaximalMatchingSet_coe_iff_forall_subset`,
  `Papers.arxiv_2103_13949.isMaxCardMatching_isMaximalMatchingSet`,
  `Papers.arxiv_2103_13949.exists_isMaxCardMatching`,
  `Papers.arxiv_2103_13949.edgeMatchingWeight`,
  `Papers.arxiv_2103_13949.IsMaxWeightMatching`,
  `Papers.arxiv_2103_13949.exists_isMaxWeightMatching`,
  `Papers.arxiv_2103_13949.IsMaxWeightMatching.isMaximalMatchingSet`,
  `Papers.arxiv_2103_13949.IsDeltaApproxMWM`,
  `Papers.arxiv_2103_13949.IsMaxWeightMatching.isDeltaApproxMWM_one`.
- **Greedy MWM algorithm and sharp $1/2$-approximation**:
  `Papers.arxiv_2103_13949.greedyMWMStep`,
  `Papers.arxiv_2103_13949.greedyMWM`,
  `Papers.arxiv_2103_13949.greedyMWM_isMatchingFinset`,
  `Papers.arxiv_2103_13949.greedyMWM_exists_blocker`,
  `Papers.arxiv_2103_13949.greedyMWM_isMaximalMatchingSet`,
  `Papers.arxiv_2103_13949.greedyMWM_isDeltaApproxMWM_half`,
  `Papers.arxiv_2103_13949.exists_greedyMWM_half_tight`.
- **Proximity bipartite graph and pair-set matching equivalence**:
  `Papers.arxiv_2103_13949.proximityBipartiteGraph`,
  `Papers.arxiv_2103_13949.isBipartite_proximityBipartiteGraph`,
  `Papers.arxiv_2103_13949.minMultEdgeWeight`,
  `Papers.arxiv_2103_13949.card_edgeFinset_proximityBipartiteGraph_le`,
  `Papers.arxiv_2103_13949.IsValidBipartitePairMatching`,
  `Papers.arxiv_2103_13949.edgesOfPairs`,
  `Papers.arxiv_2103_13949.pairsOfEdges`,
  `Papers.arxiv_2103_13949.edgeMatchingWeight_edgesOfPairs`.

## Source correspondence

- `` (lines 1195–1240): matchings, maximum cardinality matchings (MCM), matching
  weights $W_M = \sum_{e \in M} W(e)$, maximum weight matchings (MWM), and $\delta$-approximate
  maximum weight matchings following Duan and Pettie.
- `` (lines 1241–1259): `GreedyMWM` edge-scan algorithm and its $\delta = 1/2$
  approximation guarantee on general weighted graphs, together with tightness on a $3$-edge path.
- `` (lines 1261–1276): construction of the weighted proximity bipartite graph
  $G^\sigma_{PQ} = (V_P, V_Q, E^\sigma_{PQ}, W_{PQ})$ with edges $\{r, s\}$ where
  $|r - s| \le \sigma$, weights $\min\{\mathrm{multiplicity}_P(r), \mathrm{multiplicity}_Q(s)\}$,
  edge-count bound $|E^\sigma_{PQ}| \le |V_P| \cdot |V_Q|$, and bijection with vertex-disjoint
  valid root-cluster pairs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_13949

/-! ### Section 1: Matchings, MCM, MWM, and $\delta$-Approximate MWM -/

section EdgeMatchings

variable {V : Type*}

/-- Every edge of a finset matching `M` belongs to `G.edgeSet`. -/
theorem isMatchingFinset_subset_edgeSet {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingFinset M) : (↑M : Set (Sym2 V)) ⊆ G.edgeSet :=
  ((G.isMatchingSet_iff (↑M : Set (Sym2 V))).mp ((G.isMatchingFinset_def M).mp hM)).1

/-- Distinct edges in a finset matching `M` have disjoint vertex sets. -/
theorem isMatchingFinset_pairwiseDisjoint {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingFinset M) :
    (↑M : Set (Sym2 V)).PairwiseDisjoint (fun e : Sym2 V ↦ (e : Set V)) :=
  ((G.isMatchingSet_iff (↑M : Set (Sym2 V))).mp ((G.isMatchingFinset_def M).mp hM)).2

/-- No edge in a finset matching is a diagonal loop `s(v, v)`. -/
theorem isMatchingFinset_not_isDiag {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingFinset M) {e : Sym2 V} (he : e ∈ M) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (isMatchingFinset_subset_edgeSet hM he)

/-- Adding an edge of `G` that is vertex-disjoint from all edges in a finset matching `M` yields
a finset matching. -/
theorem isMatchingFinset_insert {G : SimpleGraph V} {M : Finset (Sym2 V)} {e : Sym2 V}
    [DecidableEq V] (hM : G.IsMatchingFinset M) (he : e ∈ G.edgeSet)
    (hdisj : ∀ f ∈ M, Disjoint (e : Set V) (f : Set V)) :
    G.IsMatchingFinset (insert e M) := by
  rw [G.isMatchingFinset_def, G.isMatchingSet_iff]
  refine ⟨by rw [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨he,
    isMatchingFinset_subset_edgeSet hM⟩, ?_⟩
  rw [Finset.coe_insert, Set.pairwise_insert]
  exact ⟨isMatchingFinset_pairwiseDisjoint hM,
    fun f hf _ ↦ ⟨hdisj f hf, (hdisj f hf).symm⟩⟩

/-- The subgraph of `G` supported on the vertices incident to `s ∩ G.edgeSet` and having exact
edge set `s ∩ G.edgeSet` (which equals `s` whenever `s ⊆ G.edgeSet`). -/
def matchingSubgraph (G : SimpleGraph V) (s : Set (Sym2 V)) : G.Subgraph where
  verts := ⋃ e ∈ s ∩ G.edgeSet, (e : Set V)
  Adj u v := s(u, v) ∈ s ∧ G.Adj u v
  adj_sub h := h.2
  edge_vert {u v} h := Set.mem_iUnion₂.mpr ⟨s(u, v), ⟨h.1, h.2⟩, Sym2.mem_mk_left u v⟩
  symm := ⟨fun _ _ h ↦ ⟨by simpa only [Sym2.eq_swap] using h.1, h.2.symm⟩⟩

@[simp]
theorem matchingSubgraph_adj (G : SimpleGraph V) (s : Set (Sym2 V)) (u v : V) :
    (matchingSubgraph G s).Adj u v ↔ s(u, v) ∈ s ∧ G.Adj u v := Iff.rfl

@[simp]
theorem matchingSubgraph_verts (G : SimpleGraph V) (s : Set (Sym2 V)) :
    (matchingSubgraph G s).verts = ⋃ e ∈ s ∩ G.edgeSet, (e : Set V) := by rfl

@[simp]
theorem matchingSubgraph_edgeSet (G : SimpleGraph V) (s : Set (Sym2 V)) :
    (matchingSubgraph G s).edgeSet = s ∩ G.edgeSet := by
  ext e; induction e using Sym2.ind; simp [matchingSubgraph]

/-- For any `M` with `↑M ⊆ G.edgeSet`, the spanning coercion of `matchingSubgraph G ↑M` equals
`SimpleGraph.fromEdgeSet ↑M`. -/
theorem matchingSubgraph_spanningCoe_eq_fromEdgeSet {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hsub : (↑M : Set (Sym2 V)) ⊆ G.edgeSet) :
    (matchingSubgraph G (↑M : Set (Sym2 V))).spanningCoe =
      SimpleGraph.fromEdgeSet (↑M : Set (Sym2 V)) := by
  ext u v
  simp only [SimpleGraph.Subgraph.spanningCoe_adj, matchingSubgraph_adj,
    SimpleGraph.fromEdgeSet_adj]
  exact ⟨fun ⟨hm, hadj⟩ ↦ ⟨hm, hadj.ne⟩, fun ⟨hm, _⟩ ↦ ⟨hm, hsub hm⟩⟩

/-- Characterization of `G.IsMaximalMatchingSet (↑M)` on finsets in terms of edge blocking: `M`
is a finset matching of `G` and every edge of `G` outside `M` shares a vertex with some edge of
`M`. -/
theorem isMaximalMatchingSet_coe_iff_forall_not_disjoint (G : SimpleGraph V)
    (M : Finset (Sym2 V)) :
    G.IsMaximalMatchingSet (↑M : Set (Sym2 V)) ↔
      G.IsMatchingFinset M ∧
        ∀ e ∈ G.edgeSet, e ∉ M → ∃ f ∈ M, ¬ Disjoint (e : Set V) (f : Set V) := by
  rw [G.isMaximalMatchingSet_iff, ← G.isMatchingFinset_def]
  refine ⟨fun ⟨hM, hblock⟩ ↦ ⟨hM, fun e heG heM ↦ ?_⟩,
    fun ⟨hM, hblock⟩ ↦ ⟨hM, fun x y hadj ↦ ?_⟩⟩
  · induction e using Sym2.ind with | h u v =>
    have hadj : G.Adj u v := heG
    rcases hblock hadj with ⟨f, hfM, huf⟩ | ⟨f, hfM, hvf⟩
    · exact ⟨f, hfM, Set.not_disjoint_iff.mpr ⟨u, Sym2.mem_mk_left u v, huf⟩⟩
    · exact ⟨f, hfM, Set.not_disjoint_iff.mpr ⟨v, Sym2.mem_mk_right u v, hvf⟩⟩
  · by_cases hxy : s(x, y) ∈ M
    · exact .inl ⟨s(x, y), hxy, Sym2.mem_mk_left x y⟩
    · obtain ⟨f, hfM, hnd⟩ := hblock s(x, y) hadj hxy
      obtain ⟨w, hwxy, hwf⟩ := Set.not_disjoint_iff.mp hnd
      rcases Sym2.mem_iff.mp hwxy with rfl | rfl
      · exact .inl ⟨f, hfM, hwf⟩
      · exact .inr ⟨f, hfM, hwf⟩

/-- An edge finset matching is inclusion-maximal if and only if it is maximal with respect to
finset inclusion among all finset matchings of `G`. -/
theorem isMaximalMatchingSet_coe_iff_forall_subset (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    G.IsMaximalMatchingSet (↑M : Set (Sym2 V)) ↔
      G.IsMatchingFinset M ∧ ∀ M', G.IsMatchingFinset M' → M ⊆ M' → M' = M := by
  classical
  rw [isMaximalMatchingSet_coe_iff_forall_not_disjoint]
  refine ⟨fun ⟨hM, hmax⟩ ↦ ⟨hM, fun M' hM' hsub ↦ ?_⟩, fun ⟨hM, hmax⟩ ↦ ⟨hM, fun e heG heM ↦ ?_⟩⟩
  · refine Finset.Subset.antisymm (fun e heM' ↦ ?_) hsub
    by_contra heM
    obtain ⟨f, hfM, hndisj⟩ := hmax e (isMatchingFinset_subset_edgeSet hM' heM') heM
    exact hndisj (isMatchingFinset_pairwiseDisjoint hM' heM' (hsub hfM) fun h ↦ heM (h ▸ hfM))
  · by_contra! hdisj
    have heq := hmax (insert e M) (isMatchingFinset_insert hM heG hdisj) (Finset.subset_insert e M)
    exact heM (heq ▸ Finset.mem_insert_self e M)

/-- Every maximum cardinality matching is an inclusion-maximal matching. -/
theorem isMaxCardMatching_isMaximalMatchingSet {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMaxCardMatching M) : G.IsMaximalMatchingSet (↑M : Set (Sym2 V)) := by
  rw [isMaximalMatchingSet_coe_iff_forall_subset]
  rw [G.isMaxCardMatching_def] at hM
  exact ⟨hM.1, fun M' hM' hsub ↦ (Finset.eq_of_subset_of_card_le hsub (hM.2 M' hM')).symm⟩

/-- Every simple graph on a finite vertex type admits a maximum cardinality matching. -/
theorem exists_isMaxCardMatching [Finite V] (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), G.IsMaxCardMatching M := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset (Finset (Sym2 V)) := Finset.univ.filter (G.IsMatchingFinset)
  obtain ⟨M, hMS, hmax⟩ := S.exists_max_image Finset.card ⟨∅, by simp [S, G.isMatchingFinset_empty]⟩
  exact ⟨M, (G.isMaxCardMatching_def M).mpr ⟨(Finset.mem_filter.mp hMS).2, fun M' hM' ↦
    hmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ M', hM'⟩)⟩⟩

/-- Total weight $W_M = \sum_{e \in M} W(e)$ of a finite edge set `M` under weight map `W`. -/
def edgeMatchingWeight (W : Sym2 V → ℝ) (M : Finset (Sym2 V)) : ℝ := ∑ e ∈ M, W e

/-- Unfolding lemma for `edgeMatchingWeight`. -/
theorem edgeMatchingWeight_def (W : Sym2 V → ℝ) (M : Finset (Sym2 V)) :
    edgeMatchingWeight W M = ∑ e ∈ M, W e := by rfl

@[simp]
theorem edgeMatchingWeight_empty (W : Sym2 V → ℝ) :
    edgeMatchingWeight W (∅ : Finset (Sym2 V)) = 0 := by simp [edgeMatchingWeight]

/-- Weight of `insert e M` when `e ∉ M`. -/
theorem edgeMatchingWeight_insert [DecidableEq V] (W : Sym2 V → ℝ) {e : Sym2 V}
    {M : Finset (Sym2 V)} (he : e ∉ M) :
    edgeMatchingWeight W (insert e M) = W e + edgeMatchingWeight W M := by
  simp [edgeMatchingWeight, Finset.sum_insert he]

/-- If every edge in `M` has nonnegative weight, then `edgeMatchingWeight W M` is nonnegative. -/
theorem edgeMatchingWeight_nonneg {W : Sym2 V → ℝ} {M : Finset (Sym2 V)}
    (hW : ∀ e ∈ M, 0 ≤ W e) : 0 ≤ edgeMatchingWeight W M :=
  Finset.sum_nonneg hW

/-- A maximum weight matching (MWM) in `G` with respect to `W` is a finset matching maximizing
`edgeMatchingWeight W` among all finset matchings of `G`. -/
def IsMaxWeightMatching (G : SimpleGraph V) (W : Sym2 V → ℝ) (M : Finset (Sym2 V)) : Prop :=
  G.IsMatchingFinset M ∧
    ∀ M', G.IsMatchingFinset M' → edgeMatchingWeight W M' ≤ edgeMatchingWeight W M

/-- Unfolding lemma for `IsMaxWeightMatching`. -/
theorem isMaxWeightMatching_def (G : SimpleGraph V) (W : Sym2 V → ℝ) (M : Finset (Sym2 V)) :
    IsMaxWeightMatching G W M =
      (G.IsMatchingFinset M ∧
        ∀ M', G.IsMatchingFinset M' → edgeMatchingWeight W M' ≤ edgeMatchingWeight W M) := by rfl

/-- Every simple graph on a finite vertex type admits a maximum weight matching for any edge
weight function `W`. -/
theorem exists_isMaxWeightMatching [Finite V] (G : SimpleGraph V) (W : Sym2 V → ℝ) :
    ∃ M : Finset (Sym2 V), IsMaxWeightMatching G W M := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset (Finset (Sym2 V)) := Finset.univ.filter (G.IsMatchingFinset)
  obtain ⟨M, hMS, hmax⟩ := S.exists_max_image (edgeMatchingWeight W)
    ⟨∅, by simp [S, G.isMatchingFinset_empty]⟩
  exact ⟨M, (Finset.mem_filter.mp hMS).2, fun M' hM' ↦
    hmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ M', hM'⟩)⟩

/-- Under strictly positive edge weights on `G.edgeSet`, every maximum weight matching of `G` is
an inclusion-maximal matching. -/
theorem IsMaxWeightMatching.isMaximalMatchingSet {G : SimpleGraph V} {W : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} (hM : IsMaxWeightMatching G W M)
    (hpos : ∀ e ∈ G.edgeSet, 0 < W e) : G.IsMaximalMatchingSet (↑M : Set (Sym2 V)) := by
  classical
  rw [isMaximalMatchingSet_coe_iff_forall_not_disjoint]
  refine ⟨hM.1, fun e heG heM ↦ ?_⟩
  by_contra! hdisj
  have hle := hM.2 (insert e M) (isMatchingFinset_insert hM.1 heG hdisj)
  rw [edgeMatchingWeight_insert W heM] at hle
  linarith [hpos e heG]

/-- A $\delta$-approximate maximum weight matching ($\delta$-MWM) in `G` with respect to `W`,
for $\delta \in [0, 1]$, is a finset matching whose weight is at least $\delta$ times the weight
of every finset matching in `G`. -/
def IsDeltaApproxMWM (G : SimpleGraph V) (W : Sym2 V → ℝ) (δ : ℝ)
    (M : Finset (Sym2 V)) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ G.IsMatchingFinset M ∧
    ∀ M', G.IsMatchingFinset M' → δ * edgeMatchingWeight W M' ≤ edgeMatchingWeight W M

/-- Unfolding lemma for `IsDeltaApproxMWM`. -/
theorem isDeltaApproxMWM_def (G : SimpleGraph V) (W : Sym2 V → ℝ) (δ : ℝ)
    (M : Finset (Sym2 V)) :
    IsDeltaApproxMWM G W δ M =
      (0 ≤ δ ∧ δ ≤ 1 ∧ G.IsMatchingFinset M ∧
        ∀ M', G.IsMatchingFinset M' → δ * edgeMatchingWeight W M' ≤ edgeMatchingWeight W M) := by
          rfl

/-- Every maximum weight matching is a $1$-approximate maximum weight matching. -/
theorem IsMaxWeightMatching.isDeltaApproxMWM_one {G : SimpleGraph V} {W : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} (hM : IsMaxWeightMatching G W M) :
    IsDeltaApproxMWM G W 1 M :=
  ⟨zero_le_one, le_rfl, hM.1, fun M' hM' ↦ by simpa using hM.2 M' hM'⟩

/-- Conversely, a $1$-approximate maximum weight matching is an exact maximum weight matching. -/
theorem IsDeltaApproxMWM.isMaxWeightMatching_of_one {G : SimpleGraph V} {W : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} (hM : IsDeltaApproxMWM G W 1 M) :
    IsMaxWeightMatching G W M :=
  ⟨hM.2.2.1, fun M' hM' ↦ by simpa using hM.2.2.2 M' hM'⟩

/-- Monotonicity of $\delta$-approximate maximum weight matchings in the approximation factor
$\delta \in [0, 1]$ when edge weights on `G` are nonnegative. -/
theorem IsDeltaApproxMWM.mono {G : SimpleGraph V} {W : Sym2 V → ℝ} {δ₁ δ₂ : ℝ}
    {M : Finset (Sym2 V)} (hM : IsDeltaApproxMWM G W δ₂ M)
    (hW : ∀ e ∈ G.edgeSet, 0 ≤ W e) (hδ₁ : 0 ≤ δ₁) (hle : δ₁ ≤ δ₂) :
    IsDeltaApproxMWM G W δ₁ M := by
  refine ⟨hδ₁, hle.trans hM.2.1, hM.2.2.1, fun M' hM' ↦ ?_⟩
  have hWM' : 0 ≤ edgeMatchingWeight W M' :=
    edgeMatchingWeight_nonneg fun e he ↦ hW e (isMatchingFinset_subset_edgeSet hM' he)
  exact (mul_le_mul_of_nonneg_right hle hWM').trans (hM.2.2.2 M' hM')

end EdgeMatchings

/-! ### Section 2: Greedy MWM Algorithm and $\delta = 1/2$ Approximation Theorem -/

section GreedyMWM

variable {V : Type*}

/-- Single step of the greedy matching scan: inserts `e` into `M` if `e` shares no vertex with
any edge already in `M`, and leaves `M` unchanged otherwise. -/
noncomputable def greedyMWMStep (M : Finset (Sym2 V)) (e : Sym2 V) : Finset (Sym2 V) := by
  classical
  exact if ∀ f ∈ M, Disjoint (e : Set V) (f : Set V) then insert e M else M

/-- Unfolding lemma for `greedyMWMStep` when `e` is vertex-disjoint from all edges in `M`. -/
theorem greedyMWMStep_of_forall_disjoint {M : Finset (Sym2 V)} {e : Sym2 V}
    [DecidableEq V] (h : ∀ f ∈ M, Disjoint (e : Set V) (f : Set V)) :
    greedyMWMStep M e = insert e M := by
  classical
  rw [greedyMWMStep, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
  ext x; simp

/-- Unfolding lemma for `greedyMWMStep` when `e` shares a vertex with some edge in `M`. -/
theorem greedyMWMStep_of_not_forall_disjoint {M : Finset (Sym2 V)} {e : Sym2 V}
    (h : ¬ ∀ f ∈ M, Disjoint (e : Set V) (f : Set V)) :
    greedyMWMStep M e = M := by
  classical
  rw [greedyMWMStep, ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]

/-- The greedy matching algorithm `GreedyMWM`, scanning an edge list `L` from left to right and
accumulating vertex-disjoint edges starting from `∅`. -/
noncomputable def greedyMWM (L : List (Sym2 V)) : Finset (Sym2 V) :=
  L.foldl greedyMWMStep ∅

/-- Unfolding lemma for `greedyMWM`. -/
theorem greedyMWM_def (L : List (Sym2 V)) : greedyMWM L = L.foldl greedyMWMStep ∅ := by rfl

@[simp]
theorem greedyMWM_nil : greedyMWM ([] : List (Sym2 V)) = ∅ := by rfl

private lemma subset_greedyMWMStep (M : Finset (Sym2 V)) (e : Sym2 V) :
    M ⊆ greedyMWMStep M e := by
  classical
  rw [greedyMWMStep]
  split_ifs
  · exact Finset.subset_insert e M
  · exact Finset.Subset.rfl

private lemma subset_foldl_greedyMWMStep (L : List (Sym2 V)) (M : Finset (Sym2 V)) :
    M ⊆ L.foldl greedyMWMStep M := by
  induction L generalizing M with
  | nil => exact Finset.Subset.rfl
  | cons a tl ih => exact (subset_greedyMWMStep M a).trans (ih (greedyMWMStep M a))

private lemma mem_of_mem_foldl_greedyMWMStep {L : List (Sym2 V)} {M : Finset (Sym2 V)}
    {x : Sym2 V} (hx : x ∈ L.foldl greedyMWMStep M) : x ∈ M ∨ x ∈ L := by
  classical
  induction L generalizing M with
  | nil => exact .inl hx
  | cons a tl ih =>
    rcases ih hx with hstep | htl
    · rw [greedyMWMStep] at hstep
      split_ifs at hstep
      · rcases Finset.mem_insert.mp hstep with rfl | hM
        · exact .inr List.mem_cons_self
        · exact .inl hM
      · exact .inl hstep
    · exact .inr (List.mem_cons_of_mem a htl)

/-- Every edge selected by `greedyMWM L` comes from the input list `L`. -/
theorem mem_of_mem_greedyMWM {L : List (Sym2 V)} {e : Sym2 V} (he : e ∈ greedyMWM L) : e ∈ L :=
  (mem_of_mem_foldl_greedyMWMStep he).resolve_left (by simp)

private lemma card_greedyMWMStep_le (M : Finset (Sym2 V)) (e : Sym2 V) :
    (greedyMWMStep M e).card ≤ M.card + 1 := by
  classical
  rw [greedyMWMStep]
  split_ifs
  · exact Finset.card_insert_le e M
  · exact Nat.le_succ M.card

private lemma card_foldl_greedyMWMStep_le (L : List (Sym2 V)) (M : Finset (Sym2 V)) :
    (L.foldl greedyMWMStep M).card ≤ M.card + L.length := by
  induction L generalizing M with
  | nil => simp
  | cons a tl ih =>
    calc (List.foldl greedyMWMStep (greedyMWMStep M a) tl).card
        ≤ (greedyMWMStep M a).card + tl.length := ih (greedyMWMStep M a)
      _ ≤ (M.card + 1) + tl.length := Nat.add_le_add_right (card_greedyMWMStep_le M a) _
      _ = M.card + (a :: tl).length := by simp [Nat.add_assoc, Nat.add_comm 1 tl.length]

/-- The number of edges returned by `greedyMWM L` is at most `L.length`. -/
theorem card_greedyMWM_le_length (L : List (Sym2 V)) : (greedyMWM L).card ≤ L.length := by
  simpa [greedyMWM] using card_foldl_greedyMWMStep_le L ∅

private lemma foldl_greedyMWMStep_isMatchingFinset {G : SimpleGraph V} {L : List (Sym2 V)}
    {M : Finset (Sym2 V)} (hM : G.IsMatchingFinset M) (hL : ∀ e ∈ L, e ∈ G.edgeSet) :
    G.IsMatchingFinset (L.foldl greedyMWMStep M) := by
  classical
  induction L generalizing M with
  | nil => exact hM
  | cons a tl ih =>
    refine ih ?_ (fun e he ↦ hL e (List.mem_cons_of_mem a he))
    rw [greedyMWMStep]
    split_ifs with hdisj
    · exact isMatchingFinset_insert hM (hL a List.mem_cons_self) hdisj
    · exact hM

/-- For any edge list `L` consisting of edges of `G`, `greedyMWM L` is a valid finset matching of
`G`. -/
theorem greedyMWM_isMatchingFinset {G : SimpleGraph V} {L : List (Sym2 V)}
    (hL : ∀ e ∈ L, e ∈ G.edgeSet) : G.IsMatchingFinset (greedyMWM L) :=
  foldl_greedyMWMStep_isMatchingFinset (G.isMatchingFinset_empty) hL

private lemma foldl_take_succ_greedyMWMStep (L : List (Sym2 V)) (i : ℕ) (hi : i < L.length) :
    (L.take (i + 1)).foldl greedyMWMStep ∅ =
      greedyMWMStep ((L.take i).foldl greedyMWMStep ∅) L[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

private lemma foldl_take_subset_greedyMWM (L : List (Sym2 V)) (i : ℕ) :
    (L.take i).foldl greedyMWMStep ∅ ⊆ greedyMWM L := by
  have hsplit : L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
  conv_rhs => rw [greedyMWM, hsplit, List.foldl_append]
  exact subset_foldl_greedyMWMStep (L.drop i) ((L.take i).foldl greedyMWMStep ∅)

private lemma exists_lt_index_of_mem_foldl_take {L : List (Sym2 V)} {i : ℕ} {f : Sym2 V}
    (hi : i ≤ L.length) (hf : f ∈ (L.take i).foldl greedyMWMStep ∅) :
    ∃ j : ℕ, ∃ hj : j < L.length, j < i ∧ L[j] = f := by
  have hmem : f ∈ L.take i := (mem_of_mem_foldl_greedyMWMStep hf).resolve_left (by simp)
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  have hki : k < i := (List.length_take_of_le hi) ▸ hk
  exact ⟨k, lt_of_lt_of_le hki hi, hki, by simpa [List.getElem_take] using hget⟩

/-- Blocker property of `greedyMWM`: for every edge `e` appearing in `L` (at some index `i`),
either `e ∈ greedyMWM L`, or there exists an edge `f ∈ greedyMWM L` appearing at a strictly
smaller index `j < i` in `L` that shares a vertex with `e`. -/
theorem greedyMWM_exists_blocker {L : List (Sym2 V)} {e : Sym2 V} (he : e ∈ L) :
    e ∈ greedyMWM L ∨
      ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        j < i ∧ L[i] = e ∧ L[j] ∈ greedyMWM L ∧ ¬ Disjoint (e : Set V) (L[j] : Set V) := by
  classical
  by_cases heM : e ∈ greedyMWM L
  · exact .inl heM
  · right
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    let Mi := (L.take i).foldl greedyMWMStep ∅
    have hnotdisj : ¬ ∀ f ∈ Mi, Disjoint (L[i] : Set V) (f : Set V) := fun hall ↦ by
      have hstep : (L.take (i + 1)).foldl greedyMWMStep ∅ = insert L[i] Mi := by
        rw [foldl_take_succ_greedyMWMStep L i hi, greedyMWMStep_of_forall_disjoint hall]
      exact heM (foldl_take_subset_greedyMWM L (i + 1) (hstep ▸ Finset.mem_insert_self L[i] Mi))
    push Not at hnotdisj
    obtain ⟨f, hfMi, hnd⟩ := hnotdisj
    obtain ⟨j, hjL, hji, rfl⟩ := exists_lt_index_of_mem_foldl_take (Nat.le_of_lt hi) hfMi
    exact ⟨i, j, hi, hjL, hji, rfl, foldl_take_subset_greedyMWM L i hfMi, hnd⟩

/-- When `L` enumerates all edges of `G`, `greedyMWM L` is an inclusion-maximal matching
of `G`. -/
theorem greedyMWM_isMaximalMatchingSet {G : SimpleGraph V} {L : List (Sym2 V)}
    (hL : ∀ e, e ∈ L ↔ e ∈ G.edgeSet) :
    G.IsMaximalMatchingSet (↑(greedyMWM L) : Set (Sym2 V)) := by
  rw [isMaximalMatchingSet_coe_iff_forall_not_disjoint]
  refine ⟨greedyMWM_isMatchingFinset fun e he ↦ (hL e).mp he, fun e heG heM ↦ ?_⟩
  rcases greedyMWM_exists_blocker ((hL e).mpr heG) with hin | ⟨_, j, _, _, _, _, hjM, hnd⟩
  · exact (heM hin).elim
  · exact ⟨L[j], hjM, hnd⟩

private lemma greedyMWM_exists_heavy_incident {G : SimpleGraph V} {W : Sym2 V → ℝ}
    {L : List (Sym2 V)} (hL : ∀ e, e ∈ L ↔ e ∈ G.edgeSet)
    (hsort : L.Pairwise (fun e₁ e₂ ↦ W e₂ ≤ W e₁)) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ f ∈ greedyMWM L, ¬ Disjoint (e : Set V) (f : Set V) ∧ W e ≤ W f := by
  rcases greedyMWM_exists_blocker ((hL e).mpr he) with heM | ⟨i, j, hi, hj, hji, hLi, hjM, hnd⟩
  · refine ⟨e, heM, ?_, le_rfl⟩
    induction e using Sym2.ind with | h u v =>
    exact Set.not_disjoint_iff.mpr ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u v⟩
  · exact ⟨L[j], hjM, hnd, hLi ▸ List.pairwise_iff_getElem.mp hsort j i hj hi hji⟩

private lemma card_le_two_of_subset_not_disjoint {G : SimpleGraph V}
    {M' S : Finset (Sym2 V)} (hM' : G.IsMatchingFinset M') (hSM' : S ⊆ M') (f : Sym2 V)
    (hnd : ∀ e' ∈ S, ¬ Disjoint (e' : Set V) (f : Set V)) : S.card ≤ 2 := by
  classical
  induction f using Sym2.ind with | h u v =>
  let Fu := M'.filter (fun e' ↦ u ∈ e')
  let Fv := M'.filter (fun e' ↦ v ∈ e')
  have hsub : S ⊆ Fu ∪ Fv := fun e' he'S ↦ by
    obtain ⟨w, hwe', hwuv⟩ := Set.not_disjoint_iff.mp (hnd e' he'S)
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases Sym2.mem_iff.mp hwuv with rfl | rfl
    · exact .inl ⟨hSM' he'S, hwe'⟩
    · exact .inr ⟨hSM' he'S, hwe'⟩
  have hFu : Fu.card ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦
    hM'.eq_of_mem (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
      (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
  have hFv : Fv.card ≤ 1 := Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦
    hM'.eq_of_mem (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
      (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le Fu Fv).trans (Nat.add_le_add hFu hFv))

/-- **Greedy $1/2$-Approximation Theorem**: for any simple graph `G`, nonnegative edge weight
function `W` on `G.edgeSet`, and edge list `L` enumerating `G.edgeSet` in nonincreasing order of
`W`, `greedyMWM L` is a $(1/2)$-approximate maximum weight matching of `G`. -/
theorem greedyMWM_isDeltaApproxMWM_half {G : SimpleGraph V} {W : Sym2 V → ℝ}
    {L : List (Sym2 V)} (hW : ∀ e ∈ G.edgeSet, 0 ≤ W e)
    (hL : ∀ e, e ∈ L ↔ e ∈ G.edgeSet)
    (hsort : L.Pairwise (fun e₁ e₂ ↦ W e₂ ≤ W e₁)) :
    IsDeltaApproxMWM G W (1 / 2) (greedyMWM L) := by
  classical
  have hMG : G.IsMatchingFinset (greedyMWM L) :=
    greedyMWM_isMatchingFinset fun e he ↦ (hL e).mp he
  refine ⟨by norm_num, by norm_num, hMG, fun M' hM' ↦ ?_⟩
  have hcharge : ∀ e' : M', ∃ f ∈ greedyMWM L,
      ¬ Disjoint (e'.1 : Set V) (f : Set V) ∧ W e'.1 ≤ W f :=
    fun e' ↦ greedyMWM_exists_heavy_incident hL hsort
      (isMatchingFinset_subset_edgeSet hM' e'.2)
  let φ : M' → Sym2 V := fun e' ↦ (hcharge e').choose
  have hφ_mem : ∀ e' : M', φ e' ∈ greedyMWM L := fun e' ↦ (hcharge e').choose_spec.1
  have hφ_nd : ∀ e' : M', ¬ Disjoint (e'.1 : Set V) (φ e' : Set V) :=
    fun e' ↦ (hcharge e').choose_spec.2.1
  have hφ_le : ∀ e' : M', W e'.1 ≤ W (φ e') := fun e' ↦ (hcharge e').choose_spec.2.2
  have hsum_le : edgeMatchingWeight W M' ≤ ∑ e' : M', W (φ e') := by
    rw [edgeMatchingWeight_def, ← Finset.sum_attach M']
    exact Finset.sum_le_sum fun e' _ ↦ hφ_le e'
  have hfiber : ∑ e' : M', W (φ e') =
      ∑ f ∈ greedyMWM L, ((Finset.univ.filter (fun e' : M' ↦ φ e' = f)).card : ℝ) * W f := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := greedyMWM L) (g := φ)
      (fun e' _ ↦ hφ_mem e')]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    calc ∑ e' ∈ Finset.univ.filter (fun e' : M' ↦ φ e' = f), W (φ e')
        = ∑ _e' ∈ Finset.univ.filter (fun e' : M' ↦ φ e' = f), W f :=
          Finset.sum_congr rfl fun e' he' ↦ by rw [(Finset.mem_filter.mp he').2]
      _ = ((Finset.univ.filter (fun e' : M' ↦ φ e' = f)).card : ℝ) * W f := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ∀ f ∈ greedyMWM L,
      (Finset.univ.filter (fun e' : M' ↦ φ e' = f)).card ≤ 2 := by
    intro f _
    let S := (Finset.univ.filter (fun e' : M' ↦ φ e' = f)).map ⟨Subtype.val, Subtype.val_injective⟩
    have hSM' : S ⊆ M' := fun x hx ↦ by
      obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp hx; exact e'.2
    have hSnd : ∀ x ∈ S, ¬ Disjoint (x : Set V) (f : Set V) := fun x hx ↦ by
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp he').2 ▸ hφ_nd e'
    exact (Finset.card_map _).symm.trans_le (card_le_two_of_subset_not_disjoint hM' hSM' f hSnd)
  have hbound : ∑ e' : M', W (φ e') ≤ 2 * edgeMatchingWeight W (greedyMWM L) := by
    rw [hfiber, edgeMatchingWeight_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    have hc : ((Finset.univ.filter (fun e' : M' ↦ φ e' = f)).card : ℝ) ≤ 2 := by
      exact_mod_cast hcard_le f hf
    exact mul_le_mul_of_nonneg_right hc (hW f (isMatchingFinset_subset_edgeSet hMG hf))
  linarith

private def pathFourGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet
    ({s((1 : Fin 4), 2), s((0 : Fin 4), 1), s((2 : Fin 4), 3)} : Set (Sym2 (Fin 4)))

/-- **Sharpness of $\delta = 1/2$ for Greedy MWM**: on `Fin 4`, there exist a simple graph `G`
(the $3$-edge path `0-1-2-3`), positive unit weights `W = 1`, a nonincreasing edge list `L`
enumerating `G.edgeSet`, and a maximum weight matching `Mstar` of `G` such that `greedyMWM L` has
weight `1` while `Mstar` has weight `2`, achieving `edgeMatchingWeight W (greedyMWM L) =
(1 / 2) * edgeMatchingWeight W Mstar` with equality. -/
theorem exists_greedyMWM_half_tight :
    ∃ (G : SimpleGraph (Fin 4)) (W : Sym2 (Fin 4) → ℝ) (L : List (Sym2 (Fin 4)))
      (Mstar : Finset (Sym2 (Fin 4))),
      (∀ e ∈ G.edgeSet, 0 < W e) ∧
      (∀ e, e ∈ L ↔ e ∈ G.edgeSet) ∧
      L.Pairwise (fun e₁ e₂ ↦ W e₂ ≤ W e₁) ∧
      IsMaxWeightMatching G W Mstar ∧
      edgeMatchingWeight W Mstar = 2 ∧
      edgeMatchingWeight W (greedyMWM L) = 1 ∧
      edgeMatchingWeight W (greedyMWM L) = (1 / 2) * edgeMatchingWeight W Mstar := by
  let G := pathFourGraph
  let W : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
  let e12 : Sym2 (Fin 4) := s(1, 2)
  let e01 : Sym2 (Fin 4) := s(0, 1)
  let e23 : Sym2 (Fin 4) := s(2, 3)
  let L : List (Sym2 (Fin 4)) := [e12, e01, e23]
  let Mstar : Finset (Sym2 (Fin 4)) := {e01, e23}
  have hedge : G.edgeSet = {e12, e01, e23} := by
    change (SimpleGraph.fromEdgeSet ({e12, e01, e23} : Set (Sym2 (Fin 4)))).edgeSet = _
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_diagSet]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl | rfl <;> decide⟩⟩
  have hL : ∀ e, e ∈ L ↔ e ∈ G.edgeSet := fun e ↦ by simp [hedge, L]
  have h01_ne_23 : e01 ≠ e23 := by decide
  have hMstar_match : G.IsMatchingFinset Mstar := by
    rw [G.isMatchingFinset_def, G.isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rw [hedge]
      simp only [Mstar, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he ⊢
      rcases he with rfl | rfl <;> simp
    · simp only [Mstar, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rw [Set.disjoint_left]
      intro v hvx hvy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · simp only [e01, e23, SetLike.mem_coe, Sym2.mem_iff] at hvx hvy
        rcases hvx with rfl | rfl <;> rcases hvy with h | h <;> cases h
      · simp only [e01, e23, SetLike.mem_coe, Sym2.mem_iff] at hvx hvy
        rcases hvx with rfl | rfl <;> rcases hvy with h | h <;> cases h
      · exact hxy rfl
  have hMstar_weight : edgeMatchingWeight W Mstar = 2 := by
    rw [edgeMatchingWeight_insert W (by simp [h01_ne_23])]
    simp only [edgeMatchingWeight_def, Finset.sum_singleton, W]; norm_num
  have hMstar_mwm : IsMaxWeightMatching G W Mstar := by
    refine ⟨hMstar_match, fun M' hM' ↦ ?_⟩
    rw [hMstar_weight]
    have hdisj : (M' : Set (Sym2 (Fin 4))).PairwiseDisjoint (fun e ↦ e.toFinset) :=
      fun x hx y hy hxy ↦ Finset.disjoint_left.mpr fun v hvx hvy ↦
        Set.disjoint_left.mp (isMatchingFinset_pairwiseDisjoint hM' hx hy hxy)
          (Sym2.mem_toFinset.mp hvx) (Sym2.mem_toFinset.mp hvy)
    have hcard_u : (M'.biUnion Sym2.toFinset).card ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
    rw [Finset.card_biUnion hdisj, Fintype.card_fin] at hcard_u
    have htwo : ∑ e ∈ M', e.toFinset.card = 2 * M'.card := by
      calc ∑ e ∈ M', e.toFinset.card
          = ∑ _e ∈ M', 2 := Finset.sum_congr rfl fun e he ↦
              Sym2.card_toFinset_of_not_isDiag e (isMatchingFinset_not_isDiag hM' he)
        _ = 2 * M'.card := by simp [Finset.sum_const, mul_comm]
    have hcard : M'.card ≤ 2 := by omega
    have hwM' : edgeMatchingWeight W M' = (M'.card : ℝ) := by simp [edgeMatchingWeight_def, W]
    rw [hwM']; exact_mod_cast hcard
  have hgreedy_eq : greedyMWM L = {e12} := by
    simp only [L, greedyMWM_def, List.foldl_cons, List.foldl_nil]
    have h1 : greedyMWMStep (∅ : Finset (Sym2 (Fin 4))) e12 = {e12} :=
      greedyMWMStep_of_forall_disjoint (by simp)
    have h2 : greedyMWMStep ({e12} : Finset (Sym2 (Fin 4))) e01 = {e12} :=
      greedyMWMStep_of_not_forall_disjoint <| by
        push Not
        exact ⟨e12, Finset.mem_singleton_self e12,
          Set.not_disjoint_iff.mpr ⟨1, by simp [e01], by simp [e12]⟩⟩
    have h3 : greedyMWMStep ({e12} : Finset (Sym2 (Fin 4))) e23 = {e12} :=
      greedyMWMStep_of_not_forall_disjoint <| by
        push Not
        exact ⟨e12, Finset.mem_singleton_self e12,
          Set.not_disjoint_iff.mpr ⟨2, by simp [e23], by simp [e12]⟩⟩
    rw [h1, h2, h3]
  have hgreedy_weight : edgeMatchingWeight W (greedyMWM L) = 1 := by
    rw [hgreedy_eq]; simp [edgeMatchingWeight_def, W]
  exact ⟨G, W, L, Mstar, fun _ _ ↦ zero_lt_one, hL, by simp [L, W], hMstar_mwm, hMstar_weight,
    hgreedy_weight, by linarith⟩

end GreedyMWM

/-! ### Section 3: Proximity Bipartite Graph and Pair-Set Matching Equivalence -/

section ProximityBipartiteGraph

variable {α β : Type*}

/-- The proximity bipartite graph $G^\sigma_{PQ}$ on disjoint vertex sum `α ⊕ β` associated with
complex root-cluster centers `cA : α → ℂ`, `cB : β → ℂ`, and tolerance `σ : ℝ`: a left vertex
`Sum.inl a` and a right vertex `Sum.inr b` are adjacent if and only if `‖cA a - cB b‖ ≤ σ`, with
no edges inside `α` or inside `β`. -/
def proximityBipartiteGraph (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ) : SimpleGraph (α ⊕ β) where
  Adj u v :=
    match u, v with
    | .inl a, .inr b => ‖cA a - cB b‖ ≤ σ
    | .inr b, .inl a => ‖cA a - cB b‖ ≤ σ
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by intro u v; cases u <;> cases v <;> simp⟩
  loopless := ⟨by intro u; cases u <;> simp⟩

@[simp]
theorem proximityBipartiteGraph_adj_inl_inr (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ) (a : α) (b : β) :
    (proximityBipartiteGraph cA cB σ).Adj (.inl a) (.inr b) ↔ ‖cA a - cB b‖ ≤ σ := Iff.rfl

@[simp]
theorem proximityBipartiteGraph_adj_inr_inl (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ) (a : α) (b : β) :
    (proximityBipartiteGraph cA cB σ).Adj (.inr b) (.inl a) ↔ ‖cA a - cB b‖ ≤ σ := Iff.rfl

@[simp]
theorem proximityBipartiteGraph_not_adj_inl_inl (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ) (a₁ a₂ : α) :
    ¬ (proximityBipartiteGraph cA cB σ).Adj (.inl a₁) (.inl a₂) := id

@[simp]
theorem proximityBipartiteGraph_not_adj_inr_inr (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ) (b₁ b₂ : β) :
    ¬ (proximityBipartiteGraph cA cB σ).Adj (.inr b₁) (.inr b₂) := id

/-- Explicit bipartition of `proximityBipartiteGraph cA cB σ` into `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_proximityBipartiteGraph (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ) :
    (proximityBipartiteGraph cA cB σ).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨_, hb⟩ ↦ by cases ha.trans hb.symm
  mem_of_adj u v hadj := by
    cases u <;> cases v
    · cases hadj
    · exact .inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact .inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · cases hadj

/-- Every `proximityBipartiteGraph cA cB σ` is bipartite (`2`-colorable). -/
theorem isBipartite_proximityBipartiteGraph (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ) :
    (proximityBipartiteGraph cA cB σ).IsBipartite :=
  (isBipartiteWith_proximityBipartiteGraph cA cB σ).isBipartite

/-- Every proximity bipartite graph is a subgraph of `completeBipartiteGraph α β`. -/
theorem proximityBipartiteGraph_le_completeBipartiteGraph (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ) :
    proximityBipartiteGraph cA cB σ ≤ completeBipartiteGraph α β := by
  intro u v hadj; cases u <;> cases v <;> simp_all

/-- Minimum-multiplicity edge weight $W_{PQ}(\{r, s\}) = \min\{m_A(r), m_B(s)\}$ on
`Sym2 (α ⊕ β)`, assigning `(min (mA a) (mB b) : ℝ)` to cross-edges and `0` to same-side pairs. -/
def minMultEdgeWeight (mA : α → ℕ) (mB : β → ℕ) : Sym2 (α ⊕ β) → ℝ :=
  Sym2.lift
    ⟨fun u v ↦
      match u, v with
      | .inl a, .inr b => (min (mA a) (mB b) : ℝ)
      | .inr b, .inl a => (min (mA a) (mB b) : ℝ)
      | .inl _, .inl _ => 0
      | .inr _, .inr _ => 0,
     by intro u v; cases u <;> cases v <;> rfl⟩

@[simp]
theorem minMultEdgeWeight_inl_inr (mA : α → ℕ) (mB : β → ℕ) (a : α) (b : β) :
    minMultEdgeWeight mA mB s(.inl a, .inr b) = (min (mA a) (mB b) : ℝ) := by rfl

@[simp]
theorem minMultEdgeWeight_inr_inl (mA : α → ℕ) (mB : β → ℕ) (a : α) (b : β) :
    minMultEdgeWeight mA mB s(.inr b, .inl a) = (min (mA a) (mB b) : ℝ) := by rfl

@[simp]
theorem minMultEdgeWeight_inl_inl (mA : α → ℕ) (mB : β → ℕ) (a₁ a₂ : α) :
    minMultEdgeWeight mA mB s(.inl a₁, .inl a₂) = 0 := by rfl

@[simp]
theorem minMultEdgeWeight_inr_inr (mA : α → ℕ) (mB : β → ℕ) (b₁ b₂ : β) :
    minMultEdgeWeight mA mB s(.inr b₁, .inr b₂) = 0 := by rfl

/-- `minMultEdgeWeight mA mB` is nonnegative on all vertex pairs. -/
theorem minMultEdgeWeight_nonneg (mA : α → ℕ) (mB : β → ℕ) (e : Sym2 (α ⊕ β)) :
    0 ≤ minMultEdgeWeight mA mB e := by
  induction e using Sym2.ind with | h u v => cases u <;> cases v <;> simp

private lemma exists_pair_of_mem_proximityEdgeSet {cA : α → ℂ} {cB : β → ℂ} {σ : ℝ}
    {e : Sym2 (α ⊕ β)} (he : e ∈ (proximityBipartiteGraph cA cB σ).edgeSet) :
    ∃ a b, e = s(.inl a, .inr b) := by
  induction e using Sym2.ind with | h u v =>
  rw [SimpleGraph.mem_edgeSet] at he
  cases u with
  | inl a =>
    cases v with
    | inl _ => cases he
    | inr b => exact ⟨a, b, rfl⟩
  | inr b =>
    cases v with
    | inl a => exact ⟨a, b, Sym2.eq_swap⟩
    | inr _ => cases he

/-- When all cluster multiplicities `mA a` and `mB b` are strictly positive, every edge of
`proximityBipartiteGraph cA cB σ` has strictly positive `minMultEdgeWeight`. -/
theorem minMultEdgeWeight_pos_of_mem_edgeSet {cA : α → ℂ} {cB : β → ℂ} {σ : ℝ}
    {mA : α → ℕ} {mB : β → ℕ} (hmA : ∀ a, 0 < mA a) (hmB : ∀ b, 0 < mB b)
    {e : Sym2 (α ⊕ β)} (he : e ∈ (proximityBipartiteGraph cA cB σ).edgeSet) :
    0 < minMultEdgeWeight mA mB e := by
  obtain ⟨a, b, rfl⟩ := exists_pair_of_mem_proximityEdgeSet he
  simp [hmA a, hmB b]

/-- Embedding of ordered pairs `(a, b) : α × β` into unordered cross-edges `s(Sum.inl a, Sum.inr b)`
in `Sym2 (α ⊕ β)`. -/
def pairToEdgeEmbedding : α × β ↪ Sym2 (α ⊕ β) where
  toFun p := s(.inl p.1, .inr p.2)
  inj' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)
    · cases h₁

@[simp]
theorem pairToEdgeEmbedding_apply (p : α × β) :
    pairToEdgeEmbedding p = s(.inl p.1, .inr p.2) := by rfl

/-- Classical decidability of adjacency in `proximityBipartiteGraph cA cB σ`. -/
noncomputable scoped instance instDecidableRelProximityBipartiteGraphAdj
    (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ) : DecidableRel (proximityBipartiteGraph cA cB σ).Adj :=
  Classical.decRel _

/-- The number of edges in `proximityBipartiteGraph cA cB σ` on finite index types `α` and `β` is
at most `Fintype.card α * Fintype.card β` (at most $n^2$ pairwise root-cluster comparisons when
$|V_P|, |V_Q| \le n$). -/
theorem card_edgeFinset_proximityBipartiteGraph_le [Fintype α] [Fintype β]
    (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ)
    [Fintype (proximityBipartiteGraph cA cB σ).edgeSet] :
    (proximityBipartiteGraph cA cB σ).edgeFinset.card ≤
      Fintype.card α * Fintype.card β := by
  have hsub : (proximityBipartiteGraph cA cB σ).edgeFinset ⊆
      Finset.univ.map pairToEdgeEmbedding := fun e he ↦ by
    obtain ⟨a, b, rfl⟩ := exists_pair_of_mem_proximityEdgeSet (SimpleGraph.mem_edgeFinset.mp he)
    exact Finset.mem_map.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
  calc (proximityBipartiteGraph cA cB σ).edgeFinset.card
      ≤ (Finset.univ.map pairToEdgeEmbedding).card := Finset.card_le_card hsub
    _ = (Finset.univ : Finset (α × β)).card := Finset.card_map pairToEdgeEmbedding
    _ = Fintype.card α * Fintype.card β := by simp [Fintype.card_prod]

/-- A finite set of root-cluster index pairs `P : Finset (α × β)` is a valid bipartite pair
matching at tolerance `σ` if every `(a, b) ∈ P` satisfies `‖cA a - cB b‖ ≤ σ` and both coordinate
projections `Prod.fst` and `Prod.snd` are injective on `P`. -/
def IsValidBipartitePairMatching (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ)
    (P : Finset (α × β)) : Prop :=
  (∀ p ∈ P, ‖cA p.1 - cB p.2‖ ≤ σ) ∧
    (↑P : Set (α × β)).InjOn Prod.fst ∧
    (↑P : Set (α × β)).InjOn Prod.snd

/-- Unfolding lemma for `IsValidBipartitePairMatching`. -/
theorem isValidBipartitePairMatching_def (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ)
    (P : Finset (α × β)) :
    IsValidBipartitePairMatching cA cB σ P =
      ((∀ p ∈ P, ‖cA p.1 - cB p.2‖ ≤ σ) ∧
        (↑P : Set (α × β)).InjOn Prod.fst ∧
        (↑P : Set (α × β)).InjOn Prod.snd) := by rfl

@[simp]
theorem isValidBipartitePairMatching_empty (cA : α → ℂ) (cB : β → ℂ) (σ : ℝ) :
    IsValidBipartitePairMatching cA cB σ ∅ := by simp [IsValidBipartitePairMatching]

/-- Maps a finite set of pairs `P : Finset (α × β)` to its corresponding finset of cross-edges
`{s(Sum.inl a, Sum.inr b) | (a, b) ∈ P}` in `Sym2 (α ⊕ β)`. -/
noncomputable def edgesOfPairs (P : Finset (α × β)) : Finset (Sym2 (α ⊕ β)) :=
  P.map pairToEdgeEmbedding

@[simp]
theorem mem_edgesOfPairs {P : Finset (α × β)} {e : Sym2 (α ⊕ β)} :
    e ∈ edgesOfPairs P ↔ ∃ p ∈ P, s(.inl p.1, .inr p.2) = e := by simp [edgesOfPairs]

@[simp]
theorem edgesOfPairs_empty : edgesOfPairs (∅ : Finset (α × β)) = ∅ := by simp [edgesOfPairs]

/-- `edgesOfPairs` preserves cardinality. -/
@[simp]
theorem card_edgesOfPairs (P : Finset (α × β)) : (edgesOfPairs P).card = P.card :=
  Finset.card_map pairToEdgeEmbedding

/-- Total `minMultEdgeWeight` of `edgesOfPairs P` equals $\sum_{(a, b) \in P} \min(m_A(a), m_B(b))$.
-/
theorem edgeMatchingWeight_edgesOfPairs (mA : α → ℕ) (mB : β → ℕ) (P : Finset (α × β)) :
    edgeMatchingWeight (minMultEdgeWeight mA mB) (edgesOfPairs P) =
      ∑ p ∈ P, (min (mA p.1) (mB p.2) : ℝ) := by simp [edgeMatchingWeight_def, edgesOfPairs]

/-- Every valid bipartite pair matching `P` maps under `edgesOfPairs` to a finset matching of
`proximityBipartiteGraph cA cB σ`. -/
theorem isMatchingFinset_edgesOfPairs {cA : α → ℂ} {cB : β → ℂ} {σ : ℝ} {P : Finset (α × β)}
    (hP : IsValidBipartitePairMatching cA cB σ P) :
    (proximityBipartiteGraph cA cB σ).IsMatchingFinset (edgesOfPairs P) := by
  rw [(proximityBipartiteGraph cA cB σ).isMatchingFinset_def,
    (proximityBipartiteGraph cA cB σ).isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · obtain ⟨⟨a, b⟩, hpP, rfl⟩ := mem_edgesOfPairs.mp he
    exact hP.1 (a, b) hpP
  · obtain ⟨p₁, hp₁, rfl⟩ := mem_edgesOfPairs.mp he₁
    obtain ⟨p₂, hp₂, rfl⟩ := mem_edgesOfPairs.mp he₂
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (by rw [h])
    change Disjoint (s(Sum.inl p₁.1, Sum.inr p₁.2) : Set (α ⊕ β))
      (s(Sum.inl p₂.1, Sum.inr p₂.2) : Set (α ⊕ β))
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h
    · exact hpne (hP.2.1 hp₁ hp₂ (Sum.inl.inj h))
    · cases h
    · cases h
    · exact hpne (hP.2.2 hp₁ hp₂ (Sum.inr.inj h))

private lemma existsUnique_pair_of_mem_proximityEdgeSet {cA : α → ℂ} {cB : β → ℂ} {σ : ℝ}
    {e : Sym2 (α ⊕ β)} (he : e ∈ (proximityBipartiteGraph cA cB σ).edgeSet) :
    ∃! p : α × β, pairToEdgeEmbedding p = e := by
  obtain ⟨a, b, rfl⟩ := exists_pair_of_mem_proximityEdgeSet he
  exact ⟨(a, b), rfl, fun _ hp ↦ pairToEdgeEmbedding.injective hp⟩

/-- Extracts the finite set of matched index pairs `Finset (α × β)` from any finset matching `M` of
`proximityBipartiteGraph cA cB σ`. -/
noncomputable def pairsOfEdges {cA : α → ℂ} {cB : β → ℂ} {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : (proximityBipartiteGraph cA cB σ).IsMatchingFinset M) : Finset (α × β) :=
  M.attach.map
    { toFun := fun e ↦
        (existsUnique_pair_of_mem_proximityEdgeSet
          (isMatchingFinset_subset_edgeSet hM e.2)).choose
      inj' := fun e₁ e₂ h ↦ Subtype.ext <| by
        have hsub := isMatchingFinset_subset_edgeSet hM
        have h₁ := (existsUnique_pair_of_mem_proximityEdgeSet (hsub e₁.2)).choose_spec.1
        have h₂ := (existsUnique_pair_of_mem_proximityEdgeSet (hsub e₂.2)).choose_spec.1
        exact h₁.symm.trans ((congrArg pairToEdgeEmbedding h).trans h₂) }

@[simp]
theorem mem_pairsOfEdges {cA : α → ℂ} {cB : β → ℂ} {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : (proximityBipartiteGraph cA cB σ).IsMatchingFinset M) (p : α × β) :
    p ∈ pairsOfEdges hM ↔ s(.inl p.1, .inr p.2) ∈ M := by
  have hsub := isMatchingFinset_subset_edgeSet hM
  rw [pairsOfEdges, Finset.mem_map]
  refine ⟨?_, fun hm ↦ ⟨⟨s(.inl p.1, .inr p.2), hm⟩, Finset.mem_attach _ _, ?_⟩⟩
  · rintro ⟨⟨e, heM⟩, _, hp⟩
    change (existsUnique_pair_of_mem_proximityEdgeSet (hsub heM)).choose = p at hp
    subst hp
    have heq : pairToEdgeEmbedding (existsUnique_pair_of_mem_proximityEdgeSet (hsub heM)).choose =
        e := (existsUnique_pair_of_mem_proximityEdgeSet (hsub heM)).choose_spec.1
    rw [pairToEdgeEmbedding_apply] at heq
    rwa [heq]
  · change (existsUnique_pair_of_mem_proximityEdgeSet (hsub hm)).choose = p
    exact ((existsUnique_pair_of_mem_proximityEdgeSet (hsub hm)).choose_spec.2 p rfl).symm

/-- `pairsOfEdges hM` is a valid bipartite pair matching at tolerance `σ`. -/
theorem isValidBipartitePairMatching_pairsOfEdges {cA : α → ℂ} {cB : β → ℂ} {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : (proximityBipartiteGraph cA cB σ).IsMatchingFinset M) :
    IsValidBipartitePairMatching cA cB σ (pairsOfEdges hM) := by
  have hsub := isMatchingFinset_subset_edgeSet hM
  refine ⟨fun p hp ↦ hsub ((mem_pairsOfEdges hM p).mp hp),
    fun p₁ hp₁ p₂ hp₂ hf ↦ ?_, fun p₁ hp₁ p₂ hp₂ hs ↦ ?_⟩
  · rw [Finset.mem_coe, mem_pairsOfEdges] at hp₁ hp₂
    have hv₁ : (Sum.inl p₁.1 : α ⊕ β) ∈ s(Sum.inl p₁.1, Sum.inr p₁.2) :=
      Sym2.mem_mk_left (Sum.inl p₁.1) (Sum.inr p₁.2)
    have hv₂ : (Sum.inl p₁.1 : α ⊕ β) ∈ s(Sum.inl p₂.1, Sum.inr p₂.2) := by
      rw [show p₁.1 = p₂.1 from hf]; exact Sym2.mem_mk_left (Sum.inl p₂.1) (Sum.inr p₂.2)
    exact pairToEdgeEmbedding.injective (hM.eq_of_mem hp₁ hp₂ hv₁ hv₂)
  · rw [Finset.mem_coe, mem_pairsOfEdges] at hp₁ hp₂
    have hv₁ : (Sum.inr p₁.2 : α ⊕ β) ∈ s(Sum.inl p₁.1, Sum.inr p₁.2) :=
      Sym2.mem_mk_right (Sum.inl p₁.1) (Sum.inr p₁.2)
    have hv₂ : (Sum.inr p₁.2 : α ⊕ β) ∈ s(Sum.inl p₂.1, Sum.inr p₂.2) := by
      rw [show p₁.2 = p₂.2 from hs]; exact Sym2.mem_mk_right (Sum.inl p₂.1) (Sum.inr p₂.2)
    exact pairToEdgeEmbedding.injective (hM.eq_of_mem hp₁ hp₂ hv₁ hv₂)

/-- Right-inverse law: `edgesOfPairs (pairsOfEdges hM) = M`. -/
@[simp]
theorem edgesOfPairs_pairsOfEdges {cA : α → ℂ} {cB : β → ℂ} {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : (proximityBipartiteGraph cA cB σ).IsMatchingFinset M) :
    edgesOfPairs (pairsOfEdges hM) = M := by
  have hsub := isMatchingFinset_subset_edgeSet hM
  ext e
  rw [mem_edgesOfPairs]
  refine ⟨fun ⟨p, hp, he⟩ ↦ he ▸ (mem_pairsOfEdges hM p).mp hp, fun heM ↦ ?_⟩
  obtain ⟨p, hp, _⟩ := existsUnique_pair_of_mem_proximityEdgeSet (hsub heM)
  rw [pairToEdgeEmbedding_apply] at hp
  exact ⟨p, (mem_pairsOfEdges hM p).mpr (hp.symm ▸ heM), hp⟩

/-- Left-inverse law: `pairsOfEdges` applied to `edgesOfPairs P` recovers `P`. -/
@[simp]
theorem pairsOfEdges_edgesOfPairs {cA : α → ℂ} {cB : β → ℂ} {σ : ℝ} {P : Finset (α × β)}
    (hM : (proximityBipartiteGraph cA cB σ).IsMatchingFinset (edgesOfPairs P)) :
    pairsOfEdges hM = P := by
  ext p
  rw [mem_pairsOfEdges, mem_edgesOfPairs]
  exact ⟨fun ⟨q, hq, hqe⟩ ↦ pairToEdgeEmbedding.injective hqe ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

end ProximityBipartiteGraph

end Papers.arxiv_2103_13949
