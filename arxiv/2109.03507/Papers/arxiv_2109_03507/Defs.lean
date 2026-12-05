module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Xiao-Dong Zhang, "Lower
   bounds for the $\mathcal{A}_{\alpha}$-spectral radius of uniform hypergraphs",
   arXiv:2109.03507, https://arxiv.org/abs/2109.03507. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Kneser
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Cast

/-!
# Hypergraph Invariants, the $\mathcal{A}_{\alpha}$-Tensor, and Direct Products

Foundational definitions and structural lemmas under standard Lean axioms for Peng-Li Zhang and
Xiao-Dong Zhang, *Lower bounds for the $\mathcal{A}_{\alpha}$-spectral radius of uniform
hypergraphs* (`arXiv:2109.03507v1`), built canonically on `TauCeti.UniformHypergraph k V`,
`Hypergraph V`, and `Hypermatrix k V ℝ`.

## Main declarations

- **Degree, extremal degree, and complete hypergraph bridges**: `edgeFinset_toHypergraph`,
  `sum_degree_toHypergraph`, `degree_pos_of_isConnected_of_edges_nonempty`, `minDegree_le_degree`,
  `degree_le_maxDegree`, `exists_mem_maxDegree`, `exists_mem_minDegree`,
  `isRegularOfDegree_complete`, `isRegularOfDegree_complete_fin`, `isConnected_complete_fin`,
  `card_edges_complete_fin`.
- **Complement, independence, colorings, cliques, and vertex cuts**: `complement`,
  `IsStrongIndepSet`, `strongIndepNum`, `IsMaxStrongIndepSet`, `IsWeakIndepSet`, `weakIndepNum`,
  `IsMaxWeakIndepSet`, `IsStrongColoring`, `chromaticNum_pos`,
  `card_le_chromaticNum_mul_weakIndepNum`, `IsCliqueSet`, `cliqueNum`, `IsMaxCliqueSet`,
  `isCliqueSet_complement_iff_isWeakIndepSet`, `cliqueNum_complement`, `deleteVerts`,
  `IsVertexCut`, `vertexConnectivity`, `IsMinVertexCut`.
- **$\mathcal{A}_{\alpha}$-tensor and spectral radius**: `alphaTensor`, `alphaSpectralRadius`,
  `contract_alphaTensor_apply`, `eval_alphaTensor`, `eval_alphaTensor_eq_sum_edges`,
  `isWeaklyIrreducible_alphaTensor`, `eval_le_alphaSpectralRadius`,
  `eval_eq_alphaSpectralRadius_iff_eq_principalEigenvector`.
- **Direct product of uniform hypergraphs and Kronecker tensor identities**: `directProd`,
  `card_directProd_edges`, `degree_directProd`, `primalGraph_directProd_adj_iff`,
  `degTensor_directProd`, `adjTensor_directProd`, `lapTensor_directProd`,
  `lapTensor_directProd_decomp`, `alphaTensor_directProd`, `isStrongIndepSet_prod_singleton`.

## Source correspondence

- Section 1 (`main.tex`, lines 98–174, 878–901):
  - Degrees, $\Delta(G)$, $\delta(G)$, handshaking, and $K_n^k$ regularity:
    `sum_degree_toHypergraph`, `exists_mem_maxDegree`, `exists_mem_minDegree`,
    `isRegularOfDegree_complete`, `isRegularOfDegree_complete_fin`, `isConnected_complete_fin`.
  - Complement $\overline{G}$, Definition 1.1, $\alpha_s(G)$,
    weak independence $\alpha(G)$, strong colorings, Berge's inequality $\chi(G)\alpha(G) \ge n$,
    cliques $\omega(G)$, duality $\omega(\overline{G}) = \alpha(G)$, and vertex connectivity
    $\nu(G)$.
- Section 1 & Section 2 (`main.tex`, lines 235–250, 282–315):
  - $\mathcal{A}_{\alpha}(G) = \alpha \mathcal{D}(G) + (1 - \alpha)\mathcal{A}(G)$ and
    $\rho_{\alpha}(G)$ (`alphaTensor`, `alphaSpectralRadius`), weak irreducibility, and Qi's
    Rayleigh–Perron characterization.
- Section 2 & Section 3 (`main.tex`, Definition 2.6 `\label{The direct product of  hypergraphs}`,
  lines 354–357, 527–567, 609–614, 770–776):
  - Direct product $G \times H$ (`directProd`), edge count $k!|E(G)||E(H)|$, vertex degrees,
    Kronecker decompositions for $\mathcal{D}$, $\mathcal{A}$, $\mathcal{L}$, and
    $\mathcal{A}_{\alpha}$, and strong independent fiber slices in $G \times K_k^k$.

## Formalization Notes

None in the definitions and structural identities formalized in this module.
-/

@[expose] public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2109_03507

/-! ### 1. Degree, Extremal Degree, and Connectedness Bridges -/

section DegreeAndCompleteBridges

variable {k : ℕ} {V : Type*}

/-- On a finite vertex type `V`, `G.toHypergraph.edgeFinset` coincides with `G.edges`. -/
@[scoped simp, scoped grind =]
theorem edgeFinset_toHypergraph [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    G.toHypergraph.edgeFinset = G.edges := by ext e; simp [Hypergraph.mem_edgeFinset]

/-- Handshaking identity on `G.toHypergraph`: `∑ v : V, G.toHypergraph.degree v = k * #G.edges`. -/
theorem sum_degree_toHypergraph [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    ∑ v : V, G.toHypergraph.degree v = k * G.edges.card := by
  rw [G.isUniform_toHypergraph.sum_degree_eq_mul_size_univ, G.toHypergraph_size]

/-- Every vertex of a connected `k`-uniform hypergraph (`2 ≤ k`) with at least one edge has
strictly positive degree. -/
theorem degree_pos_of_isConnected_of_edges_nonempty [Finite V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hConn : G.toHypergraph.IsConnected)
    (hne : G.edges.Nonempty) (v : V) : 0 < G.toHypergraph.degree v := by
  obtain ⟨e, he⟩ := hne
  have hcard : e.card = k := G.edge_card e he
  obtain ⟨u, _, hue, -, -⟩ := Finset.one_lt_card_iff.mp (show 1 < e.card by omega)
  have heE : (e : Set V) ∈ E(G.toHypergraph) := G.coe_mem_toHypergraph_edgeSet.mpr he
  by_cases hvu : v = u
  · subst hvu; exact G.toHypergraph.degree_pos_of_mem_edge (Set.toFinite _) heE hue
  · obtain ⟨p⟩ := (G.toHypergraph.isConnected_iff_exists_walk.mp hConn).2
      (u := v) (v := u) (by simp) (by simp)
    cases p with
    | nil _ => exact (hvu rfl).elim
    | cons f hf hv _ _ _ => exact G.toHypergraph.degree_pos_of_mem_edge (Set.toFinite _) hf hv

/-- Lower bound `G.toHypergraph.minDegree ≤ G.toHypergraph.degree v` for every vertex `v : V`. -/
theorem minDegree_le_degree (G : TauCeti.UniformHypergraph k V) (v : V) :
    G.toHypergraph.minDegree ≤ G.toHypergraph.degree v :=
  G.toHypergraph.minDegree_le_degree (by simp)

/-- Upper bound `G.toHypergraph.degree v ≤ G.toHypergraph.maxDegree` on a finite vertex type `V`. -/
theorem degree_le_maxDegree [Finite V] (G : TauCeti.UniformHypergraph k V) (v : V) :
    G.toHypergraph.degree v ≤ G.toHypergraph.maxDegree :=
  G.toHypergraph.degree_le_maxDegree (Set.toFinite _) (by simp)

/-- On a nonempty finite vertex type `V`, some vertex attains `G.toHypergraph.maxDegree`. -/
theorem exists_mem_maxDegree [Finite V] [Nonempty V] (G : TauCeti.UniformHypergraph k V) :
    ∃ i₀ : V, G.toHypergraph.degree i₀ = G.toHypergraph.maxDegree := by
  have hne : (G.toHypergraph.degree '' V(G.toHypergraph)).Nonempty :=
    G.toHypergraph_vertexSet.symm ▸ Set.univ_nonempty.image G.toHypergraph.degree
  have hmem : G.toHypergraph.maxDegree ∈ G.toHypergraph.degree '' V(G.toHypergraph) := by
    rw [Hypergraph.maxDegree_def]
    exact IsCompact.sSup_mem
      ((Set.toFinite V(G.toHypergraph)).image G.toHypergraph.degree).isCompact hne
  rcases hmem with ⟨i₀, _, hi₀⟩
  exact ⟨i₀, hi₀⟩

/-- On a nonempty vertex type `V`, some vertex attains `G.toHypergraph.minDegree`. -/
theorem exists_mem_minDegree [Nonempty V] (G : TauCeti.UniformHypergraph k V) :
    ∃ j₀ : V, G.toHypergraph.degree j₀ = G.toHypergraph.minDegree := by
  have hne : (G.toHypergraph.degree '' V(G.toHypergraph)).Nonempty :=
    G.toHypergraph_vertexSet.symm ▸ Set.univ_nonempty.image G.toHypergraph.degree
  have hmem : G.toHypergraph.minDegree ∈ G.toHypergraph.degree '' V(G.toHypergraph) := by
    rw [Hypergraph.minDegree_def]
    exact Nat.sInf_mem hne
  rcases hmem with ⟨j₀, _, hj₀⟩
  exact ⟨j₀, hj₀⟩

/-- For `1 ≤ k`, every vertex in `complete k V` has degree `(|V| - 1).choose (k - 1)`. -/
theorem degree_complete [Fintype V] (hk : 1 ≤ k) (v : V) :
    (TauCeti.UniformHypergraph.complete k V).toHypergraph.degree v =
      (Fintype.card V - 1).choose (k - 1) := by
  classical
  rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]
  have hbij : #((TauCeti.UniformHypergraph.complete k V).edges.filter (v ∈ ·)) =
      #((Finset.univ.erase v).powersetCard (k - 1)) :=
    Finset.card_bij (fun e _ ↦ e.erase v)
      (fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨hec, hve⟩
        rw [TauCeti.UniformHypergraph.mem_edges_complete] at hec
        exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v (Finset.subset_univ e),
          by rw [Finset.card_erase_of_mem hve, hec]⟩)
      (fun e₁ he₁ e₂ he₂ hEq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp he₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp he₂).2, hEq])
      (fun t ht ↦ by
        rcases Finset.mem_powersetCard.mp ht with ⟨htsub, htcard⟩
        have hvt : v ∉ t := fun h ↦ Finset.notMem_erase v Finset.univ (htsub h)
        refine ⟨insert v t, Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self v t⟩,
          Finset.erase_insert hvt⟩
        rw [TauCeti.UniformHypergraph.mem_edges_complete, Finset.card_insert_of_notMem hvt, htcard]
        omega)
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

/-- For `1 ≤ k`, `complete k V` is regular of degree `(|V| - 1).choose (k - 1)`. -/
theorem isRegularOfDegree_complete [Fintype V] (hk : 1 ≤ k) :
    (TauCeti.UniformHypergraph.complete k V).toHypergraph.IsRegularOfDegree
      ((Fintype.card V - 1).choose (k - 1)) := fun v _ ↦ degree_complete hk v

/-- The single-edge complete `k`-uniform hypergraph `K_k^k` on `Fin k` has `1` edge. -/
@[scoped simp] theorem card_edges_complete_fin (k : ℕ) :
    #(TauCeti.UniformHypergraph.complete k (Fin k)).edges = 1 := by
  rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin, Nat.choose_self]

/-- For `1 ≤ k`, `K_k^k` on `Fin k` is `1`-regular. -/
theorem isRegularOfDegree_complete_fin (hk : 1 ≤ k) :
    (TauCeti.UniformHypergraph.complete k (Fin k)).toHypergraph.IsRegularOfDegree 1 := by
  simpa [Fintype.card_fin] using isRegularOfDegree_complete (V := Fin k) hk

/-- For `1 ≤ k`, `K_k^k` on `Fin k` is connected. -/
theorem isConnected_complete_fin (hk : 1 ≤ k) :
    (TauCeti.UniformHypergraph.complete k (Fin k)).toHypergraph.IsConnected := by
  rw [Hypergraph.isConnected_def]
  refine ⟨⟨⟨0, hk⟩, by simp⟩, fun u _ v _ ↦ ?_⟩
  have he : ((Finset.univ : Finset (Fin k)) : Set (Fin k)) ∈
      E((TauCeti.UniformHypergraph.complete k (Fin k)).toHypergraph) := by
    rw [TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
      TauCeti.UniformHypergraph.mem_edges_complete, Finset.card_univ, Fintype.card_fin]
  exact Hypergraph.VertReachable.of_mem_edgeSet he (by simp) (by simp)

end DegreeAndCompleteBridges

/-! ### 2. Complement, Independence, Colorings, Cliques, and Vertex Cuts -/

section CombinatorialInvariants

variable {k : ℕ} {V : Type*}

/-- The complement `k`-uniform hypergraph `G̅` on a finite vertex type `V`, whose edges are all
`k`-element subsets of `V` not belonging to `G.edges`. -/
noncomputable def complement [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    TauCeti.UniformHypergraph k V where
  edges := by classical exact (Finset.univ.powersetCard k).filter (· ∉ G.edges)
  edge_card e he := by classical exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

lemma complement_def [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    complement G =
      ⟨by classical exact (Finset.univ.powersetCard k).filter (· ∉ G.edges),
       fun e he ↦ by
         classical exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩ := rfl

@[simp, grind =]
theorem mem_complement_edges_iff [Fintype V] {G : TauCeti.UniformHypergraph k V} {e : Finset V} :
    e ∈ (complement G).edges ↔ e.card = k ∧ e ∉ G.edges := by
  classical simp [complement_def, Finset.mem_powersetCard]

/-- Taking the complement of a `k`-uniform hypergraph twice recovers `G`. -/
@[simp]
theorem complement_complement [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    complement (complement G) = G := by
  ext e; simp only [mem_complement_edges_iff]
  exact ⟨fun ⟨hc, hnot⟩ ↦ by by_contra h; exact hnot ⟨hc, h⟩,
    fun he ↦ ⟨G.edge_card e he, fun ⟨_, hnot⟩ ↦ hnot he⟩⟩

/-- A finite vertex subset `S` is a *strong independent set* of `G` if every hyperedge of `G`
intersects `S` in at most one vertex. -/
def IsStrongIndepSet (G : TauCeti.UniformHypergraph k V) (S : Finset V) : Prop :=
  ∀ e ∈ G.edges, ((e : Set V) ∩ (S : Set V)).ncard ≤ 1

lemma isStrongIndepSet_def (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    IsStrongIndepSet G S = ∀ e ∈ G.edges, ((e : Set V) ∩ (S : Set V)).ncard ≤ 1 := rfl

@[simp, grind =]
theorem isStrongIndepSet_iff {G : TauCeti.UniformHypergraph k V} {S : Finset V} :
    IsStrongIndepSet G S ↔ ∀ e ∈ G.edges, ((e : Set V) ∩ (S : Set V)).ncard ≤ 1 := Iff.rfl

theorem isStrongIndepSet_empty (G : TauCeti.UniformHypergraph k V) :
    IsStrongIndepSet G ∅ := fun _ _ ↦ by simp

/-- Any subset of a strong independent set is a strong independent set. -/
theorem IsStrongIndepSet.subset {G : TauCeti.UniformHypergraph k V} {S T : Finset V}
    (hT : IsStrongIndepSet G T) (hST : S ⊆ T) : IsStrongIndepSet G S := fun e he ↦
  (Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hST))
    (e.finite_toSet.inter_of_left _)).trans (hT e he)

theorem isStrongIndepSet_singleton (G : TauCeti.UniformHypergraph k V) (v : V) :
    IsStrongIndepSet G {v} := fun e _ ↦
  (Set.ncard_le_ncard (by simp) (Set.finite_singleton v)).trans_eq (Set.ncard_singleton v)

/-- `S` is a strong independent set of `G` iff no two distinct vertices in `S` are adjacent in
`G.toHypergraph`. -/
theorem isStrongIndepSet_iff_pairwise_not_adj {G : TauCeti.UniformHypergraph k V} {S : Finset V} :
    IsStrongIndepSet G S ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.toHypergraph.Adj u v := by
  constructor
  · intro hS u hu v hv huv ⟨e', he', hue', hve'⟩
    rcases G.toHypergraph_edgeSet ▸ he' with ⟨e, he, rfl⟩
    have hgt : 1 < ((e : Set V) ∩ (S : Set V)).ncard :=
      (Set.one_lt_ncard_iff (e.finite_toSet.inter_of_left _)).mpr
        ⟨u, v, ⟨hue', hu⟩, ⟨hve', hv⟩, huv⟩
    exact absurd (hS e he) (not_le_of_gt hgt)
  · intro hadj e he; by_contra hnot
    have hgt : 1 < ((e : Set V) ∩ (S : Set V)).ncard := by omega
    obtain ⟨u, v, ⟨hue, huS⟩, ⟨hve, hvS⟩, huv⟩ :=
      (Set.one_lt_ncard_iff (e.finite_toSet.inter_of_left _)).mp hgt
    exact hadj u huS v hvS huv ⟨(e : Set V), G.coe_mem_toHypergraph_edgeSet.mpr he, hue, hve⟩

/-- For `i ≠ j`, `{i, j}` is a strong independent set iff `¬ G.toHypergraph.Adj i j`. -/
theorem isStrongIndepSet_pair_iff_not_adj [DecidableEq V] {G : TauCeti.UniformHypergraph k V}
    {i j : V} (hij : i ≠ j) :
    IsStrongIndepSet G {i, j} ↔ ¬ G.toHypergraph.Adj i j := by
  rw [isStrongIndepSet_iff_pairwise_not_adj]
  refine ⟨fun h ↦ h i (by simp) j (by simp) hij, fun h u hu v hv huv ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · exact h
  · exact fun hadj ↦ h hadj.symm
  · exact (huv rfl).elim

/-- Edge-partition summation over a strong independent set `S`: every edge of `G` either meets `S`
in a unique vertex `i ∈ S` or is disjoint from `S`. -/
theorem sum_edges_eq_add_filter_disjoint_of_isStrongIndepSet [Fintype V]
    {G : TauCeti.UniformHypergraph k V} {S : Finset V} (hS : IsStrongIndepSet G S)
    {M : Type*} [AddCommMonoid M] (f : Finset V → M) :
    ∑ e ∈ G.edges, f e =
      (∑ i ∈ S, ∑ e ∈ G.toHypergraph.incEdgeFinset i, f e) +
        ∑ e ∈ (by classical exact G.edges.filter (fun e ↦ Disjoint e S)), f e := by
  classical
  have hdisj : (S : Set V).PairwiseDisjoint (fun i ↦ G.toHypergraph.incEdgeFinset i) :=
    fun i hi j hj hij ↦ Finset.disjoint_left.mpr fun e hei hej ↦ by
      rcases Hypergraph.mem_incEdgeFinset.mp hei with ⟨heE, hie⟩
      rcases Hypergraph.mem_incEdgeFinset.mp hej with ⟨_, hje⟩
      exact isStrongIndepSet_iff_pairwise_not_adj.mp hS i hi j hj hij ⟨(e : Set V), heE, hie, hje⟩
  have hbiU : S.biUnion (fun i ↦ G.toHypergraph.incEdgeFinset i) =
      G.edges.filter (fun e ↦ ¬ Disjoint e S) := by
    ext e
    simp only [Finset.mem_biUnion, Hypergraph.mem_incEdgeFinset,
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet, Finset.mem_filter,
      Finset.not_disjoint_iff]
    exact ⟨fun ⟨i, hiS, heG, hie⟩ ↦ ⟨heG, i, hie, hiS⟩,
      fun ⟨heG, i, hie, hiS⟩ ↦ ⟨i, hiS, heG, hie⟩⟩
  rw [← Finset.sum_biUnion hdisj, hbiU, add_comm, Finset.sum_filter_add_sum_filter_not]

/-- Counting edges disjoint from a strong independent set `S`:
`#{e ∈ G.edges | Disjoint e S} + ∑_{i ∈ S} d_G(i) = #G.edges`. -/
theorem card_filter_disjoint_add_sum_degree_of_isStrongIndepSet [Finite V]
    {G : TauCeti.UniformHypergraph k V} {S : Finset V} (hS : IsStrongIndepSet G S) :
    ((by classical exact G.edges.filter (fun e ↦ Disjoint e S) : Finset (Finset V))).card +
      (∑ i ∈ S, G.toHypergraph.degree i) = G.edges.card := by
  cases nonempty_fintype V
  have hsum := sum_edges_eq_add_filter_disjoint_of_isStrongIndepSet hS (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Hypergraph.card_incEdgeFinset] at hsum
  exact add_comm _ _ |>.trans hsum.symm

/-- The *strong independence number* `α_s(G)` of `G`. -/
noncomputable def strongIndepNum (G : TauCeti.UniformHypergraph k V) : ℕ :=
  sSup (Finset.card '' {S : Finset V | IsStrongIndepSet G S})

lemma strongIndepNum_def (G : TauCeti.UniformHypergraph k V) :
    strongIndepNum G = sSup (Finset.card '' {S : Finset V | IsStrongIndepSet G S}) := rfl

private lemma bddAbove_card_finset [Finite V] (P : Set (Finset V)) :
    BddAbove (Finset.card '' P) := by
  cases nonempty_fintype V; exact ⟨Fintype.card V, by rintro _ ⟨S, _, rfl⟩; exact S.card_le_univ⟩

theorem IsStrongIndepSet.card_le_strongIndepNum [Finite V] {G : TauCeti.UniformHypergraph k V}
    {S : Finset V} (hS : IsStrongIndepSet G S) : S.card ≤ strongIndepNum G :=
  le_csSup (bddAbove_card_finset _) ⟨S, hS, rfl⟩

/-- `S` is a *maximum strong independent set* of `G` if `IsStrongIndepSet G S` and
`S.card = strongIndepNum G`. -/
def IsMaxStrongIndepSet (G : TauCeti.UniformHypergraph k V) (S : Finset V) : Prop :=
  IsStrongIndepSet G S ∧ S.card = strongIndepNum G

lemma isMaxStrongIndepSet_def (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    IsMaxStrongIndepSet G S = (IsStrongIndepSet G S ∧ S.card = strongIndepNum G) := rfl

@[simp, grind =]
theorem isMaxStrongIndepSet_iff {G : TauCeti.UniformHypergraph k V} {S : Finset V} :
    IsMaxStrongIndepSet G S ↔ IsStrongIndepSet G S ∧ S.card = strongIndepNum G := Iff.rfl

/-- Every `k`-uniform hypergraph on a finite vertex type admits a maximum strong independent set. -/
theorem exists_isMaxStrongIndepSet [Finite V] (G : TauCeti.UniformHypergraph k V) :
    ∃ S : Finset V, IsMaxStrongIndepSet G S := by
  have hmem : strongIndepNum G ∈ Finset.card '' {S : Finset V | IsStrongIndepSet G S} := by
    rw [strongIndepNum_def]
    exact IsCompact.sSup_mem
      ((Set.toFinite {S : Finset V | IsStrongIndepSet G S}).image Finset.card).isCompact
      ⟨0, ∅, isStrongIndepSet_empty G, rfl⟩
  rcases hmem with ⟨S, hS, hcard⟩
  exact ⟨S, hS, hcard⟩

/-- If `1 ≤ k` and `G.edges` is nonempty, every maximum strong independent set `S` on a finite
vertex type contains at least one vertex of positive degree in `G.toHypergraph`. -/
theorem exists_pos_degree_of_isMaxStrongIndepSet [Finite V] (hk : 1 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hne : G.edges.Nonempty) {S : Finset V}
    (hS : IsMaxStrongIndepSet G S) : ∃ i ∈ S, 0 < G.toHypergraph.degree i := by
  classical
  by_contra hno; push Not at hno
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨v₀, hv₀e₀⟩ := Finset.card_pos.mp (by rw [G.edge_card e₀ he₀]; omega)
  have hv₀_pos := G.toHypergraph.degree_pos_of_mem_edge (Set.toFinite _)
    (G.coe_mem_toHypergraph_edgeSet.mpr he₀) hv₀e₀
  have hv₀S : v₀ ∉ S := fun hv₀S ↦ by have := hno v₀ hv₀S; omega
  have hS_ind : IsStrongIndepSet G (insert v₀ S) := fun e he ↦ by
    have hsub : (e : Set V) ∩ ((insert v₀ S : Finset V) : Set V) ⊆ ({v₀} : Set V) := by
      rintro x ⟨hxe, hxins⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hxins
      rcases hxins with rfl | hxS
      · exact Set.mem_singleton x
      · have := G.toHypergraph.degree_pos_of_mem_edge (Set.toFinite _)
          (G.coe_mem_toHypergraph_edgeSet.mpr he) hxe
        have := hno x hxS; omega
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton v₀)).trans_eq (Set.ncard_singleton v₀)
  have hle := hS_ind.card_le_strongIndepNum
  rw [Finset.card_insert_of_notMem hv₀S, ← hS.2] at hle; omega

/-- A finite vertex subset `S` is a *weak independent set* of `G` if `S` contains no edge of `G`. -/
def IsWeakIndepSet (G : TauCeti.UniformHypergraph k V) (S : Finset V) : Prop :=
  ∀ e ∈ G.edges, ¬ e ⊆ S

lemma isWeakIndepSet_def (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    IsWeakIndepSet G S = ∀ e ∈ G.edges, ¬ e ⊆ S := rfl

@[simp, grind =]
theorem isWeakIndepSet_iff {G : TauCeti.UniformHypergraph k V} {S : Finset V} :
    IsWeakIndepSet G S ↔ ∀ e ∈ G.edges, ¬ e ⊆ S := Iff.rfl

/-- For `1 ≤ k`, `S` is a weak independent set iff every `e ∈ G.edges` intersects `S` in at most
`k - 1` vertices. -/
theorem isWeakIndepSet_iff_ncard_inter_le (hk : 1 ≤ k) {G : TauCeti.UniformHypergraph k V}
    {S : Finset V} :
    IsWeakIndepSet G S ↔ ∀ e ∈ G.edges, ((e : Set V) ∩ (S : Set V)).ncard ≤ k - 1 := by
  refine forall₂_congr fun e he ↦ ?_
  have hecard : (e : Set V).ncard = k := by rw [Set.ncard_coe_finset, G.edge_card e he]
  refine ⟨fun hnot ↦ ?_, fun hle hsub ↦ ?_⟩
  · have hlt := Set.ncard_lt_ncard
      ⟨Set.inter_subset_left, fun hsup ↦ hnot fun x hxe ↦ (hsup hxe).2⟩ e.finite_toSet
    omega
  · rw [Set.inter_eq_self_of_subset_left (Finset.coe_subset.mpr hsub), hecard] at hle; omega

/-- For ordinary graphs (`k = 2`), weak independent sets and strong independent sets coincide. -/
theorem isWeakIndepSet_iff_isStrongIndepSet_of_two {G : TauCeti.UniformHypergraph 2 V}
    {S : Finset V} : IsWeakIndepSet G S ↔ IsStrongIndepSet G S := by
  rw [isWeakIndepSet_iff_ncard_inter_le (by decide : 1 ≤ 2), isStrongIndepSet_iff]

theorem isWeakIndepSet_empty (hk : 1 ≤ k) (G : TauCeti.UniformHypergraph k V) :
    IsWeakIndepSet G ∅ := by rw [isWeakIndepSet_iff_ncard_inter_le hk]; intro e _; simp

/-- The *weak independence number* `α(G)` of `G`. -/
noncomputable def weakIndepNum (G : TauCeti.UniformHypergraph k V) : ℕ :=
  sSup (Finset.card '' {S : Finset V | IsWeakIndepSet G S})

lemma weakIndepNum_def (G : TauCeti.UniformHypergraph k V) :
    weakIndepNum G = sSup (Finset.card '' {S : Finset V | IsWeakIndepSet G S}) := rfl

theorem IsWeakIndepSet.card_le_weakIndepNum [Finite V] {G : TauCeti.UniformHypergraph k V}
    {S : Finset V} (hS : IsWeakIndepSet G S) : S.card ≤ weakIndepNum G :=
  le_csSup (bddAbove_card_finset _) ⟨S, hS, rfl⟩

/-- `S` is a *maximum weak independent set* of `G` if `IsWeakIndepSet G S` and
`S.card = weakIndepNum G`. -/
def IsMaxWeakIndepSet (G : TauCeti.UniformHypergraph k V) (S : Finset V) : Prop :=
  IsWeakIndepSet G S ∧ S.card = weakIndepNum G

lemma isMaxWeakIndepSet_def (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    IsMaxWeakIndepSet G S = (IsWeakIndepSet G S ∧ S.card = weakIndepNum G) := rfl

@[simp, grind =]
theorem isMaxWeakIndepSet_iff {G : TauCeti.UniformHypergraph k V} {S : Finset V} :
    IsMaxWeakIndepSet G S ↔ IsWeakIndepSet G S ∧ S.card = weakIndepNum G := Iff.rfl

/-- For `1 ≤ k`, every `k`-uniform hypergraph on a finite vertex type admits a maximum weak
independent set. -/
theorem exists_isMaxWeakIndepSet [Finite V] (hk : 1 ≤ k) (G : TauCeti.UniformHypergraph k V) :
    ∃ S : Finset V, IsMaxWeakIndepSet G S := by
  have hmem : weakIndepNum G ∈ Finset.card '' {S : Finset V | IsWeakIndepSet G S} := by
    rw [weakIndepNum_def]
    exact IsCompact.sSup_mem
      ((Set.toFinite {S : Finset V | IsWeakIndepSet G S}).image Finset.card).isCompact
      ⟨0, ∅, isWeakIndepSet_empty hk G, rfl⟩
  rcases hmem with ⟨S, hS, hcard⟩
  exact ⟨S, hS, hcard⟩

/-- A vertex coloring `f : V → C` is a *strong coloring* of `G` if all vertices in each hyperedge
`e ∈ G.edges` receive pairwise distinct colors (`#(f '' e) = #e`). -/
def IsStrongColoring {C : Type*} (G : TauCeti.UniformHypergraph k V) (f : V → C) : Prop :=
  ∀ e ∈ G.edges, (f '' (e : Set V)).ncard = e.card

lemma isStrongColoring_def {C : Type*} (G : TauCeti.UniformHypergraph k V) (f : V → C) :
    IsStrongColoring G f = ∀ e ∈ G.edges, (f '' (e : Set V)).ncard = e.card := rfl

@[simp, grind =]
theorem isStrongColoring_iff {C : Type*} {G : TauCeti.UniformHypergraph k V} {f : V → C} :
    IsStrongColoring G f ↔ ∀ e ∈ G.edges, (f '' (e : Set V)).ncard = e.card := Iff.rfl

/-- For `2 ≤ k` on a nonempty finite vertex type `V`, `0 < G.toHypergraph.chromaticNum`. -/
theorem chromaticNum_pos [Finite V] [Nonempty V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) : 0 < G.toHypergraph.chromaticNum := by
  have hc : G.toHypergraph.Colorable V(G.toHypergraph).ncard :=
    G.toHypergraph.colorable_ncard_vertexSet_of_forall_two_le_ncard (Set.toFinite _) fun e he ↦ by
      rw [G.isUniform_toHypergraph.ncard_eq he]; exact hk
  have hc_chi := hc.colorable_chromaticNum
  by_contra hle
  rw [show G.toHypergraph.chromaticNum = 0 by omega, Hypergraph.colorable_zero_iff] at hc_chi
  have hemp : V(G.toHypergraph) = ∅ := by simp [hc_chi]
  rw [G.toHypergraph_vertexSet] at hemp
  exact Set.univ_nonempty.ne_empty hemp

/-- **Berge's chromatic-independence inequality**: for `2 ≤ k`, `|V| ≤ χ(G) * α(G)`. -/
theorem card_le_chromaticNum_mul_weakIndepNum [Fintype V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) :
    Fintype.card V ≤ G.toHypergraph.chromaticNum * weakIndepNum G := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  · have hc : G.toHypergraph.Colorable V(G.toHypergraph).ncard :=
      G.toHypergraph.colorable_ncard_vertexSet_of_forall_two_le_ncard (Set.toFinite _)
        fun e he ↦ by rw [G.isUniform_toHypergraph.ncard_eq he]; exact hk
    obtain ⟨c, hprop⟩ := (Hypergraph.colorable_iff_exists_isProperColoring
      (chromaticNum_pos hk G)).mp hc.colorable_chromaticNum
    have hfib_indep : ∀ a : Fin G.toHypergraph.chromaticNum,
        IsWeakIndepSet G (Finset.univ.filter fun v : V ↦ c v = a) := fun a e he hsub ↦ by
      obtain ⟨u, hue, v, hve, hne⟩ := hprop (e : Set V) (G.coe_mem_toHypergraph_edgeSet.mpr he)
      exact hne ((Finset.mem_filter.mp (hsub hue)).2.trans (Finset.mem_filter.mp (hsub hve)).2.symm)
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact (Finset.sum_le_sum fun a _ ↦ (hfib_indep a).card_le_weakIndepNum).trans_eq (by simp)

/-- A finite vertex subset `S` is a *clique* of `G` if every `k`-element subset of `S` belongs to
`G.edges`. -/
def IsCliqueSet (G : TauCeti.UniformHypergraph k V) (S : Finset V) : Prop :=
  ∀ e : Finset V, e ⊆ S → e.card = k → e ∈ G.edges

lemma isCliqueSet_def (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    IsCliqueSet G S = ∀ e : Finset V, e ⊆ S → e.card = k → e ∈ G.edges := rfl

@[simp, grind =]
theorem isCliqueSet_iff {G : TauCeti.UniformHypergraph k V} {S : Finset V} :
    IsCliqueSet G S ↔ ∀ e : Finset V, e ⊆ S → e.card = k → e ∈ G.edges := Iff.rfl

/-- The *clique number* `ω(G)` of `G`. -/
noncomputable def cliqueNum (G : TauCeti.UniformHypergraph k V) : ℕ :=
  sSup (Finset.card '' {S : Finset V | IsCliqueSet G S})

lemma cliqueNum_def (G : TauCeti.UniformHypergraph k V) :
    cliqueNum G = sSup (Finset.card '' {S : Finset V | IsCliqueSet G S}) := rfl

theorem IsCliqueSet.card_le_cliqueNum [Finite V] {G : TauCeti.UniformHypergraph k V}
    {S : Finset V} (hS : IsCliqueSet G S) : S.card ≤ cliqueNum G :=
  le_csSup (bddAbove_card_finset _) ⟨S, hS, rfl⟩

/-- `S` is a *maximum clique* of `G` if `IsCliqueSet G S` and `S.card = cliqueNum G`. -/
def IsMaxCliqueSet (G : TauCeti.UniformHypergraph k V) (S : Finset V) : Prop :=
  IsCliqueSet G S ∧ S.card = cliqueNum G

lemma isMaxCliqueSet_def (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    IsMaxCliqueSet G S = (IsCliqueSet G S ∧ S.card = cliqueNum G) := rfl

@[simp, grind =]
theorem isMaxCliqueSet_iff {G : TauCeti.UniformHypergraph k V} {S : Finset V} :
    IsMaxCliqueSet G S ↔ IsCliqueSet G S ∧ S.card = cliqueNum G := Iff.rfl

/-- For `1 ≤ k`, every `k`-uniform hypergraph on a finite vertex type admits a maximum clique. -/
theorem exists_isMaxCliqueSet [Finite V] (hk : 1 ≤ k) (G : TauCeti.UniformHypergraph k V) :
    ∃ S : Finset V, IsMaxCliqueSet G S := by
  have hemp : IsCliqueSet G ∅ := fun e heS hec ↦ by
    rw [Finset.subset_empty.mp heS] at hec; simp at hec; omega
  have hmem : cliqueNum G ∈ Finset.card '' {S : Finset V | IsCliqueSet G S} := by
    rw [cliqueNum_def]
    exact IsCompact.sSup_mem
      ((Set.toFinite {S : Finset V | IsCliqueSet G S}).image Finset.card).isCompact
      ⟨0, ∅, hemp, rfl⟩
  rcases hmem with ⟨S, hS, hcard⟩
  exact ⟨S, hS, hcard⟩

/-- Complement clique–independence duality: `IsCliqueSet (complement G) S ↔ IsWeakIndepSet G S`. -/
theorem isCliqueSet_complement_iff_isWeakIndepSet [Fintype V]
    {G : TauCeti.UniformHypergraph k V} {S : Finset V} :
    IsCliqueSet (complement G) S ↔ IsWeakIndepSet G S := by
  simp only [isCliqueSet_iff, mem_complement_edges_iff, isWeakIndepSet_iff]
  exact ⟨fun h e he heS ↦ (h e heS (G.edge_card e he)).2 he,
    fun h e heS hecard ↦ ⟨hecard, fun he ↦ h e he heS⟩⟩

/-- Complement clique-number identity: `ω(G̅) = α(G)`. -/
@[simp]
theorem cliqueNum_complement [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    cliqueNum (complement G) = weakIndepNum G := by
  simp only [cliqueNum_def, weakIndepNum_def, isCliqueSet_complement_iff_isWeakIndepSet]

theorem isMaxCliqueSet_complement_iff_isMaxWeakIndepSet [Fintype V]
    {G : TauCeti.UniformHypergraph k V} {S : Finset V} :
    IsMaxCliqueSet (complement G) S ↔ IsMaxWeakIndepSet G S := by
  rw [isMaxCliqueSet_iff, isMaxWeakIndepSet_iff, isCliqueSet_complement_iff_isWeakIndepSet,
    cliqueNum_complement]

/-- The hypergraph `G - S` obtained by deleting all vertices in `S` and all incident edges. -/
def deleteVerts (G : TauCeti.UniformHypergraph k V) (S : Finset V) : Hypergraph V :=
  G.toHypergraph.induce ((S : Set V)ᶜ)

lemma deleteVerts_def (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    deleteVerts G S = G.toHypergraph.induce ((S : Set V)ᶜ) := rfl

@[simp, grind =] theorem deleteVerts_vertexSet (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    V(deleteVerts G S) = (S : Set V)ᶜ := by simp [deleteVerts_def]

@[simp, grind =]
theorem mem_deleteVerts_edgeSet_iff {G : TauCeti.UniformHypergraph k V} {S : Finset V} {e : Set V} :
    e ∈ E(deleteVerts G S) ↔ e ∈ E(G.toHypergraph) ∧ e ⊆ (S : Set V)ᶜ := by simp [deleteVerts_def]

/-- A finite vertex subset `S` is a *vertex cut* of `G` if `V \ S` is nonempty and `G - S` is
disconnected. -/
def IsVertexCut (G : TauCeti.UniformHypergraph k V) (S : Finset V) : Prop :=
  ((S : Set V)ᶜ).Nonempty ∧ ¬ (deleteVerts G S).IsConnected

lemma isVertexCut_def (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    IsVertexCut G S = (((S : Set V)ᶜ).Nonempty ∧ ¬ (deleteVerts G S).IsConnected) := rfl

@[simp, grind =]
theorem isVertexCut_iff {G : TauCeti.UniformHypergraph k V} {S : Finset V} :
    IsVertexCut G S ↔ ((S : Set V)ᶜ).Nonempty ∧ ¬ (deleteVerts G S).IsConnected := Iff.rfl

/-- The *vertex connectivity* `ν(G)` of `G`. -/
noncomputable def vertexConnectivity (G : TauCeti.UniformHypergraph k V) : ℕ :=
  sInf (Finset.card '' {S : Finset V | IsVertexCut G S})

lemma vertexConnectivity_def (G : TauCeti.UniformHypergraph k V) :
    vertexConnectivity G = sInf (Finset.card '' {S : Finset V | IsVertexCut G S}) := rfl

theorem IsVertexCut.vertexConnectivity_le {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    (hS : IsVertexCut G S) : vertexConnectivity G ≤ S.card := Nat.sInf_le ⟨S, hS, rfl⟩

/-- `S` is a *minimum vertex cut* of `G` if `IsVertexCut G S` and
`S.card = vertexConnectivity G`. -/
def IsMinVertexCut (G : TauCeti.UniformHypergraph k V) (S : Finset V) : Prop :=
  IsVertexCut G S ∧ S.card = vertexConnectivity G

lemma isMinVertexCut_def (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    IsMinVertexCut G S = (IsVertexCut G S ∧ S.card = vertexConnectivity G) := rfl

@[simp, grind =]
theorem isMinVertexCut_iff {G : TauCeti.UniformHypergraph k V} {S : Finset V} :
    IsMinVertexCut G S ↔ IsVertexCut G S ∧ S.card = vertexConnectivity G := Iff.rfl

theorem exists_isMinVertexCut_of_exists_isVertexCut {G : TauCeti.UniformHypergraph k V}
    (hex : ∃ S : Finset V, IsVertexCut G S) : ∃ S : Finset V, IsMinVertexCut G S := by
  obtain ⟨S₀, hS₀⟩ := hex
  have hmem : vertexConnectivity G ∈ Finset.card '' {S : Finset V | IsVertexCut G S} := by
    rw [vertexConnectivity_def]
    exact Nat.sInf_mem ⟨S₀.card, S₀, hS₀, rfl⟩
  rcases hmem with ⟨S, hS, hcard⟩
  exact ⟨S, hS, hcard⟩

/-- Every vertex cut of a connected `k`-uniform hypergraph `G` is nonempty. -/
theorem nonempty_of_isVertexCut_of_isConnected {G : TauCeti.UniformHypergraph k V}
    (hConn : G.toHypergraph.IsConnected) {S : Finset V} (hCut : IsVertexCut G S) :
    S.Nonempty := by
  refine Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ ?_
  subst h0
  have hind : deleteVerts G ∅ = G.toHypergraph := by ext x <;> simp [deleteVerts_def]
  exact hCut.2 (hind.symm ▸ hConn)

end CombinatorialInvariants

/-! ### 3. The $\mathcal{A}_{\alpha}$-Tensor and $\mathcal{A}_{\alpha}$-Spectral Radius -/

section AlphaTensor

variable {k : ℕ} {V : Type*}

/-- The Nikiforov–Lin–Guo–Zhou convex combination tensor
`𝒜_α(G) = α • 𝒟(G) + (1 - α) • 𝒜(G)` of a `k`-uniform hypergraph `G`. -/
noncomputable def alphaTensor (α : ℝ) (G : TauCeti.UniformHypergraph k V) : Hypermatrix k V ℝ :=
  α • G.toHypergraph.degTensor k + (1 - α) • G.toHypergraph.adjTensor k

lemma alphaTensor_def (α : ℝ) (G : TauCeti.UniformHypergraph k V) :
    alphaTensor α G = α • G.toHypergraph.degTensor k + (1 - α) • G.toHypergraph.adjTensor k := rfl

@[simp, grind =]
theorem alphaTensor_apply (α : ℝ) (G : TauCeti.UniformHypergraph k V) (m : Fin k → V) :
    alphaTensor α G m =
      α * G.toHypergraph.degTensor k m + (1 - α) * G.toHypergraph.adjTensor k m := rfl

@[simp] theorem alphaTensor_zero (G : TauCeti.UniformHypergraph k V) :
    alphaTensor 0 G = G.toHypergraph.adjTensor k := funext fun _ ↦ by simp [alphaTensor_apply]

@[simp] theorem alphaTensor_one (G : TauCeti.UniformHypergraph k V) :
    alphaTensor 1 G = G.toHypergraph.degTensor k := funext fun _ ↦ by simp [alphaTensor_apply]

/-- Scaling `alphaTensor (1 / 2) G` by `2` yields Qi's signless Laplacian tensor `𝒬(G)`. -/
theorem two_smul_alphaTensor_half (G : TauCeti.UniformHypergraph k V) :
    (2 : ℝ) • alphaTensor (1 / 2) G = G.toHypergraph.signlessLapTensor k := funext fun m ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, alphaTensor_apply, Hypergraph.signlessLapTensor_apply]
  ring

theorem isSymmetric_alphaTensor (α : ℝ) (G : TauCeti.UniformHypergraph k V) :
    (alphaTensor α G).IsSymmetric :=
  ((G.toHypergraph.isSymmetric_degTensor k).smul α).add
    ((G.toHypergraph.isSymmetric_adjTensor k).smul (1 - α))

theorem isNonneg_alphaTensor {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (G : TauCeti.UniformHypergraph k V) : (alphaTensor α G).IsNonneg :=
  ((G.toHypergraph.isNonneg_degTensor k).smul hα₀).add
    ((G.toHypergraph.isNonneg_adjTensor k).smul (sub_nonneg.mpr hα₁))

/-- The $\mathcal{A}_{\alpha}$-spectral radius `ρ_α(G) = ρ(𝒜_α(G))` of `G`. -/
noncomputable def alphaSpectralRadius [Fintype V] (α : ℝ) (G : TauCeti.UniformHypergraph k V) : ℝ :=
  (alphaTensor α G).spectralRadius

lemma alphaSpectralRadius_def [Fintype V] (α : ℝ) (G : TauCeti.UniformHypergraph k V) :
    alphaSpectralRadius α G = (alphaTensor α G).spectralRadius := rfl

theorem alphaSpectralRadius_nonneg [Fintype V] (α : ℝ) (G : TauCeti.UniformHypergraph k V) :
    0 ≤ alphaSpectralRadius α G := Hypermatrix.spectralRadius_nonneg (alphaTensor α G)

@[simp] theorem alphaSpectralRadius_zero [Fintype V] (G : TauCeti.UniformHypergraph k V) :
    alphaSpectralRadius 0 G = G.toHypergraph.spectralRadius k := by
  rw [alphaSpectralRadius_def, alphaTensor_zero, Hypergraph.spectralRadius_def]

private lemma spectralRadius_smul_of_nonneg [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {c : ℝ} (hc : 0 ≤ c) {A : Hypermatrix k V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    (c • A).spectralRadius = c * A.spectralRadius := by
  apply le_antisymm
  · rw [Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk (hSym.smul c) (hNonneg.smul hc),
      Hypermatrix.eval_smul_left]
    exact mul_le_mul_of_nonneg_left (Hypermatrix.eval_le_spectralRadius hk hSym hNonneg
      (Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk (c • A))) hc
  · rw [Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk hSym hNonneg,
      ← Hypermatrix.eval_smul_left]
    exact Hypermatrix.eval_le_spectralRadius hk (hSym.smul c) (hNonneg.smul hc)
      (Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk A)

/-- For `2 ≤ k` on a nonempty finite vertex type `V`, `2 * ρ_{1/2}(G) = ρ(𝒬(G))`. -/
theorem two_mul_alphaSpectralRadius_half [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) :
    2 * alphaSpectralRadius (1 / 2) G = G.toHypergraph.signlessLapSpectralRadius k := by
  rw [Hypergraph.signlessLapSpectralRadius_def, ← two_smul_alphaTensor_half G,
    spectralRadius_smul_of_nonneg hk (by norm_num) (isSymmetric_alphaTensor _ G)
      (isNonneg_alphaTensor (by norm_num) (by norm_num) G), alphaSpectralRadius_def]

/-- Combinatorial contraction formula for `alphaTensor α G` (`1 ≤ k`):
`(𝒜_α(G) x)_i = α d_i x_i^{k - 1} + (1 - α) ∑_{e ∈ E_i(G)} ∏_{v ∈ e \ {i}} x_v`. -/
theorem contract_alphaTensor_apply [Fintype V] (hk : 1 ≤ k) (α : ℝ)
    (G : TauCeti.UniformHypergraph k V) (x : V → ℝ) (i : V) :
    Hypermatrix.contract (alphaTensor α G) x i =
      α * (G.toHypergraph.degree i : ℝ) * x i ^ (k - 1) +
        (1 - α) * ∑ e ∈ G.toHypergraph.incEdgeFinset i,
          ∏ v ∈ (by classical exact e.erase i), x v := by
  rw [alphaTensor_def, Hypermatrix.contract_add, Pi.add_apply, Hypermatrix.contract_smul_left,
    Hypermatrix.contract_smul_left, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    G.toHypergraph.contract_degTensor_apply hk,
    G.toHypergraph.contract_adjTensor_apply hk G.isUniform_toHypergraph, mul_assoc]

/-- Contracting `alphaTensor α G` (`1 ≤ k`) with `1` gives the vertex degrees. -/
theorem contract_alphaTensor_one [Fintype V] (hk : 1 ≤ k) (α : ℝ)
    (G : TauCeti.UniformHypergraph k V) (i : V) :
    Hypermatrix.contract (alphaTensor α G) (1 : V → ℝ) i = (G.toHypergraph.degree i : ℝ) := by
  rw [alphaTensor_def, Hypermatrix.contract_add, Pi.add_apply, Hypermatrix.contract_smul_left,
    Hypermatrix.contract_smul_left, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    G.toHypergraph.contract_degTensor_apply hk,
    G.toHypergraph.contract_adjTensor_one hk G.isUniform_toHypergraph]
  simp; ring

/-- Homogeneous polynomial form of `alphaTensor α G` (`1 ≤ k`):
`x^T (𝒜_α(G) x) = α ∑_{i ∈ V} d_i x_i^k + (1 - α) k ∑_{e ∈ E(G)} ∏_{v ∈ e} x_v`. -/
theorem eval_alphaTensor [Fintype V] (hk : 1 ≤ k) (α : ℝ)
    (G : TauCeti.UniformHypergraph k V) (x : V → ℝ) :
    Hypermatrix.eval (alphaTensor α G) x =
      α * (∑ i : V, (G.toHypergraph.degree i : ℝ) * x i ^ k) +
        (1 - α) * (k : ℝ) * ∑ e ∈ G.edges, ∏ v ∈ e, x v := by
  rw [alphaTensor_def, Hypermatrix.eval_add, Hypermatrix.eval_smul_left,
    Hypermatrix.eval_smul_left, G.toHypergraph.eval_degTensor hk,
    G.toHypergraph.eval_adjTensor hk G.isUniform_toHypergraph, edgeFinset_toHypergraph, mul_assoc]

/-- Incidence double-counting identity: `∑_{i ∈ V} d_i f(i) = ∑_{e ∈ E(G)} ∑_{i ∈ e} f(i)`. -/
theorem sum_degree_mul_eq_sum_edges [Fintype V] (G : TauCeti.UniformHypergraph k V) (f : V → ℝ) :
    ∑ i : V, (G.toHypergraph.degree i : ℝ) * f i = ∑ e ∈ G.edges, ∑ i ∈ e, f i := by
  classical
  have hdeg : ∀ i : V, (G.toHypergraph.degree i : ℝ) * f i =
      ∑ e ∈ G.edges, if i ∈ e then f i else 0 := fun i ↦ by
    rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter, Finset.card_eq_sum_ones,
      Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hdeg]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Edgewise homogeneous polynomial form of `alphaTensor α G` (`1 ≤ k`):
`x^T (𝒜_α(G) x) = ∑_{e ∈ E(G)} (α ∑_{i ∈ e} x_i^k + (1 - α) k ∏_{v ∈ e} x_v)`. -/
theorem eval_alphaTensor_eq_sum_edges [Fintype V] (hk : 1 ≤ k) (α : ℝ)
    (G : TauCeti.UniformHypergraph k V) (x : V → ℝ) :
    Hypermatrix.eval (alphaTensor α G) x =
      ∑ e ∈ G.edges, (α * (∑ i ∈ e, x i ^ k) + (1 - α) * (k : ℝ) * ∏ v ∈ e, x v) := by
  rw [eval_alphaTensor hk, sum_degree_mul_eq_sum_edges, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

/-- **Weak irreducibility of $\mathcal{A}_{\alpha}(G)$**: if `G` is connected (`2 ≤ k`) on a
nonempty vertex type `V` and `0 ≤ α < 1`, then `alphaTensor α G` is weakly irreducible. -/
theorem isWeaklyIrreducible_alphaTensor [Nonempty V] (hk : 2 ≤ k) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hConn : G.toHypergraph.IsConnected) : (alphaTensor α G).IsWeaklyIrreducible := by
  have hIrrAdj : ((1 - α) • G.toHypergraph.adjTensor k).IsWeaklyIrreducible := by
    rw [Hypermatrix.isWeaklyIrreducible_iff_of_pos (by omega)]
    intro I hIne hIuniv
    obtain ⟨m, hm_pos, hm0, hmj⟩ :=
      (G.toHypergraph.isConnected_iff_forall_cut_adjTensor_pos hk G.toHypergraph_vertexSet
        G.isUniform_toHypergraph).mp hConn I hIne hIuniv
    exact ⟨m, mul_pos (sub_pos.mpr hα₁) hm_pos, hm0, hmj⟩
  exact hIrrAdj.mono fun m ↦ by
    rw [alphaTensor_apply, Pi.smul_apply, smul_eq_mul]
    exact le_add_of_nonneg_left (mul_nonneg hα₀ (G.toHypergraph.isNonneg_degTensor k m))

/-- Rayleigh bound: for `2 ≤ k`, `0 ≤ α ≤ 1`, and `x ∈ unitSphereNonneg k V`,
`x^T (𝒜_α(G) x) ≤ ρ_α(G)`. -/
theorem eval_le_alphaSpectralRadius [Fintype V] [Nonempty V] (hk : 2 ≤ k) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (G : TauCeti.UniformHypergraph k V) {x : V → ℝ}
    (hx : x ∈ Hypermatrix.unitSphereNonneg k V) :
    Hypermatrix.eval (alphaTensor α G) x ≤ alphaSpectralRadius α G :=
  Hypermatrix.eval_le_spectralRadius hk (isSymmetric_alphaTensor α G)
    (isNonneg_alphaTensor hα₀ hα₁ G) hx

/-- Qi's variational equality characterization for `alphaSpectralRadius`. -/
theorem eval_eq_alphaSpectralRadius_iff_isEigenvector [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (G : TauCeti.UniformHypergraph k V) {x : V → ℝ}
    (hx : x ∈ Hypermatrix.unitSphereNonneg k V) :
    Hypermatrix.eval (alphaTensor α G) x = alphaSpectralRadius α G ↔
      (alphaTensor α G).IsEigenvector (alphaSpectralRadius α G) x :=
  Hypermatrix.eval_eq_spectralRadius_iff_isEigenvector hk (isSymmetric_alphaTensor α G)
    (isNonneg_alphaTensor hα₀ hα₁ G) hx

/-- Perron–Frobenius Rayleigh equality characterization: if `G` is connected (`2 ≤ k`) and
`0 ≤ α < 1`, then on `unitSphereNonneg k V`, `x^T (𝒜_α(G) x) = ρ_α(G)` iff `x` equals the unique
positive unit Perron vector `principalEigenvector hk (alphaTensor α G)`. -/
theorem eval_eq_alphaSpectralRadius_iff_eq_principalEigenvector [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hConn : G.toHypergraph.IsConnected) {x : V → ℝ}
    (hx : x ∈ Hypermatrix.unitSphereNonneg k V) :
    Hypermatrix.eval (alphaTensor α G) x = alphaSpectralRadius α G ↔
      x = Hypermatrix.principalEigenvector hk (alphaTensor α G) := by
  have hSym := isSymmetric_alphaTensor α G
  have hNonneg := isNonneg_alphaTensor hα₀ hα₁.le G
  rw [alphaSpectralRadius_def,
    Hypermatrix.eval_eq_spectralRadius_iff_isEigenvector hk hSym hNonneg hx]
  exact ⟨Hypermatrix.eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg
      hk hSym hNonneg (isWeaklyIrreducible_alphaTensor hk hα₀ hα₁ hConn) hx,
    fun hEq ↦ hEq ▸ Hypermatrix.isEigenvector_principalEigenvector hk hSym hNonneg⟩

/-- If `G` (`1 ≤ k`) admits a nonzero constant eigenvector of `alphaTensor α G`, `G` is regular. -/
theorem isRegular_of_isEigenvector_alphaTensor_const [Fintype V] (hk : 1 ≤ k) {α μ c : ℝ}
    (hc : c ≠ 0) {G : TauCeti.UniformHypergraph k V}
    (heig : (alphaTensor α G).IsEigenvector μ (fun _ : V ↦ c)) :
    G.toHypergraph.IsRegular := by
  have hconst : (fun _ : V ↦ c) = c • (1 : V → ℝ) := funext fun _ ↦ by simp
  have hdeg_eq : ∀ i : V, (G.toHypergraph.degree i : ℝ) = μ := fun i ↦ by
    have hi := congrFun heig.2 i
    rw [hconst, Hypermatrix.contract_smul_right hk, Pi.smul_apply, smul_eq_mul,
      contract_alphaTensor_one hk α G i] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Hypermatrix.powVec_apply] at hi
    exact mul_left_cancel₀ (pow_ne_zero (k - 1) hc) (by linarith)
  rcases isEmpty_or_nonempty V with _ | ⟨⟨v₀⟩⟩
  · exact ⟨0, fun v _ ↦ (IsEmpty.false v).elim⟩
  · exact ⟨G.toHypergraph.degree v₀,
      (G.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ G.toHypergraph_vertexSet _).mpr
        fun i ↦ Nat.cast_injective (R := ℝ) ((hdeg_eq i).trans (hdeg_eq v₀).symm)⟩

/-- If `G` is `d`-regular (`2 ≤ k`, `0 ≤ α ≤ 1`, `[Nonempty V]`), `alphaSpectralRadius α G = d`. -/
theorem alphaSpectralRadius_eq_of_isRegularOfDegree [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {d : ℕ} {G : TauCeti.UniformHypergraph k V}
    (hd : G.toHypergraph.IsRegularOfDegree d) : alphaSpectralRadius α G = (d : ℝ) := by
  have hdeg :=
    (G.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ G.toHypergraph_vertexSet d).mp hd
  have h1_ne : (1 : V → ℝ) ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›; simpa using congrFun h0 v₀
  have heig : (alphaTensor α G).IsEigenvector (d : ℝ) (1 : V → ℝ) :=
    ⟨h1_ne, funext fun i ↦ by
      rw [contract_alphaTensor_one (by omega) α G i, hdeg i]; simp [Hypermatrix.powVec_apply]⟩
  exact (Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant hk
    (isSymmetric_alphaTensor α G) (isNonneg_alphaTensor hα₀ hα₁ G) (fun _ ↦ one_pos) heig).symm

end AlphaTensor

/-! ### 4. Direct Product of Uniform Hypergraphs and Tensor Kronecker Identities -/

section DirectProduct

variable {k : ℕ} {V W : Type*}

/-- Shao's direct product `G × H` of two `k`-uniform hypergraphs `G` and `H` on finite vertex
types `V` and `W`: a `k`-element subset `f ⊆ V × W` is an edge of `directProd G H` iff its first
and second coordinate projections belong to `E(G.toHypergraph)` and `E(H.toHypergraph)`. -/
noncomputable def directProd [Fintype V] [Fintype W] (G : TauCeti.UniformHypergraph k V)
    (H : TauCeti.UniformHypergraph k W) : TauCeti.UniformHypergraph k (V × W) where
  edges := by
    classical exact (Finset.univ.powersetCard k).filter fun f : Finset (V × W) ↦
      Prod.fst '' (f : Set (V × W)) ∈ E(G.toHypergraph) ∧
        Prod.snd '' (f : Set (V × W)) ∈ E(H.toHypergraph)
  edge_card f hf := by classical exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hf).1).2

lemma directProd_def [Fintype V] [Fintype W] (G : TauCeti.UniformHypergraph k V)
    (H : TauCeti.UniformHypergraph k W) :
    directProd G H =
      ⟨by classical exact (Finset.univ.powersetCard k).filter fun f : Finset (V × W) ↦
          Prod.fst '' (f : Set (V × W)) ∈ E(G.toHypergraph) ∧
            Prod.snd '' (f : Set (V × W)) ∈ E(H.toHypergraph),
       fun f hf ↦ by
         classical exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hf).1).2⟩ := rfl

@[simp, grind =]
theorem mem_directProd_edges_iff [Fintype V] [Fintype W] {G : TauCeti.UniformHypergraph k V}
    {H : TauCeti.UniformHypergraph k W} {f : Finset (V × W)} :
    f ∈ (directProd G H).edges ↔
      f.card = k ∧ Prod.fst '' (f : Set (V × W)) ∈ E(G.toHypergraph) ∧
        Prod.snd '' (f : Set (V × W)) ∈ E(H.toHypergraph) := by
  classical simp [directProd_def, Finset.mem_powersetCard]

/-- Tuple-range characterization of hyperedges in `(directProd G H).toHypergraph`. -/
theorem range_mem_directProd_edgeSet_iff [Fintype V] [Fintype W]
    (G : TauCeti.UniformHypergraph k V) (H : TauCeti.UniformHypergraph k W)
    (m : Fin k → V × W) :
    Set.range m ∈ E((directProd G H).toHypergraph) ↔
      Set.range (Prod.fst ∘ m) ∈ E(G.toHypergraph) ∧
        Set.range (Prod.snd ∘ m) ∈ E(H.toHypergraph) := by
  classical
  constructor
  · intro hm
    rcases (directProd G H).toHypergraph_edgeSet ▸ hm with ⟨f, hf, hfeq⟩
    rcases mem_directProd_edges_iff.mp hf with ⟨_, hfG, hfH⟩
    rw [hfeq, ← Set.range_comp] at hfG hfH; exact ⟨hfG, hfH⟩
  · rintro ⟨hmG, hmH⟩
    have hcard_fst : (Set.range (Prod.fst ∘ m)).ncard = k := G.isUniform_toHypergraph.ncard_eq hmG
    let t₁ : Finset V := Finset.univ.image (Prod.fst ∘ m)
    have ht₁_coe : (t₁ : Set V) = Set.range (Prod.fst ∘ m) := by ext; simp [t₁]
    have ht₁_card : t₁.card = k := by rw [← Set.ncard_coe_finset, ht₁_coe, hcard_fst]
    have hinj_fst : Function.Injective (Prod.fst ∘ m) := fun a b hab ↦
      Finset.card_image_iff.mp (show (Finset.univ.image (Prod.fst ∘ m)).card =
        (Finset.univ : Finset (Fin k)).card by simpa [t₁] using ht₁_card)
        (Finset.mem_univ a) (Finset.mem_univ b) hab
    let f : Finset (V × W) := Finset.univ.image m
    have hf_coe : (f : Set (V × W)) = Set.range m := by ext; simp [f]
    have hf_card : f.card = k := by
      rw [Finset.card_image_of_injective _ (Function.Injective.of_comp hinj_fst),
        Finset.card_univ, Fintype.card_fin]
    have hf_mem : f ∈ (directProd G H).edges := by
      rw [mem_directProd_edges_iff, hf_coe, ← Set.range_comp, ← Set.range_comp]
      exact ⟨hf_card, hmG, hmH⟩
    exact hf_coe ▸ (directProd G H).coe_mem_toHypergraph_edgeSet.mpr hf_mem

private noncomputable def graphOfEquiv {e₁ : Finset V} {e₂ : Finset W} (σ : e₁ ≃ e₂) :
    Finset (V × W) :=
  e₁.attach.map ⟨fun x ↦ (x.1, (σ x).1), fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1⟩

private lemma mem_graphOfEquiv_iff {e₁ : Finset V} {e₂ : Finset W} (σ : e₁ ≃ e₂) {p : V × W} :
    p ∈ graphOfEquiv σ ↔ ∃ hp₁ : p.1 ∈ e₁, (σ ⟨p.1, hp₁⟩).1 = p.2 := by
  simp only [graphOfEquiv, Finset.mem_map, Finset.mem_attach, true_and]
  refine ⟨?_, fun ⟨hp₁, hσ⟩ ↦ ⟨⟨p.1, hp₁⟩, Prod.ext rfl hσ⟩⟩
  rintro ⟨⟨u, hu⟩, hEq⟩
  rcases Prod.mk.inj hEq with ⟨h1, h2⟩
  subst h1
  exact ⟨hu, h2⟩

private lemma card_graphOfEquiv {e₁ : Finset V} {e₂ : Finset W} (σ : e₁ ≃ e₂) :
    (graphOfEquiv σ).card = e₁.card := by simp [graphOfEquiv]

private lemma fst_image_graphOfEquiv {e₁ : Finset V} {e₂ : Finset W} (σ : e₁ ≃ e₂) :
    Prod.fst '' ((graphOfEquiv σ : Finset (V × W)) : Set (V × W)) = (e₁ : Set V) := by
  ext u; simp only [Set.mem_image, Finset.mem_coe, mem_graphOfEquiv_iff, Prod.exists]
  exact ⟨fun ⟨_, _, ⟨ha, _⟩, hEq⟩ ↦ hEq ▸ ha, fun hu ↦ ⟨u, (σ ⟨u, hu⟩).1, ⟨hu, rfl⟩, rfl⟩⟩

private lemma snd_image_graphOfEquiv {e₁ : Finset V} {e₂ : Finset W} (σ : e₁ ≃ e₂) :
    Prod.snd '' ((graphOfEquiv σ : Finset (V × W)) : Set (V × W)) = (e₂ : Set W) := by
  ext w; simp only [Set.mem_image, Finset.mem_coe, mem_graphOfEquiv_iff, Prod.exists]
  refine ⟨fun ⟨a, _, ⟨ha, hσ⟩, hEq⟩ ↦ hEq ▸ hσ ▸ (σ ⟨a, ha⟩).2, fun hw ↦ ?_⟩
  let x := σ.symm ⟨w, hw⟩; exact ⟨x.1, w, ⟨x.2, by simp [x]⟩, rfl⟩

private lemma exists_equiv_of_fst_snd_image_eq {f : Finset (V × W)} {e₁ : Finset V}
    {e₂ : Finset W} (hfc : f.card = k) (he₁c : e₁.card = k) (he₂c : e₂.card = k)
    (hf₁ : Prod.fst '' (f : Set (V × W)) = (e₁ : Set V))
    (hf₂ : Prod.snd '' (f : Set (V × W)) = (e₂ : Set W)) :
    ∃ σ : e₁ ≃ e₂, f = graphOfEquiv σ := by
  classical
  have hinj₁ : Set.InjOn Prod.fst (f : Set (V × W)) := Finset.card_image_iff.mp <| by
    have hc : (f.image Prod.fst : Set V) = (e₁ : Set V) := by simpa using hf₁
    rw [Finset.coe_inj.mp hc, he₁c, hfc]
  have hinj₂ : Set.InjOn Prod.snd (f : Set (V × W)) := Finset.card_image_iff.mp <| by
    have hc : (f.image Prod.snd : Set W) = (e₂ : Set W) := by simpa using hf₂
    rw [Finset.coe_inj.mp hc, he₂c, hfc]
  have hex₁ : ∀ x : e₁, ∃ p ∈ f, p.1 = x.1 := fun x ↦ by
    have hx : x.1 ∈ Prod.fst '' (f : Set (V × W)) := hf₁ ▸ Finset.mem_coe.mpr x.2
    rcases hx with ⟨p, hpf, hp₁⟩
    exact ⟨p, Finset.mem_coe.mp hpf, hp₁⟩
  let g : e₁ → e₂ := fun x ↦
    let p := (hex₁ x).choose
    have hpf : p ∈ f := (hex₁ x).choose_spec.1
    have hp₂ : p.2 ∈ Prod.snd '' (f : Set (V × W)) := ⟨p, Finset.mem_coe.mpr hpf, rfl⟩
    ⟨p.2, Finset.mem_coe.mp (hf₂ ▸ hp₂)⟩
  have hg_mem : ∀ x : e₁, (x.1, (g x).1) ∈ f := fun x ↦
    (Prod.ext (hex₁ x).choose_spec.2.symm rfl : (x.1, (g x).1) = (hex₁ x).choose) ▸
      (hex₁ x).choose_spec.1
  have hg_inj : Function.Injective g := fun x y hxy ↦
    Subtype.ext (Prod.mk.inj (hinj₂ (hg_mem x) (hg_mem y) (congrArg Subtype.val hxy))).1
  let σ : e₁ ≃ e₂ := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [he₁c, he₂c]⟩)
  refine ⟨σ, Finset.ext fun p ↦ ⟨fun hpf ↦ ?_, fun hp ↦ ?_⟩⟩
  · have hp₁' : p.1 ∈ Prod.fst '' (f : Set (V × W)) := ⟨p, Finset.mem_coe.mpr hpf, rfl⟩
    have hp₁ : p.1 ∈ e₁ := Finset.mem_coe.mp (hf₁ ▸ hp₁')
    exact (mem_graphOfEquiv_iff σ).mpr ⟨hp₁, (Prod.mk.inj (hinj₁ (hg_mem ⟨p.1, hp₁⟩) hpf rfl)).2⟩
  · rcases (mem_graphOfEquiv_iff σ).mp hp with ⟨hp₁, hσ⟩
    have hmem := hg_mem ⟨p.1, hp₁⟩
    change (p.1, (σ ⟨p.1, hp₁⟩).1) ∈ f at hmem; rwa [hσ] at hmem

private lemma card_fiber_directProd [Fintype V] [Fintype W] {e₁ : Finset V} {e₂ : Finset W}
    (he₁ : e₁.card = k) (he₂ : e₂.card = k) :
    #(by classical exact (Finset.univ.powersetCard k).filter fun f : Finset (V × W) ↦
        Prod.fst '' (f : Set (V × W)) = (e₁ : Set V) ∧
          Prod.snd '' (f : Set (V × W)) = (e₂ : Set W)) = k.factorial := by
  classical
  have hbij : ((Finset.univ.powersetCard k).filter fun f : Finset (V × W) ↦
        Prod.fst '' (f : Set (V × W)) = (e₁ : Set V) ∧
          Prod.snd '' (f : Set (V × W)) = (e₂ : Set W)).card = Fintype.card (e₁ ≃ e₂) := by
    rw [← Finset.card_univ]; symm
    refine Finset.card_bij (fun (σ : e₁ ≃ e₂) _ ↦ graphOfEquiv σ)
      (fun σ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (card_graphOfEquiv σ).trans he₁⟩,
         fst_image_graphOfEquiv σ, snd_image_graphOfEquiv σ⟩)
      (fun σ₁ _ σ₂ _ hEq ↦ Equiv.ext fun x ↦ Subtype.ext <| by
        have hx : (x.1, (σ₁ x).1) ∈ graphOfEquiv σ₂ :=
          hEq ▸ (mem_graphOfEquiv_iff σ₁).mpr ⟨x.2, rfl⟩
        exact ((mem_graphOfEquiv_iff σ₂).mp hx).choose_spec.symm)
      (fun f hf ↦ by
        rcases Finset.mem_filter.mp hf with ⟨hfk, hf₁, hf₂⟩
        obtain ⟨σ, rfl⟩ := exists_equiv_of_fst_snd_image_eq
          (Finset.mem_powersetCard.mp hfk).2 he₁ he₂ hf₁ hf₂
        exact ⟨σ, Finset.mem_univ σ, rfl⟩)
  rw [hbij]
  let eq₁ : e₁ ≃ Fin k := Fintype.equivOfCardEq (by simp [he₁])
  let eq₂ : e₂ ≃ Fin k := Fintype.equivOfCardEq (by simp [he₂])
  rw [Fintype.card_congr (Equiv.equivCongr eq₁ eq₂), Fintype.card_perm, Fintype.card_fin]

/-- Exact hyperedge count of the direct product:
`#(directProd G H).edges = k! * #G.edges * #H.edges`. -/
theorem card_directProd_edges [Fintype V] [Fintype W] (G : TauCeti.UniformHypergraph k V)
    (H : TauCeti.UniformHypergraph k W) :
    #(directProd G H).edges = k.factorial * G.edges.card * H.edges.card := by
  classical
  let proj : Finset (V × W) → Finset V × Finset W := fun f ↦ (f.image Prod.fst, f.image Prod.snd)
  have hmaps : ∀ f ∈ (directProd G H).edges, proj f ∈ G.edges ×ˢ H.edges := fun f hf ↦ by
    rcases mem_directProd_edges_iff.mp hf with ⟨_, hfG, hfH⟩
    rw [← Finset.coe_image, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet] at hfG hfH
    exact Finset.mem_product.mpr ⟨hfG, hfH⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ q ∈ G.edges ×ˢ H.edges,
      #((directProd G H).edges.filter fun f ↦ proj f = q) = k.factorial := by
    rintro ⟨e₁, e₂⟩ hq
    rcases Finset.mem_product.mp hq with ⟨he₁, he₂⟩
    have heq_set : ((directProd G H).edges.filter fun f ↦ proj f = (e₁, e₂)) =
        (Finset.univ.powersetCard k).filter fun f : Finset (V × W) ↦
          Prod.fst '' (f : Set (V × W)) = (e₁ : Set V) ∧
            Prod.snd '' (f : Set (V × W)) = (e₂ : Set W) := by
      ext f
      simp only [Finset.mem_filter, mem_directProd_edges_iff, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, proj, Prod.mk.injEq, ← Finset.coe_inj, Finset.coe_image]
      exact ⟨fun ⟨⟨hc, _, _⟩, h1, h2⟩ ↦ ⟨hc, h1, h2⟩, fun ⟨hc, h1, h2⟩ ↦
        ⟨⟨hc, h1 ▸ G.coe_mem_toHypergraph_edgeSet.mpr he₁,
          h2 ▸ H.coe_mem_toHypergraph_edgeSet.mpr he₂⟩, h1, h2⟩⟩
    rw [heq_set]; exact card_fiber_directProd (G.edge_card e₁ he₁) (H.edge_card e₂ he₂)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product, smul_eq_mul]; ring

/-- Vertex degree in `directProd G H` (`1 ≤ k`):
`d_{G × H}(p) = (k - 1)! * d_G(p.1) * d_H(p.2)`. -/
theorem degree_directProd [Fintype V] [Fintype W] (hk : 1 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (H : TauCeti.UniformHypergraph k W) (p : V × W) :
    (directProd G H).toHypergraph.degree p =
      (k - 1).factorial * G.toHypergraph.degree p.1 * H.toHypergraph.degree p.2 := by
  classical
  rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter,
    TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter,
    TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]
  let incG := G.edges.filter (p.1 ∈ ·)
  let incH := H.edges.filter (p.2 ∈ ·)
  let proj : Finset (V × W) → Finset V × Finset W := fun f ↦ (f.image Prod.fst, f.image Prod.snd)
  have hmaps : ∀ f ∈ (directProd G H).edges.filter (p ∈ ·), proj f ∈ incG ×ˢ incH := fun f hf ↦ by
    rcases Finset.mem_filter.mp hf with ⟨hfd, hpf⟩
    rcases mem_directProd_edges_iff.mp hfd with ⟨_, hfG, hfH⟩
    rw [← Finset.coe_image, TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet] at hfG hfH
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hfG, Finset.mem_image_of_mem _ hpf⟩,
       Finset.mem_filter.mpr ⟨hfH, Finset.mem_image_of_mem _ hpf⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ q ∈ incG ×ˢ incH,
      #(((directProd G H).edges.filter (p ∈ ·)).filter fun f ↦ proj f = q) =
        (k - 1).factorial := by
    rintro ⟨e₁, e₂⟩ hq
    rcases Finset.mem_product.mp hq with ⟨he₁, he₂⟩
    rcases Finset.mem_filter.mp he₁ with ⟨he₁G, hp₁⟩
    rcases Finset.mem_filter.mp he₂ with ⟨he₂H, hp₂⟩
    have he₁c : (e₁.erase p.1).card = k - 1 := by
      rw [Finset.card_erase_of_mem hp₁, G.edge_card e₁ he₁G]
    have he₂c : (e₂.erase p.2).card = k - 1 := by
      rw [Finset.card_erase_of_mem hp₂, H.edge_card e₂ he₂H]
    have hbij : #(((directProd G H).edges.filter (p ∈ ·)).filter fun f ↦ proj f = (e₁, e₂)) =
        #((Finset.univ.powersetCard (k - 1)).filter fun f' : Finset (V × W) ↦
          Prod.fst '' (f' : Set (V × W)) = ((e₁.erase p.1 : Finset V) : Set V) ∧
            Prod.snd '' (f' : Set (V × W)) = ((e₂.erase p.2 : Finset W) : Set W)) :=
      Finset.card_bij (fun f _ ↦ f.erase p)
        (fun f hf ↦ by
          rcases Finset.mem_filter.mp hf with ⟨hfp, hproj⟩
          rcases Finset.mem_filter.mp hfp with ⟨hfd, hpf⟩
          rcases Prod.mk.inj hproj with ⟨him₁, him₂⟩
          have hfc : f.card = k := (directProd G H).edge_card f hfd
          have hinj₁ : Set.InjOn Prod.fst (f : Set (V × W)) :=
            Finset.card_image_iff.mp (by rw [him₁, G.edge_card e₁ he₁G, hfc])
          have hinj₂ : Set.InjOn Prod.snd (f : Set (V × W)) :=
            Finset.card_image_iff.mp (by rw [him₂, H.edge_card e₂ he₂H, hfc])
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by rw [Finset.card_erase_of_mem hpf, hfc]⟩, ?_, ?_⟩
          · ext u; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, ne_eq, Prod.exists]
            refine ⟨fun ⟨a, b, ⟨hnep, habf⟩, hEq⟩ ↦ ?_, fun ⟨hu_ne, hue₁⟩ ↦ ?_⟩
            · subst hEq; exact ⟨fun ha ↦ hnep (hinj₁ habf hpf ha),
                him₁ ▸ Finset.mem_image.mpr ⟨(a, b), habf, rfl⟩⟩
            · obtain ⟨⟨a, b⟩, habf, rfl⟩ := Finset.mem_image.mp (him₁.symm ▸ hue₁)
              exact ⟨a, b, ⟨fun hEq ↦ hu_ne (congrArg Prod.fst hEq), habf⟩, rfl⟩
          · ext w; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, ne_eq, Prod.exists]
            refine ⟨fun ⟨a, b, ⟨hnep, habf⟩, hEq⟩ ↦ ?_, fun ⟨hw_ne, hwe₂⟩ ↦ ?_⟩
            · subst hEq; exact ⟨fun hb ↦ hnep (hinj₂ habf hpf hb),
                him₂ ▸ Finset.mem_image.mpr ⟨(a, b), habf, rfl⟩⟩
            · obtain ⟨⟨a, b⟩, habf, rfl⟩ := Finset.mem_image.mp (him₂.symm ▸ hwe₂)
              exact ⟨a, b, ⟨fun hEq ↦ hw_ne (congrArg Prod.snd hEq), habf⟩, rfl⟩)
        (fun f₁ hf₁ f₂ hf₂ hEq ↦ by
          rw [← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hf₁).1).2,
            ← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hf₂).1).2, hEq])
        (fun f' hf' ↦ by
          rcases Finset.mem_filter.mp hf' with ⟨hf'k, hf'₁, hf'₂⟩
          have hf'c : f'.card = k - 1 := (Finset.mem_powersetCard.mp hf'k).2
          have hpf' : p ∉ f' := fun h ↦ by
            have hp₁' : p.1 ∈ Prod.fst '' (f' : Set (V × W)) := ⟨p, Finset.mem_coe.mpr h, rfl⟩
            exact (Finset.mem_erase.mp (Finset.mem_coe.mp (hf'₁ ▸ hp₁'))).1 rfl
          have him₁ : (insert p f').image Prod.fst = e₁ := by
            rw [← Finset.coe_inj]; simp only [Finset.coe_image, Finset.coe_insert,
              Set.image_insert_eq, hf'₁, Finset.coe_erase, Set.insert_sdiff_singleton,
              Set.insert_eq_of_mem hp₁]
          have him₂ : (insert p f').image Prod.snd = e₂ := by
            rw [← Finset.coe_inj]; simp only [Finset.coe_image, Finset.coe_insert,
              Set.image_insert_eq, hf'₂, Finset.coe_erase, Set.insert_sdiff_singleton,
              Set.insert_eq_of_mem hp₂]
          have hins_mem : insert p f' ∈ (directProd G H).edges := by
            rw [mem_directProd_edges_iff, Finset.card_insert_of_notMem hpf', hf'c,
              show k - 1 + 1 = k by omega, ← Finset.coe_image, him₁, ← Finset.coe_image, him₂]
            exact ⟨rfl, G.coe_mem_toHypergraph_edgeSet.mpr he₁G,
              H.coe_mem_toHypergraph_edgeSet.mpr he₂H⟩
          exact ⟨insert p f', Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hins_mem, Finset.mem_insert_self p f'⟩,
             Prod.ext him₁ him₂⟩, Finset.erase_insert hpf'⟩)
    rw [hbij]; exact card_fiber_directProd he₁c he₂c
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product, smul_eq_mul]
  dsimp [incG, incH]; ring

/-- Primal-graph tensor product adjacency (`2 ≤ k`): `p, q : V × W` are adjacent in
`(directProd G H).toHypergraph.primalGraph` iff `p.1` is adjacent to `q.1` in
`G.toHypergraph.primalGraph` and `p.2` is adjacent to `q.2` in `H.toHypergraph.primalGraph`. -/
theorem primalGraph_directProd_adj_iff [Fintype V] [Fintype W] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (H : TauCeti.UniformHypergraph k W) (p q : V × W) :
    (directProd G H).toHypergraph.primalGraph.Adj p q ↔
      G.toHypergraph.primalGraph.Adj p.1 q.1 ∧ H.toHypergraph.primalGraph.Adj p.2 q.2 := by
  classical
  simp only [Hypergraph.primalGraph_adj]
  constructor
  · rintro ⟨hpq, f', hf', hpf', hqf'⟩
    rcases (directProd G H).toHypergraph_edgeSet ▸ hf' with ⟨f, hf, rfl⟩
    rcases mem_directProd_edges_iff.mp hf with ⟨hfc, hfG, hfH⟩
    rcases G.toHypergraph_edgeSet ▸ hfG with ⟨e₁, he₁, he₁eq⟩
    rcases H.toHypergraph_edgeSet ▸ hfH with ⟨e₂, he₂, he₂eq⟩
    have hinj₁ : Set.InjOn Prod.fst (f : Set (V × W)) := Finset.card_image_iff.mp <| by
      have hc : (f.image Prod.fst : Set V) = (e₁ : Set V) := by simpa using he₁eq.symm
      rw [Finset.coe_inj.mp hc, G.edge_card e₁ he₁, hfc]
    have hinj₂ : Set.InjOn Prod.snd (f : Set (V × W)) := Finset.card_image_iff.mp <| by
      have hc : (f.image Prod.snd : Set W) = (e₂ : Set W) := by simpa using he₂eq.symm
      rw [Finset.coe_inj.mp hc, H.edge_card e₂ he₂, hfc]
    exact ⟨⟨fun h1 ↦ hpq (hinj₁ hpf' hqf' h1),
        ⟨Prod.fst '' (f : Set (V × W)), hfG, ⟨p, hpf', rfl⟩, ⟨q, hqf', rfl⟩⟩⟩,
      ⟨fun h2 ↦ hpq (hinj₂ hpf' hqf' h2),
        ⟨Prod.snd '' (f : Set (V × W)), hfH, ⟨p, hpf', rfl⟩, ⟨q, hqf', rfl⟩⟩⟩⟩
  · rintro ⟨⟨hpq₁, e₁', he₁', hp₁, hq₁⟩, ⟨hpq₂, e₂', he₂', hp₂, hq₂⟩⟩
    rcases G.toHypergraph_edgeSet ▸ he₁' with ⟨e₁, he₁, rfl⟩
    rcases H.toHypergraph_edgeSet ▸ he₂' with ⟨e₂, he₂, rfl⟩
    have hp₁' : p.1 ∈ e₁ := hp₁; have hq₁' : q.1 ∈ e₁ := hq₁
    have hp₂' : p.2 ∈ e₂ := hp₂; have hq₂' : q.2 ∈ e₂ := hq₂
    let r₁ : Finset V := (e₁.erase p.1).erase q.1
    let r₂ : Finset W := (e₂.erase p.2).erase q.2
    have hr₁c : r₁.card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq₁.symm, hq₁'⟩),
        Finset.card_erase_of_mem hp₁', G.edge_card e₁ he₁]; omega
    have hr₂c : r₂.card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq₂.symm, hq₂'⟩),
        Finset.card_erase_of_mem hp₂', H.edge_card e₂ he₂]; omega
    let τ : r₁ ≃ r₂ := Fintype.equivOfCardEq (by simp [hr₁c, hr₂c])
    let f₀ : Finset (V × W) := graphOfEquiv τ
    have hpf₀ : p ∉ f₀ := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp ((mem_graphOfEquiv_iff τ).mp h).choose).2).1 rfl
    have hqf₀ : q ∉ f₀ := fun h ↦
      (Finset.mem_erase.mp ((mem_graphOfEquiv_iff τ).mp h).choose).1 rfl
    have hpq_ne : p ≠ q := fun h ↦ hpq₁ (congrArg Prod.fst h)
    let f : Finset (V × W) := insert p (insert q f₀)
    have hfc : f.card = k := by
      dsimp [f]; rw [Finset.card_insert_of_notMem (by simp [hpq_ne, hpf₀]),
        Finset.card_insert_of_notMem hqf₀, card_graphOfEquiv τ, hr₁c]; omega
    have hf₁ : Prod.fst '' (f : Set (V × W)) = (e₁ : Set V) := by
      dsimp [f, f₀, r₁]
      rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq,
        fst_image_graphOfEquiv τ, Finset.coe_erase, Finset.coe_erase, Set.insert_sdiff_singleton,
        Set.insert_eq_of_mem (Set.mem_sdiff_singleton.mpr ⟨hq₁', hpq₁.symm⟩),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp₁']
    have hf₂ : Prod.snd '' (f : Set (V × W)) = (e₂ : Set W) := by
      dsimp [f, f₀, r₂]
      rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq,
        snd_image_graphOfEquiv τ, Finset.coe_erase, Finset.coe_erase, Set.insert_sdiff_singleton,
        Set.insert_eq_of_mem (Set.mem_sdiff_singleton.mpr ⟨hq₂', hpq₂.symm⟩),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp₂']
    have hf_mem : f ∈ (directProd G H).edges := by
      rw [mem_directProd_edges_iff, hf₁, hf₂]
      exact ⟨hfc, G.coe_mem_toHypergraph_edgeSet.mpr he₁, H.coe_mem_toHypergraph_edgeSet.mpr he₂⟩
    exact ⟨hpq_ne, (f : Set (V × W)), (directProd G H).coe_mem_toHypergraph_edgeSet.mpr hf_mem,
      by simp [f], by simp [f]⟩

/-- Kronecker product identity for the degree diagonal tensor (`1 ≤ k`):
`𝒟(G × H) = (k - 1)! • (𝒟(G) ⊗ 𝒟(H))`. -/
theorem degTensor_directProd [Fintype V] [Fintype W] (hk : 1 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (H : TauCeti.UniformHypergraph k W) :
    (directProd G H).toHypergraph.degTensor k =
      ((k - 1).factorial : ℝ) •
        Hypermatrix.kronecker (G.toHypergraph.degTensor k) (H.toHypergraph.degTensor k) := by
  classical
  have hk0 : 0 < k := hk
  funext m
  rw [Hypergraph.degTensor_apply_of_pos hk0, Pi.smul_apply, smul_eq_mul,
    Hypermatrix.kronecker_apply, Hypergraph.degTensor_apply_of_pos hk0,
    Hypergraph.degTensor_apply_of_pos hk0]
  have hall_iff : (∀ j : Fin k, m j = m ⟨0, hk0⟩) ↔
      (∀ j : Fin k, (m j).1 = (m ⟨0, hk0⟩).1) ∧ (∀ j : Fin k, (m j).2 = (m ⟨0, hk0⟩).2) :=
    ⟨fun h ↦ ⟨fun j ↦ congrArg Prod.fst (h j), fun j ↦ congrArg Prod.snd (h j)⟩,
     fun ⟨h1, h2⟩ j ↦ Prod.ext (h1 j) (h2 j)⟩
  by_cases hall : ∀ j : Fin k, m j = m ⟨0, hk0⟩
  · rcases hall_iff.mp hall with ⟨h1, h2⟩
    have h1' : ∀ j : Fin k, (Prod.fst ∘ m) j = (Prod.fst ∘ m) ⟨0, hk0⟩ := h1
    have h2' : ∀ j : Fin k, (Prod.snd ∘ m) j = (Prod.snd ∘ m) ⟨0, hk0⟩ := h2
    rw [ite_eq_left hall, ite_eq_left h1', ite_eq_left h2', degree_directProd hk G H]
    simp only [Function.comp_apply]; push_cast; ring
  · have hnot : ¬ ((∀ j : Fin k, (m j).1 = (m ⟨0, hk0⟩).1) ∧
        (∀ j : Fin k, (m j).2 = (m ⟨0, hk0⟩).2)) := fun h ↦ hall (hall_iff.mpr h)
    by_cases h1 : ∀ j : Fin k, (m j).1 = (m ⟨0, hk0⟩).1
    · have h2 : ¬ ∀ j : Fin k, (m j).2 = (m ⟨0, hk0⟩).2 := fun h2 ↦ hnot ⟨h1, h2⟩
      simp [Function.comp_apply, hall, h1, h2]
    · simp [Function.comp_apply, hall, h1]

/-- Shao's Kronecker product identity for the Cooper–Dutle adjacency tensor:
`𝒜(G × H) = (k - 1)! • (𝒜(G) ⊗ 𝒜(H))`. -/
theorem adjTensor_directProd [Fintype V] [Fintype W]
    (G : TauCeti.UniformHypergraph k V) (H : TauCeti.UniformHypergraph k W) :
    (directProd G H).toHypergraph.adjTensor k =
      ((k - 1).factorial : ℝ) •
        Hypermatrix.kronecker (G.toHypergraph.adjTensor k) (H.toHypergraph.adjTensor k) := by
  classical
  have hfact_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  funext m
  rw [Hypergraph.adjTensor_apply, Pi.smul_apply, smul_eq_mul, Hypermatrix.kronecker_apply,
    Hypergraph.adjTensor_apply, Hypergraph.adjTensor_apply, range_mem_directProd_edgeSet_iff]
  by_cases hmG : Set.range (Prod.fst ∘ m) ∈ E(G.toHypergraph)
  · by_cases hmH : Set.range (Prod.snd ∘ m) ∈ E(H.toHypergraph)
    · simp only [hmG, hmH, and_self, ↓reduceIte]; field_simp [hfact_ne]
    · simp [hmG, hmH]
  · simp [hmG]

/-- Kronecker difference formula for the Laplacian tensor of `directProd G H` (`1 ≤ k`):
`ℒ(G × H) = (k - 1)! • (𝒟(G) ⊗ 𝒟(H) - 𝒜(G) ⊗ 𝒜(H))`. -/
theorem lapTensor_directProd [Fintype V] [Fintype W] (hk : 1 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (H : TauCeti.UniformHypergraph k W) :
    (directProd G H).toHypergraph.lapTensor k =
      ((k - 1).factorial : ℝ) •
        (Hypermatrix.kronecker (G.toHypergraph.degTensor k) (H.toHypergraph.degTensor k) -
          Hypermatrix.kronecker (G.toHypergraph.adjTensor k) (H.toHypergraph.adjTensor k)) := by
  rw [Hypergraph.lapTensor_def, degTensor_directProd hk, adjTensor_directProd, smul_sub]

/-- Four-term Kronecker decomposition of `ℒ(G × H)` (`1 ≤ k`) in terms of `ℒ(G) ⊗ ℒ(H)`. -/
theorem lapTensor_directProd_decomp [Fintype V] [Fintype W] (hk : 1 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (H : TauCeti.UniformHypergraph k W) :
    (directProd G H).toHypergraph.lapTensor k =
      ((k - 1).factorial : ℝ) •
        (Hypermatrix.kronecker (G.toHypergraph.lapTensor k) (H.toHypergraph.lapTensor k) -
          (2 : ℝ) • Hypermatrix.kronecker (G.toHypergraph.adjTensor k)
            (H.toHypergraph.adjTensor k) +
          Hypermatrix.kronecker (G.toHypergraph.adjTensor k) (H.toHypergraph.degTensor k) +
          Hypermatrix.kronecker (G.toHypergraph.degTensor k) (H.toHypergraph.adjTensor k)) := by
  rw [lapTensor_directProd hk]; congr 1; funext m
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Hypermatrix.kronecker_apply,
    Hypergraph.lapTensor_apply]; ring

/-- Kronecker decomposition of the $\mathcal{A}_{\alpha}$-tensor of `directProd G H` (`1 ≤ k`):
`𝒜_α(G × H) = (k - 1)! • (α • (𝒟(G) ⊗ 𝒟(H)) + (1 - α) • (𝒜(G) ⊗ 𝒜(H)))`. -/
theorem alphaTensor_directProd [Fintype V] [Fintype W] (hk : 1 ≤ k) (α : ℝ)
    (G : TauCeti.UniformHypergraph k V) (H : TauCeti.UniformHypergraph k W) :
    alphaTensor α (directProd G H) =
      ((k - 1).factorial : ℝ) •
        (α • Hypermatrix.kronecker (G.toHypergraph.degTensor k) (H.toHypergraph.degTensor k) +
          (1 - α) • Hypermatrix.kronecker (G.toHypergraph.adjTensor k)
            (H.toHypergraph.adjTensor k)) := funext fun m ↦ by
  simp only [alphaTensor_apply, degTensor_directProd hk, adjTensor_directProd, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]; ring

/-- Division-free Kronecker identity expressing `𝒜_α(G × H)` via `𝒜_α(G) ⊗ 𝒜(H)` (`1 ≤ k`). -/
theorem alphaTensor_directProd_decomp [Fintype V] [Fintype W] (hk : 1 ≤ k) (α : ℝ)
    (G : TauCeti.UniformHypergraph k V) (H : TauCeti.UniformHypergraph k W) :
    alphaTensor α (directProd G H) =
      ((k - 1).factorial : ℝ) •
        (α • Hypermatrix.kronecker (G.toHypergraph.degTensor k) (H.toHypergraph.degTensor k) +
          Hypermatrix.kronecker (alphaTensor α G) (H.toHypergraph.adjTensor k) -
          α • Hypermatrix.kronecker (G.toHypergraph.degTensor k) (H.toHypergraph.adjTensor k)) := by
  rw [alphaTensor_directProd hk]; congr 1; funext m
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Hypermatrix.kronecker_apply,
    alphaTensor_apply]; ring

/-- Every fiber slice `S × {b}` in `directProd G H` is a strong independent set. -/
theorem isStrongIndepSet_directProd_fiber [Fintype V] [Fintype W]
    (G : TauCeti.UniformHypergraph k V) (H : TauCeti.UniformHypergraph k W)
    (S : Finset V) (b : W) :
    IsStrongIndepSet (directProd G H)
      (S.map ⟨fun i ↦ (i, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
  classical
  rw [isStrongIndepSet_iff_pairwise_not_adj]
  rintro p hp q hq hpq ⟨f', hf', hpf', hqf'⟩
  rcases Finset.mem_map.mp hp with ⟨i₁, _, rfl⟩
  rcases Finset.mem_map.mp hq with ⟨i₂, _, rfl⟩
  rcases (directProd G H).toHypergraph_edgeSet ▸ hf' with ⟨f, hf, rfl⟩
  rcases mem_directProd_edges_iff.mp hf with ⟨hfc, _, hfH⟩
  rcases H.toHypergraph_edgeSet ▸ hfH with ⟨e₂, he₂, he₂eq⟩
  have hinj₂ : Set.InjOn Prod.snd (f : Set (V × W)) := Finset.card_image_iff.mp <| by
    have hc : (f.image Prod.snd : Set W) = (e₂ : Set W) := by simpa using he₂eq.symm
    rw [Finset.coe_inj.mp hc, H.edge_card e₂ he₂, hfc]
  exact hpq (hinj₂ hpf' hqf' rfl)

/-- For `1 ≤ k`, `S : Finset V`, and `b : Fin k`, the fiber slice `S × {b}` in
`directProd G (complete k (Fin k))` is a strong independent set of cardinality `S.card` in which
each vertex `(i, b)` has degree `(k - 1)! * d_G(i)`. -/
theorem isStrongIndepSet_prod_singleton [Fintype V] (hk : 1 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (S : Finset V) (b : Fin k) :
    let emb : V ↪ V × Fin k := ⟨fun i ↦ (i, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    IsStrongIndepSet (directProd G (TauCeti.UniformHypergraph.complete k (Fin k))) (S.map emb) ∧
      (S.map emb).card = S.card ∧
      ∀ i : V,
        (directProd G (TauCeti.UniformHypergraph.complete k (Fin k))).toHypergraph.degree (i, b) =
          (k - 1).factorial * G.toHypergraph.degree i := by
  refine ⟨isStrongIndepSet_directProd_fiber G _ S b, Finset.card_map _, fun i ↦ ?_⟩
  rw [degree_directProd hk, degree_complete hk b]
  simp [Fintype.card_fin]

end DirectProduct

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section NonVacuityWitnesses

/-- Concrete connected non-regular `3`-uniform hypergraph on `Fin 4` with edges `{0, 1, 2}` and
`{0, 1, 3}`: vertices `0, 1` have degree `2`, vertices `2, 3` have degree `1`, `{2, 3}` is a
strong independent set and `{0, 1}` is a vertex cut. -/
def tightTwoEdgeWitness : TauCeti.UniformHypergraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {0, 1, 3}}
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide

/-- Positive and negative witnesses on `Fin 4` separating `IsStrongIndepSet`, `IsWeakIndepSet`,
`IsCliqueSet`, and `IsVertexCut` on `tightTwoEdgeWitness`. -/
theorem tightTwoEdgeWitness_properties :
    tightTwoEdgeWitness.toHypergraph.IsConnected ∧
      IsStrongIndepSet tightTwoEdgeWitness {2, 3} ∧
      ¬ IsStrongIndepSet tightTwoEdgeWitness {0, 1} ∧
      IsWeakIndepSet tightTwoEdgeWitness {0, 2, 3} ∧
      ¬ IsWeakIndepSet tightTwoEdgeWitness {0, 1, 2} ∧
      IsCliqueSet tightTwoEdgeWitness {0, 1, 2} ∧
      IsVertexCut tightTwoEdgeWitness {0, 1} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Hypergraph.isConnected_def]
    refine ⟨⟨0, by simp⟩, fun u _ v _ ↦ ?_⟩
    have he₁ : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∈
        E(tightTwoEdgeWitness.toHypergraph) :=
      tightTwoEdgeWitness.coe_mem_toHypergraph_edgeSet.mpr (by simp [tightTwoEdgeWitness])
    have he₂ : (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) ∈
        E(tightTwoEdgeWitness.toHypergraph) :=
      tightTwoEdgeWitness.coe_mem_toHypergraph_edgeSet.mpr (by simp [tightTwoEdgeWitness])
    fin_cases u <;> fin_cases v
    · exact .refl (by simp)
    · exact .of_mem_edgeSet he₁ (by simp) (by simp)
    · exact .of_mem_edgeSet he₁ (by simp) (by simp)
    · exact .of_mem_edgeSet he₂ (by simp) (by simp)
    · exact .of_mem_edgeSet he₁ (by simp) (by simp)
    · exact .refl (by simp)
    · exact .of_mem_edgeSet he₁ (by simp) (by simp)
    · exact .of_mem_edgeSet he₂ (by simp) (by simp)
    · exact .of_mem_edgeSet he₁ (by simp) (by simp)
    · exact .of_mem_edgeSet he₁ (by simp) (by simp)
    · exact .refl (by simp)
    · exact (Hypergraph.VertReachable.of_mem_edgeSet he₁ (u := 2) (v := 0) (by simp)
        (by simp)).trans (.of_mem_edgeSet he₂ (by simp) (by simp))
    · exact .of_mem_edgeSet he₂ (by simp) (by simp)
    · exact .of_mem_edgeSet he₂ (by simp) (by simp)
    · exact (Hypergraph.VertReachable.of_mem_edgeSet he₂ (u := 3) (v := 0) (by simp)
        (by simp)).trans (.of_mem_edgeSet he₁ (by simp) (by simp))
    · exact .refl (by simp)
  · rw [isStrongIndepSet_pair_iff_not_adj (by decide)]
    rintro ⟨e', he', h2, h3⟩
    rcases tightTwoEdgeWitness.toHypergraph_edgeSet ▸ he' with ⟨e, he, rfl⟩
    simp only [tightTwoEdgeWitness, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp at h2 h3
  · rw [isStrongIndepSet_pair_iff_not_adj (by decide), not_not]
    exact ⟨({0, 1, 2} : Finset (Fin 4)),
      tightTwoEdgeWitness.coe_mem_toHypergraph_edgeSet.mpr (by simp [tightTwoEdgeWitness]),
      by simp, by simp⟩
  · intro e he hsub
    simp only [tightTwoEdgeWitness, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · have h1 := hsub (by simp : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))); simp at h1
    · have h1 := hsub (by simp : (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4))); simp at h1
  · intro h
    exact h {0, 1, 2} (by simp [tightTwoEdgeWitness]) Finset.Subset.rfl
  · intro e heS hec
    have hcard3 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    have heEq : e = {0, 1, 2} := Finset.eq_of_subset_of_card_le heS (by omega)
    simp [heEq, tightTwoEdgeWitness]
  · refine ⟨⟨2, by simp⟩, fun hConn ↦ ?_⟩
    have hreach := hConn.2 (u := 2) (by simp) (v := 3) (by simp)
    obtain ⟨p⟩ := ((deleteVerts tightTwoEdgeWitness {0, 1}).vertReachable_iff_exists_walk.mp hreach)
    cases p with
    | cons f hf h2 _ _ _ =>
      rcases (mem_deleteVerts_edgeSet_iff.mp hf) with ⟨hfE, hfsub⟩
      rcases tightTwoEdgeWitness.toHypergraph_edgeSet ▸ hfE with ⟨e, he, rfl⟩
      simp only [tightTwoEdgeWitness, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · have h0 := hfsub (by simp : (0 : Fin 4) ∈ (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)))
        simp at h0
      · simp at h2

end NonVacuityWitnesses

end Papers.arxiv_2109_03507
