module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allison Beemer, Alberto Ravagnani, "The
   Curious Case of the Diamond Network", arXiv:2107.02144 (v1),
   https://arxiv.org/abs/2107.02144. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02144.SingletonCutSetErratum

/-!
# Two-Level Networks: Structure, Cut-Set Bound, and Damming Vertices

This module formalizes Definitions VI.1 and VI.3 and Theorem VI.2 (``)
from Section VI of Allison Beemer and Alberto Ravagnani, *"The Curious Case of the Diamond
Network"* (`arXiv:2107.02144v1`), on canonical `InformationTheory.AdversarialNetwork` and
`InformationTheory.RestrictedAdversary` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_02144.intermediateVertices`,
  `Papers.arxiv_2107_02144.IsTwoLevelNetwork`:
  intermediate vertices `V \ ({S} ∪ T)` and two-level communication networks `N = (G, S, {T})`
  in which every directed walk from `S` to `T` has length `2` (Definition VI.1).
- `Papers.arxiv_2107_02144.IsSingleSourceNetwork.src_notMem_terminals_of_singleton`:
  derives from Definition II.1 (A)–(F) alone that no edge can leave the unique terminal `T`.
- `Papers.arxiv_2107_02144.twoLevelPartitionCut`,
  `Papers.arxiv_2107_02144.twoLevelPartitionValue`,
  `Papers.arxiv_2107_02144.twoLevelCutSetBound`:
  the forward vertex cut `insert S V₁` with edge set `out(V₁) ∪ in(V₂)`, its Singleton cut
  value `∑_{v ∈ V₁} deg⁺(v) + max(0, ∑_{v ∈ V₂} deg⁻(v) - 2t)`, and the minimum over all
  2-partitions `(V₁, V₂)` of the intermediate vertices.
- `Papers.arxiv_2107_02144.IsTwoLevelNetwork.oneShotCapacity_le_twoLevelPartitionValue`,
  `Papers.arxiv_2107_02144.IsTwoLevelNetwork.oneShotCapacity_le_twoLevelCutSetBound`,
  `Papers.arxiv_2107_02144.IsTwoLevelNetwork.twoLevelCutSetBound_le_singletonCutValue`:
  Theorem VI.2 (``) via `AdversarialNetwork.singleton_cut_set_bound`
  and optimality of 2-partition cuts among all disconnecting edge sets.
- `Papers.arxiv_2107_02144.IsDamming`,
  `Papers.arxiv_2107_02144.isDamming_one_iff`,
  `Papers.arxiv_2107_02144.nonDammingHighVertices`,
  `Papers.arxiv_2107_02144.nonDammingLowVertices`,
  `Papers.arxiv_2107_02144.twoLevelCutSetBound_eq_of_no_damming`:
  damming intermediate vertices (Definition VI.3) and minimization of `twoLevelCutSetBound` at
  `V₁* = {v | deg⁻(v) ≥ deg⁺(v) + 2t}` when no intermediate vertex is damming.

## Source correspondence

- Section VI (``, `BR.tex` lines 573–655): Definition VI.1, Theorem VI.2
  (``), Definition VI.3, and the non-damming cut-set minimization step
  of Theorem VI.4 (``).
-/

public section

namespace Papers.arxiv_2107_02144

open InformationTheory DirectedMultigraph
open scoped BigOperators

private theorem sum_inter_add_sum_sdiff {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℕ) : (∑ x ∈ s ∩ t, f x) + (∑ x ∈ s \ t, f x) = ∑ x ∈ s, f x := by
  have hdisj : Disjoint (s ∩ t) (s \ t) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₂).2 (Finset.mem_inter.mp h₁).2
  have hunion : (s ∩ t) ∪ (s \ t) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [← Finset.sum_union hdisj, hunion]

private theorem exists_walk_two_edges_of_length_two {V E : Type*} {G : DirectedMultigraph V E}
    {T : Finset E} :
    ∀ {u w : V} (p : G.DirectedWalk T u w), p.length = 2 →
      ∃ (v : V) (e₁ e₂ : E),
        e₁ ∈ T ∧ G.src e₁ = u ∧ G.tgt e₁ = v ∧
        e₂ ∈ T ∧ G.src e₂ = v ∧ G.tgt e₂ = w ∧
        walkEdges p = [e₁, e₂]
  | _, _, .nil _, h => by simp at h
  | _, _, .cons _ _ _ _ (.nil _), h => by simp at h
  | _, _, .cons e₁ he₁ hs₁ ht₁ (.cons e₂ he₂ hs₂ ht₂ (.nil _)), _ =>
    ⟨_, e₁, e₂, he₁, hs₁, ht₁, he₂, hs₂, ht₂, rfl⟩
  | _, _, .cons _ _ _ _ (.cons _ _ _ _ (.cons _ _ _ _ _)), h => by
    simp only [DirectedWalk.length_cons] at h; omega

/-! ### Intermediate vertices and Definition VI.1: Two-level networks -/

/-- The finite set `V \ ({S} ∪ T)` of intermediate vertices of an `AdversarialNetwork`. -/
def intermediateVertices {V E : Type*} [Fintype V] [DecidableEq V]
    (N : AdversarialNetwork V E) : Finset V :=
  Finset.univ.filter (fun v ↦ v ≠ N.source ∧ v ∉ N.terminals)

@[simp, grind =] theorem mem_intermediateVertices {V E : Type*} [Fintype V] [DecidableEq V]
    (N : AdversarialNetwork V E) (v : V) :
    v ∈ intermediateVertices N ↔ v ≠ N.source ∧ v ∉ N.terminals := by
  simp [intermediateVertices]

theorem IsSingleSourceNetwork.isAcyclic {V E : Type*} [Fintype E]
    {N : AdversarialNetwork V E} (hN : IsSingleSourceNetwork N) :
    N.graph.IsAcyclic :=
  ((isSingleSourceNetwork_def N).mp hN).1

/-- In any single-source network with a single terminal `N.terminals = {T}`, no edge leaves `T`.
This follows directly from Definition II.1 (A)–(F) without any extra structure field. -/
theorem IsSingleSourceNetwork.src_notMem_terminals_of_singleton {V E : Type*} [Fintype E]
    {N : AdversarialNetwork V E} (hN : IsSingleSourceNetwork N) {T : V}
    (hT : N.terminals = {T}) (e : E) : N.graph.src e ∉ N.terminals := by
  intro hsrc
  rw [hT, Finset.mem_singleton] at hsrc
  have htgt_ne_S : N.graph.tgt e ≠ N.source := hN.tgt_ne_source e
  by_cases htgt_T : N.graph.tgt e ∈ N.terminals
  · rw [hT, Finset.mem_singleton] at htgt_T
    have hcyc : Relation.TransGen (fun x y ↦ ∃ e' : E, N.graph.src e' = x ∧ N.graph.tgt e' = y)
        T T := Relation.TransGen.single ⟨e, hsrc, htgt_T⟩
    exact (isAcyclic_iff N.graph).mp hN.isAcyclic T hcyc
  · obtain ⟨_, t, ht, hreach⟩ :=
      ((isSingleSourceNetwork_def N).mp hN).2.2.2.2 (N.graph.tgt e) htgt_ne_S htgt_T
    rw [hT, Finset.mem_singleton] at ht
    rw [ht] at hreach
    have hstep : Relation.TransGen (fun x y ↦ ∃ e' : E, N.graph.src e' = x ∧ N.graph.tgt e' = y)
        T (N.graph.tgt e) := Relation.TransGen.single ⟨e, hsrc, rfl⟩
    rw [reachesIn_def] at hreach
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hreach with heq | htr
    · exact htgt_T (by rw [← heq, hT]; exact Finset.mem_singleton_self T)
    · have hlift : ∀ {u v : V},
          Relation.TransGen (fun x y ↦ ∃ e' ∈ Finset.univ, N.graph.src e' = x ∧ N.graph.tgt e' = y)
            u v →
          Relation.TransGen (fun x y ↦ ∃ e' : E, N.graph.src e' = x ∧ N.graph.tgt e' = y) u v := by
        intro u v h
        induction h with
        | single h1 => rcases h1 with ⟨e', _, hs, ht⟩; exact Relation.TransGen.single ⟨e', hs, ht⟩
        | tail _ h2 ih => rcases h2 with ⟨e', _, hs, ht⟩; exact ih.tail ⟨e', hs, ht⟩
      exact (isAcyclic_iff N.graph).mp hN.isAcyclic T (hstep.trans (hlift htr))

/-- A network `N` is a two-level network with terminal `T` (Definition VI.1) if `N.terminals = {T}`
and every directed walk from `N.source` to `T` has length `2`. -/
def IsTwoLevelNetwork {V E : Type*} [Fintype E] (N : AdversarialNetwork V E) (T : V) : Prop :=
  N.terminals = {T} ∧ ∀ p : N.graph.DirectedWalk Finset.univ N.source T, p.length = 2

@[simp, grind =] theorem isTwoLevelNetwork_def {V E : Type*} [Fintype E]
    (N : AdversarialNetwork V E) (T : V) :
    IsTwoLevelNetwork N T ↔
      N.terminals = {T} ∧ ∀ p : N.graph.DirectedWalk Finset.univ N.source T, p.length = 2 := by
  rfl

namespace IsTwoLevelNetwork

section BasicStructure

variable {V E : Type*} [Fintype E] {N : AdversarialNetwork V E} {T : V}

theorem terminals_eq (h2 : IsTwoLevelNetwork N T) : N.terminals = {T} :=
  ((isTwoLevelNetwork_def N T).mp h2).1

theorem terminal_mem (h2 : IsTwoLevelNetwork N T) : T ∈ N.terminals := by
  rw [h2.terminals_eq]; exact Finset.mem_singleton_self T

theorem source_ne_terminal (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T) :
    N.source ≠ T :=
  fun h ↦ ((isSingleSourceNetwork_def N).mp hN).2.2.1 (h ▸ h2.terminal_mem)

theorem src_notMem_terminals (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T) (e : E) :
    N.graph.src e ∉ N.terminals :=
  hN.src_notMem_terminals_of_singleton h2.1 e

theorem not_src_eq_source_and_tgt_eq_terminal (h2 : IsTwoLevelNetwork N T) (e : E) :
    ¬ (N.graph.src e = N.source ∧ N.graph.tgt e = T) := by
  rintro ⟨hsrc, hdst⟩
  have hlen := h2.2 (.cons e (Finset.mem_univ e) hsrc hdst (.nil T))
  simp only [DirectedWalk.length_cons, DirectedWalk.length_nil] at hlen
  omega

theorem disjoint_outEdges_source_inEdges_terminal [DecidableEq V]
    (h2 : IsTwoLevelNetwork N T) :
    Disjoint (N.graph.outEdges N.source) (N.graph.inEdges T) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [N.graph.mem_outEdges] at he₁
  rw [N.graph.mem_inEdges] at he₂
  exact h2.not_src_eq_source_and_tgt_eq_terminal e ⟨he₁, he₂⟩

end BasicStructure

section Structure

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
variable {N : AdversarialNetwork V E} {T : V}

theorem mem_intermediateVertices_iff (h2 : IsTwoLevelNetwork N T) (v : V) :
    v ∈ intermediateVertices N ↔ v ≠ N.source ∧ v ≠ T := by
  rw [mem_intermediateVertices, h2.1, Finset.mem_singleton]

theorem intermediate_walks (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T) {v : V}
    (hv : v ∈ intermediateVertices N) :
    Nonempty (N.graph.DirectedWalk Finset.univ N.source v) ∧
      Nonempty (N.graph.DirectedWalk Finset.univ v T) := by
  rcases (mem_intermediateVertices N v).mp hv with ⟨hvS, hvT⟩
  rcases ((isSingleSourceNetwork_def N).mp hN).2.2.2.2 v hvS hvT with ⟨hr₁, t, ht, hr₂⟩
  rw [h2.1, Finset.mem_singleton] at ht
  subst ht
  exact ⟨(N.graph.reachesIn_iff_nonempty_directedWalk Finset.univ N.source v).mp hr₁,
    (N.graph.reachesIn_iff_nonempty_directedWalk Finset.univ v t).mp hr₂⟩

theorem length_eq_one_of_directedWalk_source (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {v : V} (hv : v ∈ intermediateVertices N)
    (p : N.graph.DirectedWalk Finset.univ N.source v) : p.length = 1 := by
  rcases (h2.mem_intermediateVertices_iff v).mp hv with ⟨hvS, hvT⟩
  rcases (h2.intermediate_walks hN hv).2 with ⟨q⟩
  have hp_pos : 1 ≤ p.length := by
    cases p with
    | nil => exact (hvS rfl).elim
    | cons _ _ _ _ _ => simp only [DirectedWalk.length_cons]; omega
  have hq_pos : 1 ≤ q.length := by
    cases q with
    | nil => exact (hvT rfl).elim
    | cons _ _ _ _ _ => simp only [DirectedWalk.length_cons]; omega
  have hlen := h2.2 (p.append q)
  rw [DirectedWalk.length_append] at hlen
  omega

theorem length_eq_one_of_directedWalk_terminal (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {v : V} (hv : v ∈ intermediateVertices N)
    (p : N.graph.DirectedWalk Finset.univ v T) : p.length = 1 := by
  rcases (h2.intermediate_walks hN hv).1 with ⟨q⟩
  have hq_len := h2.length_eq_one_of_directedWalk_source hN hv q
  have hlen := h2.2 (q.append p)
  rw [DirectedWalk.length_append] at hlen
  omega

theorem src_eq_source_of_mem_inEdges (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {v : V} (hv : v ∈ intermediateVertices N)
    {e : E} (he : e ∈ N.graph.inEdges v) : N.graph.src e = N.source := by
  have hdst : N.graph.tgt e = v := (N.graph.mem_inEdges v e).mp he
  have hr := (reachesIn_def _ _ _ _).mp (hN.reaches_from_source (N.graph.src e))
  rcases Relation.ReflTransGen.cases_head hr with hEq | ⟨w, ⟨e₀, _, hs₀, ht₀⟩, hrest⟩
  · exact hEq.symm
  · exfalso
    have hq_reach : N.graph.ReachesIn Finset.univ w (N.graph.src e) :=
      (reachesIn_def _ _ _ _).mpr hrest
    rcases (N.graph.reachesIn_iff_nonempty_directedWalk Finset.univ w (N.graph.src e)).mp
      hq_reach with ⟨q⟩
    have hlen := h2.length_eq_one_of_directedWalk_source hN hv
      (.cons e₀ (Finset.mem_univ e₀) hs₀ ht₀
        (q.append (.cons e (Finset.mem_univ e) rfl hdst (.nil v))))
    rw [DirectedWalk.length_cons, DirectedWalk.length_append, DirectedWalk.length_cons,
      DirectedWalk.length_nil] at hlen
    omega

theorem tgt_eq_terminal_of_mem_outEdges (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {v : V} (hv : v ∈ intermediateVertices N)
    {e : E} (he : e ∈ N.graph.outEdges v) : N.graph.tgt e = T := by
  have hsrc : N.graph.src e = v := (N.graph.mem_outEdges v e).mp he
  by_contra hne
  have hdst_inter : N.graph.tgt e ∈ intermediateVertices N := by
    rw [h2.mem_intermediateVertices_iff]
    exact ⟨hN.tgt_ne_source e, hne⟩
  rcases (h2.intermediate_walks hN hdst_inter).2 with ⟨q⟩
  have hq_len := h2.length_eq_one_of_directedWalk_terminal hN hdst_inter q
  have hlen := h2.length_eq_one_of_directedWalk_terminal hN hv
    (.cons e (Finset.mem_univ e) hsrc rfl q)
  simp only [DirectedWalk.length_cons] at hlen
  omega

theorem edge_dichotomy (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T) (e : E) :
    (N.graph.src e = N.source ∧ N.graph.tgt e ∈ intermediateVertices N) ∨
      (N.graph.src e ∈ intermediateVertices N ∧ N.graph.tgt e = T) := by
  by_cases hsrc : N.graph.src e = N.source
  · left
    refine ⟨hsrc, (h2.mem_intermediateVertices_iff (N.graph.tgt e)).mpr ⟨hN.tgt_ne_source e, ?_⟩⟩
    intro hdst
    exact h2.not_src_eq_source_and_tgt_eq_terminal e ⟨hsrc, hdst⟩
  · right
    have hsrc_inter : N.graph.src e ∈ intermediateVertices N := by
      rw [mem_intermediateVertices]
      exact ⟨hsrc, h2.src_notMem_terminals hN e⟩
    exact ⟨hsrc_inter, h2.tgt_eq_terminal_of_mem_outEdges hN hsrc_inter
      ((N.graph.mem_outEdges _ e).mpr rfl)⟩

theorem mem_outEdges_source_iff (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T)
    (e : E) : e ∈ N.graph.outEdges N.source ↔ N.graph.tgt e ∈ intermediateVertices N := by
  rw [N.graph.mem_outEdges]
  rcases h2.edge_dichotomy hN e with ⟨hsrc, hdst⟩ | ⟨hsrc_inter, hdst⟩
  · exact ⟨fun _ ↦ hdst, fun _ ↦ hsrc⟩
  · have hne_src : N.graph.src e ≠ N.source := ((mem_intermediateVertices N _).mp hsrc_inter).1
    have hnot_dst : N.graph.tgt e ∉ intermediateVertices N := by
      rw [hdst, h2.mem_intermediateVertices_iff]; simp
    exact ⟨fun h ↦ (hne_src h).elim, fun h ↦ (hnot_dst h).elim⟩

theorem mem_inEdges_terminal_iff (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T)
    (e : E) : e ∈ N.graph.inEdges T ↔ N.graph.src e ∈ intermediateVertices N := by
  rw [N.graph.mem_inEdges]
  rcases h2.edge_dichotomy hN e with ⟨hsrc, hdst_inter⟩ | ⟨hsrc_inter, hdst⟩
  · have hne_dst : N.graph.tgt e ≠ T := ((h2.mem_intermediateVertices_iff _).mp hdst_inter).2
    have hnot_src : N.graph.src e ∉ intermediateVertices N := by
      rw [hsrc, mem_intermediateVertices]; simp
    exact ⟨fun h ↦ (hne_dst h).elim, fun h ↦ (hnot_src h).elim⟩
  · exact ⟨fun _ ↦ hsrc_inter, fun _ ↦ hdst⟩

theorem outEdges_source_eq_biUnion_inEdges [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) :
    N.graph.outEdges N.source = (intermediateVertices N).biUnion N.graph.inEdges := by
  ext e
  rw [h2.mem_outEdges_source_iff hN, Finset.mem_biUnion]
  exact ⟨fun h ↦ ⟨N.graph.tgt e, h, (N.graph.mem_inEdges _ e).mpr rfl⟩,
    fun ⟨v, hv, he⟩ ↦ ((N.graph.mem_inEdges v e).mp he).symm ▸ hv⟩

theorem inEdges_terminal_eq_biUnion_outEdges [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) :
    N.graph.inEdges T = (intermediateVertices N).biUnion N.graph.outEdges := by
  ext e
  rw [h2.mem_inEdges_terminal_iff hN, Finset.mem_biUnion]
  exact ⟨fun h ↦ ⟨N.graph.src e, h, (N.graph.mem_outEdges _ e).mpr rfl⟩,
    fun ⟨v, hv, he⟩ ↦ ((N.graph.mem_outEdges v e).mp he).symm ▸ hv⟩

theorem biUnion_inEdges_subset_outEdges_source [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {S : Finset V} (hS : S ⊆ intermediateVertices N) :
    S.biUnion N.graph.inEdges ⊆ N.graph.outEdges N.source := by
  rw [h2.outEdges_source_eq_biUnion_inEdges hN]
  exact Finset.biUnion_subset_biUnion_of_subset_left N.graph.inEdges hS

theorem biUnion_outEdges_subset_inEdges_terminal [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {S : Finset V} (hS : S ⊆ intermediateVertices N) :
    S.biUnion N.graph.outEdges ⊆ N.graph.inEdges T := by
  rw [h2.inEdges_terminal_eq_biUnion_outEdges hN]
  exact Finset.biUnion_subset_biUnion_of_subset_left N.graph.outEdges hS

theorem inDeg_le_outDeg_source (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T)
    {v : V} (hv : v ∈ intermediateVertices N) :
    N.graph.indeg v ≤ N.graph.outdeg N.source := by
  apply Finset.card_le_card
  intro e he
  exact (h2.mem_outEdges_source_iff hN e).mpr (((N.graph.mem_inEdges v e).mp he) ▸ hv)

theorem exists_pair_of_directedWalk (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T)
    (p : N.graph.DirectedWalk Finset.univ N.source T) :
    ∃ (v : V) (e₁ e₂ : E),
      v ∈ intermediateVertices N ∧ e₁ ∈ N.graph.inEdges v ∧ e₂ ∈ N.graph.outEdges v ∧
        walkEdges p = [e₁, e₂] := by
  rcases exists_walk_two_edges_of_length_two p (h2.2 p) with
    ⟨v, e₁, e₂, _, hs₁, ht₁, _, hs₂, _, hp⟩
  have he₁_out : e₁ ∈ N.graph.outEdges N.source := (N.graph.mem_outEdges _ _).mpr hs₁
  have hv : v ∈ intermediateVertices N := ht₁ ▸ (h2.mem_outEdges_source_iff hN e₁).mp he₁_out
  exact ⟨v, e₁, e₂, hv, (N.graph.mem_inEdges _ _).mpr ht₁, (N.graph.mem_outEdges _ _).mpr hs₂, hp⟩

/-- Constructs the length-`2` directed walk from `N.source` to `T` passing through intermediate
vertex `v` along incoming edge `e₁` and outgoing edge `e₂`. -/
def directedWalk_pair (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T) {v : V}
    (hv : v ∈ intermediateVertices N) {e₁ e₂ : E}
    (he₁ : e₁ ∈ N.graph.inEdges v) (he₂ : e₂ ∈ N.graph.outEdges v) :
    N.graph.DirectedWalk Finset.univ N.source T :=
  .cons e₁ (Finset.mem_univ e₁) (h2.src_eq_source_of_mem_inEdges hN hv he₁)
    ((N.graph.mem_inEdges v e₁).mp he₁)
    (.cons e₂ (Finset.mem_univ e₂) ((N.graph.mem_outEdges v e₂).mp he₂)
      (h2.tgt_eq_terminal_of_mem_outEdges hN hv he₂) (.nil T))

@[simp] theorem walkEdges_directedWalk_pair (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {v : V} (hv : v ∈ intermediateVertices N) {e₁ e₂ : E}
    (he₁ : e₁ ∈ N.graph.inEdges v) (he₂ : e₂ ∈ N.graph.outEdges v) :
    walkEdges (h2.directedWalk_pair hN hv he₁ he₂) = [e₁, e₂] := by
  rfl

theorem edgePrecedes_iff (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T)
    (e₁ e₂ : E) :
    edgePrecedes N e₁ e₂ ↔
      e₁ = e₂ ∨ (N.graph.tgt e₁ ∈ intermediateVertices N ∧ N.graph.tgt e₁ = N.graph.src e₂) := by
  rw [edgePrecedes_def]
  refine or_congr_right ⟨?_, ?_⟩
  · intro hr
    rw [reachesIn_def] at hr
    rcases h2.edge_dichotomy hN e₁ with ⟨_, hdst₁⟩ | ⟨_, hdst₁⟩
    · rcases Relation.ReflTransGen.cases_head hr with heq | ⟨z, ⟨e₀, _, hs₀, ht₀⟩, hrest⟩
      · exact ⟨hdst₁, heq⟩
      · exfalso
        have hdst₀ : N.graph.tgt e₀ = T :=
          h2.tgt_eq_terminal_of_mem_outEdges hN hdst₁ ((N.graph.mem_outEdges _ _).mpr hs₀)
        have htz : T = z := hdst₀.symm.trans ht₀
        rcases Relation.ReflTransGen.cases_head hrest with hze | ⟨w, ⟨e', _, hs', _⟩, _⟩
        · exact h2.src_notMem_terminals hN e₂ ((htz.trans hze).symm ▸ h2.terminal_mem)
        · exact h2.src_notMem_terminals hN e' ((htz.trans hs'.symm).symm ▸ h2.terminal_mem)
    · exfalso
      rcases Relation.ReflTransGen.cases_head hr with heq | ⟨w, ⟨e₀, _, hs₀, _⟩, _⟩
      · exact h2.src_notMem_terminals hN e₂ ((hdst₁.symm.trans heq).symm ▸ h2.terminal_mem)
      · exact h2.src_notMem_terminals hN e₀ ((hdst₁.symm.trans hs₀.symm).symm ▸ h2.terminal_mem)
  · rintro ⟨_, hEq⟩
    rw [hEq]

end Structure

end IsTwoLevelNetwork

/-! ### Theorem VI.2: The Singleton Cut-Set Bound for Two-Level Networks -/

section CutSetBound

variable {V E : Type*} [DecidableEq V]

/-- The forward vertex subset `insert N.source V₁` associated with `V₁ ⊆ intermediateVertices N`. -/
def twoLevelPartitionVertices (N : AdversarialNetwork V E) (V₁ : Finset V) : Finset V :=
  insert N.source V₁

variable [Fintype V] [Fintype E]

/-- The edge-cut `out(V₁) ∪ in(V₂)` associated with a 2-partition `(V₁, V₂)` of
`intermediateVertices N`, where `V₂ = intermediateVertices N \ V₁`. -/
def twoLevelPartitionCut [DecidableEq E] (N : AdversarialNetwork V E) (V₁ : Finset V) : Finset E :=
  V₁.biUnion N.graph.outEdges ∪ (intermediateVertices N \ V₁).biUnion N.graph.inEdges

@[simp, grind =] theorem twoLevelPartitionCut_def [DecidableEq E]
    (N : AdversarialNetwork V E) (V₁ : Finset V) :
    twoLevelPartitionCut N V₁ =
      V₁.biUnion N.graph.outEdges ∪ (intermediateVertices N \ V₁).biUnion N.graph.inEdges := by
  rfl

/-- The Singleton cut value `∑_{v ∈ V₁} deg⁺(v) + max(0, ∑_{v ∈ V₂} deg⁻(v) - 2t)` associated
with a 2-partition `(V₁, V₂)` of `intermediateVertices N`. -/
def twoLevelPartitionValue (N : AdversarialNetwork V E) (t : ℕ) (V₁ : Finset V) : ℕ :=
  (∑ v ∈ V₁, N.graph.outdeg v) + ((∑ v ∈ intermediateVertices N \ V₁, N.graph.indeg v) - 2 * t)

@[simp, grind =] theorem twoLevelPartitionValue_def (N : AdversarialNetwork V E) (t : ℕ)
    (V₁ : Finset V) :
    twoLevelPartitionValue N t V₁ =
      (∑ v ∈ V₁, N.graph.outdeg v) +
        ((∑ v ∈ intermediateVertices N \ V₁, N.graph.indeg v) - 2 * t) := by
  rfl

/-- The minimum of `twoLevelPartitionValue N t V₁` over all subsets
`V₁ ⊆ intermediateVertices N` (i.e., all 2-partitions `(V₁, V₂)` of the intermediate
vertices). -/
def twoLevelCutSetBound (N : AdversarialNetwork V E) (t : ℕ) : ℕ :=
  ((intermediateVertices N).powerset.image (twoLevelPartitionValue N t)).min'
    ((Finset.powerset_nonempty (intermediateVertices N)).image (twoLevelPartitionValue N t))

theorem twoLevelCutSetBound_le_twoLevelPartitionValue (N : AdversarialNetwork V E) (t : ℕ)
    {V₁ : Finset V} (hV₁ : V₁ ⊆ intermediateVertices N) :
    twoLevelCutSetBound N t ≤ twoLevelPartitionValue N t V₁ := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨V₁, Finset.mem_powerset.mpr hV₁, rfl⟩

theorem exists_twoLevelPartitionValue_eq_twoLevelCutSetBound (N : AdversarialNetwork V E)
    (t : ℕ) :
    ∃ V₁ ⊆ intermediateVertices N,
      twoLevelPartitionValue N t V₁ = twoLevelCutSetBound N t := by
  have hmem := Finset.min'_mem
    ((intermediateVertices N).powerset.image (twoLevelPartitionValue N t))
    ((Finset.powerset_nonempty (intermediateVertices N)).image (twoLevelPartitionValue N t))
  rcases Finset.mem_image.mp hmem with ⟨V₁, hV₁, hEq⟩
  exact ⟨V₁, Finset.mem_powerset.mp hV₁, hEq⟩

namespace IsTwoLevelNetwork

variable {N : AdversarialNetwork V E} {T : V}

theorem isForwardCut_twoLevelPartitionVertices (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {V₁ : Finset V} (hV₁ : V₁ ⊆ intermediateVertices N) :
    N.graph.IsForwardCut N.source T (twoLevelPartitionVertices N V₁) := by
  rw [isForwardCut_iff]
  refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro hT
    rcases Finset.mem_insert.mp hT with hTS | hTV₁
    · exact h2.source_ne_terminal hN hTS.symm
    · have h := (h2.mem_intermediateVertices_iff T).mp (hV₁ hTV₁)
      exact h.2 rfl
  · intro e he
    rcases Finset.mem_insert.mp he with htgtS | htgtV₁
    · exact (hN.tgt_ne_source e htgtS).elim
    · rw [h2.src_eq_source_of_mem_inEdges hN (hV₁ htgtV₁)
        ((N.graph.mem_inEdges _ e).mpr rfl)]
      exact Finset.mem_insert_self _ _

theorem forwardCutEdges_twoLevelPartitionVertices [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {V₁ : Finset V} (hV₁ : V₁ ⊆ intermediateVertices N) :
    N.graph.forwardCutEdges (twoLevelPartitionVertices N V₁) = twoLevelPartitionCut N V₁ := by
  ext e
  rw [N.graph.mem_forwardCutEdges, twoLevelPartitionCut_def, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_biUnion]
  rcases h2.edge_dichotomy hN e with ⟨hsrc, hdst⟩ | ⟨hsrc_inter, hdst⟩
  · constructor
    · rintro ⟨_, hnot⟩
      right
      refine ⟨N.graph.tgt e, Finset.mem_sdiff.mpr ⟨hdst, fun hv₁ ↦
        hnot (Finset.mem_insert_of_mem hv₁)⟩, (N.graph.mem_inEdges _ e).mpr rfl⟩
    · rintro (⟨v, hv₁, he_out⟩ | ⟨v, hv₂, he_in⟩)
      · have hsrcv : N.graph.src e = v := (N.graph.mem_outEdges v e).mp he_out
        have hvS := ((mem_intermediateVertices N v).mp (hV₁ hv₁)).1
        exact (hvS (hsrcv ▸ hsrc)).elim
      · have hdstv : N.graph.tgt e = v := (N.graph.mem_inEdges v e).mp he_in
        refine ⟨hsrc.symm ▸ Finset.mem_insert_self _ _, fun hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with hS | hV
        · exact hN.tgt_ne_source e hS
        · exact (Finset.mem_sdiff.mp hv₂).2 (hdstv ▸ hV)
  · constructor
    · rintro ⟨hmem, _⟩
      left
      rcases Finset.mem_insert.mp hmem with hS | hv₁
      · exact (((mem_intermediateVertices N _).mp hsrc_inter).1 hS).elim
      · exact ⟨N.graph.src e, hv₁, (N.graph.mem_outEdges _ e).mpr rfl⟩
    · rintro (⟨v, hv₁, he_out⟩ | ⟨v, hv₂, he_in⟩)
      · have hsrcv : N.graph.src e = v := (N.graph.mem_outEdges v e).mp he_out
        refine ⟨Finset.mem_insert_of_mem (hsrcv ▸ hv₁), fun hmem ↦ ?_⟩
        rcases Finset.mem_insert.mp hmem with hS | hV
        · exact h2.source_ne_terminal hN (hdst ▸ hS).symm
        · exact ((h2.mem_intermediateVertices_iff T).mp (hV₁ (hdst ▸ hV))).2 rfl
      · have hdstv : N.graph.tgt e = v := (N.graph.mem_inEdges v e).mp he_in
        subst hdstv
        exact (((h2.mem_intermediateVertices_iff _).mp (Finset.mem_sdiff.mp hv₂).1).2 hdst).elim

theorem isEdgeCut_twoLevelPartitionCut [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {V₁ : Finset V} (hV₁ : V₁ ⊆ intermediateVertices N) :
    IsEdgeCut N T (twoLevelPartitionCut N V₁) := by
  rw [← h2.forwardCutEdges_twoLevelPartitionVertices hN hV₁]
  exact isEdgeCut_of_isForwardCut (h2.isForwardCut_twoLevelPartitionVertices hN hV₁)

theorem twoLevelPartitionCut_sdiff_outEdges_source [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {V₁ : Finset V} (hV₁ : V₁ ⊆ intermediateVertices N) :
    twoLevelPartitionCut N V₁ \ N.graph.outEdges N.source = V₁.biUnion N.graph.outEdges := by
  have h₁ : V₁.biUnion N.graph.outEdges ⊆ N.graph.inEdges T :=
    h2.biUnion_outEdges_subset_inEdges_terminal hN hV₁
  have h₂ : (intermediateVertices N \ V₁).biUnion N.graph.inEdges ⊆ N.graph.outEdges N.source :=
    h2.biUnion_inEdges_subset_outEdges_source hN Finset.sdiff_subset
  have hdisj := h2.disjoint_outEdges_source_inEdges_terminal
  ext e
  simp only [twoLevelPartitionCut, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hnot⟩
    · exact h
    · exact (hnot (h₂ h)).elim
  · intro h
    exact ⟨Or.inl h, fun hs ↦ Finset.disjoint_left.mp hdisj hs (h₁ h)⟩

theorem twoLevelPartitionCut_inter_outEdges_source [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {V₁ : Finset V} (hV₁ : V₁ ⊆ intermediateVertices N) :
    twoLevelPartitionCut N V₁ ∩ N.graph.outEdges N.source =
      (intermediateVertices N \ V₁).biUnion N.graph.inEdges := by
  have h₁ : V₁.biUnion N.graph.outEdges ⊆ N.graph.inEdges T :=
    h2.biUnion_outEdges_subset_inEdges_terminal hN hV₁
  have h₂ : (intermediateVertices N \ V₁).biUnion N.graph.inEdges ⊆ N.graph.outEdges N.source :=
    h2.biUnion_inEdges_subset_outEdges_source hN Finset.sdiff_subset
  have hdisj := h2.disjoint_outEdges_source_inEdges_terminal
  ext e
  simp only [twoLevelPartitionCut, Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hs⟩
    · exact (Finset.disjoint_left.mp hdisj hs (h₁ h)).elim
    · exact h
  · exact fun h ↦ ⟨Or.inr h, h₂ h⟩

theorem singletonCutValue_twoLevelPartitionCut [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {adv : RestrictedAdversary E}
    (hadv : adv.vulnerable = N.graph.outEdges N.source)
    {V₁ : Finset V} (hV₁ : V₁ ⊆ intermediateVertices N) :
    singletonCutValue adv (twoLevelPartitionCut N V₁) =
      twoLevelPartitionValue N adv.budget V₁ := by
  rw [singletonCutValue_def, hadv, h2.twoLevelPartitionCut_sdiff_outEdges_source hN hV₁,
    h2.twoLevelPartitionCut_inter_outEdges_source hN hV₁,
    card_biUnion_outEdges_graph, card_biUnion_inEdges_graph, twoLevelPartitionValue_def]

/-- **Singleton Cut-Set Bound for a 2-Partition in a Two-Level Network** (Theorem VI.2):
for `adv.vulnerable = out(S)`, `C₁(N, adv) ≤ twoLevelPartitionValue N adv.budget V₁`. -/
theorem oneShotCapacity_le_twoLevelPartitionValue [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) (A : Type*) [Fintype A] [Nonempty A]
    {adv : RestrictedAdversary E} (hadv : adv.vulnerable = N.graph.outEdges N.source)
    (hA : 2 ≤ Fintype.card A) {V₁ : Finset V} (hV₁ : V₁ ⊆ intermediateVertices N) :
    N.oneShotCapacity adv A hN.isAcyclic ≤ (twoLevelPartitionValue N adv.budget V₁ : ℝ) := by
  have hle := N.singleton_cut_set_bound adv A hN.isAcyclic hA (h2.terminal_mem)
    (h2.isForwardCut_twoLevelPartitionVertices hN hV₁)
  rw [h2.forwardCutEdges_twoLevelPartitionVertices hN hV₁] at hle
  have hval := h2.singletonCutValue_twoLevelPartitionCut hN hadv hV₁
  rw [singletonCutValue_def] at hval
  have hcast :
      ((twoLevelPartitionCut N V₁ \ adv.vulnerable).card : ℝ) +
        max (0 : ℝ) ((twoLevelPartitionCut N V₁ ∩ adv.vulnerable).card - 2 * adv.budget) =
      (twoLevelPartitionValue N adv.budget V₁ : ℝ) := by
    have hsplit : twoLevelPartitionValue N adv.budget V₁ =
        (twoLevelPartitionCut N V₁ \ adv.vulnerable).card +
          ((twoLevelPartitionCut N V₁ ∩ adv.vulnerable).card - 2 * adv.budget) := hval.symm
    rw [hsplit, Nat.cast_add]
    congr 1
    by_cases hle' : 2 * adv.budget ≤ (twoLevelPartitionCut N V₁ ∩ adv.vulnerable).card
    · have hleR : (2 : ℝ) * (adv.budget : ℝ) ≤
          ((twoLevelPartitionCut N V₁ ∩ adv.vulnerable).card : ℝ) := by
        exact_mod_cast hle'
      rw [Nat.cast_sub hle', Nat.cast_mul, Nat.cast_ofNat]
      exact max_eq_right (sub_nonneg.mpr hleR)
    · have hlt : (twoLevelPartitionCut N V₁ ∩ adv.vulnerable).card < 2 * adv.budget := by omega
      have hltR : ((twoLevelPartitionCut N V₁ ∩ adv.vulnerable).card : ℝ) <
          (2 : ℝ) * (adv.budget : ℝ) := by
        exact_mod_cast hlt
      have hnonpos :
          ((twoLevelPartitionCut N V₁ ∩ adv.vulnerable).card : ℝ) - 2 * (adv.budget : ℝ) ≤ 0 := by
        linarith
      rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero]
      exact max_eq_left hnonpos
  linarith

/-- **Singleton Cut-Set Bound for Two-Level Networks (Cardinality Form)**:
for `adv.vulnerable = out(S)`, `maxCodeCard ≤ |A|^{twoLevelCutSetBound N adv.budget}`. -/
theorem maxCodeCard_le_pow_twoLevelCutSetBound [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) (A : Type*) [Fintype A] [Nonempty A]
    {adv : RestrictedAdversary E} (hadv : adv.vulnerable = N.graph.outEdges N.source) :
    N.maxCodeCard adv A hN.isAcyclic ≤ (Fintype.card A) ^ (twoLevelCutSetBound N adv.budget) := by
  rcases exists_twoLevelPartitionValue_eq_twoLevelCutSetBound N adv.budget with ⟨V₁, hV₁, hEq⟩
  rcases N.exists_isUnambiguousCode_card_eq_maxCodeCard adv A hN.isAcyclic with ⟨F, C, _, hcard, hC⟩
  rw [← hcard, ← hEq, ← h2.singletonCutValue_twoLevelPartitionCut hN hadv hV₁,
    singletonCutValue_def]
  have hle := N.card_le_pow_forwardCut adv A hN.isAcyclic h2.terminal_mem
    (h2.isForwardCut_twoLevelPartitionVertices hN hV₁) hC
  rwa [h2.forwardCutEdges_twoLevelPartitionVertices hN hV₁] at hle

/-- **Theorem VI.2 (``)**:
for a two-level network where `adv` acts on up to `t` first-level edges
(`adv.vulnerable = out(S)`) and `|A| ≥ 2`,
`C₁(N, adv) ≤ min_{V₁, V₂} (∑_{v ∈ V₁} deg⁺(v) + max(0, ∑_{v ∈ V₂} deg⁻(v) - 2t))`. -/
theorem oneShotCapacity_le_twoLevelCutSetBound [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) (A : Type*) [Fintype A] [Nonempty A]
    {adv : RestrictedAdversary E} (hadv : adv.vulnerable = N.graph.outEdges N.source)
    (hA : 2 ≤ Fintype.card A) :
    N.oneShotCapacity adv A hN.isAcyclic ≤ (twoLevelCutSetBound N adv.budget : ℝ) := by
  rcases exists_twoLevelPartitionValue_eq_twoLevelCutSetBound N adv.budget with ⟨V₁, hV₁, hEq⟩
  rw [← hEq]
  exact h2.oneShotCapacity_le_twoLevelPartitionValue hN A hadv hA hV₁

theorem exists_twoLevelPartitionCut_subset_of_isDisconnectingEdgeSet [DecidableEq E]
    (hN : IsSingleSourceNetwork N) (h2 : IsTwoLevelNetwork N T) {E' : Finset E}
    (hdisc : IsDisconnectingEdgeSet N T E') :
    ∃ V₁ ⊆ intermediateVertices N, twoLevelPartitionCut N V₁ ⊆ E' := by
  let V₁ : Finset V := (intermediateVertices N).filter (fun v ↦ N.graph.outEdges v ⊆ E')
  refine ⟨V₁, Finset.filter_subset _ _, Finset.union_subset ?_ ?_⟩
  · intro e he
    rcases Finset.mem_biUnion.mp he with ⟨v, hv, he_out⟩
    exact (Finset.mem_filter.mp hv).2 he_out
  · intro e₁ he₁
    rcases Finset.mem_biUnion.mp he₁ with ⟨v, hv, he₁_in⟩
    rcases Finset.mem_sdiff.mp hv with ⟨hv_inter, hv_not⟩
    have hnot_sub : ¬ (N.graph.outEdges v ⊆ E') := fun hsub ↦
      hv_not (Finset.mem_filter.mpr ⟨hv_inter, hsub⟩)
    rcases Finset.not_subset.mp hnot_sub with ⟨e₂, he₂_out, he₂_not⟩
    have hwalk := (isDisconnectingEdgeSet_iff_forall_walk N T E').mp hdisc
      (h2.directedWalk_pair hN hv_inter he₁_in he₂_out)
    rcases hwalk with ⟨e, heE', he_mem⟩
    rw [walkEdges_directedWalk_pair] at he_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
    rcases he_mem with rfl | rfl
    · exact heE'
    · exact (he₂_not heE').elim

theorem twoLevelCutSetBound_le_singletonCutValue [DecidableEq E] (hN : IsSingleSourceNetwork N)
    (h2 : IsTwoLevelNetwork N T) {adv : RestrictedAdversary E}
    (hadv : adv.vulnerable = N.graph.outEdges N.source)
    {E' : Finset E} (hdisc : IsDisconnectingEdgeSet N T E') :
    twoLevelCutSetBound N adv.budget ≤ singletonCutValue adv E' := by
  rcases h2.exists_twoLevelPartitionCut_subset_of_isDisconnectingEdgeSet hN hdisc with
    ⟨V₁, hV₁, hsub⟩
  calc twoLevelCutSetBound N adv.budget
    _ ≤ twoLevelPartitionValue N adv.budget V₁ :=
        twoLevelCutSetBound_le_twoLevelPartitionValue N adv.budget hV₁
    _ = singletonCutValue adv (twoLevelPartitionCut N V₁) :=
        (h2.singletonCutValue_twoLevelPartitionCut hN hadv hV₁).symm
    _ ≤ singletonCutValue adv E' := singletonCutValue_mono hsub

end IsTwoLevelNetwork

end CutSetBound

/-! ### Definition VI.3: Damming Intermediate Vertices and Partition Minimization -/

section Damming

variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- An intermediate vertex `v` is **damming** for adversarial budget `t` (Definition VI.3) if
`deg⁺(v) + 1 ≤ deg⁻(v) ≤ deg⁺(v) + 2t - 1`. -/
def IsDamming (N : AdversarialNetwork V E) (t : ℕ) (v : V) : Prop :=
  N.graph.outdeg v + 1 ≤ N.graph.indeg v ∧ N.graph.indeg v ≤ N.graph.outdeg v + 2 * t - 1

@[simp, grind =] theorem isDamming_def (N : AdversarialNetwork V E) (t : ℕ) (v : V) :
    IsDamming N t v ↔
      N.graph.outdeg v + 1 ≤ N.graph.indeg v ∧ N.graph.indeg v ≤ N.graph.outdeg v + 2 * t - 1 := by
  rfl

theorem isDamming_one_iff (N : AdversarialNetwork V E) (v : V) :
    IsDamming N 1 v ↔ N.graph.indeg v = N.graph.outdeg v + 1 := by
  rw [isDamming_def]; omega

theorem not_isDamming_iff (N : AdversarialNetwork V E) (t : ℕ) (v : V) :
    ¬ IsDamming N t v ↔
      N.graph.indeg v ≤ N.graph.outdeg v ∨ N.graph.outdeg v + 2 * t ≤ N.graph.indeg v := by
  rw [isDamming_def]; omega

variable [Fintype V]

/-- The canonical high-indegree block
`V₁* = {v ∈ intermediateVertices N | deg⁺(v) + 2t ≤ deg⁻(v)}`. -/
def nonDammingHighVertices (N : AdversarialNetwork V E) (t : ℕ) : Finset V :=
  (intermediateVertices N).filter (fun v ↦ N.graph.outdeg v + 2 * t ≤ N.graph.indeg v)

@[grind =] theorem nonDammingHighVertices_def (N : AdversarialNetwork V E) (t : ℕ) :
    nonDammingHighVertices N t =
      (intermediateVertices N).filter (fun v ↦ N.graph.outdeg v + 2 * t ≤ N.graph.indeg v) := by
  rfl

@[simp, grind =] theorem mem_nonDammingHighVertices (N : AdversarialNetwork V E) (t : ℕ) (v : V) :
    v ∈ nonDammingHighVertices N t ↔
      v ∈ intermediateVertices N ∧ N.graph.outdeg v + 2 * t ≤ N.graph.indeg v := by
  simp [nonDammingHighVertices]

/-- The canonical low-indegree block
`V₂* = intermediateVertices N \ nonDammingHighVertices N t`. -/
def nonDammingLowVertices (N : AdversarialNetwork V E) (t : ℕ) : Finset V :=
  intermediateVertices N \ nonDammingHighVertices N t

@[grind =] theorem nonDammingLowVertices_def (N : AdversarialNetwork V E) (t : ℕ) :
    nonDammingLowVertices N t =
      intermediateVertices N \ nonDammingHighVertices N t := by
  rfl

@[simp, grind =] theorem mem_nonDammingLowVertices (N : AdversarialNetwork V E) (t : ℕ) (v : V) :
    v ∈ nonDammingLowVertices N t ↔
      v ∈ intermediateVertices N ∧ v ∉ nonDammingHighVertices N t := by
  simp [nonDammingLowVertices]

theorem nonDammingHighVertices_subset (N : AdversarialNetwork V E) (t : ℕ) :
    nonDammingHighVertices N t ⊆ intermediateVertices N := Finset.filter_subset _ _

theorem nonDammingLowVertices_subset (N : AdversarialNetwork V E) (t : ℕ) :
    nonDammingLowVertices N t ⊆ intermediateVertices N := Finset.sdiff_subset

theorem outDeg_add_two_mul_le_inDeg_of_mem_nonDammingHighVertices {N : AdversarialNetwork V E}
    {t : ℕ} {v : V} (hv : v ∈ nonDammingHighVertices N t) :
    N.graph.outdeg v + 2 * t ≤ N.graph.indeg v :=
  (Finset.mem_filter.mp hv).2

theorem inDeg_le_outDeg_of_mem_nonDammingLowVertices {N : AdversarialNetwork V E} {t : ℕ}
    (hnd : ∀ v ∈ intermediateVertices N, ¬ IsDamming N t v)
    {v : V} (hv : v ∈ nonDammingLowVertices N t) :
    N.graph.indeg v ≤ N.graph.outdeg v := by
  rcases Finset.mem_sdiff.mp hv with ⟨hv_inter, hv_not⟩
  have hnot_ge : ¬ (N.graph.outdeg v + 2 * t ≤ N.graph.indeg v) := fun hge ↦
    hv_not (Finset.mem_filter.mpr ⟨hv_inter, hge⟩)
  rcases (not_isDamming_iff N t v).mp (hnd v hv_inter) with hle | hge
  · exact hle
  · exact (hnot_ge hge).elim

theorem twoLevelPartitionValue_nonDammingHighVertices_le {N : AdversarialNetwork V E} {t : ℕ}
    (hnd : ∀ v ∈ intermediateVertices N, ¬ IsDamming N t v)
    {V₁ : Finset V} (hV₁ : V₁ ⊆ intermediateVertices N) :
    twoLevelPartitionValue N t (nonDammingHighVertices N t) ≤
      twoLevelPartitionValue N t V₁ := by
  let V₁s := nonDammingHighVertices N t
  let V₂s := nonDammingLowVertices N t
  let V₂ := intermediateVertices N \ V₁
  have h_inter₁ : V₁ ∩ V₁s = V₁s ∩ V₁ := Finset.inter_comm V₁ V₁s
  have h_sdiff₁ : V₁ \ V₁s = V₂s ∩ V₁ := by
    ext v; simp only [V₂s, nonDammingLowVertices, Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨fun ⟨hv, hnot⟩ ↦ ⟨⟨hV₁ hv, hnot⟩, hv⟩, fun ⟨⟨_, hnot⟩, hv⟩ ↦ ⟨hv, hnot⟩⟩
  have h_inter₂ : V₂ ∩ V₁s = V₁s \ V₁ := by
    ext v; simp only [V₂, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨_, hnot⟩, hv⟩ ↦ ⟨hv, hnot⟩,
      fun ⟨hv, hnot⟩ ↦ ⟨⟨nonDammingHighVertices_subset N t hv, hnot⟩, hv⟩⟩
  have h_sdiff₂ : V₂ \ V₁s = V₂s \ V₁ := by
    ext v; simp only [V₂, V₂s, nonDammingLowVertices, Finset.mem_sdiff]
    tauto
  have hsum_V₁s : ∑ v ∈ V₁s, N.graph.outdeg v =
      (∑ v ∈ V₁s ∩ V₁, N.graph.outdeg v) + (∑ v ∈ V₁s \ V₁, N.graph.outdeg v) :=
    (sum_inter_add_sum_sdiff V₁s V₁ N.graph.outdeg).symm
  have hsum_V₁ : ∑ v ∈ V₁, N.graph.outdeg v =
      (∑ v ∈ V₁s ∩ V₁, N.graph.outdeg v) + (∑ v ∈ V₂s ∩ V₁, N.graph.outdeg v) := by
    rw [← h_inter₁, ← h_sdiff₁]
    exact (sum_inter_add_sum_sdiff V₁ V₁s N.graph.outdeg).symm
  have hsum_V₂s : ∑ v ∈ V₂s, N.graph.indeg v =
      (∑ v ∈ V₂s ∩ V₁, N.graph.indeg v) + (∑ v ∈ V₂s \ V₁, N.graph.indeg v) :=
    (sum_inter_add_sum_sdiff V₂s V₁ N.graph.indeg).symm
  have hsum_V₂ : ∑ v ∈ V₂, N.graph.indeg v =
      (∑ v ∈ V₁s \ V₁, N.graph.indeg v) + (∑ v ∈ V₂s \ V₁, N.graph.indeg v) := by
    rw [← h_inter₂, ← h_sdiff₂]
    exact (sum_inter_add_sum_sdiff V₂ V₁s N.graph.indeg).symm
  have hC : ∑ v ∈ V₂s ∩ V₁, N.graph.indeg v ≤ ∑ v ∈ V₂s ∩ V₁, N.graph.outdeg v :=
    Finset.sum_le_sum fun v hv ↦
      inDeg_le_outDeg_of_mem_nonDammingLowVertices hnd (Finset.mem_inter.mp hv).1
  change (∑ v ∈ V₁s, N.graph.outdeg v) + ((∑ v ∈ V₂s, N.graph.indeg v) - 2 * t) ≤
    (∑ v ∈ V₁, N.graph.outdeg v) + ((∑ v ∈ V₂, N.graph.indeg v) - 2 * t)
  rw [hsum_V₁s, hsum_V₁, hsum_V₂s, hsum_V₂]
  by_cases hB : (V₁s \ V₁).Nonempty
  · rcases hB with ⟨v₀, hv₀⟩
    have hv₀_le : N.graph.outdeg v₀ + 2 * t ≤ N.graph.indeg v₀ :=
      outDeg_add_two_mul_le_inDeg_of_mem_nonDammingHighVertices (Finset.mem_sdiff.mp hv₀).1
    have herase_le : ∑ v ∈ (V₁s \ V₁).erase v₀, N.graph.outdeg v ≤
        ∑ v ∈ (V₁s \ V₁).erase v₀, N.graph.indeg v := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hge := outDeg_add_two_mul_le_inDeg_of_mem_nonDammingHighVertices
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).1
      omega
    have hsplit_out := (Finset.add_sum_erase (V₁s \ V₁) N.graph.outdeg hv₀).symm
    have hsplit_in := (Finset.add_sum_erase (V₁s \ V₁) N.graph.indeg hv₀).symm
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    rw [hB, Finset.sum_empty, Finset.sum_empty]
    omega

/-- When no intermediate vertex is damming for budget `t`, `twoLevelCutSetBound N t` is
achieved at `nonDammingHighVertices N t`. -/
theorem twoLevelCutSetBound_eq_of_no_damming (N : AdversarialNetwork V E) {t : ℕ}
    (hnd : ∀ v ∈ intermediateVertices N, ¬ IsDamming N t v) :
    twoLevelCutSetBound N t = twoLevelPartitionValue N t (nonDammingHighVertices N t) := by
  apply le_antisymm
  · exact twoLevelCutSetBound_le_twoLevelPartitionValue N t (nonDammingHighVertices_subset N t)
  · rcases exists_twoLevelPartitionValue_eq_twoLevelCutSetBound N t with ⟨V₁, hV₁, hEq⟩
    rw [← hEq]
    exact twoLevelPartitionValue_nonDammingHighVertices_le hnd hV₁

end Damming

end Papers.arxiv_2107_02144
