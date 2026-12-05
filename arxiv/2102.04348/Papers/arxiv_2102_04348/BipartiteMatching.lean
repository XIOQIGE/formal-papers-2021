module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paritosh Garg, Linus Jordan, Ola Svensson,
   "Semi-Streaming Algorithms for Submodular Matroid Intersection", arXiv:2102.04348,
   https://arxiv.org/abs/2102.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Matroid.BasisExchange
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2102_04348.Stream

import Mathlib.Tactic.Linarith

/-!
# Bipartite Matching, Incidence Partition Matroids, and Algorithm `\ref{lr}`

This module formalizes the classical local-ratio algorithm for weighted matching (`\ref{lr}`), the
bipartite incidence partition matroid characterization of matchings (bridging both
`SimpleGraph.IsMatchingSet` and `SimpleGraph.Subgraph.IsMatching`), the threshold-potential
correspondence (`\eqref{eq:adapt1}`) proving identical execution between `\ref{mlr2}` and `\ref{lr}`
on bipartite graphs, and the 4-cycle example of Figure `\ref{fig:simpleLR}`.

## Main declarations

- `Papers.arxiv_2102_04348.matchingSubgraph`, `Papers.arxiv_2102_04348.bipartiteIncMatroid`,
  `Papers.arxiv_2102_04348.isMatchingSet_iff_bipartiteIncMatroid_indep`,
  `Papers.arxiv_2102_04348.matchingSubgraph_isMatching_iff_indep`: canonical bipartite incidence
  partition matroids and equivalence between common independence, `SimpleGraph.IsMatchingSet`, and
  `SimpleGraph.Subgraph.IsMatching`.
- `Papers.arxiv_2102_04348.MatchingLRState`, `Papers.arxiv_2102_04348.endpointPotSum`,
  `Papers.arxiv_2102_04348.matchingLRStep`, `Papers.arxiv_2102_04348.runMatchingLR`: streaming
  local-ratio algorithm (`\ref{lr}`) for weighted matching.
- `Papers.arxiv_2102_04348.bipartiteIncMatroid_realThreshold_eq_pot`,
  `Papers.arxiv_2102_04348.runLocalRatioTwo_bipartite_eq_runMatchingLR`,
  `Papers.arxiv_2102_04348.fig_simpleLR_example`: equivalence between `\ref{mlr2}` and `\ref{lr}`
  on bipartite graphs (`\eqref{eq:adapt1}`) and the 4-cycle execution of Figure
  `\ref{fig:simpleLR}`.

## Source correspondence

In `arxiv.tex`:

- Algorithm `\ref{lr}` (``, lines 308–326): `Papers.arxiv_2102_04348.MatchingLRState`,
  `Papers.arxiv_2102_04348.matchingLRStep`, `Papers.arxiv_2102_04348.runMatchingLR`.
- Figure `\ref{fig:simpleLR}` (``, lines 301–306, 330–332, 419;
  `LRExampleFigure.tex`): `Papers.arxiv_2102_04348.fig_simpleLR_example`.
- Equation `\eqref{eq:adapt1}` and bipartite equivalence (lines 402–420):
  `Papers.arxiv_2102_04348.bipartiteIncMatroid`,
  `Papers.arxiv_2102_04348.isMatchingSet_iff_bipartiteIncMatroid_indep`,
  `Papers.arxiv_2102_04348.matchingSubgraph_isMatching_iff_indep`,
  `Papers.arxiv_2102_04348.bipartiteIncMatroid_realThreshold_eq_pot`,
  `Papers.arxiv_2102_04348.runLocalRatioTwo_bipartite_eq_runMatchingLR`.

## Formalization notes

- **Note 1 (`arxiv.tex`, line 386)**: Bipartite incidence matroids have no loops on `G.edgeSet`
  (`Papers.arxiv_2102_04348.notMem_bipartiteIncMatroid_closure_empty`), so the `WithTop ℝ` loop
  guard in `Papers.arxiv_2102_04348.thresholdWeight` reduces directly to
  `Papers.arxiv_2102_04348.endpointPotSum` on bipartite graphs.
- **Note 2 (`LRExampleFigure.tex:114–154`, `arxiv.tex:392–393`)**: On the rejected non-loop edge
  `e₄ = s(0, 3)`, `localRatioStep` sets `st_m.wMat 0 e₄ = 1` and `st_m.wMat 1 e₄ = 1` (with
  `st_m.gain e₄ = 0` and `e₄ ∉ st_m.accepted`), preserving `LocalRatioInvariant.rejected_spec`.
-/

@[expose] public section

namespace Papers.arxiv_2102_04348

open scoped BigOperators Function
open Set Function SimpleGraph

/-! ### 1. Bipartite Incidence Partition Matroids and Matching Equivalences -/

section BipartiteMatching

variable {V : Type*}

/-- Subgraph of `G` spanned by the graph edges belonging to `I : Set (Sym2 V)`. -/
def matchingSubgraph (G : SimpleGraph V) (I : Set (Sym2 V)) : G.Subgraph where
  verts := {v | ∃ w, s(v, w) ∈ I ∧ G.Adj v w}
  Adj u v := s(u, v) ∈ I ∧ G.Adj u v
  adj_sub h := h.2
  edge_vert {u v} h := ⟨v, h⟩
  symm := ⟨fun {u v} h ↦ ⟨by simpa [Sym2.eq_swap] using h.1, h.2.symm⟩⟩

/-- Unfolded adjacency characterization of `Papers.arxiv_2102_04348.matchingSubgraph`. -/
@[simp, grind =]
lemma matchingSubgraph_adj {G : SimpleGraph V} {I : Set (Sym2 V)} {u v : V} :
    (matchingSubgraph G I).Adj u v ↔ s(u, v) ∈ I ∧ G.Adj u v := Iff.rfl

/-- Unfolded vertex-support characterization of `Papers.arxiv_2102_04348.matchingSubgraph`. -/
@[simp, grind =]
lemma matchingSubgraph_verts {G : SimpleGraph V} {I : Set (Sym2 V)} {v : V} :
    v ∈ (matchingSubgraph G I).verts ↔ ∃ w, s(v, w) ∈ I ∧ G.Adj v w := Iff.rfl

/-- For `I ⊆ G.edgeSet`, the edge set of `matchingSubgraph G I` equals `I`. -/
@[simp]
lemma matchingSubgraph_edgeSet {G : SimpleGraph V} {I : Set (Sym2 V)} (hI : I ⊆ G.edgeSet) :
    (matchingSubgraph G I).edgeSet = I := by
  ext e
  refine e.ind fun u v ↦ ?_
  rw [Subgraph.mem_edgeSet, matchingSubgraph_adj]
  exact ⟨And.left, fun h ↦ ⟨h, hI h⟩⟩

/-- Incidence sets of distinct vertices sharing color `b` under `c : G.Coloring Bool` are
pairwise disjoint. -/
lemma bipartiteIncMatroid_pairwiseDisjoint (G : SimpleGraph V) (c : G.Coloring Bool)
    (b : Bool) :
    Pairwise (Disjoint on fun v : {v : V // c v = b} ↦ G.incidenceSet v.1) := by
  intro u v huv
  change Disjoint (G.incidenceSet u.1) (G.incidenceSet v.1)
  rw [Set.disjoint_left]
  intro e heu hev
  have huv_ne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have he_eq : e = s(u.1, v.1) := by
    obtain ⟨x, y⟩ := e
    simp only [incidenceSet, mem_ofPred_eq, Sym2.mem_iff] at heu hev
    rcases heu.2 with hxu | hyu <;> rcases hev.2 with hxv | hyv
    · exact absurd (hxu.trans hxv.symm) huv_ne
    · rw [← hxu, ← hyv]
    · rw [← hxv, ← hyu, Sym2.eq_swap]
    · exact absurd (hyu.trans hyv.symm) huv_ne
  exact c.valid (by simpa [he_eq] using heu.1) (u.2.trans v.2.symm)

/-- Bipartite incidence partition matroid on `G.edgeSet` for color class `c ⁻¹' {b}`: a set
`I ⊆ G.edgeSet` is independent iff every vertex `v` of color `b` is incident to at most one edge
in `I`. -/
def bipartiteIncMatroid (G : SimpleGraph V) (c : G.Coloring Bool) (b : Bool) :
    Matroid (Sym2 V) :=
  Matroid.partitionMatroid G.edgeSet (fun v : {v : V // c v = b} ↦ G.incidenceSet v.1)
    (fun _ ↦ 1) (bipartiteIncMatroid_pairwiseDisjoint G c b)

/-- Unfolding lemma for `Papers.arxiv_2102_04348.bipartiteIncMatroid`. -/
lemma bipartiteIncMatroid_def (G : SimpleGraph V) (c : G.Coloring Bool) (b : Bool) :
    bipartiteIncMatroid G c b =
      Matroid.partitionMatroid G.edgeSet (fun v : {v : V // c v = b} ↦ G.incidenceSet v.1)
        (fun _ ↦ 1) (bipartiteIncMatroid_pairwiseDisjoint G c b) := rfl

/-- Ground set of `Papers.arxiv_2102_04348.bipartiteIncMatroid` equals `G.edgeSet`. -/
@[simp, grind =]
lemma bipartiteIncMatroid_ground (G : SimpleGraph V) (c : G.Coloring Bool) (b : Bool) :
    (bipartiteIncMatroid G c b).E = G.edgeSet := rfl

private lemma edgeSet_subset_iUnion_incidenceSet (G : SimpleGraph V) (c : G.Coloring Bool)
    (b : Bool) :
    G.edgeSet ⊆ ⋃ v : {v : V // c v = b}, G.incidenceSet v.1 := by
  intro e he
  refine e.ind (fun u v hadj ↦ ?_) he
  have hcol : c u = b ∨ c v = b := by
    have hne : c u ≠ c v := c.valid hadj
    cases hu : c u <;> cases hv : c v <;> cases b <;> simp_all
  rcases hcol with hu | hv
  · exact mem_iUnion.mpr ⟨⟨u, hu⟩, hadj, Sym2.mem_mk_left u v⟩
  · exact mem_iUnion.mpr ⟨⟨v, hv⟩, hadj, Sym2.mem_mk_right u v⟩

/-- Independence characterization of `Papers.arxiv_2102_04348.bipartiteIncMatroid`:
`I ⊆ G.edgeSet` with at most one `I`-edge incident to each vertex of color `b`. -/
@[simp, grind =]
theorem bipartiteIncMatroid_indep_iff {G : SimpleGraph V} {c : G.Coloring Bool} {b : Bool}
    {I : Set (Sym2 V)} :
    (bipartiteIncMatroid G c b).Indep I ↔
      I ⊆ G.edgeSet ∧ ∀ v, c v = b → (I ∩ G.incidenceSet v).Subsingleton := by
  rw [bipartiteIncMatroid_def,
    Matroid.partitionMatroid_indep_iff_of_subset (edgeSet_subset_iUnion_incidenceSet G c b)]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h ⟨v, hv⟩ ↦ ?_⟩
  · simpa [Set.encard_le_one_iff_subsingleton] using h ⟨v, hv⟩
  · simpa [Set.encard_le_one_iff_subsingleton] using h v hv

/-- Every graph edge `e ∈ G.edgeSet` is a non-loop of
`Papers.arxiv_2102_04348.bipartiteIncMatroid G c b`. -/
lemma notMem_bipartiteIncMatroid_closure_empty {G : SimpleGraph V} {c : G.Coloring Bool}
    {b : Bool} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e ∉ (bipartiteIncMatroid G c b).closure ∅ := by
  intro hcl
  have hind : (bipartiteIncMatroid G c b).Indep {e} := by
    rw [bipartiteIncMatroid_indep_iff]
    exact ⟨singleton_subset_iff.mpr he, fun v _ ↦ Set.subsingleton_singleton.anti inter_subset_left⟩
  exact ((bipartiteIncMatroid G c b).empty_indep.notMem_closure_iff_of_notMem
    (notMem_empty e) he).mpr (by simpa using hind) hcl

/-- A subset `I : Set (Sym2 V)` is a matching set `G.IsMatchingSet I` if and only if it is
independent in both bipartite incidence partition matroids. -/
theorem isMatchingSet_iff_bipartiteIncMatroid_indep {G : SimpleGraph V} {c : G.Coloring Bool}
    {I : Set (Sym2 V)} :
    G.IsMatchingSet I ↔
      (bipartiteIncMatroid G c true).Indep I ∧ (bipartiteIncMatroid G c false).Indep I := by
  rw [isMatchingSet_iff, bipartiteIncMatroid_indep_iff, bipartiteIncMatroid_indep_iff]
  constructor
  · rintro ⟨hIE, hpair⟩
    refine ⟨⟨hIE, fun v _ ↦ ?_⟩, ⟨hIE, fun v _ ↦ ?_⟩⟩ <;>
    · rintro e₁ ⟨he₁I, _, hv₁⟩ e₂ ⟨he₂I, _, hv₂⟩
      by_contra hne
      exact (Set.disjoint_left.mp (hpair he₁I he₂I hne)) hv₁ hv₂
  · rintro ⟨⟨hIE, ht⟩, ⟨_, hf⟩⟩
    refine ⟨hIE, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    dsimp only
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    have hsub : (I ∩ G.incidenceSet v).Subsingleton := by
      cases hcv : c v
      · exact hf v hcv
      · exact ht v hcv
    exact hne (hsub ⟨he₁, hIE he₁, hv₁⟩ ⟨he₂, hIE he₂, hv₂⟩)

private lemma mem_edgeSet_exists_adj_mk {G : SimpleGraph V} {e : Sym2 V} {v : V}
    (he : e ∈ G.edgeSet) (hv : v ∈ e) : ∃ w, G.Adj v w ∧ e = s(v, w) := by
  obtain ⟨x, y⟩ := e
  simp only [mem_edgeSet, Sym2.mem_iff] at he hv
  rcases hv with rfl | rfl
  · exact ⟨y, he, rfl⟩
  · exact ⟨x, he.symm, Sym2.eq_swap⟩

/-- For `I ⊆ G.edgeSet`, `(matchingSubgraph G I).IsMatching` holds if and only if `I` is
independent in both `bipartiteIncMatroid G c true` and `bipartiteIncMatroid G c false`. -/
theorem matchingSubgraph_isMatching_iff_indep {G : SimpleGraph V} {c : G.Coloring Bool}
    {I : Set (Sym2 V)} (hI : I ⊆ G.edgeSet) :
    (matchingSubgraph G I).IsMatching ↔
      (bipartiteIncMatroid G c true).Indep I ∧ (bipartiteIncMatroid G c false).Indep I := by
  rw [← isMatchingSet_iff_bipartiteIncMatroid_indep (c := c), isMatchingSet_iff]
  simp only [hI, true_and]
  constructor
  · intro hm e₁ he₁ e₂ he₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨w₁, hw₁_adj, hw₁_eq⟩ := mem_edgeSet_exists_adj_mk (hI he₁) hv₁
    obtain ⟨w₂, hw₂_adj, hw₂_eq⟩ := mem_edgeSet_exists_adj_mk (hI he₂) hv₂
    have hadj₁ : (matchingSubgraph G I).Adj v w₁ := ⟨hw₁_eq ▸ he₁, hw₁_adj⟩
    have hadj₂ : (matchingSubgraph G I).Adj v w₂ := ⟨hw₂_eq ▸ he₂, hw₂_adj⟩
    have hw : w₁ = w₂ := hm.eq_of_adj_left hadj₁ hadj₂
    exact hne (by rw [hw₁_eq, hw₂_eq, hw])
  · intro hpair v ⟨w, hvwI, hvwG⟩
    refine ⟨w, ⟨hvwI, hvwG⟩, fun w' ⟨hvw'I, hvw'G⟩ ↦ ?_⟩
    by_contra hne
    have he_ne : s(v, w') ≠ s(v, w) := fun h ↦ hne (Sym2.congr_right.mp h)
    have hdisj := hpair hvw'I hvwI he_ne
    exact (Set.disjoint_left.mp hdisj) (Sym2.mem_mk_left v w') (Sym2.mem_mk_left v w)

end BipartiteMatching

/-! ### 2. Algorithm `\ref{lr}`, Bipartite Simulation (`\eqref{eq:adapt1}`), and
Figure `\ref{fig:simpleLR}` -/

section MatchingLR

variable {V : Type*}

/-- State of the classical streaming local-ratio algorithm for weighted matching. -/
@[ext]
structure MatchingLRState (V : Type*) where
  /-- Edges accepted into the stack `S`. -/
  edges : Finset (Sym2 V)
  /-- Vertex potentials `w(v)` accumulated along accepted edges. -/
  pot : V → ℝ
  /-- Gain `g(e)` assigned to accepted edges. -/
  gain : Sym2 V → ℝ

/-- Initial empty state of `Papers.arxiv_2102_04348.runMatchingLR`. -/
def MatchingLRState.empty (V : Type*) : MatchingLRState V where
  edges := ∅
  pot _ := 0
  gain _ := 0

@[simp] lemma MatchingLRState.empty_edges (V : Type*) :
    (MatchingLRState.empty V).edges = ∅ := rfl

@[simp] lemma MatchingLRState.empty_pot (V : Type*) (v : V) :
    (MatchingLRState.empty V).pot v = 0 := rfl

@[simp] lemma MatchingLRState.empty_gain (V : Type*) (e : Sym2 V) :
    (MatchingLRState.empty V).gain e = 0 := rfl

/-- Sum of endpoint potentials `pot u + pot v` of an edge `e = s(u, v) : Sym2 V`. -/
def endpointPotSum (pot : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ pot u + pot v, fun u v ↦ add_comm (pot u) (pot v)⟩ e

@[simp] lemma endpointPotSum_mk (pot : V → ℝ) (u v : V) :
    endpointPotSum pot s(u, v) = pot u + pot v := rfl

/-- Single streaming step of the classical weighted-matching local-ratio algorithm: if
`endpointPotSum st.pot e < w e`, adds `e` to `st.edges`, sets `gain e := w e - endpointPotSum`,
and adds `gain e` to both endpoints' potentials. -/
noncomputable def matchingLRStep [DecidableEq V] (w : Sym2 V → ℝ) (st : MatchingLRState V)
    (e : Sym2 V) : MatchingLRState V :=
  let _ := Classical.propDecidable (endpointPotSum st.pot e < w e)
  if endpointPotSum st.pot e < w e then
    let g_e : ℝ := w e - endpointPotSum st.pot e
    let pot' : V → ℝ := fun x ↦ if x ∈ e then st.pot x + g_e else st.pot x
    let gain' : Sym2 V → ℝ := fun x ↦ if x = e then g_e else st.gain x
    ⟨insert e st.edges, pot', gain'⟩
  else
    st

/-- Execute the classical weighted-matching local-ratio algorithm over an edge stream
`L : List (Sym2 V)`. -/
noncomputable def runMatchingLR [DecidableEq V] (w : Sym2 V → ℝ) (L : List (Sym2 V)) :
    MatchingLRState V :=
  L.foldl (matchingLRStep w) (MatchingLRState.empty V)

@[simp] lemma runMatchingLR_nil [DecidableEq V] (w : Sym2 V → ℝ) :
    runMatchingLR w [] = MatchingLRState.empty V := rfl

lemma runMatchingLR_snoc [DecidableEq V] (w : Sym2 V → ℝ) (L : List (Sym2 V)) (e : Sym2 V) :
    runMatchingLR w (L ++ [e]) = matchingLRStep w (runMatchingLR w L) e := by
  simp [runMatchingLR]

private lemma matchingLRStep_of_lt [DecidableEq V] {w : Sym2 V → ℝ} {st : MatchingLRState V}
    {e : Sym2 V} (h : endpointPotSum st.pot e < w e) :
    let g_e : ℝ := w e - endpointPotSum st.pot e
    matchingLRStep w st e =
      ⟨insert e st.edges, (fun x ↦ if x ∈ e then st.pot x + g_e else st.pot x),
        (fun x ↦ if x = e then g_e else st.gain x)⟩ := by
  dsimp only [matchingLRStep]
  split_ifs
  rfl

private lemma matchingLRStep_of_le [DecidableEq V] {w : Sym2 V → ℝ} {st : MatchingLRState V}
    {e : Sym2 V} (h : w e ≤ endpointPotSum st.pot e) :
    matchingLRStep w st e = st := by
  dsimp only [matchingLRStep]
  split_ifs with hlt
  · exact absurd h hlt.not_ge
  · rfl

private lemma edge_color_endpoint {G : SimpleGraph V} {c : G.Coloring Bool} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (b : Bool) :
    ∃! v : V, v ∈ e ∧ c v = b := by
  refine e.ind (fun x y hadj ↦ ?_) he
  have hne : c x ≠ c y := c.valid hadj
  cases hcx : c x <;> cases hcy : c y <;> cases b <;>
    simp_all only [Bool.false_eq_true, ne_eq, not_true_eq_false, not_false_eq_true]
  · refine ⟨x, ⟨Sym2.mem_mk_left x y, hcx⟩, fun z ⟨hz, hcz⟩ ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · rfl
    · exact absurd (hcz.symm.trans hcy) (by decide)
  · refine ⟨y, ⟨Sym2.mem_mk_right x y, hcy⟩, fun z ⟨hz, hcz⟩ ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact absurd (hcz.symm.trans hcx) (by decide)
    · rfl
  · refine ⟨y, ⟨Sym2.mem_mk_right x y, hcy⟩, fun z ⟨hz, hcz⟩ ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact absurd (hcz.symm.trans hcx) (by decide)
    · rfl
  · refine ⟨x, ⟨Sym2.mem_mk_left x y, hcx⟩, fun z ⟨hz, hcz⟩ ↦ ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · rfl
    · exact absurd (hcz.symm.trans hcy) (by decide)

private lemma bipartiteIncMatroid_realThreshold_of_invariant {G : SimpleGraph V}
    {c : G.Coloring Bool} {M : Fin 2 → Matroid (Sym2 V)}
    (hM0 : M 0 = bipartiteIncMatroid G c true) (hM1 : M 1 = bipartiteIncMatroid G c false)
    {w : Sym2 V → ℝ} {st_m : LocalRatioState 2 (Sym2 V)} {st_lr : MatchingLRState V}
    (hinv : LocalRatioInvariant M w 1 ⊤ st_m)
    (hpot : ∀ (b : Bool) (v : V), c v = b →
      (∀ f ∈ st_m.protectedSet (cond b 0 1), v ∈ f →
        st_m.wMat (cond b 0 1) f = st_lr.pot v) ∧
      ((∀ f ∈ st_m.protectedSet (cond b 0 1), v ∉ f) → st_lr.pot v = 0))
    {e : Sym2 V} (he : e ∈ G.edgeSet) (he_seen : e ∉ st_m.seen)
    (b : Bool) {v : V} (hve : v ∈ e) (hv : c v = b) :
    realThreshold (M (cond b 0 1)) st_m.mem (st_m.wMat (cond b 0 1)) e =
      st_lr.pot v := by
  let i : Fin 2 := cond b 0 1
  have hMi : M i = bipartiteIncMatroid G c b := by
    cases b <;> simp [i, hM0, hM1]
  have he_nl : e ∉ (M i).closure ∅ := hMi ▸ notMem_bipartiteIncMatroid_closure_empty he
  have he_nl' : e ∉ (bipartiteIncMatroid G c b).closure ∅ :=
    notMem_bipartiteIncMatroid_closure_empty he
  have he_mem : e ∉ st_m.mem :=
    fun h ↦ he_seen (hinv.accepted_subset_seen (hinv.mem_subset_accepted h))
  let T : Finset (Sym2 V) := st_m.protectedSet i
  have hT_bas :
      IsThresholdBasis (bipartiteIncMatroid G c b) st_m.mem (st_m.wMat i) T := by
    simpa [hMi] using hinv.basis_mem i
  have hT_ind : (bipartiteIncMatroid G c b).Indep (T : Set (Sym2 V)) := hT_bas.indep
  have hT_sub : T ⊆ st_m.mem := hT_bas.subset
  have heT : e ∉ T := fun h ↦ he_mem (hT_sub h)
  have hrt_eq : realThreshold (M i) st_m.mem (st_m.wMat i) e =
      realThreshold (bipartiteIncMatroid G c b) T (st_m.wMat i) e := by
    have htw := (hinv.basis_mem i).thresholdWeight_eq e
    rw [thresholdWeight_of_notMem_closure_empty _ _ he_nl,
      thresholdWeight_of_notMem_closure_empty _ _ he_nl, WithTop.coe_inj] at htw
    simpa [hMi, T] using htw
  rw [hrt_eq]
  have hpv := hpot b v hv
  have h_only_v : ∀ u, c u = b → u ∈ e → u = v := fun u hcu hue ↦
    (edge_color_endpoint he b).unique ⟨hue, hcu⟩ ⟨hve, hv⟩
  by_cases hex : ∃ f ∈ T, v ∈ f
  · obtain ⟨f, hfT, hvf⟩ := hex
    have hfE : f ∈ G.edgeSet := (bipartiteIncMatroid_indep_iff.mp hT_ind).1 hfT
    have he_ne_f : e ≠ f := fun h ↦ heT (h ▸ hfT)
    have hnot : ¬ (bipartiteIncMatroid G c b).Indep (insert e (T : Set (Sym2 V))) := by
      rw [bipartiteIncMatroid_indep_iff]
      intro ⟨_, hcap⟩
      exact he_ne_f
        ((hcap v hv) ⟨mem_insert e _, he, hve⟩ ⟨mem_insert_of_mem e hfT, hfE, hvf⟩)
    have hswap : (bipartiteIncMatroid G c b).Indep (insert e ((T : Set (Sym2 V)) \ {f})) := by
      rw [bipartiteIncMatroid_indep_iff]
      refine ⟨insert_subset he (sdiff_subset.trans (bipartiteIncMatroid_indep_iff.mp hT_ind).1),
        fun u hcu ↦ ?_⟩
      by_cases huv : u = v
      · subst huv
        rintro x ⟨hx_ins, hxE, hxu⟩ y ⟨hy_ins, hyE, hyu⟩
        have huniq :
            ∀ g ∈ insert e ((T : Set (Sym2 V)) \ {f}), g ∈ G.edgeSet → u ∈ g → g = e := by
          rintro g (rfl | ⟨hgT, hgf⟩) hgE hgu
          · rfl
          · have hgf' : g = f :=
              ((bipartiteIncMatroid_indep_iff.mp hT_ind).2 u hcu)
                ⟨hgT, hgE, hgu⟩ ⟨hfT, hfE, hvf⟩
            exact absurd hgf' hgf
        exact (huniq x hx_ins hxE hxu).trans (huniq y hy_ins hyE hyu).symm
      · rintro x ⟨hx_ins, hxE, hxu⟩ y ⟨hy_ins, hyE, hyu⟩
        have hx_ne : x ≠ e := fun hxe ↦ huv (h_only_v u hcu (hxe ▸ hxu))
        have hy_ne : y ≠ e := fun hye ↦ huv (h_only_v u hcu (hye ▸ hyu))
        have hxT : x ∈ (T : Set (Sym2 V)) := (mem_insert_iff.mp hx_ins).resolve_left hx_ne |>.1
        have hyT : y ∈ (T : Set (Sym2 V)) := (mem_insert_iff.mp hy_ins).resolve_left hy_ne |>.1
        exact ((bipartiteIncMatroid_indep_iff.mp hT_ind).2 u hcu) ⟨hxT, hxE, hxu⟩ ⟨hyT, hyE, hyu⟩
    have hT_refl : IsThresholdBasis (bipartiteIncMatroid G c b) T (st_m.wMat i) T :=
      ⟨Finset.Subset.refl T, hT_ind, fun θ _ hf ↦
        (bipartiteIncMatroid G c b).mem_closure_of_mem' hf (hT_ind.subset_ground hf.1)⟩
    have hl := isLeast_fundCircuit_swap_weights_realThreshold hT_refl
      (fun g _ ↦ hinv.wMat_nonneg i g) (bipartiteIncMatroid_ground G c b ▸ he) he_nl' heT hnot
    have hle₁ : realThreshold (bipartiteIncMatroid G c b) T (st_m.wMat i) e ≤
        st_m.wMat i f :=
      hl.2 ⟨f, hfT, hswap, rfl⟩
    have hle₂ : st_m.wMat i f ≤
        realThreshold (bipartiteIncMatroid G c b) T (st_m.wMat i) e := by
      obtain ⟨g, hgT, hswapg, hg_eq⟩ := hl.1
      by_cases hgf : g = f
      · exact (hgf ▸ hg_eq).le
      · exfalso
        have hgE : g ∈ G.edgeSet := (bipartiteIncMatroid_indep_iff.mp hT_ind).1 hgT
        have he_in : e ∈ insert e ((T : Set (Sym2 V)) \ {g}) ∩ G.incidenceSet v :=
          ⟨mem_insert e _, he, hve⟩
        have hf_in : f ∈ insert e ((T : Set (Sym2 V)) \ {g}) ∩ G.incidenceSet v :=
          ⟨mem_insert_of_mem e ⟨hfT, fun h ↦ hgf h.symm⟩, hfE, hvf⟩
        exact he_ne_f (((bipartiteIncMatroid_indep_iff.mp hswapg).2 v hv) he_in hf_in)
    exact (le_antisymm hle₁ hle₂).trans (hpv.1 f hfT hvf)
  · push Not at hex
    have hins : (bipartiteIncMatroid G c b).Indep (insert e (T : Set (Sym2 V))) := by
      rw [bipartiteIncMatroid_indep_iff]
      refine ⟨insert_subset he (bipartiteIncMatroid_indep_iff.mp hT_ind).1, fun u hcu ↦ ?_⟩
      by_cases huv : u = v
      · subst huv
        rintro x ⟨hx_ins, hxE, hxu⟩ y ⟨hy_ins, hyE, hyu⟩
        have hx_eq : x = e :=
          (mem_insert_iff.mp hx_ins).resolve_right fun hxT ↦ hex x hxT hxu
        have hy_eq : y = e :=
          (mem_insert_iff.mp hy_ins).resolve_right fun hyT ↦ hex y hyT hyu
        exact hx_eq.trans hy_eq.symm
      · rintro x ⟨hx_ins, hxE, hxu⟩ y ⟨hy_ins, hyE, hyu⟩
        have hxT : x ∈ (T : Set (Sym2 V)) :=
          (mem_insert_iff.mp hx_ins).resolve_left fun hxe ↦ huv (h_only_v u hcu (hxe ▸ hxu))
        have hyT : y ∈ (T : Set (Sym2 V)) :=
          (mem_insert_iff.mp hy_ins).resolve_left fun hye ↦ huv (h_only_v u hcu (hye ▸ hyu))
        exact ((bipartiteIncMatroid_indep_iff.mp hT_ind).2 u hcu) ⟨hxT, hxE, hxu⟩ ⟨hyT, hyE, hyu⟩
    exact (realThreshold_eq_zero_of_insert_indep heT hins).trans (hpv.2 hex).symm

/-- **Exact bipartite matching local-ratio simulation**: running `runLocalRatioTwo` on
`(bipartiteIncMatroid G c true, bipartiteIncMatroid G c false)` with `α_thr = 1, y = ⊤` yields the
exact same accepted edge set, edge gains, and threshold-basis endpoint potentials as
`runMatchingLR`. -/
theorem runLocalRatioTwo_bipartite_eq_runMatchingLR [DecidableEq V] (G : SimpleGraph V)
    (c : G.Coloring Bool) (w : Sym2 V → ℝ) {L : List (Sym2 V)}
    (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ G.edgeSet) :
    let st_m := runLocalRatioTwo (bipartiteIncMatroid G c true)
      (bipartiteIncMatroid G c false) w 1 ⊤ L
    let st_lr := runMatchingLR w L
    st_m.accepted = st_lr.edges ∧
      st_m.mem = st_lr.edges ∧
      st_m.gain = st_lr.gain ∧
      (∀ (b : Bool) (v : V), c v = b →
        (∀ f ∈ st_m.protectedSet (cond b 0 1), v ∈ f →
          st_m.wMat (cond b 0 1) f = st_lr.pot v) ∧
        ((∀ f ∈ st_m.protectedSet (cond b 0 1), v ∉ f) → st_lr.pot v = 0)) := by
  let M : Fin 2 → Matroid (Sym2 V) :=
    twoMatroids (bipartiteIncMatroid G c true) (bipartiteIncMatroid G c false)
  have hM0 : M 0 = bipartiteIncMatroid G c true := twoMatroids_zero _ _
  have hM1 : M 1 = bipartiteIncMatroid G c false := twoMatroids_one _ _
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, rfl, rfl, fun b v _ ↦ by cases b <;> simp [runLocalRatioTwo_def]⟩
  | append_singleton L e ih =>
    obtain ⟨hL_nodup, _, hdisj⟩ := List.nodup_append.mp hNodup
    have hLE_L : ∀ x ∈ L, x ∈ G.edgeSet := fun x hx ↦ hLE x (by simp [hx])
    have heL : e ∉ L := fun he ↦ hdisj e he e (by simp) rfl
    have heE : e ∈ G.edgeSet := hLE e (by simp)
    have hLE_M : ∀ i : Fin 2, ∀ x ∈ L, x ∈ (M i).E := fun i x hx ↦ by
      rcases i with ⟨_ | _ | _, hi⟩
      · simpa [hM0] using hLE_L x hx
      · simpa [hM1] using hLE_L x hx
      · omega
    have hinv₁ := runLocalRatio_invariant M w le_rfl ⊤ hL_nodup hLE_M
    set st_m := runLocalRatio M w 1 ⊤ L
    set st_lr := runMatchingLR w L
    obtain ⟨hacc, hmem, hgain, hpot⟩ := ih hL_nodup hLE_L
    change st_m.accepted = st_lr.edges at hacc
    change st_m.mem = st_lr.edges at hmem
    change st_m.gain = st_lr.gain at hgain
    change ∀ (b : Bool) (v : V), c v = b →
      (∀ f ∈ st_m.protectedSet (cond b 0 1), v ∈ f → st_m.wMat (cond b 0 1) f = st_lr.pot v) ∧
      ((∀ f ∈ st_m.protectedSet (cond b 0 1), v ∉ f) → st_lr.pot v = 0) at hpot
    have he_seen : e ∉ st_m.seen := by
      change e ∉ (runLocalRatio M w 1 ⊤ L).seen
      rw [runLocalRatio_seen, List.mem_toFinset]
      exact heL
    obtain ⟨ut, hut_mem, hut_col⟩ := (edge_color_endpoint heE true).exists
    obtain ⟨uf, huf_mem, huf_col⟩ := (edge_color_endpoint heE false).exists
    have hthr_t : realThreshold (M 0) st_m.mem (st_m.wMat 0) e = st_lr.pot ut :=
      bipartiteIncMatroid_realThreshold_of_invariant hM0 hM1 hinv₁ hpot heE he_seen true
        hut_mem hut_col
    have hthr_f : realThreshold (M 1) st_m.mem (st_m.wMat 1) e = st_lr.pot uf :=
      bipartiteIncMatroid_realThreshold_of_invariant hM0 hM1 hinv₁ hpot heE he_seen false
        huf_mem huf_col
    have he_pair : e = s(ut, uf) := by
      have hne_u : ut ≠ uf := fun h ↦ by cases hut_col.symm.trans (h ▸ huf_col)
      revert hut_mem huf_mem
      refine Sym2.ind (fun x y hx hy ↦ ?_) e
      simp only [Sym2.mem_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hne_u
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne_u
    have hsum_thr : ∑ i : Fin 2, realThreshold (M i) st_m.mem (st_m.wMat i) e =
        endpointPotSum st_lr.pot e := by
      rw [Fin.sum_univ_two, hthr_t, hthr_f, he_pair, endpointPotSum_mk]
    have hnl : ∀ i : Fin 2, e ∉ (M i).closure ∅ := fun i ↦ by
      rcases i with ⟨_ | _ | _, hi⟩
      · exact hM0 ▸ notMem_bipartiteIncMatroid_closure_empty heE
      · exact hM1 ▸ notMem_bipartiteIncMatroid_closure_empty heE
      · omega
    have hstep_m : runLocalRatioTwo (bipartiteIncMatroid G c true)
        (bipartiteIncMatroid G c false) w 1 ⊤ (L ++ [e]) =
        localRatioStep M w 1 ⊤ st_m e := by
      rw [runLocalRatioTwo_def, runLocalRatio_snoc]
    have hstep_lr : runMatchingLR w (L ++ [e]) = matchingLRStep w st_lr e :=
      runMatchingLR_snoc w L e
    rw [hstep_m, hstep_lr]
    by_cases hlt : endpointPotSum st_lr.pot e < w e
    · have hacc_m : LocalRatioAccepts M w 1 st_m e := by
        rw [localRatioAccepts_iff]
        exact ⟨hnl, by simpa [hsum_thr] using hlt⟩
      have hge_eq : w e - ∑ i, realThreshold (M i) st_m.mem (st_m.wMat i) e =
          w e - endpointPotSum st_lr.pot e := by rw [hsum_thr]
      dsimp only
      rw [localRatioStep_accepted_of_accept hacc_m,
        localRatioStep_mem_top_of_accept hacc_m, matchingLRStep_of_lt hlt]
      refine ⟨by rw [hacc], by rw [hmem], ?_, ?_⟩
      · funext x
        rw [localRatioStep_of_accept hacc_m]
        dsimp only
        rw [hge_eq, hgain]
      · intro b v hv
        let i : Fin 2 := cond b 0 1
        have hMi : M i = bipartiteIncMatroid G c b := by cases b <;> simp [i, hM0, hM1]
        have hprot_eq : (localRatioStep M w 1 ⊤ st_m e).protectedSet i =
            updateThresholdBasis (M i) (st_m.protectedSet i) (st_m.wMat i) e :=
          localRatioStep_protectedSet_of_accept hacc_m i
        have hthr_v : realThreshold (M i) st_m.mem (st_m.wMat i) e = st_lr.pot v →
            (localRatioStep M w 1 ⊤ st_m e).wMat i e =
              st_lr.pot v + (w e - endpointPotSum st_lr.pot e) := fun htv ↦ by
          rw [localRatioStep_wMat_self_of_accept hacc_m i, hge_eq, htv]
        have he_notin_prot : e ∉ st_m.protectedSet i := fun h ↦
          he_seen (hinv₁.accepted_subset_seen ((hinv₁.basis_accepted i).subset h))
        by_cases hve : v ∈ e
        · have htv : realThreshold (M i) st_m.mem (st_m.wMat i) e = st_lr.pot v := by
            cases b
            · obtain rfl : v = uf :=
                (edge_color_endpoint heE false).unique ⟨hve, hv⟩ ⟨huf_mem, huf_col⟩
              exact hthr_f
            · obtain rfl : v = ut :=
                (edge_color_endpoint heE true).unique ⟨hve, hv⟩ ⟨hut_mem, hut_col⟩
              exact hthr_t
          refine ⟨fun f hf hvf ↦ ?_, fun hall ↦ False.elim (hall e ?_ hve)⟩
          · rw [hprot_eq] at hf
            have hf_sub := updateThresholdBasis_subset_insert (M i) (st_m.protectedSet i)
              (st_m.wMat i) e hf
            rcases Finset.mem_insert.mp hf_sub with rfl | hf_old
            · simp only [hve, ↓reduceIte]
              exact hthr_v htv
            · exfalso
              have hT'_ind : (M i).Indep ((updateThresholdBasis (M i)
                  (st_m.protectedSet i) (st_m.wMat i) e : Finset (Sym2 V)) : Set (Sym2 V)) := by
                have hup := IsThresholdBasis.update_insert (hinv₁.basis_accepted i)
                  (fun g _ ↦ hinv₁.wMat_nonneg i g) (hMi ▸ heE) (hnl i)
                  (fun h ↦ he_seen (hinv₁.accepted_subset_seen h))
                  (fun g hg ↦ localRatioStep_wMat_of_ne M w 1 ⊤ st_m
                    (show g ≠ e from fun hge ↦
                      he_seen (hinv₁.accepted_subset_seen (hge ▸ hg))) i) ?_
                · exact hup.indep
                · rw [localRatioStep_wMat_self_of_accept hacc_m i,
                    ← hinv₁.realThreshold_mem_eq_accepted (hnl i)]
                  have hlt' := (localRatioAccepts_iff.mp hacc_m).2
                  rw [one_mul] at hlt'
                  have hsum_nn : 0 ≤ ∑ j, realThreshold (M j) st_m.mem (st_m.wMat j) e :=
                    Finset.sum_nonneg fun j _ ↦ realThreshold_nonneg _ _ _ _
                  linarith
              have hT'_bip : (bipartiteIncMatroid G c b).Indep ((updateThresholdBasis (M i)
                  (st_m.protectedSet i) (st_m.wMat i) e : Finset (Sym2 V)) : Set (Sym2 V)) := by
                rw [← hMi]; exact hT'_ind
              rw [bipartiteIncMatroid_indep_iff] at hT'_bip
              have hfE : f ∈ G.edgeSet := hLE_L f (by
                have hfs := hinv₁.accepted_subset_seen ((hinv₁.basis_accepted i).subset hf_old)
                change f ∈ (runLocalRatio M w 1 ⊤ L).seen at hfs
                rwa [runLocalRatio_seen, List.mem_toFinset] at hfs)
              have he_upd : e ∈ updateThresholdBasis (M i) (st_m.protectedSet i)
                  (st_m.wMat i) e :=
                mem_updateThresholdBasis_self _ _ _ _
              have hfe_eq : f = e := (hT'_bip.2 v hv)
                ⟨Finset.mem_coe.mpr hf, hfE, hvf⟩
                ⟨Finset.mem_coe.mpr he_upd, heE, hve⟩
              exact he_notin_prot (hfe_eq ▸ hf_old)
          · rw [hprot_eq]
            exact mem_updateThresholdBasis_self _ _ _ _
        · simp only [hve, ↓reduceIte]
          refine ⟨fun f hf hvf ↦ ?_, fun hall ↦ ?_⟩
          · rw [hprot_eq] at hf
            have hf_old : f ∈ st_m.protectedSet i :=
              (Finset.mem_insert.mp
                (updateThresholdBasis_subset_insert _ _ _ _ hf)).resolve_left
                  fun hfe ↦ hve (hfe ▸ hvf)
            have hne : f ≠ e := fun hfe ↦ he_notin_prot (hfe ▸ hf_old)
            rw [localRatioStep_wMat_of_ne M w 1 ⊤ st_m hne i]
            exact (hpot b v hv).1 f hf_old hvf
          · apply (hpot b v hv).2
            intro f hf hvf
            rw [hprot_eq] at hall
            have hfE : f ∈ G.edgeSet := by
              have hfs := hinv₁.accepted_subset_seen ((hinv₁.basis_accepted i).subset hf)
              change f ∈ (runLocalRatio M w 1 ⊤ L).seen at hfs
              rw [runLocalRatio_seen, List.mem_toFinset] at hfs
              exact hLE_L f hfs
            cases hrep : replacedElem? (M i) (st_m.protectedSet i) (st_m.wMat i) e with
            | none =>
              exact hall f (by
                rw [updateThresholdBasis_eq_insert_of_none hrep]
                exact Finset.mem_insert_of_mem hf) hvf
            | some g =>
              have hgf : g ≠ f := by
                rintro rfl
                have hspec := replacedElem?_eq_some_spec hrep
                have hdep := hspec.1
                have hswap := hspec.2.2.1
                rw [hMi, bipartiteIncMatroid_indep_iff] at hdep hswap
                have hT_ind := (hinv₁.basis_accepted i).indep
                rw [hMi, bipartiteIncMatroid_indep_iff] at hT_ind
                push Not at hdep
                obtain ⟨u, hcu, hnot_sub⟩ := hdep (insert_subset heE hT_ind.1)
                have huf' : u ∈ g := by
                  by_contra hu_not
                  refine hnot_sub.not_subsingleton ?_
                  rintro x ⟨hx, hxE, hxu⟩ y ⟨hy, hyE, hyu⟩
                  have hxg : x ≠ g := fun hxg ↦ hu_not (hxg ▸ hxu)
                  have hyg : y ≠ g := fun hyg ↦ hu_not (hyg ▸ hyu)
                  have hx_s : x ∈ insert e ((st_m.protectedSet i : Set (Sym2 V)) \ {g}) := by
                    rcases mem_insert_iff.mp hx with hxe | hxT
                    · exact mem_insert_iff.mpr (Or.inl hxe)
                    · exact mem_insert_of_mem e ⟨hxT, hxg⟩
                  have hy_s : y ∈ insert e ((st_m.protectedSet i : Set (Sym2 V)) \ {g}) := by
                    rcases mem_insert_iff.mp hy with hye | hyT
                    · exact mem_insert_iff.mpr (Or.inl hye)
                    · exact mem_insert_of_mem e ⟨hyT, hyg⟩
                  exact (hswap.2 u hcu) ⟨hx_s, hxE, hxu⟩ ⟨hy_s, hyE, hyu⟩
                have hue : u ∈ e := by
                  by_contra hu_not
                  refine hnot_sub.not_subsingleton ?_
                  rintro x ⟨hx, hxE, hxu⟩ y ⟨hy, hyE, hyu⟩
                  have hxT : x ∈ (st_m.protectedSet i : Set (Sym2 V)) :=
                    (mem_insert_iff.mp hx).resolve_left fun hxe ↦ hu_not (hxe ▸ hxu)
                  have hyT : y ∈ (st_m.protectedSet i : Set (Sym2 V)) :=
                    (mem_insert_iff.mp hy).resolve_left fun hye ↦ hu_not (hye ▸ hyu)
                  exact (hT_ind.2 u hcu) ⟨hxT, hxE, hxu⟩ ⟨hyT, hyE, hyu⟩
                have huv : u = v := (edge_color_endpoint hfE b).unique ⟨huf', hcu⟩ ⟨hvf, hv⟩
                exact hve (huv ▸ hue)
              exact hall f (by
                rw [updateThresholdBasis_eq_insert_erase_of_some hrep]
                exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf.symm, hf⟩)) hvf
    · have hle : w e ≤ endpointPotSum st_lr.pot e := not_lt.mp hlt
      have hnot_m : ¬ LocalRatioAccepts M w 1 st_m e := by
        rw [localRatioAccepts_iff]
        exact fun ⟨_, h1⟩ ↦ hle.not_gt (by simpa [hsum_thr] using h1)
      dsimp only
      rw [localRatioStep_accepted_of_not_accept hnot_m,
        localRatioStep_mem_of_not_accept hnot_m, matchingLRStep_of_le hle]
      refine ⟨hacc, hmem, ?_, ?_⟩
      · rw [localRatioStep_gain_of_not_accept hnot_m, hgain]
      · intro b v hv
        let i : Fin 2 := cond b 0 1
        rw [localRatioStep_protectedSet_of_not_accept hnot_m i]
        refine ⟨fun f hf hvf ↦ ?_, (hpot b v hv).2⟩
        have hne : f ≠ e := fun hfe ↦
          he_seen (hinv₁.accepted_subset_seen ((hinv₁.basis_accepted i).subset (hfe ▸ hf)))
        rw [localRatioStep_wMat_of_ne M w 1 ⊤ st_m hne i]
        exact (hpot b v hv).1 f hf hvf

/-- **Threshold-potential correspondence**: after processing duplicate-free edge stream
`L ⊆ G.edgeSet`, the threshold weight `Papers.arxiv_2102_04348.realThreshold` of any fresh
edge `e ∈ G.edgeSet \ L.toFinset` in `bipartiteIncMatroid G c b` equals the vertex potential
`pot v` from `runMatchingLR w L` at the unique endpoint `v ∈ e` of color `b`. -/
theorem bipartiteIncMatroid_realThreshold_eq_pot [DecidableEq V] (G : SimpleGraph V)
    (c : G.Coloring Bool) (w : Sym2 V → ℝ) {L : List (Sym2 V)}
    (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ G.edgeSet)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (heL : e ∉ L) (b : Bool) {v : V}
    (hve : v ∈ e) (hv : c v = b) :
    let st_m := runLocalRatioTwo (bipartiteIncMatroid G c true)
      (bipartiteIncMatroid G c false) w 1 ⊤ L
    realThreshold (bipartiteIncMatroid G c b) st_m.mem (st_m.wMat (cond b 0 1)) e =
      (runMatchingLR w L).pot v := by
  let M : Fin 2 → Matroid (Sym2 V) :=
    twoMatroids (bipartiteIncMatroid G c true) (bipartiteIncMatroid G c false)
  have hM0 : M 0 = bipartiteIncMatroid G c true := twoMatroids_zero _ _
  have hM1 : M 1 = bipartiteIncMatroid G c false := twoMatroids_one _ _
  have hLE_M : ∀ i : Fin 2, ∀ x ∈ L, x ∈ (M i).E := fun i x hx ↦ by
    rcases i with ⟨_ | _ | _, hi⟩
    · simpa [hM0] using hLE x hx
    · simpa [hM1] using hLE x hx
    · omega
  have hinv := runLocalRatio_invariant M w le_rfl ⊤ hNodup hLE_M
  have he_seen : e ∉ (runLocalRatio M w 1 ⊤ L).seen := by
    rw [runLocalRatio_seen, List.mem_toFinset]
    exact heL
  obtain ⟨_, _, _, hpot⟩ := runLocalRatioTwo_bipartite_eq_runMatchingLR G c w hNodup hLE
  have h := bipartiteIncMatroid_realThreshold_of_invariant hM0 hM1 hinv hpot he he_seen b hve hv
  cases b <;> simpa [M, hM0, hM1, runLocalRatioTwo_def] using h

/-- **Weighted 4-cycle local-ratio execution trace**: exact execution of both the bipartite
matching local-ratio algorithm and `runLocalRatioTwo` on the 4-cycle `[(0,1), (1,2), (2,3), (0,3)]`
with weights `1, 2, 2, 2`, selecting `{s(0,1), s(1,2), s(2,3)}`, producing vertex potentials
`(1, 2, 2, 1)`, bipartite matroid weights `(1,1), (1,2), (2,1)` on `e₁, e₂, e₃` and threshold
weights `(1,1)` with `gain = 0` on the rejected edge `e₄`, and finding maximum matching
`{s(0,1), s(2,3)}` of weight `3` inside `S` against the `4 / 3`-larger optimal matching
`{s(1,2), s(0,3)}` of weight `4`. -/
theorem fig_simpleLR_example :
    let cycleFour : SimpleGraph (Fin 4) :=
      { Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ }
    let cycleFourColoring : cycleFour.Coloring Bool :=
      Coloring.mk (fun i ↦ decide (i.val % 2 = 0)) fun {u v} hadj ↦ by
        rcases hadj with h | h <;> fin_cases u <;> fin_cases v <;> simp_all
    let e₁ : Sym2 (Fin 4) := s(0, 1)
    let e₂ : Sym2 (Fin 4) := s(1, 2)
    let e₃ : Sym2 (Fin 4) := s(2, 3)
    let e₄ : Sym2 (Fin 4) := s(0, 3)
    let w : Sym2 (Fin 4) → ℝ := fun e ↦ if e = e₁ then 1 else 2
    let L : List (Sym2 (Fin 4)) := [e₁, e₂, e₃, e₄]
    let st_lr := runMatchingLR w L
    let st_m := runLocalRatioTwo (bipartiteIncMatroid cycleFour cycleFourColoring true)
      (bipartiteIncMatroid cycleFour cycleFourColoring false) w 1 ⊤ L
    st_lr.edges = ({e₁, e₂, e₃} : Finset (Sym2 (Fin 4))) ∧
      st_m.accepted = ({e₁, e₂, e₃} : Finset (Sym2 (Fin 4))) ∧
      st_lr.pot 0 = 1 ∧ st_lr.pot 1 = 2 ∧ st_lr.pot 2 = 2 ∧ st_lr.pot 3 = 1 ∧
      st_lr.gain e₁ = 1 ∧ st_lr.gain e₂ = 1 ∧ st_lr.gain e₃ = 1 ∧
      st_m.wMat 0 e₁ = 1 ∧ st_m.wMat 1 e₁ = 1 ∧
      st_m.wMat 0 e₂ = 1 ∧ st_m.wMat 1 e₂ = 2 ∧
      st_m.wMat 0 e₃ = 2 ∧ st_m.wMat 1 e₃ = 1 ∧
      st_m.wMat 0 e₄ = 1 ∧ st_m.wMat 1 e₄ = 1 ∧
      st_m.gain e₄ = 0 ∧ e₄ ∉ st_m.accepted ∧
      (matchingSubgraph cycleFour ({e₁, e₃} : Set (Sym2 (Fin 4)))).IsMatching ∧
      ∑ e ∈ ({e₁, e₃} : Finset (Sym2 (Fin 4))), w e = 3 ∧
      (matchingSubgraph cycleFour ({e₂, e₄} : Set (Sym2 (Fin 4)))).IsMatching ∧
      ∑ e ∈ ({e₂, e₄} : Finset (Sym2 (Fin 4))), w e = 4 ∧
      ∀ T ⊆ st_lr.edges, (matchingSubgraph cycleFour (T : Set (Sym2 (Fin 4)))).IsMatching →
        ∑ e ∈ T, w e ≤ 3 := by
  intro cycleFour cycleFourColoring e₁ e₂ e₃ e₄ w L st_lr st_m
  have he1_ne : e₂ ≠ e₁ := by decide
  have he3_ne : e₃ ≠ e₁ := by decide
  have he4_ne : e₄ ≠ e₁ := by decide
  have hL_nodup : L.Nodup := by decide
  have he_mem : ∀ e ∈ L, e ∈ cycleFour.edgeSet := by
    intro e he
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [cycleFour, e₁, e₂, e₃, e₄]
  have hsim := runLocalRatioTwo_bipartite_eq_runMatchingLR cycleFour cycleFourColoring w
    hL_nodup he_mem
  have hstep1 : runMatchingLR w [e₁] =
      ⟨{e₁}, (fun x ↦ if x ∈ e₁ then 1 else 0), (fun x ↦ if x = e₁ then 1 else 0)⟩ := by
    rw [← List.nil_append [e₁], runMatchingLR_snoc, runMatchingLR_nil,
      matchingLRStep_of_lt (by simp [e₁, w, endpointPotSum_mk])]
    ext x <;> simp [e₁, w, endpointPotSum_mk]
  have hstep2 : runMatchingLR w [e₁, e₂] =
      ⟨{e₂, e₁}, (fun x ↦ if x ∈ e₂ then (if x ∈ e₁ then (1 : ℝ) else 0) + 1 else
          (if x ∈ e₁ then 1 else 0)),
        (fun x ↦ if x = e₂ then 1 else if x = e₁ then 1 else 0)⟩ := by
    rw [show [e₁, e₂] = [e₁] ++ [e₂] from rfl, runMatchingLR_snoc, hstep1]
    have hlt : endpointPotSum (fun x ↦ if x ∈ e₁ then (1 : ℝ) else 0) e₂ < w e₂ := by
      simp only [e₁, e₂, w, endpointPotSum_mk, Sym2.mem_iff]; norm_num [he1_ne]
    have hge : w e₂ - endpointPotSum (fun x ↦ if x ∈ e₁ then (1 : ℝ) else 0) e₂ = 1 := by
      simp only [e₁, e₂, w, endpointPotSum_mk, Sym2.mem_iff]; norm_num [he1_ne]
    rw [matchingLRStep_of_lt hlt]; ext x <;> simp [hge]
  have hstep3 : runMatchingLR w [e₁, e₂, e₃] =
      ⟨{e₃, e₂, e₁}, (fun x ↦ if x ∈ e₃ then
          ((if x ∈ e₂ then (if x ∈ e₁ then (1 : ℝ) else 0) + 1 else
            if x ∈ e₁ then 1 else 0) + 1)
          else (if x ∈ e₂ then (if x ∈ e₁ then (1 : ℝ) else 0) + 1 else
            if x ∈ e₁ then 1 else 0)),
        (fun x ↦ if x = e₃ then 1 else if x = e₂ then 1 else if x = e₁ then 1 else 0)⟩ := by
    rw [show [e₁, e₂, e₃] = [e₁, e₂] ++ [e₃] from rfl, runMatchingLR_snoc, hstep2]
    have hlt : endpointPotSum (fun x ↦ if x ∈ e₂ then
        (if x ∈ e₁ then (1 : ℝ) else 0) + 1 else (if x ∈ e₁ then 1 else 0)) e₃ < w e₃ := by
      simp only [e₁, e₂, e₃, w, endpointPotSum_mk, Sym2.mem_iff]; norm_num [he3_ne]
    have hge : w e₃ - endpointPotSum (fun x ↦ if x ∈ e₂ then
        (if x ∈ e₁ then (1 : ℝ) else 0) + 1 else (if x ∈ e₁ then 1 else 0)) e₃ = 1 := by
      simp only [e₁, e₂, e₃, w, endpointPotSum_mk, Sym2.mem_iff]; norm_num [he3_ne]
    rw [matchingLRStep_of_lt hlt]; ext x <;> simp [hge]
  have hstep4 : st_lr = runMatchingLR w [e₁, e₂, e₃] := by
    change runMatchingLR w ([e₁, e₂, e₃] ++ [e₄]) = _; rw [runMatchingLR_snoc, hstep3]
    refine matchingLRStep_of_le ?_
    simp only [e₁, e₂, e₃, e₄, w, endpointPotSum_mk, Sym2.mem_iff]; norm_num [he4_ne]
  have hedges : st_lr.edges = {e₁, e₂, e₃} := by
    rw [hstep4, hstep3]; ext x; simp [or_comm, or_assoc]
  let M : Fin 2 → Matroid (Sym2 (Fin 4)) :=
    twoMatroids (bipartiteIncMatroid cycleFour cycleFourColoring true)
      (bipartiteIncMatroid cycleFour cycleFourColoring false)
  have hnl : ∀ i : Fin 2, ∀ e ∈ L, e ∉ (M i).closure ∅ := fun i e he ↦ by
    fin_cases i <;> exact notMem_bipartiteIncMatroid_closure_empty (he_mem e he)
  have hpot_eq (P : List (Sym2 (Fin 4))) (hP : P.Nodup) (hsub : ∀ x ∈ P, x ∈ L)
      {e : Sym2 (Fin 4)} (he : e ∈ L) (heP : e ∉ P) (b : Bool) {v : Fin 4}
      (hve : v ∈ e) (hv : cycleFourColoring v = b) :
      realThreshold (M (cond b 0 1)) (runLocalRatio M w 1 ⊤ P).mem
        ((runLocalRatio M w 1 ⊤ P).wMat (cond b 0 1)) e = (runMatchingLR w P).pot v := by
    have h := bipartiteIncMatroid_realThreshold_eq_pot cycleFour cycleFourColoring w hP
      (fun x hx ↦ he_mem x (hsub x hx)) (he_mem e he) heP b hve hv
    cases b <;> simpa [M, runLocalRatioTwo_def] using h
  have hacc1 : LocalRatioAccepts M w 1 (LocalRatioState.empty 2 (Sym2 (Fin 4))) e₁ :=
    localRatioAccepts_iff.mpr ⟨fun i ↦ hnl i e₁ (by simp [L]), by simp [w, realThreshold_empty]⟩
  set st1 := runLocalRatio M w 1 ⊤ [e₁]
  have hst1 : st1 = localRatioStep M w 1 ⊤ (LocalRatioState.empty 2 _) e₁ :=
    runLocalRatio_snoc M w 1 ⊤ [] e₁
  have ht20 : realThreshold (M 0) st1.mem (st1.wMat 0) e₂ = 0 := by
    have h := hpot_eq [e₁] (by decide) (by simp [L]) (e := e₂) (by simp [L]) (by decide) true
      (Sym2.mem_mk_right 1 2) (by decide)
    simpa [st1, hstep1, e₁] using h
  have ht21 : realThreshold (M 1) st1.mem (st1.wMat 1) e₂ = 1 := by
    have h := hpot_eq [e₁] (by decide) (by simp [L]) (e := e₂) (by simp [L]) (by decide) false
      (Sym2.mem_mk_left 1 2) (by decide)
    simpa [st1, hstep1, e₁] using h
  have hacc2 : LocalRatioAccepts M w 1 st1 e₂ := localRatioAccepts_iff.mpr
    ⟨fun i ↦ hnl i e₂ (by simp [L]), by rw [Fin.sum_univ_two, ht20, ht21]; simp [w, he1_ne]⟩
  set st2 := runLocalRatio M w 1 ⊤ [e₁, e₂]
  have hst2 : st2 = localRatioStep M w 1 ⊤ st1 e₂ := runLocalRatio_snoc M w 1 ⊤ [e₁] e₂
  have ht30 : realThreshold (M 0) st2.mem (st2.wMat 0) e₃ = 1 := by
    have h := hpot_eq [e₁, e₂] (by decide) (by simp [L]) (e := e₃) (by simp [L]) (by decide) true
      (Sym2.mem_mk_left 2 3) (by decide)
    simpa [st2, hstep2, e₁, e₂] using h
  have ht31 : realThreshold (M 1) st2.mem (st2.wMat 1) e₃ = 0 := by
    have h := hpot_eq [e₁, e₂] (by decide) (by simp [L]) (e := e₃) (by simp [L]) (by decide) false
      (Sym2.mem_mk_right 2 3) (by decide)
    simpa [st2, hstep2, e₁, e₂] using h
  have hacc3 : LocalRatioAccepts M w 1 st2 e₃ := localRatioAccepts_iff.mpr
    ⟨fun i ↦ hnl i e₃ (by simp [L]), by rw [Fin.sum_univ_two, ht30, ht31]; simp [w, he3_ne]⟩
  set st3 := runLocalRatio M w 1 ⊤ [e₁, e₂, e₃]
  have hst3 : st3 = localRatioStep M w 1 ⊤ st2 e₃ := runLocalRatio_snoc M w 1 ⊤ [e₁, e₂] e₃
  have ht40 : realThreshold (M 0) st3.mem (st3.wMat 0) e₄ = 1 := by
    have h := hpot_eq [e₁, e₂, e₃] (by decide) (by simp [L]) (e := e₄) (by simp [L]) (by decide)
      true (Sym2.mem_mk_left 0 3) (by decide)
    simpa [st3, hstep3, e₁, e₂, e₃] using h
  have ht41 : realThreshold (M 1) st3.mem (st3.wMat 1) e₄ = 1 := by
    have h := hpot_eq [e₁, e₂, e₃] (by decide) (by simp [L]) (e := e₄) (by simp [L]) (by decide)
      false (Sym2.mem_mk_right 0 3) (by decide)
    simpa [st3, hstep3, e₁, e₂, e₃] using h
  have hnot4 : ¬ LocalRatioAccepts M w 1 st3 e₄ := by
    rw [localRatioAccepts_iff, not_and, not_lt]; intro _
    rw [Fin.sum_univ_two, ht40, ht41]; simp only [w, he4_ne, ↓reduceIte]; norm_num
  have hstm : st_m = localRatioStep M w 1 ⊤ st3 e₄ :=
    (runLocalRatioTwo_def _ _ _ _ _ _).trans (runLocalRatio_snoc M w 1 ⊤ [e₁, e₂, e₃] e₄)
  have hw1 (i : Fin 2) : st_m.wMat i e₁ = 1 := by
    rw [hstm, localRatioStep_wMat_of_ne _ _ _ _ _ he4_ne.symm, hst3,
      localRatioStep_wMat_of_ne _ _ _ _ _ he3_ne.symm, hst2,
      localRatioStep_wMat_of_ne _ _ _ _ _ he1_ne.symm, hst1,
      localRatioStep_wMat_self_of_accept hacc1]; simp [w, realThreshold_empty]
  have hw2 (i : Fin 2) : st_m.wMat i e₂ = if i = 0 then 1 else 2 := by
    rw [hstm, localRatioStep_wMat_of_ne _ _ _ _ _ (by decide : e₂ ≠ e₄), hst3,
      localRatioStep_wMat_of_ne _ _ _ _ _ (by decide : e₂ ≠ e₃), hst2,
      localRatioStep_wMat_self_of_accept hacc2, Fin.sum_univ_two, ht20, ht21]
    match i with
    | 0 => rw [ht20]; simp [w, he1_ne]; norm_num
    | 1 => rw [ht21]; simp [w, he1_ne]
  have hw3 (i : Fin 2) : st_m.wMat i e₃ = if i = 0 then 2 else 1 := by
    rw [hstm, localRatioStep_wMat_of_ne _ _ _ _ _ (by decide : e₃ ≠ e₄), hst3,
      localRatioStep_wMat_self_of_accept hacc3, Fin.sum_univ_two, ht30, ht31]
    match i with
    | 0 => rw [ht30]; simp [w, he3_ne]
    | 1 => rw [ht31]; simp [w, he3_ne]; norm_num
  have hw4 (i : Fin 2) : st_m.wMat i e₄ = 1 := by
    rw [hstm, localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty hnot4
      (hnl i e₄ (by simp [L]))]; fin_cases i <;> [exact ht40; exact ht41]
  have hlr_vals : st_lr.pot 0 = 1 ∧ st_lr.pot 1 = 2 ∧ st_lr.pot 2 = 2 ∧ st_lr.pot 3 = 1 ∧
      st_lr.gain e₁ = 1 ∧ st_lr.gain e₂ = 1 ∧ st_lr.gain e₃ = 1 ∧ st_m.gain e₄ = 0 := by
    have hm_gain : st_m.gain = st_lr.gain := hsim.2.2.1
    rw [hm_gain, hstep4, hstep3]
    simp [e₁, e₂, e₃, e₄]
    norm_num
  have hm13 : (matchingSubgraph cycleFour ({e₁, e₃} : Set (Sym2 (Fin 4)))).IsMatching := by
    rintro v ⟨_, hw'⟩; fin_cases v <;> simp only [e₁, e₃, mem_insert_iff, mem_singleton_iff,
      Sym2.eq_iff, Fin.isValue] at hw'
    exacts [⟨1, by simp [e₁, e₃, cycleFour], by simp [e₁, e₃, cycleFour]⟩,
      ⟨0, by simp [e₁, e₃, cycleFour], by simp [e₁, e₃, cycleFour]⟩,
      ⟨3, by simp [e₁, e₃, cycleFour], by simp [e₁, e₃, cycleFour]⟩,
      ⟨2, by simp [e₁, e₃, cycleFour], by simp [e₁, e₃, cycleFour]⟩]
  have hm24 : (matchingSubgraph cycleFour ({e₂, e₄} : Set (Sym2 (Fin 4)))).IsMatching := by
    rintro v ⟨_, hw'⟩; fin_cases v <;> simp only [e₂, e₄, mem_insert_iff, mem_singleton_iff,
      Sym2.eq_iff, Fin.isValue] at hw'
    exacts [⟨3, by simp [e₂, e₄, cycleFour], by simp [e₂, e₄, cycleFour]⟩,
      ⟨2, by simp [e₂, e₄, cycleFour], by simp [e₂, e₄, cycleFour]⟩,
      ⟨1, by simp [e₂, e₄, cycleFour], by simp [e₂, e₄, cycleFour]⟩,
      ⟨0, by simp [e₂, e₄, cycleFour], by simp [e₂, e₄, cycleFour]⟩]
  refine ⟨hedges, hsim.1.trans hedges, hlr_vals.1, hlr_vals.2.1, hlr_vals.2.2.1,
    hlr_vals.2.2.2.1, hlr_vals.2.2.2.2.1, hlr_vals.2.2.2.2.2.1, hlr_vals.2.2.2.2.2.2.1,
    hw1 0, hw1 1, by simpa using hw2 0, by simpa using hw2 1, by simpa using hw3 0,
    by simpa using hw3 1, hw4 0, hw4 1, hlr_vals.2.2.2.2.2.2.2,
    by rw [hsim.1.trans hedges]; simp only [e₁, e₂, e₃, e₄]; decide, hm13,
    by rw [Finset.sum_pair (by decide : e₁ ≠ e₃)]; simp [w, he3_ne]; norm_num, hm24,
    by rw [Finset.sum_pair (by decide : e₂ ≠ e₄)]; simp [w, he1_ne, he4_ne]; norm_num, ?_⟩
  intro T hT_sub hT_m
  have hT_sub_set : T ⊆ {e₁, e₂, e₃} := hT_sub.trans hedges.le
  have hT_E : (T : Set (Sym2 (Fin 4))) ⊆ cycleFour.edgeSet := fun e he ↦
    he_mem e (by
      rcases Finset.mem_insert.mp (hT_sub_set he) with rfl | h <;>
        [simp [L]; rcases Finset.mem_insert.mp h with rfl | h' <;> simp_all [L]])
  have hind := (matchingSubgraph_isMatching_iff_indep (c := cycleFourColoring) hT_E).mp hT_m
  have hcap1 := (bipartiteIncMatroid_indep_iff.mp hind.1).2
  have hcap0 := (bipartiteIncMatroid_indep_iff.mp hind.2).2
  have h12_not : ¬ (e₁ ∈ T ∧ e₂ ∈ T) := fun ⟨h1, h2⟩ ↦ absurd ((hcap0 1 (by decide))
    ⟨h1, he_mem e₁ (by simp [L]), Sym2.mem_mk_right 0 1⟩
    ⟨h2, he_mem e₂ (by simp [L]), Sym2.mem_mk_left 1 2⟩) (by decide)
  have h23_not : ¬ (e₂ ∈ T ∧ e₃ ∈ T) := fun ⟨h2, h3⟩ ↦ absurd ((hcap1 2 (by decide))
    ⟨h2, he_mem e₂ (by simp [L]), Sym2.mem_mk_right 1 2⟩
    ⟨h3, he_mem e₃ (by simp [L]), Sym2.mem_mk_left 2 3⟩) (by decide)
  by_cases h2 : e₂ ∈ T
  · have hT_eq : T = {e₂} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h2, fun x hx ↦ by
      rcases Finset.mem_insert.mp (hT_sub_set hx) with rfl | hx'
      · exact absurd ⟨hx, h2⟩ h12_not
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · rfl
        · exact absurd ⟨h2, Finset.mem_singleton.mp hx'' ▸ hx⟩ h23_not⟩
    rw [hT_eq, Finset.sum_singleton]; simp [w, he1_ne]; norm_num
  · have hT_sub' : T ⊆ {e₁, e₃} := fun x hx ↦ by
      rcases Finset.mem_insert.mp (hT_sub_set hx) with rfl | hx'
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact absurd hx h2
        · exact Finset.mem_insert_of_mem hx''
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hT_sub' fun x _ _ ↦ by
      change 0 ≤ (if x = e₁ then (1 : ℝ) else 2); split_ifs <;> norm_num
    rw [Finset.sum_pair (by decide : e₁ ≠ e₃)] at hle
    simpa [w, he3_ne, show (1 : ℝ) + 2 = 3 by norm_num] using hle

end MatchingLR

end Papers.arxiv_2102_04348
