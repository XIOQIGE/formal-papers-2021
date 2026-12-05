module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián Burella Pérez, Sydney Hauke, Umberto
   Lupo, Matteo Caorsi, Alberto Dassatti, "giotto-ph: A Python Library for High-Performance
   Computation of Persistent Homology of Vietoris-Rips Filtrations", arXiv:2107.05412,
   https://arxiv.org/abs/2107.05412. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Vietoris–Rips and Weighted-Graph Flag Filtrations (`arXiv:2107.05412`)

This module formalizes the foundational simplicial filtrations described in Section 1
(`main.tex:115, 117`) and Section 2.2 (`main.tex:150, 230`) of `arXiv:2107.05412`:

- Vertex- and edge-weighted undirected graphs (`WeightedGraph V`) with extended real weights in
  `WithTop ℝ`, where `⊤` encodes absent edges (`main.tex:115, 193`).
- Clique complexes of active subgraphs and the monotone **flag filtration** (`flagComplex`,
  `flagFiltration`), together with the exact simplex filtration value (`simplexFiltrationValue`).
- The **Vietoris–Rips filtration** (`vrComplex`, `vrAbstractComplex`, `vrFiltration`) of a
  metric space (`PseudoMetricSpace X`), its exact diameter characterization via `Metric.diam`,
  and its identification with the flag filtration of the distance graph `WeightedGraph.ofMetric`.
- Vertex-reweighted (DTM-style) Vietoris–Rips weighted graphs (`weightedVRGraph`,
  `main.tex:150, 230`).
- The exact simplex count of the `(D + 1)`-skeleton of a finite Vietoris–Rips complex
  (`card_vrSkeletonSimplices`) together with a counterexample (`vrSimplexCount_source_formula_ne`)
  to the off-by-one index shift in the introductory count expression at `main.tex:117`.

## Main definitions

* `Papers.arxiv_2107_05412.WeightedGraph`: undirected graph with arbitrary vertex and symmetric
  edge weights in `WithTop ℝ`.
* `Papers.arxiv_2107_05412.cliqueComplex`: clique complex on an active vertex subset of a
  `SimpleGraph`.
* `Papers.arxiv_2107_05412.WeightedGraph.flagComplex`: sublevel flag complex at threshold `t`.
* `Papers.arxiv_2107_05412.WeightedGraph.flagFiltration`: monotone flag filtration
  `WithTop ℝ →o PreAbstractSimplicialComplex V`.
* `Papers.arxiv_2107_05412.WeightedGraph.ofMetric`: distance graph of a `PseudoMetricSpace`.
* `Papers.arxiv_2107_05412.vrComplex`: Vietoris–Rips complex at scale `t : ℝ`.
* `Papers.arxiv_2107_05412.weightedVRGraph`: vertex-and-edge reweighted Vietoris–Rips graph.
* `Papers.arxiv_2107_05412.vrSkeletonSimplices`: nonempty simplices of dimension `≤ D + 1`.

## Main results

* `Papers.arxiv_2107_05412.WeightedGraph.flagComplex_eq_cliqueComplex`: the sublevel flag
  complex coincides with the clique complex of the sublevel `1`-skeleton.
* `Papers.arxiv_2107_05412.vrComplex_eq_flagComplex`: for `0 ≤ t`, the Vietoris–Rips complex
  equals the flag complex of the metric distance graph.
* `Papers.arxiv_2107_05412.mem_vrComplex_iff_diam`: nonempty simplices belong to `vrComplex X t`
  iff their metric diameter is at most `t` (`0 ≤ t`).
* `Papers.arxiv_2107_05412.card_vrSkeletonSimplices`: exact count
  `∑ k ∈ Finset.range (D + 2), (Fintype.card V).choose (k + 1)` of nonempty simplices up to
  dimension `D + 1`.
* `Papers.arxiv_2107_05412.vrSimplexCount_source_formula_ne`: counterexample to the literal
  `main.tex:117` formula `∑ k ∈ Finset.range (D + 2), n.choose k`.
-/

public section

namespace Papers.arxiv_2107_05412

universe u

/-- An undirected graph on vertex type `V` equipped with arbitrary vertex and symmetric edge
weights in `WithTop ℝ`, where `⊤` denotes an absent vertex or edge (`main.tex:115, 193`). -/
@[ext]
structure WeightedGraph (V : Type u) where
  /-- Filtration weight assigned to each vertex. -/
  vertexWeight : V → WithTop ℝ
  /-- Filtration weight assigned to each unordered pair of vertices (`⊤` for absent edges). -/
  edgeWeight : V → V → WithTop ℝ
  /-- Symmetry of edge weights. -/
  edgeWeight_symm : ∀ u v : V, edgeWeight u v = edgeWeight v u

/-- The clique (flag) simplicial complex of a simple graph `G` restricted to an `active` set of
vertices: faces are nonempty finite cliques contained in `active`. -/
def cliqueComplex {V : Type u} (G : SimpleGraph V) (active : Set V) :
    PreAbstractSimplicialComplex V where
  faces :=
    {σ : Finset V |
      σ.Nonempty ∧ (∀ v ∈ σ, v ∈ active) ∧
        ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → G.Adj u v}
  isRelLowerSet_faces := by
    intro σ hσ
    exact ⟨hσ.1, fun τ hτσ hτ =>
      ⟨hτ, fun v hv => hσ.2.1 v (hτσ hv),
        fun u hu v hv huv => hσ.2.2 u (hτσ hu) v (hτσ hv) huv⟩⟩

theorem mem_cliqueComplex_iff {V : Type u} {G : SimpleGraph V} {active : Set V} {σ : Finset V} :
    σ ∈ cliqueComplex G active ↔
      σ.Nonempty ∧ (∀ v ∈ σ, v ∈ active) ∧
        ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → G.Adj u v := by
  rfl

@[gcongr]
theorem cliqueComplex_mono {V : Type u} {G₁ G₂ : SimpleGraph V} {A₁ A₂ : Set V}
    (hG : G₁ ≤ G₂) (hA : A₁ ⊆ A₂) :
    cliqueComplex G₁ A₁ ≤ cliqueComplex G₂ A₂ := by
  intro σ hσ
  exact ⟨hσ.1, fun v hv => hA (hσ.2.1 v hv),
    fun u hu v hv huv => hG (hσ.2.2 u hu v hv huv)⟩

namespace WeightedGraph

variable {V : Type u}

/-- The active vertex set of `G` at filtration threshold `t`. -/
def activeVertices (G : WeightedGraph V) (t : WithTop ℝ) : Set V :=
  {v : V | G.vertexWeight v ≤ t}

theorem mem_activeVertices_iff (G : WeightedGraph V) (t : WithTop ℝ) (v : V) :
    v ∈ G.activeVertices t ↔ G.vertexWeight v ≤ t := by
  rfl

/-- The sublevel `1`-skeleton of a weighted graph `G` at filtration threshold `t`. -/
def flagGraph (G : WeightedGraph V) (t : WithTop ℝ) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧ G.vertexWeight u ≤ t ∧ G.vertexWeight v ≤ t ∧ G.edgeWeight u v ≤ t
  symm := ⟨fun u v h =>
    ⟨h.1.symm, h.2.2.1, h.2.1, by rw [G.edgeWeight_symm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem flagGraph_adj_iff (G : WeightedGraph V) (t : WithTop ℝ) {u v : V} :
    (G.flagGraph t).Adj u v ↔
      u ≠ v ∧ G.vertexWeight u ≤ t ∧ G.vertexWeight v ≤ t ∧ G.edgeWeight u v ≤ t := by
  rfl

@[gcongr]
theorem flagGraph_mono (G : WeightedGraph V) {s t : WithTop ℝ} (hst : s ≤ t) :
    G.flagGraph s ≤ G.flagGraph t := by
  intro u v h
  exact ⟨h.1, h.2.1.trans hst, h.2.2.1.trans hst, h.2.2.2.trans hst⟩

/-- The flag simplicial complex of a weighted graph `G` at filtration value `t`: simplices are
nonempty vertex subsets all of whose vertices and distinct vertex pairs have weight `≤ t`
(`main.tex:115`). -/
def flagComplex (G : WeightedGraph V) (t : WithTop ℝ) : PreAbstractSimplicialComplex V where
  faces :=
    {σ : Finset V |
      σ.Nonempty ∧ (∀ v ∈ σ, G.vertexWeight v ≤ t) ∧
        ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → G.edgeWeight u v ≤ t}
  isRelLowerSet_faces := by
    intro σ hσ
    exact ⟨hσ.1, fun τ hτσ hτ =>
      ⟨hτ, fun v hv => hσ.2.1 v (hτσ hv),
        fun u hu v hv huv => hσ.2.2 u (hτσ hu) v (hτσ hv) huv⟩⟩

theorem mem_flagComplex_iff (G : WeightedGraph V) (t : WithTop ℝ) {σ : Finset V} :
    σ ∈ G.flagComplex t ↔
      σ.Nonempty ∧ (∀ v ∈ σ, G.vertexWeight v ≤ t) ∧
        ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → G.edgeWeight u v ≤ t := by
  rfl

/-- The sublevel flag complex coincides with the clique complex of the sublevel `1`-skeleton. -/
theorem flagComplex_eq_cliqueComplex (G : WeightedGraph V) (t : WithTop ℝ) :
    G.flagComplex t = cliqueComplex (G.flagGraph t) (G.activeVertices t) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_flagComplex_iff, mem_cliqueComplex_iff]
  constructor
  · rintro ⟨hne, hv, he⟩
    exact ⟨hne, fun v h => hv v h,
      fun u hu v hv' huv => ⟨huv, hv u hu, hv v hv', he u hu v hv' huv⟩⟩
  · rintro ⟨hne, hv, he⟩
    exact ⟨hne, fun v h => hv v h, fun u hu v hv' huv => (he u hu v hv' huv).2.2.2⟩

@[gcongr]
theorem flagComplex_mono (G : WeightedGraph V) {s t : WithTop ℝ} (hst : s ≤ t) :
    G.flagComplex s ≤ G.flagComplex t := by
  intro σ hσ
  exact ⟨hσ.1, fun v hv => (hσ.2.1 v hv).trans hst,
    fun u hu v hv huv => (hσ.2.2 u hu v hv huv).trans hst⟩

/-- The monotone flag filtration `WithTop ℝ →o PreAbstractSimplicialComplex V` of a weighted
graph (`main.tex:115`). -/
def flagFiltration (G : WeightedGraph V) :
    WithTop ℝ →o PreAbstractSimplicialComplex V where
  toFun := G.flagComplex
  monotone' _ _ h := G.flagComplex_mono h

@[simp]
theorem flagFiltration_apply (G : WeightedGraph V) (t : WithTop ℝ) :
    G.flagFiltration t = G.flagComplex t := by
  rfl

/-- The filtration value of a nonempty simplex `σ` in a weighted graph `G`: the maximum of all
vertex weights and distinct-pair edge weights inside `σ` (`main.tex:115`). -/
noncomputable def simplexFiltrationValue (G : WeightedGraph V) (σ : Finset V) (hσ : σ.Nonempty) :
    WithTop ℝ := by
  classical
  exact
    (σ.sup' hσ G.vertexWeight) ⊔
      (σ.sup' hσ fun u =>
        if h : (σ.erase u).Nonempty then
          (σ.erase u).sup' h (fun v => G.edgeWeight u v)
        else
          G.vertexWeight u)

/-- A simplex belongs to `G.flagComplex t` if and only if it is nonempty and its filtration value
is at most `t`. -/
theorem mem_flagComplex_iff_simplexFiltrationValue (G : WeightedGraph V) (t : WithTop ℝ)
    (σ : Finset V) :
    σ ∈ G.flagComplex t ↔ ∃ hσ : σ.Nonempty, G.simplexFiltrationValue σ hσ ≤ t := by
  classical
  constructor
  · intro h
    refine ⟨h.1, sup_le ?_ ?_⟩
    · exact Finset.sup'_le h.1 _ fun v hv => h.2.1 v hv
    · refine Finset.sup'_le h.1 _ fun u hu => ?_
      split_ifs with he
      · refine Finset.sup'_le he _ fun v hv => ?_
        obtain ⟨hvu, hvσ⟩ := Finset.mem_erase.mp hv
        exact h.2.2 u hu v hvσ hvu.symm
      · exact h.2.1 u hu
  · rintro ⟨hσ, hle⟩
    have hv : σ.sup' hσ G.vertexWeight ≤ t := le_trans le_sup_left hle
    have he : (σ.sup' hσ fun u =>
        if h : (σ.erase u).Nonempty then
          (σ.erase u).sup' h (fun v => G.edgeWeight u v)
        else
          G.vertexWeight u) ≤ t := le_trans le_sup_right hle
    refine ⟨hσ, fun v hvσ => le_trans (Finset.le_sup' G.vertexWeight hvσ) hv,
      fun u hu v hvσ huv => ?_⟩
    have hv_er : v ∈ σ.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvσ⟩
    have hne : (σ.erase u).Nonempty := ⟨v, hv_er⟩
    have hu_le := le_trans (Finset.le_sup' (f := fun u =>
        if h : (σ.erase u).Nonempty then
          (σ.erase u).sup' h (fun v => G.edgeWeight u v)
        else
          G.vertexWeight u) hu) he
    rw [dite_eq_left hne] at hu_le
    exact le_trans (Finset.le_sup' (fun w => G.edgeWeight u w) hv_er) hu_le

/-- The weighted distance graph associated to a metric space `(X, d)`: vertex weights are `0` and
edge weights are pairwise distances `dist u v` (`main.tex:115`). -/
def ofMetric (X : Type u) [PseudoMetricSpace X] : WeightedGraph X where
  vertexWeight _ := ((0 : ℝ) : WithTop ℝ)
  edgeWeight u v := ((dist u v : ℝ) : WithTop ℝ)
  edgeWeight_symm u v := by rw [dist_comm]

@[simp]
theorem ofMetric_vertexWeight {X : Type u} [PseudoMetricSpace X] (x : X) :
    (ofMetric X).vertexWeight x = ((0 : ℝ) : WithTop ℝ) := by
  rfl

@[simp]
theorem ofMetric_edgeWeight {X : Type u} [PseudoMetricSpace X] (x y : X) :
    (ofMetric X).edgeWeight x y = ((dist x y : ℝ) : WithTop ℝ) := by
  rfl

/-- Thresholding a weighted graph `G` at `r : WithTop ℝ`: vertices and edges of weight strictly
greater than `r` are discarded (assigned weight `⊤`), matching `giotto-ph`'s distance-matrix
thresholding step (`main.tex:144, 226`). -/
noncomputable def threshold (G : WeightedGraph V) (r : WithTop ℝ) : WeightedGraph V := by
  classical
  exact
    { vertexWeight := fun v => if G.vertexWeight v ≤ r then G.vertexWeight v else ⊤
      edgeWeight := fun u v => if G.edgeWeight u v ≤ r then G.edgeWeight u v else ⊤
      edgeWeight_symm := fun u v => by simp only [G.edgeWeight_symm u v] }

theorem threshold_vertexWeight_of_le (G : WeightedGraph V) {r : WithTop ℝ} {v : V}
    (hv : G.vertexWeight v ≤ r) :
    (G.threshold r).vertexWeight v = G.vertexWeight v := by
  classical
  simp [threshold, hv]

theorem threshold_edgeWeight_of_le (G : WeightedGraph V) {r : WithTop ℝ} {u v : V}
    (huv : G.edgeWeight u v ≤ r) :
    (G.threshold r).edgeWeight u v = G.edgeWeight u v := by
  classical
  simp [threshold, huv]

theorem threshold_edgeWeight_of_gt (G : WeightedGraph V) {r : WithTop ℝ} {u v : V}
    (huv : r < G.edgeWeight u v) :
    (G.threshold r).edgeWeight u v = ⊤ := by
  classical
  simp [threshold, not_le.mpr huv]

theorem flagComplex_threshold_le (G : WeightedGraph V) (r t : WithTop ℝ) :
    (G.threshold r).flagComplex t ≤ G.flagComplex t := by
  classical
  intro σ hσ
  refine ⟨hσ.1, fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · have h := hσ.2.1 v hv
    simp only [threshold] at h
    split_ifs at h with hvr
    · exact h
    · exact le_trans le_top h
  · have h := hσ.2.2 u hu v hv huv
    simp only [threshold] at h
    split_ifs at h with huvr
    · exact h
    · exact le_trans le_top h

/-- Below or at the threshold `r`, the thresholded flag complex agrees identically with the
original flag complex (`main.tex:226`). -/
theorem flagComplex_threshold_eq_of_le (G : WeightedGraph V) {r t : WithTop ℝ} (ht : t ≤ r) :
    (G.threshold r).flagComplex t = G.flagComplex t := by
  classical
  refine le_antisymm (G.flagComplex_threshold_le r t) ?_
  intro σ hσ
  refine ⟨hσ.1, fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · have hv_r : G.vertexWeight v ≤ r := (hσ.2.1 v hv).trans ht
    rw [G.threshold_vertexWeight_of_le hv_r]
    exact hσ.2.1 v hv
  · have huv_r : G.edgeWeight u v ≤ r := (hσ.2.2 u hu v hv huv).trans ht
    rw [G.threshold_edgeWeight_of_le huv_r]
    exact hσ.2.2 u hu v hv huv

/-- Above or at the threshold `r` (for finite `t < ⊤`), no new simplices enter the thresholded
flag complex: it stabilizes at `G.flagComplex r`. -/
theorem flagComplex_threshold_eq_of_ge (G : WeightedGraph V) {r : WithTop ℝ} {t : ℝ}
    (hr : r ≤ (t : WithTop ℝ)) :
    (G.threshold r).flagComplex (t : WithTop ℝ) = G.flagComplex r := by
  classical
  refine SetLike.ext fun σ => ?_
  rw [mem_flagComplex_iff, mem_flagComplex_iff]
  constructor
  · rintro ⟨hne, hv, he⟩
    refine ⟨hne, fun v hvσ => ?_, fun u hu v hvσ huv => ?_⟩
    · have h := hv v hvσ
      simp only [threshold] at h
      split_ifs at h with hvr
      · exact hvr
      · exact absurd h (not_le.mpr (WithTop.coe_lt_top t))
    · have h := he u hu v hvσ huv
      simp only [threshold] at h
      split_ifs at h with huvr
      · exact huvr
      · exact absurd h (not_le.mpr (WithTop.coe_lt_top t))
  · rintro ⟨hne, hv, he⟩
    refine ⟨hne, fun v hvσ => ?_, fun u hu v hvσ huv => ?_⟩
    · rw [G.threshold_vertexWeight_of_le (hv v hvσ)]
      exact (hv v hvσ).trans hr
    · rw [G.threshold_edgeWeight_of_le (he u hu v hvσ huv)]
      exact (he u hu v hvσ huv).trans hr

end WeightedGraph

/-- The Vietoris–Rips simplicial complex `VR_t(X)` of a metric space `(X, d)` at scale `t : ℝ`:
nonempty finite subsets all of whose pairwise distances are at most `t` (`main.tex:115`). -/
def vrComplex (X : Type u) [PseudoMetricSpace X] (t : ℝ) : PreAbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, dist u v ≤ t}
  isRelLowerSet_faces := by
    intro σ hσ
    exact ⟨hσ.1, fun τ hτσ hτ =>
      ⟨hτ, fun u hu v hv => hσ.2 u (hτσ hu) v (hτσ hv)⟩⟩

theorem mem_vrComplex_iff {X : Type u} [PseudoMetricSpace X] {t : ℝ} {σ : Finset X} :
    σ ∈ vrComplex X t ↔ σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, dist u v ≤ t := by
  rfl

@[gcongr]
theorem vrComplex_mono {X : Type u} [PseudoMetricSpace X] {s t : ℝ} (hst : s ≤ t) :
    vrComplex X s ≤ vrComplex X t := by
  intro σ hσ
  exact ⟨hσ.1, fun u hu v hv => (hσ.2 u hu v hv).trans hst⟩

/-- The monotone Vietoris–Rips filtration `ℝ →o PreAbstractSimplicialComplex X`
(`main.tex:115`). -/
def vrFiltration (X : Type u) [PseudoMetricSpace X] :
    ℝ →o PreAbstractSimplicialComplex X where
  toFun := vrComplex X
  monotone' _ _ h := vrComplex_mono h

@[simp]
theorem vrFiltration_apply {X : Type u} [PseudoMetricSpace X] (t : ℝ) :
    vrFiltration X t = vrComplex X t := by
  rfl

/-- For `t ≥ 0`, every vertex singleton is a face of `vrComplex X t`, promoting it to an
`AbstractSimplicialComplex X`. -/
def vrAbstractComplex (X : Type u) [PseudoMetricSpace X] {t : ℝ} (ht : 0 ≤ t) :
    AbstractSimplicialComplex X where
  toPreAbstractSimplicialComplex := vrComplex X t
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, fun u hu w hw => ?_⟩
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw, dist_self]
    exact ht

@[simp]
theorem vrAbstractComplex_toPre {X : Type u} [PseudoMetricSpace X] {t : ℝ} (ht : 0 ≤ t) :
    (vrAbstractComplex X ht).toPreAbstractSimplicialComplex = vrComplex X t := by
  rfl

/-- For `t < 0`, the Vietoris–Rips complex has no faces. -/
theorem vrComplex_eq_bot_of_lt_zero {X : Type u} [PseudoMetricSpace X] {t : ℝ} (ht : t < 0) :
    vrComplex X t = ⊥ := by
  refine SetLike.ext fun σ => ?_
  constructor
  · intro h
    obtain ⟨⟨x, hx⟩, hdist⟩ := h
    have h0 : (0 : ℝ) ≤ t := by simpa [dist_self] using hdist x hx x hx
    linarith
  · intro h
    exact False.elim h

/-- For `0 ≤ t`, a nonempty finite subset `σ` belongs to `vrComplex X t` if and only if its
metric diameter `Metric.diam (σ : Set X)` is at most `t` (`main.tex:115`). -/
theorem mem_vrComplex_iff_diam {X : Type u} [PseudoMetricSpace X] {t : ℝ} (ht : 0 ≤ t)
    {σ : Finset X} (hσ : σ.Nonempty) :
    σ ∈ vrComplex X t ↔ Metric.diam (σ : Set X) ≤ t := by
  rw [mem_vrComplex_iff]
  constructor
  · rintro ⟨_, hdist⟩
    exact Metric.diam_le_of_forall_dist_le ht fun u hu v hv => hdist u hu v hv
  · intro hdiam
    refine ⟨hσ, fun u hu v hv => ?_⟩
    exact (Metric.dist_le_diam_of_mem σ.finite_toSet.isBounded hu hv).trans hdiam

/-- For `0 ≤ t`, the Vietoris–Rips complex coincides identically with the flag complex of the
metric distance graph `WeightedGraph.ofMetric X` (`main.tex:115`). -/
theorem vrComplex_eq_flagComplex {X : Type u} [PseudoMetricSpace X] {t : ℝ} (ht : 0 ≤ t) :
    vrComplex X t = (WeightedGraph.ofMetric X).flagComplex (t : WithTop ℝ) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_vrComplex_iff, WeightedGraph.mem_flagComplex_iff]
  simp only [WeightedGraph.ofMetric_vertexWeight, WeightedGraph.ofMetric_edgeWeight,
    WithTop.coe_le_coe]
  constructor
  · rintro ⟨hne, hdist⟩
    exact ⟨hne, fun _ _ => ht, fun u hu v hv _ => hdist u hu v hv⟩
  · rintro ⟨hne, _, hdist⟩
    refine ⟨hne, fun u hu v hv => ?_⟩
    by_cases huv : u = v
    · subst huv
      simpa [dist_self] using ht
    · exact hdist u hu v hv huv

/-- A vertex-and-edge reweighted Vietoris–Rips weighted graph (modeling DTM-based and general
weighted VR filtrations in `main.tex:150, 230`), with vertex weights `vWeight` and symmetric
pairwise edge weights `eWeight`. -/
def weightedVRGraph {X : Type u}
    (vWeight : X → ℝ) (eWeight : X → X → WithTop ℝ)
    (heSymm : ∀ u v, eWeight u v = eWeight v u) : WeightedGraph X where
  vertexWeight x := (vWeight x : WithTop ℝ)
  edgeWeight := eWeight
  edgeWeight_symm := heSymm

/-- Specializing `weightedVRGraph` to zero vertex weights and metric distances recovers the
standard Vietoris–Rips distance graph `WeightedGraph.ofMetric X`. -/
theorem weightedVRGraph_zero_eq_ofMetric (X : Type u) [PseudoMetricSpace X] :
    weightedVRGraph (X := X) (fun _ => 0) (fun u v => (dist u v : WithTop ℝ))
      (fun u v => by rw [dist_comm]) = WeightedGraph.ofMetric X := by
  ext <;> rfl

/-- The finite set of all nonempty simplices of dimension at most `D + 1` (i.e., subsets of
cardinality `1 ≤ |σ| ≤ D + 2`) on a finite vertex set `V`, which are the simplices required to
compute persistent homology up to and including dimension `D` (`main.tex:115, 117`). -/
def vrSkeletonSimplices (V : Type u) [Fintype V] (D : ℕ) : Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.filter fun σ => 1 ≤ σ.card ∧ σ.card ≤ D + 2

theorem mem_vrSkeletonSimplices_iff {V : Type u} [Fintype V] {D : ℕ} {σ : Finset V} :
    σ ∈ vrSkeletonSimplices V D ↔ 1 ≤ σ.card ∧ σ.card ≤ D + 2 := by
  simp [vrSkeletonSimplices]

/-- **Exact VR Simplex Count (`main.tex:115, 117`, repaired):** On a finite vertex set `V`, the
total number of nonempty simplices up to dimension `D + 1` (cardinality `1` through `D + 2`) is
`∑ k ∈ Finset.range (D + 2), (Fintype.card V).choose (k + 1)`. -/
theorem card_vrSkeletonSimplices (V : Type u) [Fintype V] (D : ℕ) :
    (vrSkeletonSimplices V D).card =
      ∑ k ∈ Finset.range (D + 2), (Fintype.card V).choose (k + 1) := by
  classical
  have hdecomp :
      vrSkeletonSimplices V D =
        (Finset.range (D + 2)).biUnion fun k =>
          (Finset.univ : Finset V).powersetCard (k + 1) := by
    ext σ
    simp only [mem_vrSkeletonSimplices_iff, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨σ.card - 1, by omega, by omega⟩
    · rintro ⟨k, hk, hcard⟩
      omega
  rw [hdecomp, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hσi hσj
    rw [Finset.mem_powersetCard] at hσi hσj
    exact hij (by omega)

/-- **Counterexample to the literal index shift in `main.tex:117` (`## Formalization Notes`):**
The introductory sentence in `main.tex:117` writes `N = ∑_{k=0}^{D+1} C(|M|, k)` for the number
of simplices needed to compute homology up to dimension `D`. Because `k`-simplices have `k + 1`
vertices (`main.tex:115`), that sum counts `∅` and omits `(D + 1)`-simplices; on `|M| = 4`,
`D = 1`, the exact count is `14` whereas `∑_{k=0}^{2} C(4, k) = 11`. -/
theorem vrSimplexCount_source_formula_ne :
    (vrSkeletonSimplices (Fin 4) 1).card ≠
      ∑ k ∈ Finset.range (1 + 2), (Fintype.card (Fin 4)).choose k := by
  rw [card_vrSkeletonSimplices]
  decide

end Papers.arxiv_2107_05412
