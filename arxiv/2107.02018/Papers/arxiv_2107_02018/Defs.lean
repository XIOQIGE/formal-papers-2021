module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Finn Stutzenstein, "Spanner
   Approximations in Practice", arXiv:2107.02018, https://arxiv.org/abs/2107.02018. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Spanner Approximations in Practice

This module formalizes the foundational graph-spanner definitions from Section 1
(`def:spanner`, `def:spanner-problem`, `main.tex:101-109`) of Chimani and Stutzenstein,
*"Spanner Approximations in Practice"* (`arXiv:2107.02018`), for both undirected graphs
(`SimpleGraph V`, unweighted and weighted) and directed graphs (`Digraph V`, weighted):

## Main definitions

* `IsUnweightedMultSpanner`: unweighted undirected multiplicative `α`-spanner
  (`def:spanner`, `main.tex:101-103`), recalling `SimpleGraph.IsMultSpanner`.
* `IsWeightedMultSpanner`: weighted undirected multiplicative `α`-spanner
  (`def:spanner`, `main.tex:101-104`) on `SimpleGraph.vertexDist`.
* `spannerSize`, `spannerSparseness`, `mstWeight`, `spannerLightness`: the size,
  sparseness, MST weight, and lightness quality measures (`main.tex:106`).
* `IsSparsestSpanner`, `IsLightestSpanner`: the Sparsest and Lightest `α`-Spanner
  optimization problems (`def:spanner-problem`, `main.tex:107-109`).
* `DigraphReachable`, `digraphWalkWeight`, `digraphDist`, `IsDirectedMultSpanner`,
  `IsDirectedSparsestSpanner`: weighted directed walk lengths, shortest-path distances,
  multiplicative `α`-spanners, and sparsest directed spanners on `Digraph V` and
  `TauCeti.ArrowWalk`.

## Main results

* `isWeightedMultSpanner_self`, `isWeightedMultSpanner_const_one_iff`,
  `isWeightedMultSpanner_iff_forall_adj`.
* `exists_isSparsestSpanner`, `exists_isLightestSpanner`,
  `exists_isDirectedSparsestSpanner`.
* `exists_isPath_digraphWalkWeight_eq_digraphDist`, `isDirectedMultSpanner_self`,
  `isDirectedMultSpanner_iff_forall_adj`.
-/

public section

namespace Papers.arxiv_2107_02018

open SimpleGraph

/-! ### Undirected multiplicative spanners (`def:spanner`, `main.tex:101-104`) -/

section UndirectedSpanner

variable {V : Type*}

/-- An unweighted undirected multiplicative `α`-spanner (`def:spanner`, `main.tex:101-103`),
recalling `SimpleGraph.IsMultSpanner` from `PaperLib.Combinatorics.SimpleGraph.Spanner.Basic`. -/
public abbrev IsUnweightedMultSpanner (G : SimpleGraph V) (α : ℝ) (H : SimpleGraph V) : Prop :=
  G.IsMultSpanner α H

/-- A weighted undirected multiplicative `α`-spanner (`def:spanner`, `main.tex:101-104`):
`H` is a spanning subgraph of `G` preserving reachability and satisfying
`d_H(u, v) ≤ α · d_G(u, v)` for all `G`-reachable vertex pairs `(u, v)`. -/
def IsWeightedMultSpanner (G : SimpleGraph V) (w : Sym2 V → ℝ) (α : ℝ)
    (H : SimpleGraph V) : Prop :=
  H ≤ G ∧ ∀ u v : V, G.Reachable u v →
    H.Reachable u v ∧ H.vertexDist w u v ≤ α * G.vertexDist w u v

/-- Characterization of `IsWeightedMultSpanner`. -/
theorem isWeightedMultSpanner_iff {G H : SimpleGraph V} {w : Sym2 V → ℝ} {α : ℝ} :
    IsWeightedMultSpanner G w α H ↔
      H ≤ G ∧ ∀ u v : V, G.Reachable u v →
        H.Reachable u v ∧ H.vertexDist w u v ≤ α * G.vertexDist w u v :=
  Iff.rfl

/-- A weighted multiplicative spanner is a spanning subgraph of `G`. -/
theorem IsWeightedMultSpanner.le {G H : SimpleGraph V} {w : Sym2 V → ℝ} {α : ℝ}
    (h : IsWeightedMultSpanner G w α H) : H ≤ G :=
  h.1

/-- A weighted multiplicative spanner preserves vertex reachability. -/
theorem IsWeightedMultSpanner.reachable {G H : SimpleGraph V} {w : Sym2 V → ℝ} {α : ℝ}
    (h : IsWeightedMultSpanner G w α H) {u v : V} (hr : G.Reachable u v) : H.Reachable u v :=
  (h.2 u v hr).1

/-- A weighted multiplicative spanner stretches pairwise weighted distances by at most `α`. -/
theorem IsWeightedMultSpanner.dist_le {G H : SimpleGraph V} {w : Sym2 V → ℝ} {α : ℝ}
    (h : IsWeightedMultSpanner G w α H) {u v : V} (hr : G.Reachable u v) :
    H.vertexDist w u v ≤ α * G.vertexDist w u v :=
  (h.2 u v hr).2

/-- Walk length is preserved when mapping a walk into a supergraph. -/
theorem walkLength_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) (w : Sym2 V → ℝ)
    {u v : V} (p : H.Walk u v) :
    G.walkLength w (p.mapLe hHG) = H.walkLength w p := by
  induction p with
  | nil => rfl
  | cons hadj p ih => simp [SimpleGraph.Walk.mapLe, ih]

/-- Adding edges can only decrease weighted shortest-path distances between reachable pairs
on a finite graph. -/
theorem vertexDist_anti [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {u v : V} (hr : H.Reachable u v) :
    G.vertexDist w u v ≤ H.vertexDist w u v := by
  obtain ⟨p, -, hp⟩ :=
    H.exists_isPath_walkLength_eq_vertexDist (fun _ _ hab ↦ hw (hHG hab)) hr
  rw [← hp, ← walkLength_mapLe hHG w p]
  exact G.vertexDist_le hw (p.mapLe hHG)

/-- Any graph `G` is trivially a weighted multiplicative `α`-spanner of itself for `1 ≤ α`
(`main.tex:106`). -/
theorem isWeightedMultSpanner_self (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {α : ℝ} (hα : 1 ≤ α) :
    IsWeightedMultSpanner G w α G := by
  refine ⟨le_rfl, fun u v hr ↦ ⟨hr, ?_⟩⟩
  have hnn : 0 ≤ G.vertexDist w u v := G.vertexDist_nonneg hw u v
  nlinarith

/-- Adding edges within `G` preserves the weighted multiplicative `α`-spanner property. -/
theorem IsWeightedMultSpanner.mono_graph [Finite V] {G H H' : SimpleGraph V} {w : Sym2 V → ℝ}
    {α : ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (h : IsWeightedMultSpanner G w α H) (hHH' : H ≤ H') (hH'G : H' ≤ G) :
    IsWeightedMultSpanner G w α H' := by
  refine ⟨hH'G, fun u v hr ↦ ?_⟩
  have hHr := h.reachable hr
  refine ⟨hHr.mono hHH', ?_⟩
  exact (vertexDist_anti hHH' (fun _ _ hab ↦ hw (hH'G hab)) hHr).trans (h.dist_le hr)

/-- Increasing the stretch factor preserves the weighted multiplicative spanner property. -/
theorem IsWeightedMultSpanner.mono_stretch {G H : SimpleGraph V} {w : Sym2 V → ℝ} {α β : ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (h : IsWeightedMultSpanner G w α H) (hαβ : α ≤ β) :
    IsWeightedMultSpanner G w β H := by
  refine ⟨h.le, fun u v hr ↦ ⟨h.reachable hr, ?_⟩⟩
  exact (h.dist_le hr).trans (mul_le_mul_of_nonneg_right hαβ (G.vertexDist_nonneg hw u v))

/-- Composition of weighted multiplicative spanners multiplies the stretch factors. -/
theorem IsWeightedMultSpanner.trans {G H₁ H₂ : SimpleGraph V} {w : Sym2 V → ℝ} {α₁ α₂ : ℝ}
    (h₁ : IsWeightedMultSpanner G w α₁ H₁) (h₂ : IsWeightedMultSpanner H₁ w α₂ H₂)
    (hα₂ : 0 ≤ α₂) :
    IsWeightedMultSpanner G w (α₂ * α₁) H₂ := by
  refine ⟨h₂.le.trans h₁.le, fun u v hr ↦ ?_⟩
  have hr₁ := h₁.reachable hr
  refine ⟨h₂.reachable hr₁, ?_⟩
  calc H₂.vertexDist w u v ≤ α₂ * H₁.vertexDist w u v := h₂.dist_le hr₁
    _ ≤ α₂ * (α₁ * G.vertexDist w u v) := mul_le_mul_of_nonneg_left (h₁.dist_le hr) hα₂
    _ = (α₂ * α₁) * G.vertexDist w u v := by ring

/-- Under unit edge weights, `walkLength` equals the hop length of a walk. -/
theorem walkLength_const_one {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    G.walkLength (fun _ ↦ (1 : ℝ)) p = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons _ p ih => simp [ih, add_comm]

/-- Under unit edge weights on a finite graph, `vertexDist` coincides with unweighted graph
distance `G.dist` on reachable pairs. -/
theorem vertexDist_const_one_eq_dist [Finite V] {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) :
    G.vertexDist (fun _ ↦ (1 : ℝ)) u v = (G.dist u v : ℝ) := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  refine le_antisymm ?_ ?_
  · calc G.vertexDist (fun _ ↦ 1) u v ≤ G.walkLength (fun _ ↦ 1) p :=
          G.vertexDist_le (fun _ _ _ ↦ zero_le_one) p
      _ = (G.dist u v : ℝ) := by rw [walkLength_const_one, hp]
  · obtain ⟨q, -, hq⟩ :=
      G.exists_isPath_walkLength_eq_vertexDist (w := fun _ ↦ (1 : ℝ))
        (fun _ _ _ ↦ zero_le_one) hr
    rw [← hq, walkLength_const_one]
    exact_mod_cast G.dist_le q

/-- Unit-weighted `IsWeightedMultSpanner` is equivalent to `IsUnweightedMultSpanner` on finite
graphs. -/
theorem isWeightedMultSpanner_const_one_iff [Finite V] {G H : SimpleGraph V} {α : ℝ} :
    IsWeightedMultSpanner G (fun _ ↦ (1 : ℝ)) α H ↔ IsUnweightedMultSpanner G α H := by
  rw [isWeightedMultSpanner_iff, IsUnweightedMultSpanner, SimpleGraph.isMultSpanner_iff]
  constructor
  · rintro ⟨hHG, h⟩
    refine ⟨hHG, fun u v hr ↦ ?_⟩
    obtain ⟨hrH, hle⟩ := h u v hr
    rw [vertexDist_const_one_eq_dist hrH, vertexDist_const_one_eq_dist hr] at hle
    exact ⟨hrH, hle⟩
  · rintro ⟨hHG, h⟩
    refine ⟨hHG, fun u v hr ↦ ?_⟩
    obtain ⟨hrH, hle⟩ := h u v hr
    rw [vertexDist_const_one_eq_dist hrH, vertexDist_const_one_eq_dist hr]
    exact ⟨hrH, hle⟩

/-- Adjacent-pair sufficiency for weighted multiplicative `α`-spanners on finite graphs:
if every edge `s(u, v)` of `G` has an `H`-path of weighted length at most `α · w s(u, v)`,
then `H` is a weighted `α`-spanner of `G`. -/
theorem isWeightedMultSpanner_of_forall_adj [Finite V] {G H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {α : ℝ}
    (hHG : H ≤ G)
    (hadj : ∀ u v : V, G.Adj u v → H.Reachable u v ∧ H.vertexDist w u v ≤ α * w s(u, v)) :
    IsWeightedMultSpanner G w α H := by
  have hwH : ∀ ⦃a b : V⦄, H.Adj a b → 0 ≤ w s(a, b) := fun _ _ hab ↦ hw (hHG hab)
  have hwalk : ∀ {u v : V} (p : G.Walk u v),
      H.Reachable u v ∧ H.vertexDist w u v ≤ α * G.walkLength w p := by
    intro u v p
    induction p with
    | nil =>
      refine ⟨.rfl, ?_⟩
      simp [H.vertexDist_self hwH]
    | @cons a b c hab q ih =>
      obtain ⟨hr_ab, hd_ab⟩ := hadj a b hab
      obtain ⟨hr_bc, hd_bc⟩ := ih
      refine ⟨hr_ab.trans hr_bc, ?_⟩
      calc H.vertexDist w a c
          ≤ H.vertexDist w a b + H.vertexDist w b c := H.vertexDist_triangle hwH hr_ab hr_bc
        _ ≤ α * w s(a, b) + α * G.walkLength w q := add_le_add hd_ab hd_bc
        _ = α * G.walkLength w (Walk.cons hab q) := by rw [SimpleGraph.walkLength_cons]; ring
  refine ⟨hHG, fun u v hr ↦ ?_⟩
  obtain ⟨p, -, hp⟩ := G.exists_isPath_walkLength_eq_vertexDist hw hr
  rw [← hp]
  exact hwalk p

/-- Adjacent-pair characterization of weighted multiplicative `α`-spanners for `0 ≤ α` and
nonnegative edge weights on finite graphs. -/
theorem isWeightedMultSpanner_iff_forall_adj [Finite V] {G H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {α : ℝ} (hα : 0 ≤ α) :
    IsWeightedMultSpanner G w α H ↔
      H ≤ G ∧ ∀ u v : V, G.Adj u v →
        H.Reachable u v ∧ H.vertexDist w u v ≤ α * w s(u, v) := by
  constructor
  · intro h
    refine ⟨h.le, fun u v hab ↦ ?_⟩
    refine ⟨h.reachable hab.reachable, ?_⟩
    exact (h.dist_le hab.reachable).trans
      (mul_le_mul_of_nonneg_left (G.vertexDist_adj_le hw hab) hα)
  · rintro ⟨hHG, hadj⟩
    exact isWeightedMultSpanner_of_forall_adj hw hHG hadj

end UndirectedSpanner

/-! ### Spanner quality measures and optimization (`def:spanner-problem`, `main.tex:106-109`) -/

section QualityAndOptimization

variable {V : Type*}

/-- The size `|E'|` of a subgraph `H` (`main.tex:106`), defined via `Set.ncard H.edgeSet`. -/
noncomputable def spannerSize (H : SimpleGraph V) : ℕ :=
  H.edgeSet.ncard

/-- On graphs with finite edge sets, `spannerSize H` equals `H.edgeFinset.card`. -/
theorem spannerSize_eq_card_edgeFinset (H : SimpleGraph V) [Fintype H.edgeSet] :
    spannerSize H = H.edgeFinset.card := by
  rw [spannerSize, ← H.coe_edgeFinset, Set.ncard_coe_finset]

/-- The sparseness `s(H) = |E'| / |E|` of `H` relative to `G` (`main.tex:106`). -/
noncomputable def spannerSparseness (G H : SimpleGraph V) : ℝ :=
  (spannerSize H : ℝ) / (spannerSize G : ℝ)

/-- Sparseness as the ratio of edge counts. -/
theorem spannerSparseness_eq_div (G H : SimpleGraph V) :
    spannerSparseness G H = (spannerSize H : ℝ) / (spannerSize G : ℝ) := by
  rfl

/-- Sparseness is always nonnegative. -/
theorem spannerSparseness_nonneg (G H : SimpleGraph V) : 0 ≤ spannerSparseness G H := by
  unfold spannerSparseness
  positivity

/-- For any spanning subgraph `H ≤ G` of a finite graph `G`, `s(H) ≤ 1`. -/
theorem spannerSparseness_le_one [Finite V] {G H : SimpleGraph V} (hHG : H ≤ G) :
    spannerSparseness G H ≤ 1 := by
  unfold spannerSparseness spannerSize
  by_cases h0 : G.edgeSet.ncard = 0
  · rw [h0]; simp
  · have hpos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_one hpos]
    exact_mod_cast Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hHG) (Set.toFinite G.edgeSet)

/-- When `G` has at least one edge, `s(H₁) ≤ s(H₂) ↔ |E(H₁)| ≤ |E(H₂)|`. -/
theorem spannerSparseness_le_iff [Finite V] {G H₁ H₂ : SimpleGraph V}
    (hG : G.edgeSet.Nonempty) :
    spannerSparseness G H₁ ≤ spannerSparseness G H₂ ↔ spannerSize H₁ ≤ spannerSize H₂ := by
  have hpos : (0 : ℝ) < (spannerSize G : ℝ) := by
    rw [spannerSize]
    exact Nat.cast_pos.mpr (Set.ncard_pos (Set.toFinite G.edgeSet) |>.mpr hG)
  unfold spannerSparseness
  rw [div_le_div_iff_of_pos_right hpos, Nat.cast_le]

/-- Minimum spanning tree weight `W(MST(G))` of a graph `G` under edge weights `w`, built on
`CslibFrontier`'s `SimpleGraph.IsSpanningTree` and `SimpleGraph.edgeWeightSum` (`main.tex:106`). -/
noncomputable def mstWeight (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  sInf { c : ℝ | ∃ T : SimpleGraph V, G.IsSpanningTree T ∧ T.edgeWeightSum w = c }

/-- Any minimum spanning tree `T` of `(G, w)` attains `mstWeight G w`. -/
theorem mstWeight_eq_of_isMST {G T : SimpleGraph V} {w : Sym2 V → ℝ} (hT : G.IsMST w T) :
    mstWeight G w = T.edgeWeightSum w := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨T.edgeWeightSum w, ?_⟩ ⟨T, hT.1, rfl⟩
    rintro _ ⟨T', hT', rfl⟩
    exact hT.2 T' hT'
  · refine le_csInf ⟨T.edgeWeightSum w, T, hT.1, rfl⟩ ?_
    rintro _ ⟨T', hT', rfl⟩
    exact hT.2 T' hT'

/-- Every finite connected graph admits an MST whose total edge weight equals `mstWeight G w`. -/
theorem exists_isMST_edgeWeightSum_eq [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (w : Sym2 V → ℝ) :
    ∃ T : SimpleGraph V, G.IsMST w T ∧ T.edgeWeightSum w = mstWeight G w := by
  obtain ⟨T, hT⟩ := G.exists_isMST hG w
  exact ⟨T, hT, (mstWeight_eq_of_isMST hT).symm⟩

/-- On a finite connected graph with positive edge weights and at least two vertices,
`mstWeight G w > 0`. -/
theorem mstWeight_pos [Fintype V] {G : SimpleGraph V} (hG : G.Connected) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 < w s(a, b)) (hV : 2 ≤ Fintype.card V) :
    0 < mstWeight G w := by
  classical
  obtain ⟨T, hT, hTeq⟩ := exists_isMST_edgeWeightSum_eq hG w
  rw [← hTeq, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  have hne : T.edgeFinset.Nonempty := by
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    obtain ⟨p⟩ := hT.1.2.1 u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ z _ huz _ => exact ⟨s(u, z), SimpleGraph.mem_edgeFinset.mpr huz⟩
  refine Finset.sum_pos (fun e he ↦ ?_) hne
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ a b => exact hw (hT.1.1 he)

/-- The lightness `ℓ(H) = W(E') / W(MST(G))` of a subgraph `H` relative to `(G, w)`
(`main.tex:106`). -/
noncomputable def spannerLightness (G H : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  H.edgeWeightSum w / mstWeight G w

/-- Lightness as the ratio of total edge weight to MST weight. -/
theorem spannerLightness_eq_div (G H : SimpleGraph V) (w : Sym2 V → ℝ) :
    spannerLightness G H w = H.edgeWeightSum w / mstWeight G w := by
  rfl

/-- When `0 < mstWeight G w`, `ℓ(H₁) ≤ ℓ(H₂) ↔ W(E(H₁)) ≤ W(E(H₂))`. -/
theorem spannerLightness_le_iff {G H₁ H₂ : SimpleGraph V} {w : Sym2 V → ℝ}
    (hmst : 0 < mstWeight G w) :
    spannerLightness G H₁ w ≤ spannerLightness G H₂ w ↔
      H₁.edgeWeightSum w ≤ H₂.edgeWeightSum w := by
  unfold spannerLightness
  exact div_le_div_iff_of_pos_right hmst

/-- When `0 < mstWeight G w`, `1 ≤ ℓ(H) ↔ W(MST(G)) ≤ W(E(H))`. -/
theorem one_le_spannerLightness_iff {G H : SimpleGraph V} {w : Sym2 V → ℝ}
    (hmst : 0 < mstWeight G w) :
    1 ≤ spannerLightness G H w ↔ mstWeight G w ≤ H.edgeWeightSum w := by
  unfold spannerLightness
  exact one_le_div hmst

/-- A sparsest multiplicative `α`-spanner (`def:spanner-problem`, `main.tex:107-109`):
an `α`-spanner `H` minimizing sparseness `s(H)` among all `α`-spanners of `(G, w)`. -/
def IsSparsestSpanner (G : SimpleGraph V) (w : Sym2 V → ℝ) (α : ℝ)
    (H : SimpleGraph V) : Prop :=
  IsWeightedMultSpanner G w α H ∧
    ∀ H' : SimpleGraph V, IsWeightedMultSpanner G w α H' →
      spannerSparseness G H ≤ spannerSparseness G H'

/-- Characterization of `IsSparsestSpanner`. -/
theorem isSparsestSpanner_iff {G H : SimpleGraph V} {w : Sym2 V → ℝ} {α : ℝ} :
    IsSparsestSpanner G w α H ↔
      IsWeightedMultSpanner G w α H ∧
        ∀ H' : SimpleGraph V, IsWeightedMultSpanner G w α H' →
          spannerSparseness G H ≤ spannerSparseness G H' :=
  Iff.rfl

/-- A lightest multiplicative `α`-spanner (`def:spanner-problem`, `main.tex:107-109`):
an `α`-spanner `H` minimizing lightness `ℓ(H)` among all `α`-spanners of `(G, w)`. -/
def IsLightestSpanner (G : SimpleGraph V) (w : Sym2 V → ℝ) (α : ℝ)
    (H : SimpleGraph V) : Prop :=
  IsWeightedMultSpanner G w α H ∧
    ∀ H' : SimpleGraph V, IsWeightedMultSpanner G w α H' →
      spannerLightness G H w ≤ spannerLightness G H' w

/-- Characterization of `IsLightestSpanner`. -/
theorem isLightestSpanner_iff {G H : SimpleGraph V} {w : Sym2 V → ℝ} {α : ℝ} :
    IsLightestSpanner G w α H ↔
      IsWeightedMultSpanner G w α H ∧
        ∀ H' : SimpleGraph V, IsWeightedMultSpanner G w α H' →
          spannerLightness G H w ≤ spannerLightness G H' w :=
  Iff.rfl

/-- Every finite graph with nonnegative edge weights admits a sparsest `α`-spanner for `1 ≤ α`
(`def:spanner-problem`, `main.tex:107-109`). -/
theorem exists_isSparsestSpanner [Finite V] (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {α : ℝ} (hα : 1 ≤ α) :
    ∃ H : SimpleGraph V, IsSparsestSpanner G w α H := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H ↦ IsWeightedMultSpanner G w α H
  have hne : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isWeightedMultSpanner_self G hw hα⟩⟩
  obtain ⟨H, hHmem, hHmin⟩ := Finset.exists_min_image S (fun H ↦ spannerSparseness G H) hne
  exact ⟨H, (Finset.mem_filter.mp hHmem).2, fun H' hH' ↦
    hHmin H' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'⟩)⟩

/-- Every finite graph with nonnegative edge weights admits a lightest `α`-spanner for `1 ≤ α`
(`def:spanner-problem`, `main.tex:107-109`). -/
theorem exists_isLightestSpanner [Finite V] (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) {α : ℝ} (hα : 1 ≤ α) :
    ∃ H : SimpleGraph V, IsLightestSpanner G w α H := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H ↦ IsWeightedMultSpanner G w α H
  have hne : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isWeightedMultSpanner_self G hw hα⟩⟩
  obtain ⟨H, hHmem, hHmin⟩ := Finset.exists_min_image S (fun H ↦ spannerLightness G H w) hne
  exact ⟨H, (Finset.mem_filter.mp hHmem).2, fun H' hH' ↦
    hHmin H' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'⟩)⟩

end QualityAndOptimization

/-! ### Directed weighted graphs and spanners (`def:spanner`, `main.tex:101-104`) -/

section DirectedSpanner

variable {V : Type*}

/-- Directed reachability in a digraph `D : Digraph V`, matching `Relation.ReflTransGen D.Adj`. -/
def DigraphReachable (D : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen D.Adj u v

/-- Characterization of `DigraphReachable` via `Relation.ReflTransGen`. -/
theorem digraphReachable_iff_reflTransGen {D : Digraph V} {u v : V} :
    DigraphReachable D u v ↔ Relation.ReflTransGen D.Adj u v :=
  Iff.rfl

/-- Directed reachability is equivalent to the existence of a `TauCeti.ArrowWalk`. -/
theorem digraphReachable_iff_nonempty_arrowWalk {D : Digraph V} {u v : V} :
    DigraphReachable D u v ↔ Nonempty (TauCeti.ArrowWalk D.AdjHom u v) :=
  (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := D)).symm

/-- Reflexivity of directed reachability. -/
theorem digraphReachable_refl (D : Digraph V) (u : V) : DigraphReachable D u u :=
  Relation.ReflTransGen.refl

/-- Transitivity of directed reachability. -/
theorem DigraphReachable.trans {D : Digraph V} {u v z : V}
    (h1 : DigraphReachable D u v) (h2 : DigraphReachable D v z) : DigraphReachable D u z :=
  Relation.ReflTransGen.trans h1 h2

/-- An arc gives directed reachability. -/
theorem digraphReachable_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) :
    DigraphReachable D u v :=
  Relation.ReflTransGen.single h

/-- Monotonicity of directed reachability under subdigraph inclusion. -/
theorem DigraphReachable.mono {H D : Digraph V} (hHD : H ≤ D) {u v : V}
    (hr : DigraphReachable H u v) : DigraphReachable D u v :=
  Relation.ReflTransGen.mono (fun _ _ h ↦ hHD h) u v hr

/-- Total weight of a directed walk `p : TauCeti.ArrowWalk D.AdjHom s t` under arc weights `w`. -/
def digraphWalkWeight {D : Digraph V} (w : V → V → ℝ) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) : ℝ :=
  (p.arrows.map fun a ↦ w a.1 a.2.1).sum

@[simp]
theorem digraphWalkWeight_nil {D : Digraph V} (w : V → V → ℝ) (s : V) :
    digraphWalkWeight (D := D) w (TauCeti.ArrowWalk.nil s) = 0 := by
  simp [digraphWalkWeight, TauCeti.ArrowWalk.arrows_nil]

@[simp]
theorem digraphWalkWeight_cons {D : Digraph V} (w : V → V → ℝ) {s t x : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (e : D.AdjHom t x) :
    digraphWalkWeight (D := D) w (p.cons e) = digraphWalkWeight w p + w t x := by
  simp [digraphWalkWeight, TauCeti.ArrowWalk.arrows_cons]

theorem digraphWalkWeight_comp {D : Digraph V} (w : V → V → ℝ) {s t x : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (q : TauCeti.ArrowWalk D.AdjHom t x) :
    digraphWalkWeight (D := D) w (p.comp q) = digraphWalkWeight w p + digraphWalkWeight w q := by
  simp [digraphWalkWeight, TauCeti.ArrowWalk.arrows_comp]

/-- Nonnegativity of directed walk weight under nonnegative arc weights. -/
theorem digraphWalkWeight_nonneg {D : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    0 ≤ digraphWalkWeight w p := by
  unfold digraphWalkWeight
  refine List.sum_nonneg fun x hx ↦ ?_
  rw [List.mem_map] at hx
  obtain ⟨⟨a, b, e⟩, _, rfl⟩ := hx
  exact hw e.down

/-- Lifting a directed walk from a subdigraph `H ≤ D` into `D`. -/
def liftArrowWalk {H D : Digraph V} (hHD : H ≤ D) {s t : V}
    (p : TauCeti.ArrowWalk H.AdjHom s t) : TauCeti.ArrowWalk D.AdjHom s t :=
  @Quiver.Path.rec V ⟨H.AdjHom⟩ s (fun t _ ↦ TauCeti.ArrowWalk D.AdjHom s t)
    (TauCeti.ArrowWalk.nil s)
    (fun _ e ih ↦ TauCeti.ArrowWalk.cons ih (PLift.up (hHD e.down))) t p

/-- Lifting a `cons` directed walk distributes over `TauCeti.ArrowWalk.cons`. -/
theorem liftArrowWalk_cons {H D : Digraph V} (hHD : H ≤ D) {s t x : V}
    (p : TauCeti.ArrowWalk H.AdjHom s t) (e : H.AdjHom t x) :
    liftArrowWalk hHD (TauCeti.ArrowWalk.cons p e) =
      TauCeti.ArrowWalk.cons (liftArrowWalk hHD p) (PLift.up (hHD e.down)) := by
  rfl

/-- Lifting a directed walk preserves its vertex list. -/
theorem vertices_liftArrowWalk {H D : Digraph V} (hHD : H ≤ D) {s t : V}
    (p : TauCeti.ArrowWalk H.AdjHom s t) :
    (liftArrowWalk hHD p).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (TauCeti.ArrowWalk.cons (liftArrowWalk hHD p) (PLift.up (hHD e.down))).vertices =
      (TauCeti.ArrowWalk.cons p e).vertices
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, ih]

/-- Lifting a directed walk preserves its total weight. -/
theorem digraphWalkWeight_liftArrowWalk {H D : Digraph V} (hHD : H ≤ D) (w : V → V → ℝ)
    {s t : V} (p : TauCeti.ArrowWalk H.AdjHom s t) :
    digraphWalkWeight (D := D) w (liftArrowWalk hHD p) = digraphWalkWeight w p := by
  induction p with
  | nil =>
    change digraphWalkWeight (D := D) w (TauCeti.ArrowWalk.nil s) =
      digraphWalkWeight (D := H) w (TauCeti.ArrowWalk.nil s)
    rw [digraphWalkWeight_nil, digraphWalkWeight_nil]
  | cons p e ih =>
    change digraphWalkWeight w (TauCeti.ArrowWalk.cons (liftArrowWalk hHD p)
      (PLift.up (hHD e.down))) = digraphWalkWeight w (TauCeti.ArrowWalk.cons p e)
    rw [digraphWalkWeight_cons, digraphWalkWeight_cons, ih]

/-- Shortest-path directed distance `d_D(u, v)` under arc weights `w` (`0` if unreachable). -/
noncomputable def digraphDist (D : Digraph V) (w : V → V → ℝ) (u v : V) : ℝ :=
  sInf { c : ℝ | ∃ p : TauCeti.ArrowWalk D.AdjHom u v, digraphWalkWeight w p = c }

/-- Directed shortest-path distance is bounded above by the weight of any directed walk. -/
theorem digraphDist_le {D : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    digraphDist D w u v ≤ digraphWalkWeight w p := by
  refine csInf_le ⟨0, ?_⟩ ⟨p, rfl⟩
  rintro _ ⟨q, rfl⟩
  exact digraphWalkWeight_nonneg hw q

/-- Directed shortest-path distance is nonnegative under nonnegative arc weights. -/
theorem digraphDist_nonneg {D : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) (u v : V) :
    0 ≤ digraphDist D w u v := by
  by_cases hne : ({ c : ℝ | ∃ p : TauCeti.ArrowWalk D.AdjHom u v,
      digraphWalkWeight w p = c }).Nonempty
  · exact le_csInf hne fun _ ⟨p, hp⟩ ↦ hp ▸ digraphWalkWeight_nonneg hw p
  · rw [digraphDist, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Directed distance from a vertex to itself is `0` under nonnegative arc weights. -/
theorem digraphDist_self {D : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) (u : V) :
    digraphDist D w u u = 0 :=
  le_antisymm ((digraphDist_le hw (TauCeti.ArrowWalk.nil u)).trans_eq (digraphWalkWeight_nil w u))
    (digraphDist_nonneg hw u u)

/-- Directed distance along a single arc is at most its weight. -/
theorem digraphDist_adj_le {D : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {u v : V} (h : D.Adj u v) :
    digraphDist D w u v ≤ w u v := by
  have hle := digraphDist_le hw ((TauCeti.ArrowWalk.nil u).cons (PLift.up h))
  simpa using hle

/-- Triangle inequality for directed shortest-path distances between reachable pairs. -/
theorem digraphDist_triangle {D : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {u v x : V}
    (h1 : DigraphReachable D u v) (h2 : DigraphReachable D v x) :
    digraphDist D w u x ≤ digraphDist D w u v + digraphDist D w v x := by
  obtain ⟨p₀⟩ := digraphReachable_iff_nonempty_arrowWalk.mp h1
  obtain ⟨q₀⟩ := digraphReachable_iff_nonempty_arrowWalk.mp h2
  have hS1 : { c : ℝ | ∃ p : TauCeti.ArrowWalk D.AdjHom u v,
      digraphWalkWeight w p = c }.Nonempty := ⟨_, p₀, rfl⟩
  have hS2 : { c : ℝ | ∃ q : TauCeti.ArrowWalk D.AdjHom v x,
      digraphWalkWeight w q = c }.Nonempty := ⟨_, q₀, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨p, rfl⟩, hc₁⟩ := exists_lt_of_csInf_lt hS1 (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨_, ⟨q, rfl⟩, hc₂⟩ := exists_lt_of_csInf_lt hS2 (lt_add_of_pos_right _ (half_pos hε))
  change digraphWalkWeight w p < digraphDist D w u v + ε / 2 at hc₁
  change digraphWalkWeight w q < digraphDist D w v x + ε / 2 at hc₂
  have htri : digraphDist D w u x ≤ digraphWalkWeight w p + digraphWalkWeight w q :=
    (digraphDist_le hw (p.comp q)).trans_eq (digraphWalkWeight_comp w p q)
  linarith

/-- Adding arcs can only decrease directed shortest-path distances between reachable pairs. -/
theorem digraphDist_anti {H D : Digraph V} (hHD : H ≤ D) {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {u v : V} (hr : DigraphReachable H u v) :
    digraphDist D w u v ≤ digraphDist H w u v := by
  obtain ⟨p₀⟩ := digraphReachable_iff_nonempty_arrowWalk.mp hr
  refine le_csInf ⟨digraphWalkWeight w p₀, p₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩
  rw [← digraphWalkWeight_liftArrowWalk hHD w p]
  exact digraphDist_le hw (liftArrowWalk hHD p)

/-- On a finite digraph with nonnegative arc weights, every reachable pair admits a simple
directed path attaining `digraphDist`. -/
theorem exists_isPath_digraphWalkWeight_eq_digraphDist [Finite V] {D : Digraph V}
    {w : V → V → ℝ} (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {u v : V}
    (hr : DigraphReachable D u v) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧
      digraphWalkWeight w p = digraphDist D w u v := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have : ∀ a b : V, Subsingleton (D.AdjHom a b) := fun _ _ ↦ inferInstance
  let f : { p : TauCeti.ArrowWalk D.AdjHom u v // p.IsPath } →
      Fin (Fintype.card V + 1) × (Fin (Fintype.card V + 1) → Option V) :=
    fun p ↦ (⟨p.1.vertices.length,
      Nat.lt_succ_of_le (TauCeti.ArrowWalk.isPath_def _ |>.mp p.2).length_le_card⟩,
      fun i ↦ p.1.vertices[i.1]?)
  have hf : Function.Injective f := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    refine Subtype.ext (TauCeti.ArrowWalk.vertices_injective ?_)
    refine List.ext_getElem? fun i ↦ ?_
    by_cases hi : i < Fintype.card V + 1
    · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩
    · have hp_ge : p.vertices.length ≤ i := by
        have := (TauCeti.ArrowWalk.isPath_def _ |>.mp hp).length_le_card; omega
      have hq_ge : q.vertices.length ≤ i := by
        have := (TauCeti.ArrowWalk.isPath_def _ |>.mp hq).length_le_card; omega
      rw [List.getElem?_eq_none hp_ge, List.getElem?_eq_none hq_ge]
  have : Finite { p : TauCeti.ArrowWalk D.AdjHom u v // p.IsPath } :=
    Finite.of_injective f hf
  obtain ⟨p₀⟩ := digraphReachable_iff_nonempty_arrowWalk.mp hr
  obtain ⟨p₁, hp₁, _⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset p₀
  let S := Set.range fun p : { p : TauCeti.ArrowWalk D.AdjHom u v // p.IsPath } ↦
    digraphWalkWeight w p.1
  have hne : S.Nonempty := ⟨_, ⟨p₁, hp₁⟩, rfl⟩
  have hfin : S.Finite := Set.finite_range _
  obtain ⟨⟨p, hp⟩, hpeq⟩ := hfin.isClosed.csInf_mem hne hfin.bddBelow
  refine ⟨p, hp, hpeq.trans (le_antisymm ?_ ?_)⟩
  · refine le_csInf ⟨_, p₀, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨q', hq'path, hq'sub⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset q
    refine (csInf_le hfin.bddBelow ⟨⟨q', hq'path⟩, rfl⟩).trans ?_
    have hsp : q'.arrows.Subperm q.arrows := hq'path.nodup_arrows.subperm hq'sub
    obtain ⟨l, hlperm, hlsub⟩ := hsp
    dsimp only
    unfold digraphWalkWeight
    rw [← (hlperm.map fun a ↦ w a.1 a.2.1).sum_eq]
    exact (hlsub.map fun a ↦ w a.1 a.2.1).sum_le_sum fun x hx ↦ by
      rw [List.mem_map] at hx
      obtain ⟨⟨a, b, e⟩, _, rfl⟩ := hx
      exact hw e.down
  · refine le_csInf hne ?_
    rintro _ ⟨⟨q, _⟩, rfl⟩
    exact digraphDist_le hw q

/-- A weighted directed multiplicative `α`-spanner (`def:spanner`, `main.tex:101-104`):
`H` is a spanning subdigraph of `D` preserving directed reachability and satisfying
`d_H(u, v) ≤ α · d_D(u, v)` for all `D`-reachable vertex pairs `(u, v)`. -/
def IsDirectedMultSpanner (D : Digraph V) (w : V → V → ℝ) (α : ℝ) (H : Digraph V) : Prop :=
  H ≤ D ∧ ∀ u v : V, DigraphReachable D u v →
    DigraphReachable H u v ∧ digraphDist H w u v ≤ α * digraphDist D w u v

/-- Characterization of `IsDirectedMultSpanner`. -/
theorem isDirectedMultSpanner_iff {D H : Digraph V} {w : V → V → ℝ} {α : ℝ} :
    IsDirectedMultSpanner D w α H ↔
      H ≤ D ∧ ∀ u v : V, DigraphReachable D u v →
        DigraphReachable H u v ∧ digraphDist H w u v ≤ α * digraphDist D w u v :=
  Iff.rfl

/-- Any digraph `D` is trivially a directed multiplicative `α`-spanner of itself for `1 ≤ α`
(`main.tex:106`). -/
theorem isDirectedMultSpanner_self (D : Digraph V) {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} (hα : 1 ≤ α) :
    IsDirectedMultSpanner D w α D := by
  refine ⟨le_rfl, fun u v hr ↦ ⟨hr, ?_⟩⟩
  have hnn : 0 ≤ digraphDist D w u v := digraphDist_nonneg hw u v
  nlinarith

/-- Adding arcs within `D` preserves the directed multiplicative `α`-spanner property. -/
theorem IsDirectedMultSpanner.mono_graph {D H H' : Digraph V} {w : V → V → ℝ} {α : ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b)
    (h : IsDirectedMultSpanner D w α H) (hHH' : H ≤ H') (hH'D : H' ≤ D) :
    IsDirectedMultSpanner D w α H' := by
  refine ⟨hH'D, fun u v hr ↦ ?_⟩
  obtain ⟨hrH, hdH⟩ := h.2 u v hr
  exact ⟨hrH.mono hHH',
    (digraphDist_anti hHH' (fun _ _ hab ↦ hw (hH'D hab)) hrH).trans hdH⟩

/-- Adjacent-pair characterization of directed multiplicative `α`-spanners for `0 ≤ α` and
nonnegative arc weights. -/
theorem isDirectedMultSpanner_iff_forall_adj {D H : Digraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} (hα : 0 ≤ α) :
    IsDirectedMultSpanner D w α H ↔
      H ≤ D ∧ ∀ u v : V, D.Adj u v →
        DigraphReachable H u v ∧ digraphDist H w u v ≤ α * w u v := by
  constructor
  · intro h
    refine ⟨h.1, fun u v hab ↦ ?_⟩
    obtain ⟨hrH, hdH⟩ := h.2 u v (digraphReachable_of_adj hab)
    exact ⟨hrH, hdH.trans (mul_le_mul_of_nonneg_left (digraphDist_adj_le hw hab) hα)⟩
  · rintro ⟨hHD, hadj⟩
    have hwH : ∀ ⦃a b : V⦄, H.Adj a b → 0 ≤ w a b := fun _ _ hab ↦ hw (hHD hab)
    have hwalk : ∀ {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v),
        DigraphReachable H u v ∧ digraphDist H w u v ≤ α * digraphWalkWeight w p := by
      intro u v p
      induction p with
      | nil =>
        refine ⟨digraphReachable_refl H u, ?_⟩
        simp [digraphDist_self hwH]
      | @cons b c q e ih =>
        obtain ⟨hr_ub, hd_ub⟩ := ih
        obtain ⟨hr_bc, hd_bc⟩ := hadj b c e.down
        refine ⟨hr_ub.trans hr_bc, ?_⟩
        calc digraphDist H w u c
            ≤ digraphDist H w u b + digraphDist H w b c :=
              digraphDist_triangle hwH hr_ub hr_bc
          _ ≤ α * digraphWalkWeight w q + α * w b c := add_le_add hd_ub hd_bc
          _ = α * digraphWalkWeight w (TauCeti.ArrowWalk.cons q e) := by
              rw [digraphWalkWeight_cons]; ring
    refine ⟨hHD, fun u v hr ↦ ?_⟩
    obtain ⟨p₀⟩ := digraphReachable_iff_nonempty_arrowWalk.mp hr
    refine ⟨(hwalk p₀).1, ?_⟩
    by_cases hα0 : α = 0
    · subst hα0
      simpa using (hwalk p₀).2
    · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have hdiv : digraphDist H w u v / α ≤ digraphDist D w u v := by
        refine le_csInf ⟨digraphWalkWeight w p₀, p₀, rfl⟩ ?_
        rintro _ ⟨q, rfl⟩
        rw [div_le_iff₀ hα_pos, mul_comm]
        exact (hwalk q).2
      rwa [div_le_iff₀ hα_pos, mul_comm] at hdiv

/-- Number of directed arcs of `H : Digraph V`, defined via `Set.ncard`. -/
noncomputable def digraphSpannerSize (H : Digraph V) : ℕ :=
  { e : V × V | H.Adj e.1 e.2 }.ncard

/-- Strict subdigraph inclusion strictly decreases `digraphSpannerSize` on finite vertex types. -/
theorem digraphSpannerSize_lt_of_lt [Finite V] {H₁ H₂ : Digraph V} (h : H₁ < H₂) :
    digraphSpannerSize H₁ < digraphSpannerSize H₂ := by
  have hsub : { e : V × V | H₁.Adj e.1 e.2 } ⊂ { e : V × V | H₂.Adj e.1 e.2 } := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ h.le he, fun heq ↦ h.ne ?_⟩
    exact Digraph.adj_inj.mp (funext fun x ↦ funext fun y ↦ propext
      (by simpa using Set.ext_iff.mp heq (x, y)))
  exact Set.ncard_lt_ncard hsub (Set.toFinite _)

/-- Sparseness of a directed subgraph `H` relative to `D` (`main.tex:106`). -/
noncomputable def digraphSpannerSparseness (D H : Digraph V) : ℝ :=
  (digraphSpannerSize H : ℝ) / (digraphSpannerSize D : ℝ)

/-- A sparsest directed multiplicative `α`-spanner (`def:spanner-problem`, `main.tex:107-109`). -/
def IsDirectedSparsestSpanner (D : Digraph V) (w : V → V → ℝ) (α : ℝ)
    (H : Digraph V) : Prop :=
  IsDirectedMultSpanner D w α H ∧
    ∀ H' : Digraph V, IsDirectedMultSpanner D w α H' →
      digraphSpannerSparseness D H ≤ digraphSpannerSparseness D H'

/-- Every finite digraph with nonnegative arc weights admits a sparsest directed `α`-spanner
for `1 ≤ α` (`def:spanner-problem`, `main.tex:107-109`). -/
theorem exists_isDirectedSparsestSpanner [Finite V] (D : Digraph V) {w : V → V → ℝ}
    (hw : ∀ ⦃a b : V⦄, D.Adj a b → 0 ≤ w a b) {α : ℝ} (hα : 1 ≤ α) :
    ∃ H : Digraph V, IsDirectedSparsestSpanner D w α H := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let S : Finset (Digraph V) :=
    Finset.univ.filter fun H ↦ IsDirectedMultSpanner D w α H
  have hne : S.Nonempty := ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isDirectedMultSpanner_self D hw hα⟩⟩
  obtain ⟨H, hHmem, hHmin⟩ := Finset.exists_min_image S
    (fun H ↦ digraphSpannerSparseness D H) hne
  exact ⟨H, (Finset.mem_filter.mp hHmem).2, fun H' hH' ↦
    hHmin H' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'⟩)⟩

end DirectedSpanner

end Papers.arxiv_2107_02018
