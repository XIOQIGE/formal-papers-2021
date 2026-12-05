module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Manne, Geevarghese Philip, Saket
   Saurabh, Prafullkumar Tale, "$\alpha$-approximate Reductions: a Novel Source of Heuristics
   for Better Approximation Algorithms", arXiv:2106.14169, https://arxiv.org/abs/2106.14169.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.Kernelization
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Computability.Partrec
public import Mathlib.Data.EReal.Basic
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries: Graph Theory and the Lossy Kernelization Framework

This module formalizes Section 2 (`sec:prelims`) of Manne, Philip, Saurabh, and Tale,
*"$\alpha$-approximate Reductions: a Novel Source of Heuristics for Better Approximation
Algorithms"* (`arXiv:2106.14169`), covering:

* the mediant inequality (`main.tex:496`) and the extended-nonnegative approximation ratio
  convention `approxRatio`;
* graph-theoretic preliminaries (`subsec:graph`, `main.tex:498-541`), reusing canonical
  `Mathlib.Combinatorics.SimpleGraph`, `CslibFrontier` (`SimpleGraph.IsDominatingSet`), and
  `PaperLib` (`SimpleGraph.IsDegenerate`) carriers together with the generalized blue-red
  dominating set structure `BlueRedGraph`;
* Definitions 2.1–2.5 of the lossy kernelization framework (`subsec:lossy`, `main.tex:542-648`):
  parameterized optimization/minimization problems, $\alpha$-approximate reduction rules,
  strict $\alpha$-approximate reduction rules, $\alpha$-approximate kernels, and classical
  kernelization (directly referencing `Cslib.Complexity.IsKernelization`).

## Main definitions

* `Papers.arxiv_2106_14169.approxRatio`: extended-nonnegative approximation ratio with the
  standard lossy-kernelization convention `0 / 0 = 1`, `a / 0 = ⊤` (`a > 0`), `⊤ / b = ⊤`.
* `Papers.arxiv_2106_14169.closedNeighborFinset`,
  `Papers.arxiv_2106_14169.setClosedNeighborFinset`,
  `Papers.arxiv_2106_14169.setOpenNeighborFinset`,
  `Papers.arxiv_2106_14169.Dominates`: closed/open neighborhoods and set domination.
* `Papers.arxiv_2106_14169.BlueRedGraph`: a finite simple graph equipped with a bipartition
  `(V_b, V_r)` of its vertex set into blue (yet to be dominated) and red (already dominated)
  vertices.
* `Papers.arxiv_2106_14169.ParameterizedOptProblem`,
  `Papers.arxiv_2106_14169.ParameterizedMinProblem`: Definition 2.1 (`main.tex:552-553`).
* `Papers.arxiv_2106_14169.ApproxReductionRule`: Definition 2.2 (`main.tex:571-580`).
* `Papers.arxiv_2106_14169.StrictApproxReductionRule`: Definition 2.3 (`main.tex:595-602`).
* `Papers.arxiv_2106_14169.ApproxKernel`: Definition 2.4 (`main.tex:625-630`).
* `Papers.arxiv_2106_14169.ClassicalKernelization`: Definition 2.5 (`main.tex:635-642`).

## Main results

* `Papers.arxiv_2106_14169.add_div_add_le_max_div`,
  `Papers.arxiv_2106_14169.approxRatio_add_le_max_one`,
  `Papers.arxiv_2106_14169.approxRatio_two_mul_le`: mediant and approximation-ratio bounds.
* `Papers.arxiv_2106_14169.averageDegree_eq_two_mul_card_edges_div`,
  `Papers.arxiv_2106_14169.card_edgeFinset_le_of_isDegenerate`,
  `Papers.arxiv_2106_14169.BlueRedGraph.isSolution_ofGraph_iff`: graph-theoretic preliminaries.
* `Papers.arxiv_2106_14169.ApproxReductionRule.isApproxSolution_lift`,
  `Papers.arxiv_2106_14169.ApproxReductionRule.comp`,
  `Papers.arxiv_2106_14169.StrictApproxReductionRule.toApproxReductionRule`,
  `Papers.arxiv_2106_14169.StrictApproxReductionRule.comp`: structural closure properties of
  approximate and strict approximate reduction rules.
-/

public section

namespace Papers.arxiv_2106_14169

open Turing.MultiTapeTM

/-! ### Mediant Inequality and Approximation Ratio -/

section Mediant

/-- Mediant inequality (`main.tex:496`): for `z > 0` and `w > 0`,
`(x + y) / (z + w) ≤ max (x / z) (y / w)`. -/
theorem add_div_add_le_max_div {x y z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    (x + y) / (z + w) ≤ max (x / z) (y / w) := by
  have hzw : 0 < z + w := add_pos hz hw
  rw [div_le_iff₀ hzw]
  have hx : x ≤ max (x / z) (y / w) * z := by
    have h1 : x / z ≤ max (x / z) (y / w) := le_max_left _ _
    exact (div_le_iff₀ hz).mp h1
  have hy : y ≤ max (x / z) (y / w) * w := by
    have h2 : y / w ≤ max (x / z) (y / w) := le_max_right _ _
    exact (div_le_iff₀ hw).mp h2
  linarith

/-- Extended-nonnegative mediant inequality for finite positive denominators. -/
theorem add_div_add_le_max_div_ennreal {x y z w : ENNReal}
    (hz0 : z ≠ 0) (hzT : z ≠ ⊤) (hw0 : w ≠ 0) (hwT : w ≠ ⊤) :
    (x + y) / (z + w) ≤ max (x / z) (y / w) := by
  have hzw0 : z + w ≠ 0 := by simp [hz0]
  have hzwT : z + w ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hzT, hwT⟩
  rw [ENNReal.div_le_iff_le_mul (Or.inl hzw0) (Or.inl hzwT), mul_add]
  have hx : x ≤ max (x / z) (y / w) * z :=
    (ENNReal.div_le_iff_le_mul (Or.inl hz0) (Or.inl hzT)).mp (le_max_left _ _)
  have hy : y ≤ max (x / z) (y / w) * w :=
    (ENNReal.div_le_iff_le_mul (Or.inl hw0) (Or.inl hwT)).mp (le_max_right _ _)
  exact add_le_add hx hy

/-- Approximation ratio `val / opt` in `ENNReal` following the lossy kernelization convention:
invalid solutions (`val = ⊤`) have ratio `⊤`; when `opt = 0`, ratio is `1` if `val = 0` and
`⊤` otherwise; when `0 < opt < ⊤`, ratio is `val / opt`. -/
@[expose] noncomputable def approxRatio (val opt : ENNReal) : ENNReal :=
  if val = ⊤ then ⊤ else if opt = 0 then if val = 0 then 1 else ⊤ else val / opt

@[simp]
theorem approxRatio_top_left (opt : ENNReal) : approxRatio ⊤ opt = ⊤ := by
  simp [approxRatio]

@[simp]
theorem approxRatio_zero_zero : approxRatio 0 0 = 1 := by
  simp [approxRatio]

theorem approxRatio_of_pos {val opt : ENNReal} (hval : val ≠ ⊤) (hopt : opt ≠ 0) :
    approxRatio val opt = val / opt := by
  simp [approxRatio, hval, hopt]

@[gcongr]
theorem approxRatio_mono_left {v₁ v₂ opt : ENNReal} (h : v₁ ≤ v₂) :
    approxRatio v₁ opt ≤ approxRatio v₂ opt := by
  by_cases hv₂ : v₂ = ⊤
  · simp [hv₂]
  · have hv₁ : v₁ ≠ ⊤ := ne_top_of_le_ne_top hv₂ h
    by_cases hopt : opt = 0
    · simp only [approxRatio, hv₁, hv₂, hopt, ↓reduceIte]
      by_cases h1 : v₁ = 0
      · simp only [h1, ↓reduceIte]
        split_ifs <;> simp
      · have h2 : v₂ ≠ 0 := fun h0 => h1 (le_antisymm (h0 ▸ h) (bot_le))
        simp [h1, h2]
    · simp only [approxRatio, hv₁, hv₂, hopt, ↓reduceIte]
      exact ENNReal.div_le_div_right h opt

theorem approxRatio_anti_right {val o₁ o₂ : ENNReal} (h : o₁ ≤ o₂) :
    approxRatio val o₂ ≤ approxRatio val o₁ := by
  by_cases hv : val = ⊤
  · simp [hv]
  · by_cases ho₁ : o₁ = 0
    · simp only [approxRatio, hv, ho₁, ↓reduceIte]
      by_cases hv0 : val = 0
      · simp only [hv0, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · simp
      · simp only [hv0, ↓reduceIte]
        exact le_top
    · have ho₂ : o₂ ≠ 0 := fun h0 => ho₁ (le_antisymm (h0 ▸ h) (bot_le))
      simp only [approxRatio, hv, ho₁, ho₂, ↓reduceIte]
      exact ENNReal.div_le_div_left h val

theorem one_le_approxRatio {val opt : ENNReal} (h : opt ≤ val) :
    1 ≤ approxRatio val opt := by
  by_cases hv : val = ⊤
  · simp [hv]
  · by_cases ho : opt = 0
    · simp only [approxRatio, hv, ho, ↓reduceIte]
      split_ifs <;> simp
    · have hoT : opt ≠ ⊤ := ne_top_of_le_ne_top hv h
      rw [approxRatio_of_pos hv ho, ENNReal.le_div_iff_mul_le (Or.inl ho) (Or.inl hoT)]
      simpa using h

/-- Adding the same finite nonnegative offset `d` to numerator and denominator yields a ratio
at most `max (approxRatio val opt) 1`. -/
theorem approxRatio_add_le_max_one {val opt d : ENNReal}
    (hoT : opt ≠ ⊤) (hdT : d ≠ ⊤) :
    approxRatio (val + d) (opt + d) ≤ max (approxRatio val opt) 1 := by
  by_cases hv : val = ⊤
  · simp [hv]
  · have hvdT : val + d ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hv, hdT⟩
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hod0 : opt + d ≠ 0 := by simp [hd0]
      rw [approxRatio_of_pos hvdT hod0]
      by_cases ho0 : opt = 0
      · by_cases hv0 : val = 0
        · simp [ho0, hv0, ENNReal.div_self hd0 hdT]
        · simp [approxRatio, hv, ho0, hv0]
      · rw [approxRatio_of_pos hv ho0]
        calc (val + d) / (opt + d)
            ≤ max (val / opt) (d / d) :=
              add_div_add_le_max_div_ennreal ho0 hoT hd0 hdT
          _ = max (val / opt) 1 := by rw [ENNReal.div_self hd0 hdT]

/-- Doubling numerator bound with non-decreasing denominator multiplies the approximation ratio
by at most `2`. -/
theorem approxRatio_two_mul_le {v₁ v₂ o₁ o₂ : ENNReal}
    (hv : v₁ ≤ 2 * v₂) (ho : o₂ ≤ o₁) :
    approxRatio v₁ o₁ ≤ 2 * approxRatio v₂ o₂ := by
  calc approxRatio v₁ o₁
      ≤ approxRatio (2 * v₂) o₂ :=
        (approxRatio_mono_left hv).trans (approxRatio_anti_right ho)
    _ ≤ 2 * approxRatio v₂ o₂ := by
        by_cases hv₂ : v₂ = ⊤
        · simp [hv₂]
        · have h2v₂ : 2 * v₂ ≠ ⊤ := ENNReal.mul_ne_top (by simp) hv₂
          by_cases ho₂ : o₂ = 0
          · simp only [approxRatio, hv₂, h2v₂, ho₂, ↓reduceIte]
            by_cases hv₂0 : v₂ = 0
            · simp [hv₂0]
            · simp [hv₂0]
          · rw [approxRatio_of_pos h2v₂ ho₂, approxRatio_of_pos hv₂ ho₂, mul_div_assoc]

end Mediant

/-! ### Graph Theory Preliminaries (`subsec:graph`, `main.tex:498-541`) -/

section GraphTheory

variable {V : Type*}

/-- Closed neighborhood `N_G[v] = {v} ∪ N_G(v)` of a vertex `v` (`main.tex:508`). -/
@[expose] def closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  insert v (G.neighborFinset v)

theorem mem_closedNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ closedNeighborFinset G v ↔ w = v ∨ G.Adj v w := by
  simp [closedNeighborFinset]

theorem self_mem_closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ closedNeighborFinset G v :=
  Finset.mem_insert_self v _

theorem mem_closedNeighborFinset_comm [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ closedNeighborFinset G v ↔ v ∈ closedNeighborFinset G w := by
  simp only [mem_closedNeighborFinset, eq_comm, SimpleGraph.adj_comm]

theorem card_closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (closedNeighborFinset G v).card = G.degree v + 1 := by
  rw [closedNeighborFinset, Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree]

/-- Closed neighborhood `N_G[S] = ⋃_{v ∈ S} N_G[v]` of a vertex subset `S` (`main.tex:512`). -/
@[expose] def setClosedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion (closedNeighborFinset G)

theorem mem_setClosedNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {w : V} :
    w ∈ setClosedNeighborFinset G S ↔ w ∈ S ∨ ∃ v ∈ S, G.Adj v w := by
  simp only [setClosedNeighborFinset, Finset.mem_biUnion, mem_closedNeighborFinset]
  constructor
  · rintro ⟨v, hv, rfl | hadj⟩
    · exact Or.inl hv
    · exact Or.inr ⟨v, hv, hadj⟩
  · rintro (hw | ⟨v, hv, hadj⟩)
    · exact ⟨w, hw, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr hadj⟩

/-- Open neighborhood `N_G(S) = (⋃_{v ∈ S} N_G(v)) \ S` of a vertex subset `S` (`main.tex:511`). -/
@[expose] def setOpenNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  (S.biUnion fun v => G.neighborFinset v) \ S

theorem mem_setOpenNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {w : V} :
    w ∈ setOpenNeighborFinset G S ↔ (∃ v ∈ S, G.Adj v w) ∧ w ∉ S := by
  simp [setOpenNeighborFinset]

/-- Set `S` dominates set `W` in `G` when `W ⊆ N_G[S]` (`main.tex:523-524`). -/
@[expose] def Dominates (G : SimpleGraph V) (S W : Set V) : Prop :=
  ∀ w ∈ W, w ∈ S ∨ ∃ s ∈ S, G.Adj s w

theorem dominates_finset_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S W : Finset V} :
    Dominates G (S : Set V) (W : Set V) ↔ W ⊆ setClosedNeighborFinset G S := by
  simp only [Dominates, Finset.subset_iff, mem_setClosedNeighborFinset, Finset.mem_coe]

/-- A subset `S` dominates `V(G)` if and only if `S` is a dominating set (`main.tex:524-528`),
connecting directly to `SimpleGraph.IsDominatingSet` from `CslibFrontier`. -/
theorem dominates_univ_iff_isDominatingSet {G : SimpleGraph V} {S : Set V} :
    Dominates G S Set.univ ↔ G.IsDominatingSet S := by
  rw [SimpleGraph.isDominatingSet_iff]
  simp only [Dominates, Set.mem_univ, forall_true_left, SimpleGraph.adj_comm]

/-- A vertex `v` is a *pendant* vertex in `G` if its degree is `1` (`main.tex:515`). -/
@[expose] def IsPendant [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = 1

theorem isPendant_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    IsPendant G v ↔ G.degree v = 1 := Iff.rfl

/-- If `v` is a pendant vertex adjacent to `u`, then `N_G(v) = {u}`. -/
theorem IsPendant.neighborFinset_eq_singleton [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v u : V} (hp : IsPendant G v) (hvu : G.Adj v u) :
    G.neighborFinset v = {u} := by
  have hcard : (G.neighborFinset v).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hp
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr hvu
  rw [hw, Finset.mem_singleton] at hu
  subst hu
  exact hw

/-- If `v` is a pendant vertex, it has a unique neighbor in `G`. -/
theorem IsPendant.existsUnique_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hp : IsPendant G v) : ∃! u : V, G.Adj v u := by
  have hcard : (G.neighborFinset v).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hp
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
  refine ⟨u, ?_, ?_⟩
  · exact (SimpleGraph.mem_neighborFinset G v u).mp (hu ▸ Finset.mem_singleton_self u)
  · intro w hvw
    have hw : w ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w).mpr hvw
    rw [hu, Finset.mem_singleton] at hw
    exact hw

/-- Average degree `avg_deg(G) = (1 / |V(G)|) * ∑_{v ∈ V(G)} deg(v)` (`main.tex:517-518`). -/
@[expose] noncomputable def averageDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)

/-- Average degree formula `avg_deg(G) = 2 |E(G)| / |V(G)|` (`main.tex:518-519`). -/
theorem averageDegree_eq_two_mul_card_edges_div [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    averageDegree G = (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) := by
  unfold averageDegree
  have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum]

/-- Edge bound for `d`-degenerate graphs (`main.tex:520-521`): if `G` is `d`-degenerate, then
`|E(G)| ≤ d |V(G)|`, recalling `SimpleGraph.IsDegenerate.card_edgeFinset_le` from `PaperLib`. -/
theorem card_edgeFinset_le_of_isDegenerate [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {d : ℕ} (h : G.IsDegenerate d) :
    G.edgeFinset.card ≤ d * Fintype.card V :=
  h.card_edgeFinset_le

/-- Subgraph-degeneracy edge bound (`main.tex:519-521`): if every nonempty subgraph of a finite
graph `G` has a vertex of degree at most `d`, then `|E(G)| ≤ d |V(G)|`. -/
theorem card_edgeFinset_le_of_isSubgraphDegenerate [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (h : G.IsSubgraphDegenerate d) :
    G.edgeFinset.card ≤ d * Fintype.card V :=
  h.isDegenerate.card_edgeFinset_le

/-- A graph `G` with a bipartition `(V_b, V_r)` of its vertex set into blue vertices (`V_b`, yet
to be dominated) and red vertices (`V_r`, already dominated), as in `main.tex:532-540`. -/
@[ext]
structure BlueRedGraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying simple undirected graph `G`. -/
  graph : SimpleGraph V
  /-- Set `V_b` of blue vertices requiring domination. -/
  blue : Finset V
  /-- Set `V_r` of red vertices already dominated. -/
  red : Finset V
  /-- Disjointness of the bipartition `(V_b, V_r)`. -/
  disjoint_blue_red : Disjoint blue red
  /-- Coverage `V_b ∪ V_r = V(G)`. -/
  union_eq_univ : blue ∪ red = Finset.univ

namespace BlueRedGraph

variable [Fintype V] [DecidableEq V]

/-- Construct a `BlueRedGraph` from a graph `G` and blue set `V_b`, setting `V_r = V(G) \ V_b`. -/
@[expose] def ofBlue (G : SimpleGraph V) (blue : Finset V) : BlueRedGraph V where
  graph := G
  blue := blue
  red := Finset.univ \ blue
  disjoint_blue_red := Finset.disjoint_sdiff
  union_eq_univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    exact em (v ∈ blue)

@[simp]
theorem ofBlue_graph (G : SimpleGraph V) (blue : Finset V) :
    (ofBlue G blue).graph = G := rfl

@[simp]
theorem ofBlue_blue (G : SimpleGraph V) (blue : Finset V) :
    (ofBlue G blue).blue = blue := rfl

@[simp]
theorem ofBlue_red (G : SimpleGraph V) (blue : Finset V) :
    (ofBlue G blue).red = Finset.univ \ blue := rfl

/-- Embed a classical `Dominating Set` instance `G` as `G(V(G), ∅)` (`main.tex:539-540`). -/
@[expose] def ofGraph (G : SimpleGraph V) : BlueRedGraph V where
  graph := G
  blue := Finset.univ
  red := ∅
  disjoint_blue_red := Finset.disjoint_empty_right _
  union_eq_univ := Finset.union_empty _

/-- Move a set `T` of vertices from `V_b` to `V_r`, yielding `G(V_b \ T, V_r ∪ T)`. -/
@[expose] def moveToRed (B : BlueRedGraph V) (T : Finset V) : BlueRedGraph V where
  graph := B.graph
  blue := B.blue \ T
  red := B.red ∪ T
  disjoint_blue_red := by
    rw [Finset.disjoint_left]
    intro v hv hvr
    simp only [Finset.mem_sdiff] at hv
    simp only [Finset.mem_union] at hvr
    rcases hvr with hr | ht
    · exact Finset.disjoint_left.mp B.disjoint_blue_red hv.1 hr
    · exact hv.2 ht
  union_eq_univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
    have hv : v ∈ B.blue ∨ v ∈ B.red := by
      have := B.union_eq_univ ▸ Finset.mem_univ v
      exact Finset.mem_union.mp this
    tauto

@[simp]
theorem moveToRed_graph (B : BlueRedGraph V) (T : Finset V) :
    (B.moveToRed T).graph = B.graph := rfl

@[simp]
theorem moveToRed_blue (B : BlueRedGraph V) (T : Finset V) :
    (B.moveToRed T).blue = B.blue \ T := rfl

@[simp]
theorem moveToRed_red (B : BlueRedGraph V) (T : Finset V) :
    (B.moveToRed T).red = B.red ∪ T := rfl

/-- A vertex subset `S` is a valid solution to `G(V_b, V_r)` iff `V_b ⊆ N_G[S]`
(`main.tex:535-536`). -/
@[expose] def IsSolution (B : BlueRedGraph V) (S : Finset V) : Prop :=
  Dominates B.graph (S : Set V) (B.blue : Set V)

theorem isSolution_iff (B : BlueRedGraph V) (S : Finset V) :
    B.IsSolution S ↔ ∀ v ∈ B.blue, v ∈ S ∨ ∃ s ∈ S, B.graph.Adj s v := Iff.rfl

theorem isSolution_iff_subset (B : BlueRedGraph V) [DecidableRel B.graph.Adj] (S : Finset V) :
    B.IsSolution S ↔ B.blue ⊆ setClosedNeighborFinset B.graph S :=
  dominates_finset_iff

theorem isSolution_univ (B : BlueRedGraph V) : B.IsSolution Finset.univ :=
  fun v _ => Or.inl (Finset.mem_univ v)

theorem IsSolution.mono {B : BlueRedGraph V} {S T : Finset V}
    (hS : B.IsSolution S) (hST : S ⊆ T) : B.IsSolution T := fun v hv => by
  rcases hS v hv with h | ⟨s, hs, hadj⟩
  · exact Or.inl (hST h)
  · exact Or.inr ⟨s, hST hs, hadj⟩

/-- Classical Dominating Set reduces to Generalized Dominating Set via `V_b = V(G), V_r = ∅`
(`main.tex:539-540`). -/
theorem isSolution_ofGraph_iff (G : SimpleGraph V) (S : Finset V) :
    (BlueRedGraph.ofGraph G).IsSolution S ↔ G.IsDominatingSet (S : Set V) := by
  simpa [ofGraph, IsSolution, Finset.coe_univ] using
    (dominates_univ_iff_isDominatingSet (G := G) (S := (S : Set V)))

end BlueRedGraph

end GraphTheory

/-! ### Lossy Kernelization Framework (`subsec:lossy`, `main.tex:542-648`) -/

section LossyKernelization

/-- **Definition 2.1 (`main.tex:552-553`)**: A parameterized optimization problem is a function
`Π : Inst × ℕ × Sol → ℝ ∪ {±∞}` (encoded over `{0, 1}^*`), where a solution `S` to `(I, k)`
satisfies `|S| ≤ |I| + k`. -/
structure ParameterizedOptProblem {Inst Sol : Type}
    (encI : Inst ↪ List Bool) (encS : Sol ↪ List Bool) where
  /-- Objective value `Π(I, k, S) ∈ ℝ ∪ {±∞}`. -/
  val : Inst → ℕ → Sol → EReal

/-- Solution length condition `|S| ≤ |I| + k` (`main.tex:556-557`). -/
@[expose] def ParameterizedOptProblem.IsSolution {Inst Sol : Type}
    {encI : Inst ↪ List Bool} {encS : Sol ↪ List Bool}
    (_P : ParameterizedOptProblem encI encS) (I : Inst) (k : ℕ) (S : Sol) : Prop :=
  (encS S).length ≤ (encI I).length + k

/-- A nonnegative parameterized minimization problem `Π : Inst × ℕ × Sol → ℝ≥0∞`
(`main.tex:552-568`), specializing `ParameterizedOptProblem` to nonnegative objective values. -/
structure ParameterizedMinProblem {Inst Sol : Type}
    (encI : Inst ↪ List Bool) (encS : Sol ↪ List Bool) where
  /-- Nonnegative objective value `Π(I, k, S) ∈ [0, ∞]`. -/
  val : Inst → ℕ → Sol → ENNReal

namespace ParameterizedMinProblem

variable {Inst Sol : Type} {encI : Inst ↪ List Bool} {encS : Sol ↪ List Bool}

/-- Embed a nonnegative minimization problem into `ParameterizedOptProblem` (`EReal`). -/
@[expose] noncomputable def toOptProblem (P : ParameterizedMinProblem encI encS) :
    ParameterizedOptProblem encI encS where
  val I k S := (P.val I k S : EReal)

/-- A string `S` is a candidate solution to `(I, k)` when `|S| ≤ |I| + k` (`main.tex:556-557`). -/
@[expose] def IsSolution (_P : ParameterizedMinProblem encI encS) (I : Inst) (k : ℕ) (S : Sol) :
    Prop :=
  (encS S).length ≤ (encI I).length + k

/-- Optimum value `OPT_Π(I, k) = inf { Π(I, k, S) | |S| ≤ |I| + k }` (`main.tex:561-562`). -/
@[expose] noncomputable def opt (P : ParameterizedMinProblem encI encS) (I : Inst) (k : ℕ) :
    ENNReal :=
  sInf {v : ENNReal | ∃ S : Sol, P.IsSolution I k S ∧ P.val I k S = v}

theorem opt_le_val (P : ParameterizedMinProblem encI encS) {I : Inst} {k : ℕ} {S : Sol}
    (hS : P.IsSolution I k S) :
    P.opt I k ≤ P.val I k S :=
  sInf_le ⟨S, hS, rfl⟩

/-- `S` is an optimum solution for `(I, k)` when `|S| ≤ |I| + k` and `Π(I, k, S) = OPT_Π(I, k)`
(`main.tex:563-564`). -/
@[expose] def IsOptSolution (P : ParameterizedMinProblem encI encS) (I : Inst) (k : ℕ) (S : Sol) :
    Prop :=
  P.IsSolution I k S ∧ P.val I k S = P.opt I k

/-- `S` is a `c`-factor approximate solution for `(I, k)` (`c ≥ 1`) when `|S| ≤ |I| + k` and
`Π(I, k, S) / OPT_Π(I, k) ≤ c` (`main.tex:564-566`). -/
@[expose] def IsApproxSolution (P : ParameterizedMinProblem encI encS) (c : ENNReal) (I : Inst)
    (k : ℕ) (S : Sol) : Prop :=
  1 ≤ c ∧ P.IsSolution I k S ∧ approxRatio (P.val I k S) (P.opt I k) ≤ c

theorem isApproxSolution_one_of_isOpt (P : ParameterizedMinProblem encI encS)
    {I : Inst} {k : ℕ} {S : Sol}
    (hS : P.IsOptSolution I k S) (hfin : P.val I k S ≠ ⊤) :
    P.IsApproxSolution 1 I k S := by
  refine ⟨le_rfl, hS.1, ?_⟩
  rw [hS.2]
  by_cases h0 : P.opt I k = 0
  · simp [h0]
  · have hT : P.opt I k ≠ ⊤ := hS.2 ▸ hfin
    rw [approxRatio_of_pos hT h0, ENNReal.div_self h0 hT]

end ParameterizedMinProblem

/-- **Definition 2.2 (`main.tex:571-580`)**: For `α ≥ 1` and a parameterized minimization problem
`P`, an *`α`-approximate reduction rule* is a pair of polynomial-time algorithms (`reduce` and
`lift`) mapping `(I, k)` to `(I', k')` and lifting any solution `S'` of `(I', k')` to a solution
`S` of `(I, k)` with `Π(I, k, S) / OPT(I, k) ≤ α · Π(I', k', S') / OPT(I', k')`. -/
structure ApproxReductionRule {Inst Sol : Type}
    {encI : Inst ↪ List Bool} {encS : Sol ↪ List Bool}
    (P : ParameterizedMinProblem encI encS) (α : ENNReal) where
  /-- Approximation factor satisfies `α ≥ 1`. -/
  one_le_alpha : 1 ≤ α
  /-- Approximation factor is finite (`α ∈ ℝ`). -/
  alpha_ne_top : α ≠ ⊤
  /-- Reduction algorithm `(I, k) ↦ (I', k')`. -/
  reduce : Inst × ℕ → Inst × ℕ
  /-- Solution lifting algorithm `((I, k), (I', k'), S') ↦ S`. -/
  lift : (Inst × ℕ) × (Inst × ℕ) × Sol → Sol
  /-- Reduction runs in time polynomial in `|I| + k`. -/
  reduce_polyTime :
    ComputableInPolyTime reduce (encPair encI encUnary) (encPair encI encUnary)
  /-- Solution lifting runs in polynomial time. -/
  lift_polyTime :
    ComputableInPolyTime lift
      (encPair (encPair encI encUnary) (encPair (encPair encI encUnary) encS)) encS
  /-- Lifted output is a valid candidate solution to `(I, k)`. -/
  lift_isSolution : ∀ (I : Inst) (k : ℕ) (S' : Sol),
    P.IsSolution (reduce (I, k)).1 (reduce (I, k)).2 S' →
    P.IsSolution I k (lift ((I, k), reduce (I, k), S'))
  /-- Approximation-ratio guarantee `Π(I, k, S) / OPT(I, k) ≤ α · Π(I', k', S') / OPT(I', k')`. -/
  ratio_le : ∀ (I : Inst) (k : ℕ) (S' : Sol),
    P.IsSolution (reduce (I, k)).1 (reduce (I, k)).2 S' →
    approxRatio (P.val I k (lift ((I, k), reduce (I, k), S'))) (P.opt I k) ≤
      α * approxRatio (P.val (reduce (I, k)).1 (reduce (I, k)).2 S')
        (P.opt (reduce (I, k)).1 (reduce (I, k)).2)

namespace ApproxReductionRule

variable {Inst Sol : Type} {encI : Inst ↪ List Bool} {encS : Sol ↪ List Bool}
  {P : ParameterizedMinProblem encI encS}

/-- Lifting a `β`-approximate solution via an `α`-approximate reduction rule yields an
`(α * β)`-approximate solution (`main.tex:359-361`). -/
theorem isApproxSolution_lift {α β : ENNReal} (R : ApproxReductionRule P α)
    {I : Inst} {k : ℕ} {S' : Sol}
    (hS' : P.IsApproxSolution β (R.reduce (I, k)).1 (R.reduce (I, k)).2 S') :
    P.IsApproxSolution (α * β) I k (R.lift ((I, k), R.reduce (I, k), S')) := by
  refine ⟨?_, R.lift_isSolution I k S' hS'.2.1, ?_⟩
  · simpa using mul_le_mul' R.one_le_alpha hS'.1
  · exact (R.ratio_le I k S' hS'.2.1).trans (mul_le_mul_right hS'.2.2 α)

/-- Sequential composition of an `α`-approximate reduction rule and a `β`-approximate reduction
rule yields an `(α * β)`-approximate reduction rule. -/
def comp {α β : ENNReal} (R₁ : ApproxReductionRule P α) (R₂ : ApproxReductionRule P β) :
    ApproxReductionRule P (α * β) where
  one_le_alpha := by simpa using mul_le_mul' R₁.one_le_alpha R₂.one_le_alpha
  alpha_ne_top := ENNReal.mul_ne_top R₁.alpha_ne_top R₂.alpha_ne_top
  reduce := fun p => R₂.reduce (R₁.reduce p)
  lift := fun q =>
    let p₁ := q.1
    let p₂ := R₁.reduce p₁
    let p₃ := q.2.1
    let S₂ := R₂.lift (p₂, p₃, q.2.2)
    R₁.lift (p₁, p₂, S₂)
  reduce_polyTime := R₂.reduce_polyTime.comp R₁.reduce_polyTime
  lift_polyTime := by
    let encP := encPair encI encUnary
    let encIn := encPair encP (encPair encP encS)
    have hfst : ComputableInPolyTime (fun q : (Inst × ℕ) × (Inst × ℕ) × Sol => q.1) encIn encP :=
      ComputableInPolyTime.fst encP (encPair encP encS)
    have hp₂ : ComputableInPolyTime (fun q : (Inst × ℕ) × (Inst × ℕ) × Sol => R₁.reduce q.1)
        encIn encP := R₁.reduce_polyTime.comp hfst
    have hsnd : ComputableInPolyTime (fun q : (Inst × ℕ) × (Inst × ℕ) × Sol => q.2)
        encIn (encPair encP encS) := ComputableInPolyTime.snd encP (encPair encP encS)
    have hS₂ : ComputableInPolyTime
        (fun q : (Inst × ℕ) × (Inst × ℕ) × Sol => R₂.lift (R₁.reduce q.1, q.2.1, q.2.2))
        encIn encS :=
      R₂.lift_polyTime.comp (ComputableInPolyTime.pair hp₂ hsnd)
    have hp₂S₂ : ComputableInPolyTime
        (fun q : (Inst × ℕ) × (Inst × ℕ) × Sol =>
          (R₁.reduce q.1, R₂.lift (R₁.reduce q.1, q.2.1, q.2.2)))
        encIn (encPair encP encS) :=
      ComputableInPolyTime.pair hp₂ hS₂
    exact R₁.lift_polyTime.comp (ComputableInPolyTime.pair hfst hp₂S₂)
  lift_isSolution := fun I k S'' hS'' => by
    have h1 := R₂.lift_isSolution (R₁.reduce (I, k)).1 (R₁.reduce (I, k)).2 S'' hS''
    exact R₁.lift_isSolution I k _ h1
  ratio_le := fun I k S'' hS'' => by
    have h1 := R₂.lift_isSolution (R₁.reduce (I, k)).1 (R₁.reduce (I, k)).2 S'' hS''
    have hr1 := R₁.ratio_le I k _ h1
    have hr2 := R₂.ratio_le (R₁.reduce (I, k)).1 (R₁.reduce (I, k)).2 S'' hS''
    calc approxRatio (P.val I k (R₁.lift ((I, k), R₁.reduce (I, k),
            R₂.lift (R₁.reduce (I, k), R₂.reduce (R₁.reduce (I, k)), S'')))) (P.opt I k)
        ≤ α * approxRatio (P.val (R₁.reduce (I, k)).1 (R₁.reduce (I, k)).2
            (R₂.lift (R₁.reduce (I, k), R₂.reduce (R₁.reduce (I, k)), S'')))
            (P.opt (R₁.reduce (I, k)).1 (R₁.reduce (I, k)).2) := hr1
      _ ≤ α * (β * approxRatio (P.val (R₂.reduce (R₁.reduce (I, k))).1
            (R₂.reduce (R₁.reduce (I, k))).2 S'')
            (P.opt (R₂.reduce (R₁.reduce (I, k))).1 (R₂.reduce (R₁.reduce (I, k))).2)) :=
          mul_le_mul_right hr2 α
      _ = (α * β) * approxRatio (P.val (R₂.reduce (R₁.reduce (I, k))).1
            (R₂.reduce (R₁.reduce (I, k))).2 S'')
            (P.opt (R₂.reduce (R₁.reduce (I, k))).1 (R₂.reduce (R₁.reduce (I, k))).2) := by
          rw [mul_assoc]

end ApproxReductionRule

/-- **Definition 2.3 (`main.tex:595-602`)**: A *strict `α`-approximate reduction rule* is an
`α`-approximate reduction rule whose lifted solution satisfies the stricter bound
`Π(I, k, S) / OPT(I, k) ≤ max { Π(I', k', S') / OPT(I', k'), α }`. -/
structure StrictApproxReductionRule {Inst Sol : Type}
    {encI : Inst ↪ List Bool} {encS : Sol ↪ List Bool}
    (P : ParameterizedMinProblem encI encS) (α : ENNReal) where
  /-- Approximation factor satisfies `α ≥ 1`. -/
  one_le_alpha : 1 ≤ α
  /-- Approximation factor is finite (`α ∈ ℝ`). -/
  alpha_ne_top : α ≠ ⊤
  /-- Reduction algorithm `(I, k) ↦ (I', k')`. -/
  reduce : Inst × ℕ → Inst × ℕ
  /-- Solution lifting algorithm `((I, k), (I', k'), S') ↦ S`. -/
  lift : (Inst × ℕ) × (Inst × ℕ) × Sol → Sol
  /-- Reduction runs in time polynomial in `|I| + k`. -/
  reduce_polyTime :
    ComputableInPolyTime reduce (encPair encI encUnary) (encPair encI encUnary)
  /-- Solution lifting runs in polynomial time. -/
  lift_polyTime :
    ComputableInPolyTime lift
      (encPair (encPair encI encUnary) (encPair (encPair encI encUnary) encS)) encS
  /-- Lifted output is a valid candidate solution to `(I, k)`. -/
  lift_isSolution : ∀ (I : Inst) (k : ℕ) (S' : Sol),
    P.IsSolution (reduce (I, k)).1 (reduce (I, k)).2 S' →
    P.IsSolution I k (lift ((I, k), reduce (I, k), S'))
  /-- Strict approximation-ratio guarantee
  `Π(I, k, S) / OPT(I, k) ≤ max (Π(I', k', S') / OPT(I', k')) α`. -/
  strict_ratio_le : ∀ (I : Inst) (k : ℕ) (S' : Sol),
    P.IsSolution (reduce (I, k)).1 (reduce (I, k)).2 S' →
    approxRatio (P.val I k (lift ((I, k), reduce (I, k), S'))) (P.opt I k) ≤
      max (approxRatio (P.val (reduce (I, k)).1 (reduce (I, k)).2 S')
        (P.opt (reduce (I, k)).1 (reduce (I, k)).2)) α

namespace StrictApproxReductionRule

variable {Inst Sol : Type} {encI : Inst ↪ List Bool} {encS : Sol ↪ List Bool}
  {P : ParameterizedMinProblem encI encS}

/-- Every strict `α`-approximate reduction rule is an `α`-approximate reduction rule. -/
def toApproxReductionRule {α : ENNReal} (R : StrictApproxReductionRule P α) :
    ApproxReductionRule P α where
  one_le_alpha := R.one_le_alpha
  alpha_ne_top := R.alpha_ne_top
  reduce := R.reduce
  lift := R.lift
  reduce_polyTime := R.reduce_polyTime
  lift_polyTime := R.lift_polyTime
  lift_isSolution := R.lift_isSolution
  ratio_le := fun I k S' hS' => by
    have hge1 : 1 ≤ approxRatio (P.val (R.reduce (I, k)).1 (R.reduce (I, k)).2 S')
        (P.opt (R.reduce (I, k)).1 (R.reduce (I, k)).2) :=
      one_le_approxRatio (P.opt_le_val hS')
    refine (R.strict_ratio_le I k S' hS').trans (max_le ?_ ?_)
    · simpa using mul_le_mul_left R.one_le_alpha
        (approxRatio (P.val (R.reduce (I, k)).1 (R.reduce (I, k)).2 S')
          (P.opt (R.reduce (I, k)).1 (R.reduce (I, k)).2))
    · simpa using mul_le_mul_right hge1 α

/-- Chaining a strict `α`-approximate rule and a strict `β`-approximate rule yields a strict
`max α β`-approximate reduction rule (in particular, chaining strict `1`-approximate rules
remains strict `1`-approximate). -/
def comp {α β : ENNReal}
    (R₁ : StrictApproxReductionRule P α) (R₂ : StrictApproxReductionRule P β) :
    StrictApproxReductionRule P (max α β) where
  one_le_alpha := le_trans R₁.one_le_alpha (le_max_left α β)
  alpha_ne_top := max_ne_top R₁.alpha_ne_top R₂.alpha_ne_top
  reduce := (R₁.toApproxReductionRule.comp R₂.toApproxReductionRule).reduce
  lift := (R₁.toApproxReductionRule.comp R₂.toApproxReductionRule).lift
  reduce_polyTime := (R₁.toApproxReductionRule.comp R₂.toApproxReductionRule).reduce_polyTime
  lift_polyTime := (R₁.toApproxReductionRule.comp R₂.toApproxReductionRule).lift_polyTime
  lift_isSolution := (R₁.toApproxReductionRule.comp R₂.toApproxReductionRule).lift_isSolution
  strict_ratio_le := fun I k S'' hS'' => by
    have h1 := R₂.lift_isSolution (R₁.reduce (I, k)).1 (R₁.reduce (I, k)).2 S'' hS''
    have hr1 := R₁.strict_ratio_le I k _ h1
    have hr2 := R₂.strict_ratio_le (R₁.reduce (I, k)).1 (R₁.reduce (I, k)).2 S'' hS''
    calc approxRatio (P.val I k (R₁.lift ((I, k), R₁.reduce (I, k),
            R₂.lift (R₁.reduce (I, k), R₂.reduce (R₁.reduce (I, k)), S'')))) (P.opt I k)
        ≤ max (approxRatio (P.val (R₁.reduce (I, k)).1 (R₁.reduce (I, k)).2
            (R₂.lift (R₁.reduce (I, k), R₂.reduce (R₁.reduce (I, k)), S'')))
            (P.opt (R₁.reduce (I, k)).1 (R₁.reduce (I, k)).2)) α := hr1
      _ ≤ max (max (approxRatio (P.val (R₂.reduce (R₁.reduce (I, k))).1
            (R₂.reduce (R₁.reduce (I, k))).2 S'')
            (P.opt (R₂.reduce (R₁.reduce (I, k))).1 (R₂.reduce (R₁.reduce (I, k))).2)) β) α :=
          max_le_max_right α hr2
      _ = max (approxRatio (P.val (R₂.reduce (R₁.reduce (I, k))).1
            (R₂.reduce (R₁.reduce (I, k))).2 S'')
            (P.opt (R₂.reduce (R₁.reduce (I, k))).1 (R₂.reduce (R₁.reduce (I, k))).2))
            (max α β) := by
          rw [max_assoc, max_comm β α]

end StrictApproxReductionRule

/-- **Definition 2.4 (`main.tex:625-630`)**: An *`α`-approximate kernel* for `P` is an
`α`-approximate reduction rule whose reduced instance size `|I'| + k'` is bounded by a
computable function `f(k)` of the original parameter `k`. -/
structure ApproxKernel {Inst Sol : Type}
    {encI : Inst ↪ List Bool} {encS : Sol ↪ List Bool}
    (P : ParameterizedMinProblem encI encS) (α : ENNReal)
    extends ApproxReductionRule P α where
  /-- Size-bounding function `f : ℕ → ℕ`. -/
  sizeBound : ℕ → ℕ
  /-- The size-bounding function `f` is computable. -/
  computable_sizeBound : Computable sizeBound
  /-- Reduced instance size `|I'| + k' ≤ f(k)`. -/
  size_le : ∀ (I : Inst) (k : ℕ),
    (encI (reduce (I, k)).1).length + (reduce (I, k)).2 ≤ sizeBound k

/-- **Definition 2.5 (`main.tex:635-642`)**: Classical kernelization for a parameterized decision
problem `(A, κ)`, directly referencing `Cslib.Complexity.IsKernelization` from `CslibFrontier`
together with computability of the size bound `f`. -/
structure ClassicalKernelization {α : Type*} (enc : α ↪ List Bool) (κ : α → ℕ)
    (A : Set α) (K : α → α) (f : ℕ → ℕ) : Prop where
  /-- Underlying `Cslib.Complexity.IsKernelization` certificate (polynomial time, equivalence,
  and length/parameter bounds). -/
  isKernelization : Cslib.Complexity.IsKernelization enc κ A K f
  /-- Computability of the kernel size bound `f`. -/
  computable_bound : Computable f

/-- From a `ClassicalKernelization` with size bound `f`, the combined output size
`|I'| + k'` is bounded by the computable function `2 * f(k)`. -/
theorem ClassicalKernelization.size_add_param_le {α : Type*} {enc : α ↪ List Bool}
    {κ : α → ℕ} {A : Set α} {K : α → α} {f : ℕ → ℕ}
    (h : ClassicalKernelization enc κ A K f) (a : α) :
    (enc (K a)).length + κ (K a) ≤ 2 * f (κ a) := by
  have h1 := h.isKernelization.length_le a
  have h2 := h.isKernelization.parameter_le a
  omega

end LossyKernelization

end Papers.arxiv_2106_14169
