module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Nöllenburg, Anaïs Villedieu, Jules
   Wulms, "Layered Area-Proportional Rectangle Contact Representations", arXiv:2108.10711,
   https://arxiv.org/abs/2108.10711. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10711.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Two-Layer Contact Maximization Algorithm A (Section 3.1 and Appendix B)

Formalization of Algorithm `A` (`main.tex:186–204`, Appendix B `main.tex:287–345`) of
*Layered Area-Proportional Rectangle Contact Representations* (`arXiv:2108.10711`) and its sound
structural properties (fan/T-vertex dichotomy, planar edge count, and validity). The Case-2
refutations of Theorem 2 (`thm:2layer`) and standing-hypothesis non-vacuity witness live in
`Papers.arxiv_2108_10711.TwoLayerRefutation`.

## Main definitions

* `Papers.arxiv_2108_10711.TwoLayerGraph`: internally triangulated 2-layer graph embedding into
  `LayeredGraph` (`TwoLayerGraph.toLayeredGraph`).
* `Papers.arxiv_2108_10711.TwoLayerGraph.IsBotFan`, `IsBotTVertex`, `IsTopFan`, `IsTopTVertex`:
  fan and T-vertex classification (`main.tex:188`).
* `Papers.arxiv_2108_10711.algAWith` and `Papers.arxiv_2108_10711.algA`: faithful
  formalization of Algorithm `A` (`main.tex:190–197`) following the fan-alternating placement
  order `≺`, with leftmost non-overlapping placement and rightward block/solo fan shifts.

## Main results

* `Papers.arxiv_2108_10711.TwoLayerGraph.initial_fan_dichotomy`: for any non-trivial 2-layer
  graph (`1 < n₀ ∨ 1 < n₁`), one of `v_{0,0}`, `v_{1,0}` is a fan and the other is a T-vertex
  (`main.tex:190`).
* `Papers.arxiv_2108_10711.TwoLayerGraph.vertEdge_card`: exact vertical edge count
  `n₀ + n₁ - 1` (`main.tex:220, 328`).
* `Papers.arxiv_2108_10711.algAWith_isValid` and `Papers.arxiv_2108_10711.algA_isValid`:
  Algorithm `A` always produces a valid representation for any 2-layer internally triangulated
  graph.
-/

public section

namespace Papers.arxiv_2108_10711

open Finset

/-! ### Two-layer internally triangulated graphs, fans, and T-vertices -/

/-- An internally triangulated 2-layer graph (`L = 2`) with prescribed positive rectangle widths
(`main.tex:188–190`). -/
structure TwoLayerGraph where
  /-- Number of vertices on layer `0`. -/
  n₀ : ℕ
  /-- Number of vertices on layer `1`. -/
  n₁ : ℕ
  /-- Layer `0` is non-empty. -/
  n₀_pos : 0 < n₀
  /-- Layer `1` is non-empty. -/
  n₁_pos : 0 < n₁
  /-- Widths on layer `0`. -/
  w₀ : Fin n₀ → ℝ
  /-- Widths on layer `1`. -/
  w₁ : Fin n₁ → ℝ
  /-- Widths on layer `0` are positive. -/
  w₀_pos : ∀ j, 0 < w₀ j
  /-- Widths on layer `1` are positive. -/
  w₁_pos : ∀ k, 0 < w₁ k
  /-- Internally triangulated adjacency strip between layers `0` and `1`. -/
  strip : TriangulatedStrip n₀ n₁ n₀_pos n₁_pos

namespace TwoLayerGraph

/-- Canonical embedding of a `TwoLayerGraph` as a `LayeredGraph` with `numLayers = 2`. -/
@[expose] def toLayeredGraph (G : TwoLayerGraph) : LayeredGraph where
  numLayers := 2
  numLayers_pos := by omega
  layerSize i := match i with | ⟨0, _⟩ => G.n₀ | ⟨_ + 1, _⟩ => G.n₁
  layerSize_pos i := match i with | ⟨0, _⟩ => G.n₀_pos | ⟨_ + 1, _⟩ => G.n₁_pos
  width i := match i with
    | ⟨0, _⟩ => G.w₀
    | ⟨_ + 1, _⟩ => G.w₁
  width_pos i := match i with
    | ⟨0, _⟩ => G.w₀_pos
    | ⟨_ + 1, _⟩ => G.w₁_pos
  strip s := match s with
    | ⟨0, _⟩ => G.strip

/-- Construct a `Representation G.toLayeredGraph` from coordinate arrays on rows `0` and `1`. -/
@[expose] def mkRepr (G : TwoLayerGraph) (x₀ : Fin G.n₀ → ℝ) (x₁ : Fin G.n₁ → ℝ) :
    Representation G.toLayeredGraph where
  x v := match v with
    | ⟨⟨0, _⟩, j⟩ => x₀ j
    | ⟨⟨_ + 1, _⟩, k⟩ => x₁ k

theorem mkRepr_x_bot (G : TwoLayerGraph) (x₀ : Fin G.n₀ → ℝ) (x₁ : Fin G.n₁ → ℝ)
    (j : Fin G.n₀) :
    (G.mkRepr x₀ x₁).x ⟨⟨0, by dsimp [toLayeredGraph]; omega⟩, j⟩ = x₀ j := by rfl

theorem mkRepr_x_top (G : TwoLayerGraph) (x₀ : Fin G.n₀ → ℝ) (x₁ : Fin G.n₁ → ℝ)
    (k : Fin G.n₁) :
    (G.mkRepr x₀ x₁).x ⟨⟨1, by dsimp [toLayeredGraph]; omega⟩, k⟩ = x₁ k := by rfl

theorem toLayeredGraph_vWidth_gt_iff (G : TwoLayerGraph) (c : ℝ) :
    (∀ v : G.toLayeredGraph.Vertex, c < G.toLayeredGraph.vWidth v) ↔
      (∀ j : Fin G.n₀, c < G.w₀ j) ∧ (∀ k : Fin G.n₁, c < G.w₁ k) := by
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
    · have h0 := h ⟨⟨0, by dsimp [toLayeredGraph]; omega⟩, j⟩
      have hw : G.toLayeredGraph.vWidth ⟨⟨0, by dsimp [toLayeredGraph]; omega⟩, j⟩ = G.w₀ j :=
        LayeredGraph.vWidth_mk G.toLayeredGraph ⟨0, by dsimp [toLayeredGraph]; omega⟩ j
      rwa [hw] at h0
    · have h1 := h ⟨⟨1, by dsimp [toLayeredGraph]; omega⟩, k⟩
      have hw : G.toLayeredGraph.vWidth ⟨⟨1, by dsimp [toLayeredGraph]; omega⟩, k⟩ = G.w₁ k :=
        LayeredGraph.vWidth_mk G.toLayeredGraph ⟨1, by dsimp [toLayeredGraph]; omega⟩ k
      rwa [hw] at h1
  · rintro ⟨h0, h1⟩ ⟨⟨i, hi⟩, j⟩
    rw [LayeredGraph.vWidth_mk]
    dsimp [toLayeredGraph] at hi ⊢
    interval_cases i
    · exact h0 j
    · exact h1 j

/-- Opposite-layer neighborhood of bottom vertex `j` on layer `1`. -/
def botNeighbors (G : TwoLayerGraph) (j : Fin G.n₀) : Finset (Fin G.n₁) :=
  Finset.univ.filter fun k ↦ G.strip.adj j k

/-- Opposite-layer neighborhood of top vertex `k` on layer `0`. -/
def topNeighbors (G : TwoLayerGraph) (k : Fin G.n₁) : Finset (Fin G.n₀) :=
  Finset.univ.filter fun j ↦ G.strip.adj j k

/-- A bottom vertex is a *T-vertex* if it has exactly one neighbor on layer `1` (`main.tex:188`). -/
def IsBotTVertex (G : TwoLayerGraph) (j : Fin G.n₀) : Prop :=
  (G.botNeighbors j).card = 1

/-- A bottom vertex is a *fan* if it has at least two neighbors on layer `1` (`main.tex:188`). -/
def IsBotFan (G : TwoLayerGraph) (j : Fin G.n₀) : Prop :=
  2 ≤ (G.botNeighbors j).card

/-- A top vertex is a *T-vertex* if it has exactly one neighbor on layer `0` (`main.tex:188`). -/
def IsTopTVertex (G : TwoLayerGraph) (k : Fin G.n₁) : Prop :=
  (G.topNeighbors k).card = 1

/-- A top vertex is a *fan* if it has at least two neighbors on layer `0` (`main.tex:188`). -/
def IsTopFan (G : TwoLayerGraph) (k : Fin G.n₁) : Prop :=
  2 ≤ (G.topNeighbors k).card

theorem botNeighbors_card (G : TwoLayerGraph) (j : Fin G.n₀) :
    (G.botNeighbors j).card = (G.strip.hi j).1 - (G.strip.lo j).1 + 1 := by
  have hle : (G.strip.lo j).1 ≤ (G.strip.hi j).1 := G.strip.lo_le_hi j
  let emb : Fin ((G.strip.hi j).1 - (G.strip.lo j).1 + 1) ↪ Fin G.n₁ :=
    ⟨fun d ↦ ⟨(G.strip.lo j).1 + d.1, by have := (G.strip.hi j).2; omega⟩,
     fun d₁ d₂ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have hset : G.botNeighbors j = Finset.univ.map emb := by
    ext k
    simp only [botNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
      TriangulatedStrip.adj_iff, Finset.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : (G.strip.lo j).1 ≤ k.1 := h1
      have h2' : k.1 ≤ (G.strip.hi j).1 := h2
      refine ⟨⟨k.1 - (G.strip.lo j).1, by omega⟩, Fin.ext ?_⟩
      change (G.strip.lo j).1 + (k.1 - (G.strip.lo j).1) = k.1
      omega
    · rintro ⟨d, hdk⟩
      have hv : (G.strip.lo j).1 + d.1 = k.1 := congrArg Fin.val hdk
      have hd := d.2
      exact ⟨by omega, by omega⟩
  rw [hset, Finset.card_map, Finset.card_fin]

theorem isBotFan_iff (G : TwoLayerGraph) (j : Fin G.n₀) :
    G.IsBotFan j ↔ (G.strip.lo j).1 < (G.strip.hi j).1 := by
  dsimp [IsBotFan]
  rw [botNeighbors_card]
  have := G.strip.lo_le_hi j
  omega

theorem isBotTVertex_iff (G : TwoLayerGraph) (j : Fin G.n₀) :
    G.IsBotTVertex j ↔ (G.strip.lo j).1 = (G.strip.hi j).1 := by
  dsimp [IsBotTVertex]
  rw [botNeighbors_card]
  have := G.strip.lo_le_hi j
  omega

/-- **Initial-fan dichotomy (`main.tex:190`)**: in any non-trivial 2-layer internally triangulated
graph (`1 < n₀ ∨ 1 < n₁`), one of `v_{0,0}` and `v_{1,0}` is a fan while the other is a T-vertex
(and never both fans). -/
theorem initial_fan_dichotomy (G : TwoLayerGraph) (hnt : 1 < G.n₀ ∨ 1 < G.n₁) :
    ((G.IsBotFan ⟨0, G.n₀_pos⟩ ∧ G.IsTopTVertex ⟨0, G.n₁_pos⟩) ∨
     (G.IsTopFan ⟨0, G.n₁_pos⟩ ∧ G.IsBotTVertex ⟨0, G.n₀_pos⟩)) ∧
    ¬ (G.IsBotFan ⟨0, G.n₀_pos⟩ ∧ G.IsTopFan ⟨0, G.n₁_pos⟩) := by
  have hlo0 : (G.strip.lo ⟨0, G.n₀_pos⟩).1 = 0 := G.strip.lo_zero
  by_cases hhi0 : 0 < (G.strip.hi ⟨0, G.n₀_pos⟩).1
  · have hbf : G.IsBotFan ⟨0, G.n₀_pos⟩ := (G.isBotFan_iff _).2 (by omega)
    have htop0 : G.topNeighbors ⟨0, G.n₁_pos⟩ = {⟨0, G.n₀_pos⟩} := by
      ext j
      simp only [topNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
        TriangulatedStrip.adj_iff, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro ⟨h1, _⟩
        by_contra hj0
        have hj1 : 1 ≤ j.1 := by omega
        have hlo1 : (G.strip.lo ⟨1, by omega⟩).1 = (G.strip.hi ⟨0, G.n₀_pos⟩).1 :=
          G.strip.lo_succ 0 (by omega)
        have hmono : (G.strip.lo ⟨1, by omega⟩).1 ≤ (G.strip.lo j).1 :=
          G.strip.lo_mono hj1
        omega
      · intro hj
        have hjeq : j = ⟨0, G.n₀_pos⟩ := Fin.ext hj
        subst hjeq; omega
    have htt : G.IsTopTVertex ⟨0, G.n₁_pos⟩ := by dsimp [IsTopTVertex]; rw [htop0]; simp
    have hntf : ¬ G.IsTopFan ⟨0, G.n₁_pos⟩ := by dsimp [IsTopFan]; rw [htop0]; simp
    exact ⟨Or.inl ⟨hbf, htt⟩, fun ⟨_, h⟩ ↦ hntf h⟩
  · have hhi0_eq : (G.strip.hi ⟨0, G.n₀_pos⟩).1 = 0 := by omega
    have hn0 : 1 < G.n₀ := by
      rcases hnt with h | h
      · exact h
      · by_contra hle
        have hlast := G.strip.hi_last
        have hidx : (⟨G.n₀ - 1, Nat.sub_lt G.n₀_pos Nat.one_pos⟩ : Fin G.n₀) =
            ⟨0, G.n₀_pos⟩ := Fin.ext (by have := G.n₀_pos; dsimp; omega)
        rw [hidx] at hlast
        omega
    have hbt : G.IsBotTVertex ⟨0, G.n₀_pos⟩ := (G.isBotTVertex_iff _).2 (by omega)
    have hnbf : ¬ G.IsBotFan ⟨0, G.n₀_pos⟩ := by
      rw [G.isBotFan_iff]; omega
    have hmem0 : (⟨0, G.n₀_pos⟩ : Fin G.n₀) ∈ G.topNeighbors ⟨0, G.n₁_pos⟩ := by
      simp only [topNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
        TriangulatedStrip.adj_iff]; omega
    have hmem1 : (⟨1, hn0⟩ : Fin G.n₀) ∈ G.topNeighbors ⟨0, G.n₁_pos⟩ := by
      simp only [topNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
        TriangulatedStrip.adj_iff]
      have hlo1 : (G.strip.lo ⟨1, hn0⟩).1 = (G.strip.hi ⟨0, G.n₀_pos⟩).1 :=
        G.strip.lo_succ 0 hn0
      omega
    have htf : G.IsTopFan ⟨0, G.n₁_pos⟩ := by
      dsimp [IsTopFan]
      have hsub : ({⟨0, G.n₀_pos⟩, ⟨1, hn0⟩} : Finset (Fin G.n₀)) ⊆
          G.topNeighbors ⟨0, G.n₁_pos⟩ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hne : (⟨0, G.n₀_pos⟩ : Fin G.n₀) ≠ ⟨1, hn0⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hc
      exact hc
    exact ⟨Or.inr ⟨htf, hbt⟩, fun ⟨h, _⟩ ↦ hnbf h⟩

/-- Exact vertical edge count of an internally triangulated 2-layer graph: `|E_V| = n₀ + n₁ - 1`
(`main.tex:220, 328`, planarity / linear size). -/
theorem vertEdge_card (G : TwoLayerGraph) :
    Fintype.card G.toLayeredGraph.VertEdge = G.n₀ + G.n₁ - 1 := by
  let eEquiv : G.toLayeredGraph.VertEdge ≃ Σ j : Fin G.n₀, { k : Fin G.n₁ // G.strip.adj j k } :=
    { toFun := fun e ↦
        match e with
        | ⟨⟨0, _⟩, j, k, h⟩ => ⟨j, ⟨k, h⟩⟩
      invFun := fun ⟨j, ⟨k, h⟩⟩ ↦ ⟨⟨0, by dsimp [toLayeredGraph]; omega⟩, j, k, h⟩
      left_inv := fun ⟨⟨si, hsi⟩, j, k, h⟩ ↦ by
        have h0 : si = 0 := by dsimp [toLayeredGraph] at hsi; omega
        subst h0; rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_sigma]
  have hcard_j : ∀ j : Fin G.n₀,
      Fintype.card { k : Fin G.n₁ // G.strip.adj j k } =
        (G.strip.hi j).1 - (G.strip.lo j).1 + 1 := by
    intro j
    rw [Fintype.card_subtype]
    exact G.botNeighbors_card j
  simp_rw [hcard_j]
  have htele : ∀ (m : ℕ) (hm : m < G.n₀),
      (∑ j : Fin (m + 1), ((G.strip.hi ⟨j.1, by omega⟩).1 - (G.strip.lo ⟨j.1, by omega⟩).1 + 1)) =
        (G.strip.hi ⟨m, hm⟩).1 + (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [Fin.sum_univ_one]
      have hlo0 : (G.strip.lo ⟨0, hm⟩).1 = 0 := G.strip.lo_zero
      dsimp; omega
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (by omega)
      have hcast :
          (∑ j : Fin (m + 1),
            ((G.strip.hi ⟨j.castSucc.1, by omega⟩).1 -
              (G.strip.lo ⟨j.castSucc.1, by omega⟩).1 + 1)) =
          ∑ j : Fin (m + 1),
            ((G.strip.hi ⟨j.1, by omega⟩).1 - (G.strip.lo ⟨j.1, by omega⟩).1 + 1) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_castSucc]
      rw [hcast, hprev]
      simp only [Fin.val_last]
      have hlo_succ : (G.strip.lo ⟨m + 1, hm⟩).1 = (G.strip.hi ⟨m, by omega⟩).1 :=
        G.strip.lo_succ m hm
      have hle := G.strip.lo_le_hi ⟨m + 1, hm⟩
      omega
  have hmain := htele (G.n₀ - 1) (Nat.sub_lt G.n₀_pos Nat.one_pos)
  have hlast : (G.strip.hi ⟨G.n₀ - 1, Nat.sub_lt G.n₀_pos Nat.one_pos⟩).1 = G.n₁ - 1 :=
    G.strip.hi_last
  have hn0_eq : G.n₀ - 1 + 1 = G.n₀ := Nat.sub_add_cancel G.n₀_pos
  have hsum_eq :
      (∑ j : Fin G.n₀, ((G.strip.hi j).1 - (G.strip.lo j).1 + 1)) =
      ∑ j : Fin (G.n₀ - 1 + 1),
        ((G.strip.hi ⟨j.1, by omega⟩).1 - (G.strip.lo ⟨j.1, by omega⟩).1 + 1) := by
    refine Fintype.sum_equiv (finCongr hn0_eq.symm) _ _ fun j ↦ ?_
    simp [finCongr]
  rw [hsum_eq, hmain, hlast]
  have := G.n₀_pos
  have := G.n₁_pos
  omega

/-- Total edge count of a 2-layer internally triangulated graph:
`|E| = (n₀ - 1) + (n₁ - 1) + (n₀ + n₁ - 1) = 2(n₀ + n₁) - 3`. -/
theorem numEdges_eq (G : TwoLayerGraph) :
    G.toLayeredGraph.numEdges = 2 * (G.n₀ + G.n₁) - 3 := by
  rw [LayeredGraph.numEdges_eq, G.vertEdge_card]
  have hH : Fintype.card G.toLayeredGraph.HorizEdge = (G.n₀ - 1) + (G.n₁ - 1) := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    change ∑ i : Fin 2, (G.toLayeredGraph.layerSize i - 1) = _
    rw [Fin.sum_univ_two]
    rfl
  rw [hH]
  have := G.n₀_pos; have := G.n₁_pos; omega

end TwoLayerGraph

/-! ### Prefix validity, prefix contact counting, and Algorithm `A` (`main.tex:188–197`) -/

/-- Validity restricted to the placed prefix `[0, p₀)` on row `0` and `[0, p₁)` on row `1`. -/
@[expose] def PrefixValid (G : TwoLayerGraph) (p₀ p₁ : ℕ)
    (x₀ : Fin G.n₀ → ℝ) (x₁ : Fin G.n₁ → ℝ) : Prop :=
  (∀ j : Fin G.n₀, j.1 + 1 < p₀ →
    ∀ hj' : j.1 + 1 < G.n₀, x₀ j + G.w₀ j ≤ x₀ ⟨j.1 + 1, hj'⟩) ∧
  (∀ k : Fin G.n₁, k.1 + 1 < p₁ →
    ∀ hk' : k.1 + 1 < G.n₁, x₁ k + G.w₁ k ≤ x₁ ⟨k.1 + 1, hk'⟩) ∧
  (∀ j : Fin G.n₀, ∀ k : Fin G.n₁, j.1 < p₀ → k.1 < p₁ →
    k.1 + 1 = (G.strip.lo j).1 → x₁ k + G.w₁ k ≤ x₀ j) ∧
  (∀ j : Fin G.n₀, ∀ k : Fin G.n₁, j.1 < p₀ → k.1 < p₁ →
    k.1 = (G.strip.hi j).1 + 1 → x₀ j + G.w₀ j ≤ x₁ k)

/-- On the complete vertex set (`p₀ = n₀, p₁ = n₁`), `PrefixValid` is equivalent to
`Representation.IsValid`. -/
theorem prefixValid_full_iff (G : TwoLayerGraph) (x₀ : Fin G.n₀ → ℝ) (x₁ : Fin G.n₁ → ℝ) :
    PrefixValid G G.n₀ G.n₁ x₀ x₁ ↔ (G.mkRepr x₀ x₁).IsValid := by
  constructor
  · rintro ⟨h0, h1, hfl, hfr⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Representation.noHorizOverlap_iff]
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      rw [Representation.rightX_eq, LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk,
        LayeredGraph.vWidth_mk]
      dsimp [TwoLayerGraph.toLayeredGraph] at hi
      interval_cases i
      · change j < G.n₀ - 1 at hj
        exact h0 ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · change j < G.n₁ - 1 at hj
        exact h1 ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · rintro ⟨s, hs⟩ j k hfl'
      have hs0 : s = 0 := by dsimp [TwoLayerGraph.toLayeredGraph] at hs; omega
      subst hs0
      rw [LayeredGraph.isFL_iff] at hfl'
      rw [Representation.rightX_eq, LayeredGraph.vWidth_mk]
      exact hfl j k j.2 k.2 hfl'
    · rintro ⟨s, hs⟩ j k hfr'
      have hs0 : s = 0 := by dsimp [TwoLayerGraph.toLayeredGraph] at hs; omega
      subst hs0
      rw [LayeredGraph.isFR_iff] at hfr'
      rw [Representation.rightX_eq, LayeredGraph.vWidth_mk]
      exact hfr j k j.2 k.2 hfr'
  · intro hV
    have hov := (Representation.noHorizOverlap_iff _).1 hV.noHorizOverlap
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj _
      have h := hov ⟨⟨0, by dsimp [TwoLayerGraph.toLayeredGraph]; omega⟩,
        ⟨j.1, by change j.1 < G.n₀ - 1; omega⟩⟩
      rw [Representation.rightX_eq, LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk,
        LayeredGraph.vWidth_mk] at h
      exact h
    · intro k hk _
      have h := hov ⟨⟨1, by dsimp [TwoLayerGraph.toLayeredGraph]; omega⟩,
        ⟨k.1, by change k.1 < G.n₁ - 1; omega⟩⟩
      rw [Representation.rightX_eq, LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk,
        LayeredGraph.vWidth_mk] at h
      exact h
    · intro j k _ _ hfl
      let s0 : Fin (G.toLayeredGraph.numLayers - 1) :=
        ⟨0, by dsimp [TwoLayerGraph.toLayeredGraph]; omega⟩
      have hfl' : G.toLayeredGraph.isFL s0 j k := (G.toLayeredGraph.isFL_iff s0 j k).2 hfl
      have h := hV.fl s0 j k hfl'
      rw [Representation.rightX_eq] at h
      have hw : G.toLayeredGraph.vWidth ⟨G.toLayeredGraph.stripTop s0, k⟩ = G.w₁ k :=
        LayeredGraph.vWidth_mk G.toLayeredGraph (G.toLayeredGraph.stripTop s0) k
      rw [hw] at h
      exact h
    · intro j k _ _ hfr
      let s0 : Fin (G.toLayeredGraph.numLayers - 1) :=
        ⟨0, by dsimp [TwoLayerGraph.toLayeredGraph]; omega⟩
      have hfr' : G.toLayeredGraph.isFR s0 j k := (G.toLayeredGraph.isFR_iff s0 j k).2 hfr
      have h := hV.fr s0 j k hfr'
      rw [Representation.rightX_eq] at h
      have hw : G.toLayeredGraph.vWidth ⟨G.toLayeredGraph.stripBot s0, j⟩ = G.w₀ j :=
        LayeredGraph.vWidth_mk G.toLayeredGraph (G.toLayeredGraph.stripBot s0) j
      rw [hw] at h
      exact h

/-- Number of realized contacts (horizontal plus `ε`-length vertical) among the placed prefix
`[0, p₀)` on row `0` and `[0, p₁)` on row `1`. -/
@[expose] noncomputable def prefixContacts (G : TwoLayerGraph) (ε : ℝ) (p₀ p₁ : ℕ)
    (x₀ : Fin G.n₀ → ℝ) (x₁ : Fin G.n₁ → ℝ) : ℕ := by
  classical
  exact
    (Finset.univ.filter fun j : Fin G.n₀ ↦
      j.1 + 1 < p₀ ∧ ∃ hj' : j.1 + 1 < G.n₀, x₀ j + G.w₀ j = x₀ ⟨j.1 + 1, hj'⟩).card +
    (Finset.univ.filter fun k : Fin G.n₁ ↦
      k.1 + 1 < p₁ ∧ ∃ hk' : k.1 + 1 < G.n₁, x₁ k + G.w₁ k = x₁ ⟨k.1 + 1, hk'⟩).card +
    (Finset.univ.filter fun p : Fin G.n₀ × Fin G.n₁ ↦
      p.1.1 < p₀ ∧ p.2.1 < p₁ ∧ G.strip.adj p.1 p.2 ∧
        ε ≤ min (x₀ p.1 + G.w₀ p.1) (x₁ p.2 + G.w₁ p.2) - max (x₀ p.1) (x₁ p.2)).card

theorem prefixContacts_eq_sum (G : TwoLayerGraph) (ε : ℝ) (p₀ p₁ : ℕ)
    (x₀ : Fin G.n₀ → ℝ) (x₁ : Fin G.n₁ → ℝ) :
    prefixContacts G ε p₀ p₁ x₀ x₁ =
      (∑ j : Fin G.n₀,
        @ite ℕ (j.1 + 1 < p₀ ∧ ∃ hj' : j.1 + 1 < G.n₀, x₀ j + G.w₀ j = x₀ ⟨j.1 + 1, hj'⟩)
          (Classical.propDecidable _) 1 0) +
      (∑ k : Fin G.n₁,
        @ite ℕ (k.1 + 1 < p₁ ∧ ∃ hk' : k.1 + 1 < G.n₁, x₁ k + G.w₁ k = x₁ ⟨k.1 + 1, hk'⟩)
          (Classical.propDecidable _) 1 0) +
      (∑ j : Fin G.n₀, ∑ k : Fin G.n₁,
        @ite ℕ (j.1 < p₀ ∧ k.1 < p₁ ∧ (G.strip.lo j).1 ≤ k.1 ∧ k.1 ≤ (G.strip.hi j).1 ∧
            ε ≤ min (x₀ j + G.w₀ j) (x₁ k + G.w₁ k) - max (x₀ j) (x₁ k))
          (Classical.propDecidable _) 1 0) := by
  classical
  dsimp [prefixContacts]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [TriangulatedStrip.adj_iff, and_assoc]
    congr 1

/-- Leftmost index of the maximal contiguous horizontal-contact block ending at `f` in an array
`x` with widths `w` (`main.tex:188, 197`). -/
@[expose] noncomputable def blockStart {n : ℕ} (x w : Fin n → ℝ) : (f : ℕ) → f < n → ℕ
  | 0, _ => 0
  | k + 1, hk => by
      classical
      exact if x ⟨k, by omega⟩ + w ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ then
        blockStart x w k (by omega)
      else
        k + 1

theorem blockStart_zero {n : ℕ} (x w : Fin n → ℝ) (h : 0 < n) :
    blockStart x w 0 h = 0 := rfl

theorem blockStart_succ_eq {n : ℕ} (x w : Fin n → ℝ) (k : ℕ) (hk : k + 1 < n)
    (heq : x ⟨k, by omega⟩ + w ⟨k, by omega⟩ = x ⟨k + 1, hk⟩) :
    blockStart x w (k + 1) hk = blockStart x w k (by omega) := by
  conv_lhs => unfold blockStart
  simp only [heq, ↓reduceIte]

/-- State of Algorithm `A` during its sequential placement along `≺`. -/
structure AlgAState (G : TwoLayerGraph) where
  /-- Number of placed vertices on row `0`. -/
  p₀ : ℕ
  /-- Number of placed vertices on row `1`. -/
  p₁ : ℕ
  /-- Active fan layer (`false` = row `0`, `true` = row `1`). -/
  fanLayer : Bool
  /-- Current x-coordinates on row `0`. -/
  x₀ : Fin G.n₀ → ℝ
  /-- Current x-coordinates on row `1`. -/
  x₁ : Fin G.n₁ → ℝ

/-- Update coordinate at index `idx` in `x : Fin n → ℝ`. -/
@[expose] def setCoord {n : ℕ} (x : Fin n → ℝ) (idx : ℕ) (val : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 = idx then val else x i

theorem setCoord_apply {n : ℕ} (x : Fin n → ℝ) (idx : ℕ) (val : ℝ) (i : Fin n) :
    setCoord x idx val i = if i.1 = idx then val else x i := rfl

/-- Shift all coordinates in `[lo, hi]` rightward by `δ`. -/
@[expose] def shiftRange {n : ℕ} (x : Fin n → ℝ) (lo hi : ℕ) (δ : ℝ) : Fin n → ℝ :=
  fun i ↦ if lo ≤ i.1 ∧ i.1 ≤ hi then x i + δ else x i

theorem shiftRange_apply {n : ℕ} (x : Fin n → ℝ) (lo hi : ℕ) (δ : ℝ) (i : Fin n) :
    shiftRange x lo hi δ i = if lo ≤ i.1 ∧ i.1 ≤ hi then x i + δ else x i := rfl

/-- One step of Algorithm `A` (`main.tex:190–197`), parameterized by `preferNewOnTie`
(`true` = exact paper specification preferring the newer/rightward position on a contact tie;
`false` = conservative tie-breaking preferring the unshifted position). -/
@[expose] noncomputable def algAStep (G : TwoLayerGraph) (ε : ℝ) (preferNewOnTie : Bool)
    (st : AlgAState G) : AlgAState G := by
  classical
  exact
    if hdone : G.n₀ + G.n₁ ≤ st.p₀ + st.p₁ then st
    else if hfan : st.fanLayer = false then
      if hp1 : st.p₁ < G.n₁ then
        if hp0 : 0 < st.p₀ ∧ st.p₀ ≤ G.n₀ then
          let f : ℕ := st.p₀ - 1
          let hf : f < G.n₀ := by omega
          let k : ℕ := st.p₁
          let xNew : ℝ :=
            if hk0 : k = 0 then
              st.x₀ ⟨0, G.n₀_pos⟩ + ε - G.w₁ ⟨0, G.n₁_pos⟩
            else
              let predR := st.x₁ ⟨k - 1, by omega⟩ + G.w₁ ⟨k - 1, by omega⟩
              if hf0 : 0 < f then
                max predR (st.x₀ ⟨f - 1, by omega⟩ + G.w₀ ⟨f - 1, by omega⟩)
              else
                predR
          let x₁' := setCoord st.x₁ k xNew
          let p₁' := st.p₁ + 1
          let δ := xNew + ε - (st.x₀ ⟨f, hf⟩ + G.w₀ ⟨f, hf⟩)
          let x₀' :=
            if δ ≤ 0 then st.x₀
            else
              let bStart := blockStart st.x₀ G.w₀ f hf
              let x₀_blk := shiftRange st.x₀ bStart f δ
              let x₀_solo := shiftRange st.x₀ f f δ
              let cBase := prefixContacts G ε st.p₀ p₁' st.x₀ x₁'
              let cBlk := prefixContacts G ε st.p₀ p₁' x₀_blk x₁'
              let cSolo := prefixContacts G ε st.p₀ p₁' x₀_solo x₁'
              let blkOk := PrefixValid G st.p₀ p₁' x₀_blk x₁' ∧
                (if preferNewOnTie then cBase ≤ cBlk else cBase < cBlk)
              let soloOk := if preferNewOnTie then cBase ≤ cSolo else cBase < cSolo
              if blkOk then x₀_blk else if soloOk then x₀_solo else st.x₀
          let nextFan : Bool := decide (k = (G.strip.hi ⟨f, hf⟩).1)
          ⟨st.p₀, p₁', nextFan, x₀', x₁'⟩
        else st
      else st
    else
      if hp0 : st.p₀ < G.n₀ then
        if hp1 : 0 < st.p₁ ∧ st.p₁ ≤ G.n₁ then
          let f : ℕ := st.p₁ - 1
          let hf : f < G.n₁ := by omega
          let j : ℕ := st.p₀
          let xNew : ℝ :=
            if hj0 : j = 0 then
              st.x₁ ⟨0, G.n₁_pos⟩ + ε - G.w₀ ⟨0, G.n₀_pos⟩
            else
              let predR := st.x₀ ⟨j - 1, by omega⟩ + G.w₀ ⟨j - 1, by omega⟩
              if hf0 : 0 < f then
                max predR (st.x₁ ⟨f - 1, by omega⟩ + G.w₁ ⟨f - 1, by omega⟩)
              else
                predR
          let x₀' := setCoord st.x₀ j xNew
          let p₀' := st.p₀ + 1
          let δ := xNew + ε - (st.x₁ ⟨f, hf⟩ + G.w₁ ⟨f, hf⟩)
          let x₁' :=
            if δ ≤ 0 then st.x₁
            else
              let bStart := blockStart st.x₁ G.w₁ f hf
              let x₁_blk := shiftRange st.x₁ bStart f δ
              let x₁_solo := shiftRange st.x₁ f f δ
              let cBase := prefixContacts G ε p₀' st.p₁ x₀' st.x₁
              let cBlk := prefixContacts G ε p₀' st.p₁ x₀' x₁_blk
              let cSolo := prefixContacts G ε p₀' st.p₁ x₀' x₁_solo
              let blkOk := PrefixValid G p₀' st.p₁ x₀' x₁_blk ∧
                (if preferNewOnTie then cBase ≤ cBlk else cBase < cBlk)
              let soloOk := if preferNewOnTie then cBase ≤ cSolo else cBase < cSolo
              if blkOk then x₁_blk else if soloOk then x₁_solo else st.x₁
          let nextFan : Bool :=
            if hnext : j + 1 < G.n₀ then decide ((G.strip.lo ⟨j + 1, hnext⟩).1 = f) else false
          ⟨p₀', st.p₁, nextFan, x₀', x₁'⟩
        else st
      else st

/-- Initial state of Algorithm `A`: `R_{0,0}` placed at coordinate `0` (`main.tex:191, 194`). -/
@[expose] def algAInit (G : TwoLayerGraph) : AlgAState G where
  p₀ := 1
  p₁ := 0
  fanLayer := false
  x₀ := fun _ ↦ 0
  x₁ := fun _ ↦ 0

theorem algAInit_eq (G : TwoLayerGraph) :
    algAInit G = ⟨1, 0, false, fun _ ↦ 0, fun _ ↦ 0⟩ := rfl

/-- Final state after running `n₀ + n₁ - 1` placement steps of Algorithm `A`. -/
@[expose] noncomputable def algARun (G : TwoLayerGraph) (ε : ℝ) (preferNewOnTie : Bool) :
    AlgAState G :=
  (algAStep G ε preferNewOnTie)^[G.n₀ + G.n₁ - 1] (algAInit G)

theorem algARun_eq (G : TwoLayerGraph) (ε : ℝ) (preferNewOnTie : Bool) :
    algARun G ε preferNewOnTie = (algAStep G ε preferNewOnTie)^[G.n₀ + G.n₁ - 1] (algAInit G) := rfl

/-- Output representation of Algorithm `A` with configurable tie-breaking (`preferNewOnTie = true`
is the exact paper specification). -/
@[expose] noncomputable def algAWith (preferNewOnTie : Bool) (G : TwoLayerGraph) (ε : ℝ) :
    Representation G.toLayeredGraph :=
  let st := algARun G ε preferNewOnTie
  G.mkRepr st.x₀ st.x₁

theorem algAWith_eq (preferNewOnTie : Bool) (G : TwoLayerGraph) (ε : ℝ) :
    algAWith preferNewOnTie G ε =
      G.mkRepr (algARun G ε preferNewOnTie).x₀ (algARun G ε preferNewOnTie).x₁ := rfl

/-- **Algorithm `A` (`main.tex:188–197`)**: exact specification preferring newer (rightward)
positions on a tie. -/
@[expose] noncomputable def algA (G : TwoLayerGraph) (ε : ℝ) : Representation G.toLayeredGraph :=
  algAWith true G ε

theorem algA_eq (G : TwoLayerGraph) (ε : ℝ) : algA G ε = algAWith true G ε := rfl

/-! ### Step-evaluation semantic API for `algAStep` -/

theorem algAStep_bot_noShift {G : TwoLayerGraph} {ε : ℝ} {pref : Bool}
    {st : AlgAState G} (hfan : st.fanLayer = false)
    (hnd : ¬ G.n₀ + G.n₁ ≤ st.p₀ + st.p₁) (hp1 : st.p₁ < G.n₁)
    (hp0 : 0 < st.p₀ ∧ st.p₀ ≤ G.n₀) {xNew : ℝ}
    (hxNew : (if st.p₁ = 0 then st.x₀ ⟨0, G.n₀_pos⟩ + ε - G.w₁ ⟨0, G.n₁_pos⟩
      else if _hf0 : 0 < st.p₀ - 1 then
        max (st.x₁ ⟨st.p₁ - 1, by omega⟩ + G.w₁ ⟨st.p₁ - 1, by omega⟩)
          (st.x₀ ⟨st.p₀ - 1 - 1, by omega⟩ + G.w₀ ⟨st.p₀ - 1 - 1, by omega⟩)
      else st.x₁ ⟨st.p₁ - 1, by omega⟩ + G.w₁ ⟨st.p₁ - 1, by omega⟩) = xNew)
    (hδ : xNew + ε - (st.x₀ ⟨st.p₀ - 1, by omega⟩ + G.w₀ ⟨st.p₀ - 1, by omega⟩) ≤ 0) :
    algAStep G ε pref st =
      ⟨st.p₀, st.p₁ + 1, decide (st.p₁ = (G.strip.hi ⟨st.p₀ - 1, by omega⟩).1),
       st.x₀, setCoord st.x₁ st.p₁ xNew⟩ := by
  classical
  dsimp [algAStep]
  simp only [hnd, hfan, hp1, hp0, and_self, ↓reduceDIte, ↓reduceIte]
  rw [hxNew]
  simp only [hδ, ↓reduceIte]

theorem algAStep_top_noShift {G : TwoLayerGraph} {ε : ℝ} {pref : Bool}
    {st : AlgAState G} (hfan : st.fanLayer ≠ false)
    (hnd : ¬ G.n₀ + G.n₁ ≤ st.p₀ + st.p₁) (hp0 : st.p₀ < G.n₀)
    (hp1 : 0 < st.p₁ ∧ st.p₁ ≤ G.n₁) {xNew : ℝ}
    (hxNew : (if st.p₀ = 0 then st.x₁ ⟨0, G.n₁_pos⟩ + ε - G.w₀ ⟨0, G.n₀_pos⟩
      else if _hf0 : 0 < st.p₁ - 1 then
        max (st.x₀ ⟨st.p₀ - 1, by omega⟩ + G.w₀ ⟨st.p₀ - 1, by omega⟩)
          (st.x₁ ⟨st.p₁ - 1 - 1, by omega⟩ + G.w₁ ⟨st.p₁ - 1 - 1, by omega⟩)
      else st.x₀ ⟨st.p₀ - 1, by omega⟩ + G.w₀ ⟨st.p₀ - 1, by omega⟩) = xNew)
    (hδ : xNew + ε - (st.x₁ ⟨st.p₁ - 1, by omega⟩ + G.w₁ ⟨st.p₁ - 1, by omega⟩) ≤ 0) :
    algAStep G ε pref st =
      ⟨st.p₀ + 1, st.p₁,
       if hnext : st.p₀ + 1 < G.n₀ then
         decide ((G.strip.lo ⟨st.p₀ + 1, hnext⟩).1 = st.p₁ - 1)
       else false,
       setCoord st.x₀ st.p₀ xNew, st.x₁⟩ := by
  classical
  dsimp [algAStep]
  simp only [hnd, hfan, Bool.true_eq_false, hp0, hp1, and_self, ↓reduceDIte, ↓reduceIte]
  rw [hxNew]
  simp only [hδ, ↓reduceIte]

theorem algAStep_bot_shift_blk {G : TwoLayerGraph} {ε : ℝ} {pref : Bool}
    {st : AlgAState G} (hfan : st.fanLayer = false)
    (hnd : ¬ G.n₀ + G.n₁ ≤ st.p₀ + st.p₁) (hp1 : st.p₁ < G.n₁)
    (hp0 : 0 < st.p₀ ∧ st.p₀ ≤ G.n₀) {xNew δ : ℝ} {bStart : ℕ}
    (hxNew : (if st.p₁ = 0 then st.x₀ ⟨0, G.n₀_pos⟩ + ε - G.w₁ ⟨0, G.n₁_pos⟩
      else if _hf0 : 0 < st.p₀ - 1 then
        max (st.x₁ ⟨st.p₁ - 1, by omega⟩ + G.w₁ ⟨st.p₁ - 1, by omega⟩)
          (st.x₀ ⟨st.p₀ - 1 - 1, by omega⟩ + G.w₀ ⟨st.p₀ - 1 - 1, by omega⟩)
      else st.x₁ ⟨st.p₁ - 1, by omega⟩ + G.w₁ ⟨st.p₁ - 1, by omega⟩) = xNew)
    (hδeq : xNew + ε - (st.x₀ ⟨st.p₀ - 1, by omega⟩ + G.w₀ ⟨st.p₀ - 1, by omega⟩) = δ)
    (hδpos : ¬ δ ≤ 0)
    (hb : blockStart st.x₀ G.w₀ (st.p₀ - 1) (by omega) = bStart)
    (hVblk : PrefixValid G st.p₀ (st.p₁ + 1)
      (shiftRange st.x₀ bStart (st.p₀ - 1) δ) (setCoord st.x₁ st.p₁ xNew))
    (hCblk : if pref then
        prefixContacts G ε st.p₀ (st.p₁ + 1) st.x₀ (setCoord st.x₁ st.p₁ xNew) ≤
          prefixContacts G ε st.p₀ (st.p₁ + 1)
            (shiftRange st.x₀ bStart (st.p₀ - 1) δ) (setCoord st.x₁ st.p₁ xNew)
      else
        prefixContacts G ε st.p₀ (st.p₁ + 1) st.x₀ (setCoord st.x₁ st.p₁ xNew) <
          prefixContacts G ε st.p₀ (st.p₁ + 1)
            (shiftRange st.x₀ bStart (st.p₀ - 1) δ) (setCoord st.x₁ st.p₁ xNew)) :
    algAStep G ε pref st =
      ⟨st.p₀, st.p₁ + 1, decide (st.p₁ = (G.strip.hi ⟨st.p₀ - 1, by omega⟩).1),
       shiftRange st.x₀ bStart (st.p₀ - 1) δ, setCoord st.x₁ st.p₁ xNew⟩ := by
  classical
  dsimp [algAStep]
  simp only [hnd, hfan, hp1, hp0, and_self, ↓reduceDIte, ↓reduceIte]
  simp only [hxNew, hδeq, hδpos, ↓reduceIte, hb]
  have hok : PrefixValid G st.p₀ (st.p₁ + 1)
      (shiftRange st.x₀ bStart (st.p₀ - 1) δ) (setCoord st.x₁ st.p₁ xNew) ∧
      (if pref then
        prefixContacts G ε st.p₀ (st.p₁ + 1) st.x₀ (setCoord st.x₁ st.p₁ xNew) ≤
          prefixContacts G ε st.p₀ (st.p₁ + 1)
            (shiftRange st.x₀ bStart (st.p₀ - 1) δ) (setCoord st.x₁ st.p₁ xNew)
      else
        prefixContacts G ε st.p₀ (st.p₁ + 1) st.x₀ (setCoord st.x₁ st.p₁ xNew) <
          prefixContacts G ε st.p₀ (st.p₁ + 1)
            (shiftRange st.x₀ bStart (st.p₀ - 1) δ) (setCoord st.x₁ st.p₁ xNew)) :=
    ⟨hVblk, hCblk⟩
  simp only [hok, and_self, ↓reduceIte]

theorem algAStep_top_shift_stay {G : TwoLayerGraph} {ε : ℝ} {pref : Bool}
    {st : AlgAState G} (hfan : st.fanLayer ≠ false)
    (hnd : ¬ G.n₀ + G.n₁ ≤ st.p₀ + st.p₁) (hp0 : st.p₀ < G.n₀)
    (hp1 : 0 < st.p₁ ∧ st.p₁ ≤ G.n₁) {xNew δ : ℝ} {bStart : ℕ}
    (hxNew : (if st.p₀ = 0 then st.x₁ ⟨0, G.n₁_pos⟩ + ε - G.w₀ ⟨0, G.n₀_pos⟩
      else if _hf0 : 0 < st.p₁ - 1 then
        max (st.x₀ ⟨st.p₀ - 1, by omega⟩ + G.w₀ ⟨st.p₀ - 1, by omega⟩)
          (st.x₁ ⟨st.p₁ - 1 - 1, by omega⟩ + G.w₁ ⟨st.p₁ - 1 - 1, by omega⟩)
      else st.x₀ ⟨st.p₀ - 1, by omega⟩ + G.w₀ ⟨st.p₀ - 1, by omega⟩) = xNew)
    (hδeq : xNew + ε - (st.x₁ ⟨st.p₁ - 1, by omega⟩ + G.w₁ ⟨st.p₁ - 1, by omega⟩) = δ)
    (hδpos : ¬ δ ≤ 0)
    (hb : blockStart st.x₁ G.w₁ (st.p₁ - 1) (by omega) = bStart)
    (hnb : ¬ (PrefixValid G (st.p₀ + 1) st.p₁
      (setCoord st.x₀ st.p₀ xNew) (shiftRange st.x₁ bStart (st.p₁ - 1) δ) ∧
      (if pref then
        prefixContacts G ε (st.p₀ + 1) st.p₁ (setCoord st.x₀ st.p₀ xNew) st.x₁ ≤
          prefixContacts G ε (st.p₀ + 1) st.p₁
            (setCoord st.x₀ st.p₀ xNew) (shiftRange st.x₁ bStart (st.p₁ - 1) δ)
      else
        prefixContacts G ε (st.p₀ + 1) st.p₁ (setCoord st.x₀ st.p₀ xNew) st.x₁ <
          prefixContacts G ε (st.p₀ + 1) st.p₁
            (setCoord st.x₀ st.p₀ xNew) (shiftRange st.x₁ bStart (st.p₁ - 1) δ))))
    (hns : ¬ (if pref then
        prefixContacts G ε (st.p₀ + 1) st.p₁ (setCoord st.x₀ st.p₀ xNew) st.x₁ ≤
          prefixContacts G ε (st.p₀ + 1) st.p₁
            (setCoord st.x₀ st.p₀ xNew) (shiftRange st.x₁ (st.p₁ - 1) (st.p₁ - 1) δ)
      else
        prefixContacts G ε (st.p₀ + 1) st.p₁ (setCoord st.x₀ st.p₀ xNew) st.x₁ <
          prefixContacts G ε (st.p₀ + 1) st.p₁
            (setCoord st.x₀ st.p₀ xNew) (shiftRange st.x₁ (st.p₁ - 1) (st.p₁ - 1) δ))) :
    algAStep G ε pref st =
      ⟨st.p₀ + 1, st.p₁,
       if hnext : st.p₀ + 1 < G.n₀ then
         decide ((G.strip.lo ⟨st.p₀ + 1, hnext⟩).1 = st.p₁ - 1)
       else false,
       setCoord st.x₀ st.p₀ xNew, st.x₁⟩ := by
  classical
  dsimp [algAStep]
  simp only [hnd, hfan, Bool.true_eq_false, hp0, hp1, and_self, ↓reduceDIte, ↓reduceIte]
  simp only [hxNew, hδeq, hδpos, ↓reduceIte, hb]
  simp only [hnb, hns, ↓reduceIte]

theorem algAStep_top_shift_solo {G : TwoLayerGraph} {ε : ℝ} {pref : Bool}
    {st : AlgAState G} (hfan : st.fanLayer ≠ false)
    (hnd : ¬ G.n₀ + G.n₁ ≤ st.p₀ + st.p₁) (hp0 : st.p₀ < G.n₀)
    (hp1 : 0 < st.p₁ ∧ st.p₁ ≤ G.n₁) {xNew δ : ℝ} {bStart : ℕ}
    (hxNew : (if st.p₀ = 0 then st.x₁ ⟨0, G.n₁_pos⟩ + ε - G.w₀ ⟨0, G.n₀_pos⟩
      else if _hf0 : 0 < st.p₁ - 1 then
        max (st.x₀ ⟨st.p₀ - 1, by omega⟩ + G.w₀ ⟨st.p₀ - 1, by omega⟩)
          (st.x₁ ⟨st.p₁ - 1 - 1, by omega⟩ + G.w₁ ⟨st.p₁ - 1 - 1, by omega⟩)
      else st.x₀ ⟨st.p₀ - 1, by omega⟩ + G.w₀ ⟨st.p₀ - 1, by omega⟩) = xNew)
    (hδeq : xNew + ε - (st.x₁ ⟨st.p₁ - 1, by omega⟩ + G.w₁ ⟨st.p₁ - 1, by omega⟩) = δ)
    (hδpos : ¬ δ ≤ 0)
    (hb : blockStart st.x₁ G.w₁ (st.p₁ - 1) (by omega) = bStart)
    (hnb : ¬ (PrefixValid G (st.p₀ + 1) st.p₁
      (setCoord st.x₀ st.p₀ xNew) (shiftRange st.x₁ bStart (st.p₁ - 1) δ) ∧
      (if pref then
        prefixContacts G ε (st.p₀ + 1) st.p₁ (setCoord st.x₀ st.p₀ xNew) st.x₁ ≤
          prefixContacts G ε (st.p₀ + 1) st.p₁
            (setCoord st.x₀ st.p₀ xNew) (shiftRange st.x₁ bStart (st.p₁ - 1) δ)
      else
        prefixContacts G ε (st.p₀ + 1) st.p₁ (setCoord st.x₀ st.p₀ xNew) st.x₁ <
          prefixContacts G ε (st.p₀ + 1) st.p₁
            (setCoord st.x₀ st.p₀ xNew) (shiftRange st.x₁ bStart (st.p₁ - 1) δ))))
    (hs : if pref then
        prefixContacts G ε (st.p₀ + 1) st.p₁ (setCoord st.x₀ st.p₀ xNew) st.x₁ ≤
          prefixContacts G ε (st.p₀ + 1) st.p₁
            (setCoord st.x₀ st.p₀ xNew) (shiftRange st.x₁ (st.p₁ - 1) (st.p₁ - 1) δ)
      else
        prefixContacts G ε (st.p₀ + 1) st.p₁ (setCoord st.x₀ st.p₀ xNew) st.x₁ <
          prefixContacts G ε (st.p₀ + 1) st.p₁
            (setCoord st.x₀ st.p₀ xNew) (shiftRange st.x₁ (st.p₁ - 1) (st.p₁ - 1) δ)) :
    algAStep G ε pref st =
      ⟨st.p₀ + 1, st.p₁,
       if hnext : st.p₀ + 1 < G.n₀ then
         decide ((G.strip.lo ⟨st.p₀ + 1, hnext⟩).1 = st.p₁ - 1)
       else false,
       setCoord st.x₀ st.p₀ xNew, shiftRange st.x₁ (st.p₁ - 1) (st.p₁ - 1) δ⟩ := by
  classical
  dsimp [algAStep]
  simp only [hnd, hfan, Bool.true_eq_false, hp0, hp1, and_self, ↓reduceDIte, ↓reduceIte]
  simp only [hxNew, hδeq, hδpos, ↓reduceIte, hb]
  simp only [hnb, hs, ↓reduceIte]

/-! ### Invariant and validity theorem for Algorithm `A` -/

/-- Loop invariant for Algorithm `A` after placing `p₀ + p₁` vertices along `≺`. -/
private structure AlgAInv (G : TwoLayerGraph) (st : AlgAState G) : Prop where
  p₀_pos : 1 ≤ st.p₀
  p₀_le : st.p₀ ≤ G.n₀
  p₁_le : st.p₁ ≤ G.n₁
  valid : PrefixValid G st.p₀ st.p₁ st.x₀ st.x₁
  bot_fan : st.fanLayer = false → st.p₀ + st.p₁ < G.n₀ + G.n₁ →
    st.p₁ ≤ (G.strip.hi ⟨st.p₀ - 1, by omega⟩).1 ∧
    (∀ j : Fin G.n₀, j.1 < st.p₀ - 1 → (G.strip.hi j).1 < st.p₁)
  top_fan : st.fanLayer = true → st.p₀ + st.p₁ < G.n₀ + G.n₁ →
    ∃ hp0 : st.p₀ < G.n₀, 1 ≤ st.p₁ ∧
      (G.strip.lo ⟨st.p₀, hp0⟩).1 = st.p₁ - 1 ∧
      (∀ j : Fin G.n₀, j.1 < st.p₀ → (G.strip.hi j).1 < st.p₁)

private lemma algAInit_inv (G : TwoLayerGraph) : AlgAInv G (algAInit G) where
  p₀_pos := le_rfl
  p₀_le := G.n₀_pos
  p₁_le := Nat.zero_le _
  valid := ⟨fun _ hj _ ↦ by dsimp [algAInit] at hj; omega,
    fun _ hk _ ↦ by dsimp [algAInit] at hk; omega,
    fun _ _ _ hk _ ↦ by dsimp [algAInit] at hk; omega,
    fun _ _ _ hk _ ↦ by dsimp [algAInit] at hk; omega⟩
  bot_fan _ _ := ⟨Nat.zero_le _, fun _ hj ↦ by dsimp [algAInit] at hj; omega⟩
  top_fan h _ := by cases h

private lemma prefixValid_mono_row0_horiz {G : TwoLayerGraph} {p₀ p₁ : ℕ}
    {x₀ : Fin G.n₀ → ℝ} {x₁ : Fin G.n₁ → ℝ} (hV : PrefixValid G p₀ p₁ x₀ x₁)
    {a b : Fin G.n₀} (hab : a.1 ≤ b.1) (hb : b.1 < p₀) :
    x₀ a + G.w₀ a ≤ x₀ b + G.w₀ b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb_lt⟩ := b
  dsimp at hab hb
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.mp hab; subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hprev := ih (by omega) (by omega) (by omega)
      have hstep := hV.1 ⟨b, by omega⟩ (by dsimp; omega) hb_lt
      linarith [G.w₀_pos ⟨b + 1, hb_lt⟩]

private lemma algAStep_preserves_inv (G : TwoLayerGraph) (ε : ℝ) (preferNewOnTie : Bool)
    (st : AlgAState G) (hInv : AlgAInv G st) (hlt : st.p₀ + st.p₁ < G.n₀ + G.n₁) :
    AlgAInv G (algAStep G ε preferNewOnTie st) ∧
      (algAStep G ε preferNewOnTie st).p₀ + (algAStep G ε preferNewOnTie st).p₁ =
        st.p₀ + st.p₁ + 1 := by
  classical
  have hnotdone : ¬ G.n₀ + G.n₁ ≤ st.p₀ + st.p₁ := by omega
  by_cases hfan : st.fanLayer = false
  · obtain ⟨hp1_hi, hprev_hi⟩ := hInv.bot_fan hfan hlt
    have hp1 : st.p₁ < G.n₁ := lt_of_le_of_lt hp1_hi (G.strip.hi _).2
    have hp0 : 0 < st.p₀ ∧ st.p₀ ≤ G.n₀ := ⟨hInv.p₀_pos, hInv.p₀_le⟩
    dsimp [algAStep]
    simp only [hnotdone, hfan, hp1, hp0, and_self, ↓reduceDIte, ↓reduceIte]
    set f : ℕ := st.p₀ - 1 with hf_def
    have hf : f < G.n₀ := by omega
    set k : ℕ := st.p₁ with hk_def
    have hp1_hi' : k ≤ (G.strip.hi ⟨f, hf⟩).1 := hp1_hi
    set xNew : ℝ :=
      if hk0 : k = 0 then st.x₀ ⟨0, G.n₀_pos⟩ + ε - G.w₁ ⟨0, G.n₁_pos⟩
      else
        let predR := st.x₁ ⟨k - 1, by omega⟩ + G.w₁ ⟨k - 1, by omega⟩
        if hf0 : 0 < f then
          max predR (st.x₀ ⟨f - 1, by omega⟩ + G.w₀ ⟨f - 1, by omega⟩)
        else predR
    set x₁' := setCoord st.x₁ k xNew
    have hBaseValid : PrefixValid G st.p₀ (st.p₁ + 1) st.x₀ x₁' := by
      refine ⟨hInv.valid.1, ?_, ?_, ?_⟩
      · intro m hm hm'
        dsimp [x₁', setCoord]
        have hmne : m.1 ≠ k := by omega
        simp only [hmne, ↓reduceIte]
        by_cases hm1 : m.1 + 1 = k
        · simp only [hm1, ↓reduceIte]
          have hk0 : k ≠ 0 := by omega
          dsimp only [xNew]; simp only [hk0, ↓reduceDIte]
          have heq : (⟨k - 1, by omega⟩ : Fin G.n₁) = m := Fin.ext (by dsimp; omega)
          rw [heq]
          split_ifs
          · exact le_max_left _ _
          · exact le_rfl
        · simp only [hm1, ↓reduceIte]
          exact hInv.valid.2.1 m (by omega) hm'
      · intro j m hj hm hfl
        by_cases hmk : m.1 = k
        · exfalso
          have hj_le : j.1 ≤ f := by omega
          by_cases hj0 : j.1 = 0
          · have : j = ⟨0, G.n₀_pos⟩ := Fin.ext hj0; subst this
            have hlo0 := G.strip.lo_zero
            omega
          · have hlo_eq : (G.strip.lo j).1 = (G.strip.hi ⟨j.1 - 1, by omega⟩).1 := by
              have hsucc := G.strip.lo_succ (j.1 - 1) (by omega)
              have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin G.n₀) = j := Fin.ext (by dsimp; omega)
              rwa [hj_eq] at hsucc
            have hprev := hprev_hi ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
            omega
        · dsimp [x₁', setCoord]; simp only [hmk, ↓reduceIte]
          exact hInv.valid.2.2.1 j m hj (by omega) hfl
      · intro j m hj hm hfr
        dsimp [x₁', setCoord]
        by_cases hmk : m.1 = k
        · simp only [hmk, ↓reduceIte]
          have hj_lt : j.1 < f := by
            have hj_le : j.1 ≤ f := by omega
            by_contra hnot
            have : j = ⟨f, hf⟩ := Fin.ext (by dsimp; omega)
            subst this; omega
          have hk0 : k ≠ 0 := by omega
          have hf0 : 0 < f := by omega
          dsimp only [xNew]; simp only [hk0, hf0, ↓reduceDIte]
          have hle := prefixValid_mono_row0_horiz hInv.valid (a := j) (b := ⟨f - 1, by omega⟩)
            (by dsimp; omega) (by dsimp; omega)
          exact le_trans hle (le_max_right _ _)
        · simp only [hmk, ↓reduceIte]
          exact hInv.valid.2.2.2 j m hj (by omega) hfr
    set δ := xNew + ε - (st.x₀ ⟨f, hf⟩ + G.w₀ ⟨f, hf⟩)
    have hSoloValid : ¬ δ ≤ 0 →
        PrefixValid G st.p₀ (st.p₁ + 1) (shiftRange st.x₀ f f δ) x₁' := by
      intro hpos
      refine ⟨?_, hBaseValid.2.1, ?_, ?_⟩
      · intro j hj hj'
        dsimp [shiftRange]
        have h1 : ¬ (f ≤ j.1 ∧ j.1 ≤ f) := by omega
        simp only [h1, ↓reduceIte]
        have hstep := hBaseValid.1 j hj hj'
        split_ifs
        · linarith
        · exact hstep
      · intro j m hj hm hfl
        dsimp [shiftRange]
        have hstep := hBaseValid.2.2.1 j m hj hm hfl
        split_ifs
        · linarith
        · exact hstep
      · intro j m hj hm hfr
        dsimp [shiftRange]
        have hne : j.1 ≠ f := by
          intro heq
          have : j = ⟨f, hf⟩ := Fin.ext heq
          subst this; omega
        have hnot : ¬ (f ≤ j.1 ∧ j.1 ≤ f) := by omega
        simp only [hnot, ↓reduceIte]
        exact hBaseValid.2.2.2 j m hj hm hfr
    have hNewValid : PrefixValid G st.p₀ (st.p₁ + 1)
        (if δ ≤ 0 then st.x₀
         else
           let bStart := blockStart st.x₀ G.w₀ f hf
           let x₀_blk := shiftRange st.x₀ bStart f δ
           let x₀_solo := shiftRange st.x₀ f f δ
           let cBase := prefixContacts G ε st.p₀ (st.p₁ + 1) st.x₀ x₁'
           let cBlk := prefixContacts G ε st.p₀ (st.p₁ + 1) x₀_blk x₁'
           let cSolo := prefixContacts G ε st.p₀ (st.p₁ + 1) x₀_solo x₁'
           let blkOk := PrefixValid G st.p₀ (st.p₁ + 1) x₀_blk x₁' ∧
             (if preferNewOnTie then cBase ≤ cBlk else cBase < cBlk)
           let soloOk := if preferNewOnTie then cBase ≤ cSolo else cBase < cSolo
           if blkOk then x₀_blk else if soloOk then x₀_solo else st.x₀) x₁' := by
      by_cases hδ : δ ≤ 0
      · simp only [hδ, ↓reduceIte]; exact hBaseValid
      · simp only [hδ, ↓reduceIte]
        set bStart := blockStart st.x₀ G.w₀ f hf
        set x₀_blk := shiftRange st.x₀ bStart f δ
        set x₀_solo := shiftRange st.x₀ f f δ
        set cBase := prefixContacts G ε st.p₀ (st.p₁ + 1) st.x₀ x₁'
        set cBlk := prefixContacts G ε st.p₀ (st.p₁ + 1) x₀_blk x₁'
        set cSolo := prefixContacts G ε st.p₀ (st.p₁ + 1) x₀_solo x₁'
        by_cases hblk : PrefixValid G st.p₀ (st.p₁ + 1) x₀_blk x₁' ∧
            (if preferNewOnTie then cBase ≤ cBlk else cBase < cBlk)
        · simp only [hblk]; exact hblk.1
        · simp only [hblk]
          by_cases hsolo : (if preferNewOnTie then cBase ≤ cSolo else cBase < cSolo)
          · simp only [hsolo, ↓reduceIte]; exact hSoloValid hδ
          · simp only [hsolo, ↓reduceIte]; exact hBaseValid
    refine ⟨{
      p₀_pos := hInv.p₀_pos
      p₀_le := hInv.p₀_le
      p₁_le := by change st.p₁ + 1 ≤ G.n₁; omega
      valid := hNewValid
      bot_fan := fun hnext _ ↦ ?_
      top_fan := fun hnext hlt' ↦ ?_ }, by omega⟩
    · have hne : k ≠ (G.strip.hi ⟨f, hf⟩).1 := by
        simpa [decide_eq_false_iff_not] using hnext
      change st.p₁ + 1 ≤ (G.strip.hi ⟨f, hf⟩).1 ∧
        ∀ j : Fin G.n₀, j.1 < st.p₀ - 1 → (G.strip.hi j).1 < st.p₁ + 1
      refine ⟨by omega, fun j hj ↦ lt_trans (hprev_hi j hj) (Nat.lt_succ_self _)⟩
    · have heq : k = (G.strip.hi ⟨f, hf⟩).1 := by
        simpa [decide_eq_true_eq] using hnext
      change st.p₀ + (st.p₁ + 1) < G.n₀ + G.n₁ at hlt'
      have hp0_lt : st.p₀ < G.n₀ := by
        by_contra hge
        have hp0_eq : st.p₀ = G.n₀ := by omega
        have hlast := G.strip.hi_last
        have hfeq : (⟨f, hf⟩ : Fin G.n₀) = ⟨G.n₀ - 1, Nat.sub_lt G.n₀_pos Nat.one_pos⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfeq] at heq
        omega
      have hlo_next : (G.strip.lo ⟨st.p₀, hp0_lt⟩).1 = st.p₁ := by
        have hsucc := G.strip.lo_succ f (by omega)
        have hidx : (⟨f + 1, by omega⟩ : Fin G.n₀) = ⟨st.p₀, hp0_lt⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hsucc
        omega
      change ∃ hp0 : st.p₀ < G.n₀, 1 ≤ st.p₁ + 1 ∧
        (G.strip.lo ⟨st.p₀, hp0⟩).1 = st.p₁ + 1 - 1 ∧
        ∀ j : Fin G.n₀, j.1 < st.p₀ → (G.strip.hi j).1 < st.p₁ + 1
      refine ⟨hp0_lt, by omega, by omega, fun j hj ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j.1 < f + 1)) with hlt_f | heq_f
      · exact lt_trans (hprev_hi j (by omega)) (Nat.lt_succ_self _)
      · have : j = ⟨f, hf⟩ := Fin.ext heq_f
        subst this; omega
  · have hfan_t : st.fanLayer = true := by cases h : st.fanLayer <;> simp_all
    obtain ⟨hp0_lt, hp1_pos, hlo_p0, hprev_hi⟩ := hInv.top_fan hfan_t hlt
    have hp1 : 0 < st.p₁ ∧ st.p₁ ≤ G.n₁ := ⟨hp1_pos, hInv.p₁_le⟩
    dsimp [algAStep]
    simp only [hnotdone, hfan, hp0_lt, hp1, and_self, ↓reduceDIte, ↓reduceIte]
    set f : ℕ := st.p₁ - 1 with hf_def
    have hf : f < G.n₁ := by omega
    set j : ℕ := st.p₀ with hj_def
    have hlo_j : (G.strip.lo ⟨j, hp0_lt⟩).1 = f := hlo_p0
    set xNew : ℝ :=
      if hj0 : j = 0 then st.x₁ ⟨0, G.n₁_pos⟩ + ε - G.w₀ ⟨0, G.n₀_pos⟩
      else
        let predR := st.x₀ ⟨j - 1, by omega⟩ + G.w₀ ⟨j - 1, by omega⟩
        if hf0 : 0 < f then
          max predR (st.x₁ ⟨f - 1, by omega⟩ + G.w₁ ⟨f - 1, by omega⟩)
        else predR
    set x₀' := setCoord st.x₀ j xNew
    have hBaseValid : PrefixValid G (st.p₀ + 1) st.p₁ x₀' st.x₁ := by
      refine ⟨?_, hInv.valid.2.1, ?_, ?_⟩
      · intro m hm hm'
        dsimp [x₀', setCoord]
        have hmne : m.1 ≠ j := by omega
        simp only [hmne, ↓reduceIte]
        by_cases hm1 : m.1 + 1 = j
        · simp only [hm1, ↓reduceIte]
          have hj0 : j ≠ 0 := by omega
          dsimp only [xNew]; simp only [hj0, ↓reduceDIte]
          have heq : (⟨j - 1, by omega⟩ : Fin G.n₀) = m := Fin.ext (by dsimp; omega)
          rw [heq]
          split_ifs
          · exact le_max_left _ _
          · exact le_rfl
        · simp only [hm1, ↓reduceIte]
          exact hInv.valid.1 m (by omega) hm'
      · intro m k hm hk hfl
        dsimp [x₀', setCoord]
        by_cases hmj : m.1 = j
        · simp only [hmj, ↓reduceIte]
          have hm_eq : m = ⟨j, hp0_lt⟩ := Fin.ext hmj
          subst hm_eq
          have hk_eq : k.1 = f - 1 := by omega
          have hf0 : 0 < f := by omega
          have hj0 : j ≠ 0 := by have := hInv.p₀_pos; omega
          dsimp only [xNew]; simp only [hj0, hf0, ↓reduceDIte]
          have hkf : (⟨f - 1, by omega⟩ : Fin G.n₁) = k := Fin.ext (by dsimp; omega)
          rw [hkf]
          exact le_max_right _ _
        · simp only [hmj, ↓reduceIte]
          exact hInv.valid.2.2.1 m k (by omega) hk hfl
      · intro m k hm hk hfr
        by_cases hmj : m.1 = j
        · exfalso
          have hm_eq : m = ⟨j, hp0_lt⟩ := Fin.ext hmj
          subst hm_eq
          have hle := G.strip.lo_le_hi ⟨j, hp0_lt⟩
          omega
        · dsimp [x₀', setCoord]; simp only [hmj, ↓reduceIte]
          exact hInv.valid.2.2.2 m k (by omega) hk hfr
    set δ := xNew + ε - (st.x₁ ⟨f, hf⟩ + G.w₁ ⟨f, hf⟩)
    have hSoloValid : ¬ δ ≤ 0 →
        PrefixValid G (st.p₀ + 1) st.p₁ x₀' (shiftRange st.x₁ f f δ) := by
      intro hpos
      refine ⟨hBaseValid.1, ?_, ?_, ?_⟩
      · intro k hk hk'
        dsimp [shiftRange]
        have h1 : ¬ (f ≤ k.1 ∧ k.1 ≤ f) := by omega
        simp only [h1, ↓reduceIte]
        have hstep := hBaseValid.2.1 k hk hk'
        split_ifs
        · linarith
        · exact hstep
      · intro m k hm hk hfl
        dsimp [shiftRange]
        have hne : k.1 ≠ f := by
          intro heq
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm_lt | hm_eq
          · have hhi := hprev_hi m hm_lt
            have hle := G.strip.lo_le_hi m
            omega
          · have : m = ⟨j, hp0_lt⟩ := Fin.ext hm_eq
            subst this; omega
        have hnot : ¬ (f ≤ k.1 ∧ k.1 ≤ f) := by omega
        simp only [hnot, ↓reduceIte]
        exact hBaseValid.2.2.1 m k hm hk hfl
      · intro m k hm hk hfr
        dsimp [shiftRange]
        have hstep := hBaseValid.2.2.2 m k hm hk hfr
        split_ifs
        · linarith
        · exact hstep
    have hNewValid : PrefixValid G (st.p₀ + 1) st.p₁ x₀'
        (if δ ≤ 0 then st.x₁
         else
           let bStart := blockStart st.x₁ G.w₁ f hf
           let x₁_blk := shiftRange st.x₁ bStart f δ
           let x₁_solo := shiftRange st.x₁ f f δ
           let cBase := prefixContacts G ε (st.p₀ + 1) st.p₁ x₀' st.x₁
           let cBlk := prefixContacts G ε (st.p₀ + 1) st.p₁ x₀' x₁_blk
           let cSolo := prefixContacts G ε (st.p₀ + 1) st.p₁ x₀' x₁_solo
           let blkOk := PrefixValid G (st.p₀ + 1) st.p₁ x₀' x₁_blk ∧
             (if preferNewOnTie then cBase ≤ cBlk else cBase < cBlk)
           let soloOk := if preferNewOnTie then cBase ≤ cSolo else cBase < cSolo
           if blkOk then x₁_blk else if soloOk then x₁_solo else st.x₁) := by
      by_cases hδ : δ ≤ 0
      · simp only [hδ, ↓reduceIte]; exact hBaseValid
      · simp only [hδ, ↓reduceIte]
        set bStart := blockStart st.x₁ G.w₁ f hf
        set x₁_blk := shiftRange st.x₁ bStart f δ
        set x₁_solo := shiftRange st.x₁ f f δ
        set cBase := prefixContacts G ε (st.p₀ + 1) st.p₁ x₀' st.x₁
        set cBlk := prefixContacts G ε (st.p₀ + 1) st.p₁ x₀' x₁_blk
        set cSolo := prefixContacts G ε (st.p₀ + 1) st.p₁ x₀' x₁_solo
        by_cases hblk : PrefixValid G (st.p₀ + 1) st.p₁ x₀' x₁_blk ∧
            (if preferNewOnTie then cBase ≤ cBlk else cBase < cBlk)
        · simp only [hblk]; exact hblk.1
        · simp only [hblk]
          by_cases hsolo : (if preferNewOnTie then cBase ≤ cSolo else cBase < cSolo)
          · simp only [hsolo, ↓reduceIte]; exact hSoloValid hδ
          · simp only [hsolo, ↓reduceIte]; exact hBaseValid
    refine ⟨{
      p₀_pos := by change 1 ≤ st.p₀ + 1; omega
      p₀_le := by change st.p₀ + 1 ≤ G.n₀; omega
      p₁_le := hInv.p₁_le
      valid := hNewValid
      bot_fan := fun hnext hlt' ↦ ?_
      top_fan := fun hnext _ ↦ ?_ }, by change st.p₀ + 1 + st.p₁ = st.p₀ + st.p₁ + 1; omega⟩
    · change (if hnext : j + 1 < G.n₀ then decide ((G.strip.lo ⟨j + 1, hnext⟩).1 = f) else false) =
        false at hnext
      change st.p₀ + 1 + st.p₁ < G.n₀ + G.n₁ at hlt'
      have hp1_le_hi : st.p₁ ≤ (G.strip.hi ⟨j, hp0_lt⟩).1 := by
        by_cases hjn : j + 1 < G.n₀
        · simp only [hjn, ↓reduceDIte] at hnext
          have hne : (G.strip.lo ⟨j + 1, hjn⟩).1 ≠ f := by
            simpa [decide_eq_false_iff_not] using hnext
          have hlo_succ : (G.strip.lo ⟨j + 1, hjn⟩).1 = (G.strip.hi ⟨j, hp0_lt⟩).1 :=
            G.strip.lo_succ j hjn
          have hle := G.strip.lo_le_hi ⟨j, hp0_lt⟩
          omega
        · have hlast := G.strip.hi_last
          have hjeq : (⟨j, hp0_lt⟩ : Fin G.n₀) = ⟨G.n₀ - 1, Nat.sub_lt G.n₀_pos Nat.one_pos⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hjeq]
          omega
      change st.p₁ ≤ (G.strip.hi ⟨st.p₀ + 1 - 1, by omega⟩).1 ∧
        ∀ m : Fin G.n₀, m.1 < st.p₀ + 1 - 1 → (G.strip.hi m).1 < st.p₁
      refine ⟨hp1_le_hi, fun m hm ↦ hprev_hi m (by omega)⟩
    · change (if hnext : j + 1 < G.n₀ then decide ((G.strip.lo ⟨j + 1, hnext⟩).1 = f) else false) =
        true at hnext
      by_cases hjn : j + 1 < G.n₀
      · simp only [hjn, ↓reduceDIte] at hnext
        have heq : (G.strip.lo ⟨j + 1, hjn⟩).1 = f := by
          simpa [decide_eq_true_eq] using hnext
        have hhi_j : (G.strip.hi ⟨j, hp0_lt⟩).1 = f := by
          have := G.strip.lo_succ j hjn; omega
        change ∃ hp0 : st.p₀ + 1 < G.n₀, 1 ≤ st.p₁ ∧
          (G.strip.lo ⟨st.p₀ + 1, hp0⟩).1 = st.p₁ - 1 ∧
          ∀ m : Fin G.n₀, m.1 < st.p₀ + 1 → (G.strip.hi m).1 < st.p₁
        refine ⟨hjn, hp1_pos, by omega, fun m hm ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm_lt | hm_eq
        · exact hprev_hi m hm_lt
        · have : m = ⟨j, hp0_lt⟩ := Fin.ext hm_eq; subst this; omega
      · simp only [hjn, ↓reduceDIte] at hnext; cases hnext

/-- **Validity of Algorithm `A`**: for any 2-layer internally triangulated graph and any `ε : ℝ`,
`algAWith preferNewOnTie G ε` always produces a valid representation of `G`. -/
theorem algAWith_isValid (preferNewOnTie : Bool) (G : TwoLayerGraph) (ε : ℝ) :
    (algAWith preferNewOnTie G ε).IsValid := by
  have hiter : ∀ k ≤ G.n₀ + G.n₁ - 1,
      let st := (algAStep G ε preferNewOnTie)^[k] (algAInit G)
      AlgAInv G st ∧ st.p₀ + st.p₁ = k + 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨algAInit_inv G, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hinv, hsum⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      obtain ⟨hinv', hsum'⟩ := algAStep_preserves_inv G ε preferNewOnTie _ hinv (by omega)
      exact ⟨hinv', by omega⟩
  obtain ⟨hinv, hsum⟩ := hiter (G.n₀ + G.n₁ - 1) le_rfl
  change AlgAInv G (algARun G ε preferNewOnTie) at hinv
  change (algARun G ε preferNewOnTie).p₀ + (algARun G ε preferNewOnTie).p₁ =
    G.n₀ + G.n₁ - 1 + 1 at hsum
  have hp0_eq : (algARun G ε preferNewOnTie).p₀ = G.n₀ := by
    have := hinv.p₀_le; have := hinv.p₁_le; have := G.n₀_pos; have := G.n₁_pos; omega
  have hp1_eq : (algARun G ε preferNewOnTie).p₁ = G.n₁ := by
    have := hinv.p₀_le; have := hinv.p₁_le; have := G.n₀_pos; have := G.n₁_pos; omega
  have hvalid := hinv.valid
  rw [hp0_eq, hp1_eq] at hvalid
  exact (prefixValid_full_iff G _ _).1 hvalid

/-- Exact Algorithm `A` always produces a valid representation. -/
theorem algA_isValid (G : TwoLayerGraph) (ε : ℝ) : (algA G ε).IsValid :=
  algAWith_isValid true G ε

/-- Full-graph contact count agrees with `prefixContacts G ε G.n₀ G.n₁`. -/
theorem realizedContacts_mkRepr_eq_prefixContacts (G : TwoLayerGraph) (ε : ℝ)
    (x₀ : Fin G.n₀ → ℝ) (x₁ : Fin G.n₁ → ℝ) :
    (G.mkRepr x₀ x₁).realizedContacts ε = prefixContacts G ε G.n₀ G.n₁ x₀ x₁ := by
  classical
  rw [Representation.realizedContacts_eq_card_add]
  dsimp [prefixContacts]
  have hH : (Finset.univ.filter (G.mkRepr x₀ x₁).RealizesHoriz).card =
      (Finset.univ.filter fun j : Fin G.n₀ ↦
        j.1 + 1 < G.n₀ ∧ ∃ hj' : j.1 + 1 < G.n₀,
          x₀ j + G.w₀ j = x₀ ⟨j.1 + 1, hj'⟩).card +
      (Finset.univ.filter fun k : Fin G.n₁ ↦
        k.1 + 1 < G.n₁ ∧ ∃ hk' : k.1 + 1 < G.n₁,
          x₁ k + G.w₁ k = x₁ ⟨k.1 + 1, hk'⟩).card := by
    let S0 := Finset.univ.filter fun e : G.toLayeredGraph.HorizEdge ↦
      (G.mkRepr x₀ x₁).RealizesHoriz e ∧ e.1.1 = 0
    let S1 := Finset.univ.filter fun e : G.toLayeredGraph.HorizEdge ↦
      (G.mkRepr x₀ x₁).RealizesHoriz e ∧ e.1.1 = 1
    have hunion : Finset.univ.filter (G.mkRepr x₀ x₁).RealizesHoriz = S0 ∪ S1 := by
      ext ⟨⟨i, hi⟩, j⟩
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hi2 : i < 2 := hi
      constructor
      · intro h; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, rfl⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    congr 1
    · refine Finset.card_bij (fun e he ↦ ⟨e.2.1, by
        have hi0 : e.1.1 = 0 := (Finset.mem_filter.1 he).2.2
        rcases e with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        dsimp at hi0 ⊢
        subst hi0
        have hj' : j < G.n₀ - 1 := hj
        omega⟩) ?_ ?_ ?_
      · intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ he
        rw [Finset.mem_filter] at he ⊢
        rcases he.2 with ⟨hr, hi0⟩
        dsimp at hi0
        subst hi0
        rw [Representation.realizesHoriz_iff, Representation.rightX_eq,
          LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk, LayeredGraph.vWidth_mk] at hr
        have hj' : j < G.n₀ - 1 := hj
        exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hr⟩
      · rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ h₁ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ h₂ heq
        have hi1 : i₁ = 0 := (Finset.mem_filter.1 h₁).2.2
        have hi2 : i₂ = 0 := (Finset.mem_filter.1 h₂).2.2
        subst hi1; subst hi2
        have hv : j₁ = j₂ := congrArg Fin.val heq
        subst hv; rfl
      · rintro ⟨j, hj⟩ hmem
        rw [Finset.mem_filter] at hmem
        obtain ⟨_, hj1, _, heq⟩ := hmem
        dsimp at hj1
        refine ⟨⟨⟨0, by dsimp [TwoLayerGraph.toLayeredGraph]; omega⟩,
          ⟨j, by change j < G.n₀ - 1; omega⟩⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, rfl⟩
        rw [Representation.realizesHoriz_iff, Representation.rightX_eq,
          LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk, LayeredGraph.vWidth_mk]
        exact heq
    · refine Finset.card_bij (fun e he ↦ ⟨e.2.1, by
        have hi1 : e.1.1 = 1 := (Finset.mem_filter.1 he).2.2
        rcases e with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        dsimp at hi1 ⊢
        subst hi1
        have hj' : j < G.n₁ - 1 := hj
        omega⟩) ?_ ?_ ?_
      · intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ he
        rw [Finset.mem_filter] at he ⊢
        rcases he.2 with ⟨hr, hi1⟩
        dsimp at hi1
        subst hi1
        rw [Representation.realizesHoriz_iff, Representation.rightX_eq,
          LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk, LayeredGraph.vWidth_mk] at hr
        have hj' : j < G.n₁ - 1 := hj
        exact ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, hr⟩
      · rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ h₁ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ h₂ heq
        have hi1 : i₁ = 1 := (Finset.mem_filter.1 h₁).2.2
        have hi2 : i₂ = 1 := (Finset.mem_filter.1 h₂).2.2
        subst hi1; subst hi2
        have hv : j₁ = j₂ := congrArg Fin.val heq
        subst hv; rfl
      · rintro ⟨k, hk⟩ hmem
        rw [Finset.mem_filter] at hmem
        obtain ⟨_, hk1, _, heq⟩ := hmem
        dsimp at hk1
        refine ⟨⟨⟨1, by dsimp [TwoLayerGraph.toLayeredGraph]; omega⟩,
          ⟨k, by change k < G.n₁ - 1; omega⟩⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, rfl⟩
        rw [Representation.realizesHoriz_iff, Representation.rightX_eq,
          LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk, LayeredGraph.vWidth_mk]
        exact heq
  have hV : (Finset.univ.filter ((G.mkRepr x₀ x₁).RealizesVert ε)).card =
      (Finset.univ.filter fun p : Fin G.n₀ × Fin G.n₁ ↦
        p.1.1 < G.n₀ ∧ p.2.1 < G.n₁ ∧ G.strip.adj p.1 p.2 ∧
          ε ≤ min (x₀ p.1 + G.w₀ p.1) (x₁ p.2 + G.w₁ p.2) - max (x₀ p.1) (x₁ p.2)).card := by
    refine Finset.card_bij (fun e _ ↦
        match e with | ⟨⟨0, _⟩, j, k, _⟩ => (j, k)) ?_ ?_ ?_
    · rintro ⟨⟨si, hsi⟩, j, k, hadj⟩ he
      have hs0 : si = 0 := by dsimp [TwoLayerGraph.toLayeredGraph] at hsi; omega
      subst hs0
      rw [Finset.mem_filter] at he ⊢
      have hr := he.2
      rw [Representation.realizesVert_iff, Representation.xOverlapLen_eq,
        Representation.rightX_eq, Representation.rightX_eq,
        LayeredGraph.vertBot_mk, LayeredGraph.vertTop_mk,
        LayeredGraph.vWidth_mk, LayeredGraph.vWidth_mk] at hr
      exact ⟨Finset.mem_univ _, j.2, k.2, hadj, hr⟩
    · rintro ⟨⟨s₁, hs₁⟩, j₁, k₁, _⟩ _ ⟨⟨s₂, hs₂⟩, j₂, k₂, _⟩ _ heq
      have h1 : s₁ = 0 := by dsimp [TwoLayerGraph.toLayeredGraph] at hs₁; omega
      have h2 : s₂ = 0 := by dsimp [TwoLayerGraph.toLayeredGraph] at hs₂; omega
      subst h1; subst h2
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rfl
    · rintro ⟨j, k⟩ hmem
      rw [Finset.mem_filter] at hmem
      obtain ⟨_, _, _, hadj, hov⟩ := hmem
      let s0 : Fin (G.toLayeredGraph.numLayers - 1) :=
        ⟨0, by dsimp [TwoLayerGraph.toLayeredGraph]; omega⟩
      let e : G.toLayeredGraph.VertEdge := ⟨s0, j, k, hadj⟩
      refine ⟨e, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Representation.realizesVert_iff, Representation.xOverlapLen_eq,
        Representation.rightX_eq, Representation.rightX_eq]
      have hbot : G.toLayeredGraph.vertBot e = ⟨G.toLayeredGraph.stripBot s0, j⟩ :=
        G.toLayeredGraph.vertBot_mk s0 j k hadj
      have htop : G.toLayeredGraph.vertTop e = ⟨G.toLayeredGraph.stripTop s0, k⟩ :=
        G.toLayeredGraph.vertTop_mk s0 j k hadj
      have hw0 : G.toLayeredGraph.vWidth ⟨G.toLayeredGraph.stripBot s0, j⟩ = G.w₀ j :=
        LayeredGraph.vWidth_mk G.toLayeredGraph (G.toLayeredGraph.stripBot s0) j
      have hw1 : G.toLayeredGraph.vWidth ⟨G.toLayeredGraph.stripTop s0, k⟩ = G.w₁ k :=
        LayeredGraph.vWidth_mk G.toLayeredGraph (G.toLayeredGraph.stripTop s0) k
      rw [hbot, htop, hw0, hw1]
      exact hov
  rw [hH, hV]

end Papers.arxiv_2108_10711
