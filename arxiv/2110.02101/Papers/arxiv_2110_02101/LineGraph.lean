module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeepamol J Palathingal, Aparna Lakshmanan
   S, Greg Markowsky, "The transformation of edge-regular and pseudo strongly regular graphs
   under graph operations", arXiv:2110.02101 (v1), https://arxiv.org/abs/2110.02101. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PseudoStronglyRegular
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 9 (Part I): Line Graphs — Edge-Regularity, `μ ≤ 4`, `μ = 0`, and `μ ≠ 3`

Formalization of Section 9 ("Line graph") of `main.tex`
(lines 248–273), Part I: covering `G.lineGraph` degree and common-neighbor formulas,
edge-regularity (Theorem `\label{27}` with connectedness and `0 < k` boundary witnesses), the
upper bound `μ ≤ 4` (Lemma `\label{37}`), the `μ = 0` characterization (with the star-graph
`K_{1,n}` boundary example), and nonexistence for `μ = 3` (Lemma 9.2). Theorem 9.3
(`μ = 4, 2, 1`) and its witnesses live in `Papers.arxiv_2110_02101.LineGraphPSRG`.

## Main declarations

- **Line-graph API**: `instDecidableRelLineGraphAdj`, `lineGraph_adj_iff`, `lineGraph_adj_mk_iff`,
  `exists_eq_mk_of_lineGraph_adj`, `disjoint_endpoints_of_not_lineGraph_adj`,
  `mk_edge_ne_of_not_mem`, `two_mul_card_edgeSet_eq`, `two_mul_card_edgeSet_eq_of_regular`,
  `card_edgeSet_eq_div_two_of_regular`, `degree_lineGraph_eq`, `isRegularOfDegree_lineGraph`,
  `card_commonNeighbors_lineGraph_of_adj`, `card_commonNeighbors_lineGraph_of_not_adj`,
  `card_commonNeighbors_lineGraph_le_four`.
- **Edge-regularity (Theorem `\label{27}`)**: `isEdgeRegular_lineGraph_iff`,
  `isEdgeRegular_lineGraph_iff_of_isEdgeRegularWith`,
  `isEdgeRegularWith_lineGraph_of_cliqueFree`, `isEdgeRegularWith_lineGraph_of_k12Free`,
  `isEdgeRegular_lineGraph_iff_of_connected`, `eq_zero_or_eq_sub_two_of_isEdgeRegular_lineGraph`,
  and boundary/positive witnesses (`isEdgeRegularWith_lineGraph_cycleGraph_four`,
  `isEdgeRegularWith_lineGraph_top_four`, `isEdgeRegularWith_twoKThree`,
  `isEdgeRegularWith_lineGraph_twoKThree`, `not_cliqueFree_three_twoKThree`, `ne_top_twoKThree`,
  `not_isEdgeRegular_lineGraph_bot_fin_two`).
- **Upper bound `μ ≤ 4` (Lemma `\label{37}`)**: `isPseudoSRGWith_mu_le_four_of_iso_lineGraph`,
  `lineGraph_isPseudoSRGWith_mu_le_four`.
- **`μ = 0` characterization and `K_{1,n}` note**: `deg_eq_one_or_two_of_lineGraph_psrg_zero`,
  `exists_isPseudoSRGWith_zero_lineGraph_iff`, `starGraphLineGraphIsoTop`,
  `not_isRegular_starGraph`, `isSRGWith_lineGraph_starGraph`,
  `isPseudoSRGWith_lineGraph_starGraph`.
- **Nonexistence for `μ = 3` (Lemma 9.2)**: `cross_of_sum_four`,
  `exists_diamond_of_cross_sum_three`, `lineGraph_cross_sum_eq_mu`,
  `not_isPseudoSRGWith_three_lineGraph_of_regular`,
  `not_isPseudoSRGWith_three_lineGraph_of_isPseudoSRGWith`.

## Source correspondence

From `main.tex`, Section 9 (lines 248–273):
- Theorem `\label{27}` (lines 250–254): `isEdgeRegular_lineGraph_iff`,
  `isEdgeRegular_lineGraph_iff_of_isEdgeRegularWith`,
  `isEdgeRegularWith_lineGraph_of_cliqueFree`, `isEdgeRegularWith_lineGraph_of_k12Free`,
  `isEdgeRegular_lineGraph_iff_of_connected`, `eq_zero_or_eq_sub_two_of_isEdgeRegular_lineGraph`.
- Lemma `\label{37}` (`μ ≤ 4`, lines 261–263): `isPseudoSRGWith_mu_le_four_of_iso_lineGraph`,
  `lineGraph_isPseudoSRGWith_mu_le_four`.
- Note on `μ = 0` and `K_{1,n}` (line 267): `exists_isPseudoSRGWith_zero_lineGraph_iff`,
  `starGraphLineGraphIsoTop`, `not_isRegular_starGraph`, `isSRGWith_lineGraph_starGraph`,
  `isPseudoSRGWith_lineGraph_starGraph`.
- Lemma 9.2 (`μ = 3` nonexistence, lines 268–270):
  `not_isPseudoSRGWith_three_lineGraph_of_regular`,
  `not_isPseudoSRGWith_three_lineGraph_of_isPseudoSRGWith`.

## Formalization Notes

See `README.md#formalization-notes` for source documentation.
-/

@[expose] public section

namespace Papers.arxiv_2110_02101

open SimpleGraph

/-! ### 1. Adjacency, Vertex Count, Degrees, and Common Neighbors in `G.lineGraph` -/

section LineGraphAPI

/-- Computable decidable adjacency for `SimpleGraph.lineGraph`. -/
scoped instance instDecidableRelLineGraphAdj {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    DecidableRel G.lineGraph.Adj := fun e₁ e₂ ↦
  decidable_of_iff (e₁ ≠ e₂ ∧
    Sym2.lift ⟨fun a b ↦ decide (a ∈ (e₂ : Sym2 V) ∨ b ∈ (e₂ : Sym2 V)),
      fun a b ↦ by simp [or_comm]⟩ (e₁ : Sym2 V) = true) (by
    refine and_congr Iff.rfl ?_
    rcases e₁ with ⟨s₁, _⟩
    induction s₁ using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk, decide_eq_true_eq, Set.Nonempty, Set.mem_inter_iff,
        SetLike.mem_coe, Sym2.mem_iff]
      exact ⟨by rintro (ha | hb); exacts [⟨a, Or.inl rfl, ha⟩, ⟨b, Or.inr rfl, hb⟩],
        fun ⟨v, hv₁, hv₂⟩ ↦ by rcases hv₁ with rfl | rfl; exacts [Or.inl hv₂, Or.inr hv₂]⟩)

/-- Adjacency characterization for `G.lineGraph`. -/
theorem lineGraph_adj_iff {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet} :
    G.lineGraph.Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) :=
  SimpleGraph.lineGraph_adj_iff_exists

/-- Adjacency characterization on explicit edge constructors in `G.lineGraph`. -/
theorem lineGraph_adj_mk_iff {V : Type*} {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) :
    G.lineGraph.Adj ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩ ↔
      s(u₁, v₁) ≠ s(u₂, v₂) ∧ (u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂) := by
  rw [lineGraph_adj_iff]
  simp only [ne_eq, Subtype.ext_iff, Sym2.mem_iff]
  constructor
  · rintro ⟨hne, w, rfl | rfl, rfl | rfl⟩ <;> exact ⟨hne, by tauto⟩
  · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
    · exact ⟨hne, u₁, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨hne, u₁, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨hne, v₁, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨hne, v₁, Or.inr rfl, Or.inr rfl⟩

/-- Any two adjacent vertices of `G.lineGraph` arise as edges `s(w, a)` and `s(w, b)` sharing a
unique endpoint `w` with `a ≠ b`. -/
theorem exists_eq_mk_of_lineGraph_adj {V : Type*} {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (h : G.lineGraph.Adj e₁ e₂) :
    ∃ w a b : V, w ≠ a ∧ w ≠ b ∧ a ≠ b ∧ G.Adj w a ∧ G.Adj w b ∧
      (e₁ : Sym2 V) = s(w, a) ∧ (e₂ : Sym2 V) = s(w, b) := by
  obtain ⟨hne, w, hw₁, hw₂⟩ := lineGraph_adj_iff.mp h
  classical
  have ha := Sym2.other_spec hw₁
  have hb := Sym2.other_spec hw₂
  let a := Sym2.Mem.other hw₁
  let b := Sym2.Mem.other hw₂
  have hwa : G.Adj w a := by
    have hp : s(w, a) ∈ G.edgeSet := ha.symm ▸ e₁.2
    exact G.mem_edgeSet.mp hp
  have hwb : G.Adj w b := by
    have hp : s(w, b) ∈ G.edgeSet := hb.symm ▸ e₂.2
    exact G.mem_edgeSet.mp hp
  have hab : a ≠ b := fun hEq ↦ by
    apply hne
    apply Subtype.ext
    exact ha.symm.trans ((congrArg (s(w, ·)) hEq).trans hb)
  exact ⟨w, a, b, hwa.ne, hwb.ne, hab, hwa, hwb, ha.symm, hb.symm⟩

/-- Distinct non-adjacent edges `s(u₁, v₁)` and `s(u₂, v₂)` in `G.lineGraph` have pairwise
distinct endpoints `u₁, v₁, u₂, v₂`. -/
theorem disjoint_endpoints_of_not_lineGraph_adj {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) (hna : ¬ G.lineGraph.Adj e₁ e₂)
    {u₁ v₁ u₂ v₂ : V} (h₁ : (e₁ : Sym2 V) = s(u₁, v₁)) (h₂ : (e₂ : Sym2 V) = s(u₂, v₂)) :
    u₁ ≠ v₁ ∧ u₂ ≠ v₂ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
  have he₁ : G.Adj u₁ v₁ := G.mem_edgeSet.mp (h₁ ▸ e₁.2)
  have he₂ : G.Adj u₂ v₂ := G.mem_edgeSet.mp (h₂ ▸ e₂.2)
  have hshare : ∀ x : V, ¬ (x ∈ (e₁ : Sym2 V) ∧ x ∈ (e₂ : Sym2 V)) := by
    intro x hx
    exact hna (lineGraph_adj_iff.mpr ⟨hne, x, hx⟩)
  refine ⟨he₁.ne, he₂.ne, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact hshare u₁ ⟨by simp [h₁], by simp [h₂]⟩
  · rintro rfl; exact hshare u₁ ⟨by simp [h₁], by simp [h₂]⟩
  · rintro rfl; exact hshare v₁ ⟨by simp [h₁], by simp [h₂]⟩
  · rintro rfl; exact hshare v₁ ⟨by simp [h₁], by simp [h₂]⟩

private lemma lineGraph_adj_mk_left {V : Type*} {G : SimpleGraph V} {w a b : V}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hab : a ≠ b) :
    G.lineGraph.Adj ⟨s(w, a), hwa⟩ ⟨s(w, b), hwb⟩ :=
  (lineGraph_adj_mk_iff hwa hwb).mpr ⟨by simp [hab, hwb.ne], Or.inl rfl⟩

private lemma lineGraph_adj_mk_right {V : Type*} {G : SimpleGraph V} {u a b : V}
    (hau : G.Adj u a) (hab : G.Adj a b) (hub : u ≠ b) :
    G.lineGraph.Adj ⟨s(u, a), hau⟩ ⟨s(a, b), hab⟩ :=
  (lineGraph_adj_mk_iff hau hab).mpr ⟨by simp [hub, hab.ne], Or.inr (Or.inr (Or.inl rfl))⟩

/-- Edges `s(u₁, v₁)` and `s(u₂, v₂)` are distinct whenever `u₁ ∉ {u₂, v₂}`. -/
theorem mk_edge_ne_of_not_mem {V : Type*} {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hu : u₁ ≠ u₂) (hv : u₁ ≠ v₂) :
    (⟨s(u₁, v₁), h₁⟩ : G.edgeSet) ≠ ⟨s(u₂, v₂), h₂⟩ := by
  intro hEq
  have h' : s(u₁, v₁) = s(u₂, v₂) := Subtype.ext_iff.mp hEq
  have hmem : u₁ ∈ s(u₂, v₂) := by rw [← h']; simp
  rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> contradiction

/-- Handshaking relation for the vertex cardinality of `G.lineGraph`. -/
theorem two_mul_card_edgeSet_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    2 * Fintype.card G.edgeSet = ∑ v : V, G.degree v := by
  classical
  rw [G.card_edgeSet, G.sum_degrees_eq_twice_card_edges]

/-- For a `k`-regular finite graph on `n` vertices, `2 * Fintype.card G.edgeSet = n * k`. -/
theorem two_mul_card_edgeSet_eq_of_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    2 * Fintype.card G.edgeSet = Fintype.card V * k := by
  rw [two_mul_card_edgeSet_eq]
  simp [hreg.degree_eq]

/-- For a `k`-regular finite graph on `n` vertices, `Fintype.card G.edgeSet = n * k / 2`. -/
theorem card_edgeSet_eq_div_two_of_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    Fintype.card G.edgeSet = Fintype.card V * k / 2 := by
  have h := two_mul_card_edgeSet_eq_of_regular hreg
  omega

private lemma mem_edge_other_of_lineGraph_adj {V : Type*} {G : SimpleGraph V} {e f : G.edgeSet}
    {u v : V} (hf : G.lineGraph.Adj e f) (he : (e : Sym2 V) = s(u, v)) (hu : u ∉ (f : Sym2 V)) :
    v ∈ (f : Sym2 V) := by
  obtain ⟨_, x, hx₁, hx₂⟩ := lineGraph_adj_iff.mp hf
  rw [he, Sym2.mem_iff] at hx₁
  rcases hx₁ with rfl | rfl; exacts [(hu hx₂).elim, hx₂]

private lemma adj_mk_of_mem_edge_ne {V : Type*} {G : SimpleGraph V} {e : G.edgeSet}
    {u v x : V} (he : (e : Sym2 V) = s(u, v)) (hux : G.Adj u x) (hvx : x ≠ v) :
    G.lineGraph.Adj e ⟨s(u, x), hux⟩ :=
  lineGraph_adj_iff.mpr ⟨fun hEq ↦ hvx (Sym2.congr_right.mp (by rw [← he, hEq])).symm,
    u, by simp [he], by simp⟩

private noncomputable def lineGraphNeighborEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    (e : G.edgeSet) {u v : V} (he : (e : Sym2 V) = s(u, v)) :
    G.lineGraph.neighborFinset e ≃
      ({w ∈ G.neighborFinset u | w ≠ v} ⊕ {w ∈ G.neighborFinset v | w ≠ u}) where
  toFun f :=
    have hf : G.lineGraph.Adj e f.1 := (mem_neighborFinset G.lineGraph e f.1).mp f.2
    if hu : u ∈ (f.1 : Sym2 V) then
      Sum.inl ⟨Sym2.Mem.other hu, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G u _).mpr (G.mem_edgeSet.mp ((Sym2.other_spec hu).symm ▸ f.1.2)),
          fun hEq ↦ hf.ne (Subtype.ext (by rw [he, ← Sym2.other_spec hu, hEq]))⟩⟩
    else
      have hv := mem_edge_other_of_lineGraph_adj hf he hu
      Sum.inr ⟨Sym2.Mem.other hv, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G v _).mpr (G.mem_edgeSet.mp ((Sym2.other_spec hv).symm ▸ f.1.2)),
          fun hEq ↦ hf.ne (Subtype.ext (by rw [he, ← Sym2.other_spec hv, hEq, Sym2.eq_swap]))⟩⟩
  invFun
    | Sum.inl x =>
      have hx := Finset.mem_filter.mp x.2
      ⟨⟨s(u, x.1), (mem_neighborFinset G u x.1).mp hx.1⟩,
        (mem_neighborFinset G.lineGraph e _).mpr
          (adj_mk_of_mem_edge_ne he ((mem_neighborFinset G u x.1).mp hx.1) hx.2)⟩
    | Sum.inr y =>
      have hy := Finset.mem_filter.mp y.2
      ⟨⟨s(v, y.1), (mem_neighborFinset G v y.1).mp hy.1⟩,
        (mem_neighborFinset G.lineGraph e _).mpr
          (adj_mk_of_mem_edge_ne (he.trans Sym2.eq_swap)
            ((mem_neighborFinset G v y.1).mp hy.1) hy.2)⟩
  left_inv f := by
    have hf : G.lineGraph.Adj e f.1 := (mem_neighborFinset G.lineGraph e f.1).mp f.2
    dsimp only; split_ifs with hu
    · apply Subtype.ext; apply Subtype.ext; exact Sym2.other_spec hu
    · apply Subtype.ext; apply Subtype.ext
      exact Sym2.other_spec (mem_edge_other_of_lineGraph_adj hf he hu)
  right_inv
    | Sum.inl x => by
      have hu : u ∈ (⟨s(u, x.1), (mem_neighborFinset G u x.1).mp (Finset.mem_filter.mp x.2).1⟩ :
        G.edgeSet).1 := by simp
      dsimp only; split_ifs with h
      · congr 1; apply Subtype.ext; exact Sym2.congr_right.mp (Sym2.other_spec h)
      · exact (h hu).elim
    | Sum.inr y => by
      have hy := Finset.mem_filter.mp y.2
      have huv : u ≠ v := (G.mem_edgeSet.mp (he ▸ e.2)).ne
      have hu : u ∉ (⟨s(v, y.1), (mem_neighborFinset G v y.1).mp hy.1⟩ : G.edgeSet).1 := by
        simp only [Sym2.mem_iff, not_or]; exact ⟨huv, hy.2.symm⟩
      dsimp only; split_ifs with h
      · exact (hu h).elim
      · congr 1; apply Subtype.ext
        exact Sym2.congr_right.mp (Sym2.other_spec (by simp : v ∈ s(v, y.1)))

/-- Exact degree formula in `G.lineGraph`: an edge `s(u, v)` has degree
`G.degree u + G.degree v - 2`. -/
theorem degree_lineGraph_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (e : G.edgeSet) [DecidableRel G.lineGraph.Adj] {u v : V} (he : (e : Sym2 V) = s(u, v)) :
    G.lineGraph.degree e = G.degree u + G.degree v - 2 := by
  classical
  have huv : G.Adj u v := G.mem_edgeSet.mp (he ▸ e.2)
  rw [← card_neighborFinset_eq_degree, ← Fintype.card_coe (G.lineGraph.neighborFinset e),
    Fintype.card_congr (lineGraphNeighborEquiv e he), Fintype.card_sum]
  have h1 : Fintype.card {w ∈ G.neighborFinset u | w ≠ v} = G.degree u - 1 := by
    rw [Fintype.card_coe, Finset.filter_ne', Finset.card_erase_of_mem
      ((mem_neighborFinset G u v).mpr huv), card_neighborFinset_eq_degree]
  have h2 : Fintype.card {w ∈ G.neighborFinset v | w ≠ u} = G.degree v - 1 := by
    rw [Fintype.card_coe, Finset.filter_ne', Finset.card_erase_of_mem
      ((mem_neighborFinset G v u).mpr huv.symm), card_neighborFinset_eq_degree]
  have := huv.degree_pos_left; have := huv.degree_pos_right
  rw [h1, h2]; omega

/-- If `G` is `k`-regular, then `G.lineGraph` is `(2 * k - 2)`-regular. -/
theorem isRegularOfDegree_lineGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) [DecidableRel G.lineGraph.Adj] :
    G.lineGraph.IsRegularOfDegree (2 * k - 2) := fun e ↦ by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v => rw [degree_lineGraph_eq ⟨s(u, v), hs⟩ rfl, hreg u, hreg v]; omega

private noncomputable def lineGraphCommonNeighborsAdjEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e₁ e₂ : G.edgeSet}
    {w a b : V} (hab : a ≠ b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (he₁ : (e₁ : Sym2 V) = s(w, a)) (he₂ : (e₂ : Sym2 V) = s(w, b)) :
    G.lineGraph.commonNeighbors e₁ e₂ ≃
      ({c ∈ G.neighborFinset w | c ≠ a ∧ c ≠ b} ⊕ { _u : Unit // G.Adj a b }) where
  toFun f :=
    have hf₁ : G.lineGraph.Adj e₁ f.1 := f.2.1
    have hf₂ : G.lineGraph.Adj e₂ f.1 := f.2.2
    if hw : w ∈ (f.1 : Sym2 V) then
      Sum.inl ⟨Sym2.Mem.other hw, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G w _).mpr (G.mem_edgeSet.mp ((Sym2.other_spec hw).symm ▸ f.1.2)),
          fun hEq ↦ hf₁.ne (Subtype.ext (by rw [he₁, ← Sym2.other_spec hw, hEq])),
          fun hEq ↦ hf₂.ne (Subtype.ext (by rw [he₂, ← Sym2.other_spec hw, hEq]))⟩⟩
    else
      have ha := mem_edge_other_of_lineGraph_adj hf₁ he₁ hw
      have hb := mem_edge_other_of_lineGraph_adj hf₂ he₂ hw
      have hfab : (f.1 : Sym2 V) = s(a, b) := Sym2.eq_of_ne_mem hab ha hb (by simp) (by simp)
      Sum.inr ⟨(), G.mem_edgeSet.mp (hfab ▸ f.1.2)⟩
  invFun
    | Sum.inl c =>
      have hc := Finset.mem_filter.mp c.2
      have hwc : G.Adj w c.1 := (mem_neighborFinset G w c.1).mp hc.1
      ⟨⟨s(w, c.1), hwc⟩,
        adj_mk_of_mem_edge_ne he₁ hwc hc.2.1, adj_mk_of_mem_edge_ne he₂ hwc hc.2.2⟩
    | Sum.inr h =>
      ⟨⟨s(a, b), h.2⟩,
        adj_mk_of_mem_edge_ne (he₁.trans Sym2.eq_swap) h.2 hwb.ne.symm,
        by
          have hadj := adj_mk_of_mem_edge_ne (he₂.trans Sym2.eq_swap) h.2.symm hwa.ne.symm
          rwa [show (⟨s(b, a), h.2.symm⟩ : G.edgeSet) = ⟨s(a, b), h.2⟩ from
            Subtype.ext Sym2.eq_swap] at hadj⟩
  left_inv f := by
    dsimp only; split_ifs with hw
    · apply Subtype.ext; apply Subtype.ext; exact Sym2.other_spec hw
    · have ha := mem_edge_other_of_lineGraph_adj f.2.1 he₁ hw
      have hb := mem_edge_other_of_lineGraph_adj f.2.2 he₂ hw
      apply Subtype.ext; apply Subtype.ext
      exact (Sym2.eq_of_ne_mem hab ha hb (by simp) (by simp)).symm
  right_inv
    | Sum.inl c => by
      have hc := Finset.mem_filter.mp c.2
      have hw : w ∈ (⟨s(w, c.1), (mem_neighborFinset G w c.1).mp hc.1⟩ : G.edgeSet).1 := by simp
      dsimp only; split_ifs with h
      · congr 1; apply Subtype.ext; exact Sym2.congr_right.mp (Sym2.other_spec h)
      · exact (h hw).elim
    | Sum.inr h => by
      have hw : w ∉ (⟨s(a, b), h.2⟩ : G.edgeSet).1 := by
        simp only [Sym2.mem_iff, not_or]; exact ⟨hwa.ne, hwb.ne⟩
      dsimp only; split_ifs with h'
      · exact (hw h').elim
      · rfl

/-- Common-neighbor count of two adjacent edges `s(w, a)` and `s(w, b)` (`a ≠ b`) in
`G.lineGraph`: `G.degree w - 2 + (if G.Adj a b then 1 else 0)`. -/
theorem card_commonNeighbors_lineGraph_of_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e₁ e₂ : G.edgeSet}
    {w a b : V} (hab : a ≠ b) (hwa : G.Adj w a) (hwb : G.Adj w b)
    (he₁ : (e₁ : Sym2 V) = s(w, a)) (he₂ : (e₂ : Sym2 V) = s(w, b))
    [Fintype (G.lineGraph.commonNeighbors e₁ e₂)] :
    Fintype.card (G.lineGraph.commonNeighbors e₁ e₂) =
      (by classical exact (G.degree w - 2) + if G.Adj a b then 1 else 0) := by
  classical
  rw [Fintype.card_congr (lineGraphCommonNeighborsAdjEquiv hab hwa hwb he₁ he₂), Fintype.card_sum]
  have h1 : Fintype.card {c ∈ G.neighborFinset w | c ≠ a ∧ c ≠ b} = G.degree w - 2 := by
    have hset : {c ∈ G.neighborFinset w | c ≠ a ∧ c ≠ b} =
        ((G.neighborFinset w).erase a).erase b := by
      ext c; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_erase]; tauto
    have hmem_b : b ∈ (G.neighborFinset w).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, (mem_neighborFinset G w b).mpr hwb⟩
    rw [Fintype.card_coe, hset, Finset.card_erase_of_mem hmem_b,
      Finset.card_erase_of_mem ((mem_neighborFinset G w a).mpr hwa),
      card_neighborFinset_eq_degree]; omega
  have h2 : Fintype.card { _u : Unit // G.Adj a b } = if G.Adj a b then 1 else 0 := by
    split_ifs with h
    · rw [Fintype.card_eq_one_iff]; exact ⟨⟨(), h⟩, fun ⟨(), _⟩ ↦ rfl⟩
    · rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨_, h'⟩ ↦ h h'⟩
  rw [h1, h2]

private noncomputable def lineGraphCommonNeighborsNotAdjEquiv {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) (hna : ¬ G.lineGraph.Adj e₁ e₂)
    {u₁ v₁ u₂ v₂ : V} (h₁ : (e₁ : Sym2 V) = s(u₁, v₁)) (h₂ : (e₂ : Sym2 V) = s(u₂, v₂)) :
    G.lineGraph.commonNeighbors e₁ e₂ ≃
      {p : Bool × Bool // G.Adj (cond p.1 v₁ u₁) (cond p.2 v₂ u₂)} := by
  classical
  have hdisj := disjoint_endpoints_of_not_lineGraph_adj hne hna h₁ h₂
  rcases hdisj with ⟨hu₁v₁, hu₂v₂, hu₁u₂, hu₁v₂, hv₁u₂, hv₁v₂⟩
  have cond_mem : ∀ {x y : V} {e : G.edgeSet} (he : (e : Sym2 V) = s(x, y))
      {f : G.edgeSet} (hf : G.lineGraph.Adj e f),
      cond (decide (y ∈ (f : Sym2 V))) y x ∈ (f : Sym2 V) := fun {x y e} he {f} hf ↦ by
    cases hb : decide (y ∈ (f : Sym2 V))
    · exact mem_edge_other_of_lineGraph_adj hf (he.trans Sym2.eq_swap) (of_decide_eq_false hb)
    · exact of_decide_eq_true hb
  refine
    { toFun := fun f ↦
        let p₁ : Bool := decide (v₁ ∈ (f.1 : Sym2 V))
        let p₂ : Bool := decide (v₂ ∈ (f.1 : Sym2 V))
        have hxy : cond p₁ v₁ u₁ ≠ cond p₂ v₂ u₂ := by
          cases p₁ <;> cases p₂ <;> simp only [Bool.cond_false, Bool.cond_true] <;> assumption
        have hfeq := Sym2.eq_of_ne_mem hxy (cond_mem h₁ f.2.1) (cond_mem h₂ f.2.2)
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
        ⟨(p₁, p₂), G.mem_edgeSet.mp (hfeq ▸ f.1.2)⟩
      invFun := fun ⟨⟨b₁, b₂⟩, hp⟩ ↦
        ⟨⟨s(cond b₁ v₁ u₁, cond b₂ v₂ u₂), hp⟩,
          lineGraph_adj_iff.mpr ⟨fun hEq ↦ by
            have hmem : cond b₂ v₂ u₂ ∈ s(u₁, v₁) := by rw [← h₁, hEq]; simp
            cases b₂ <;> simp only [Bool.cond_false, Bool.cond_true, Sym2.mem_iff] at hmem
            · rcases hmem with hmem | hmem <;> [exact hu₁u₂ hmem.symm; exact hv₁u₂ hmem.symm]
            · rcases hmem with hmem | hmem <;> [exact hu₁v₂ hmem.symm; exact hv₁v₂ hmem.symm],
            cond b₁ v₁ u₁, by cases b₁ <;> simp [h₁], by simp⟩,
          lineGraph_adj_iff.mpr ⟨fun hEq ↦ by
            have hmem : cond b₁ v₁ u₁ ∈ s(u₂, v₂) := by rw [← h₂, hEq]; simp
            cases b₁ <;> simp only [Bool.cond_false, Bool.cond_true, Sym2.mem_iff] at hmem
            · rcases hmem with hmem | hmem <;> [exact hu₁u₂ hmem; exact hu₁v₂ hmem]
            · rcases hmem with hmem | hmem <;> [exact hv₁u₂ hmem; exact hv₁v₂ hmem],
            cond b₂ v₂ u₂, by cases b₂ <;> simp [h₂], by simp⟩⟩
      left_inv := fun f ↦ by
        dsimp only
        set p₁ : Bool := decide (v₁ ∈ (f.1 : Sym2 V))
        set p₂ : Bool := decide (v₂ ∈ (f.1 : Sym2 V))
        have hxy : cond p₁ v₁ u₁ ≠ cond p₂ v₂ u₂ := by
          cases p₁ <;> cases p₂ <;> simp only [Bool.cond_false, Bool.cond_true] <;> assumption
        apply Subtype.ext; apply Subtype.ext
        exact (Sym2.eq_of_ne_mem hxy (cond_mem h₁ f.2.1) (cond_mem h₂ f.2.2)
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)).symm
      right_inv := fun ⟨⟨b₁, b₂⟩, _⟩ ↦ by
        apply Subtype.ext; ext1
        · cases b₁ <;> cases b₂ <;> simp only [Bool.cond_false, Bool.cond_true, Sym2.mem_iff]
          · exact decide_eq_false (not_or.mpr ⟨hu₁v₁.symm, hv₁u₂⟩)
          · exact decide_eq_false (not_or.mpr ⟨hu₁v₁.symm, hv₁v₂⟩)
          · exact decide_eq_true (Or.inl trivial)
          · exact decide_eq_true (Or.inl trivial)
        · cases b₁ <;> cases b₂ <;> simp only [Bool.cond_false, Bool.cond_true, Sym2.mem_iff]
          · exact decide_eq_false (not_or.mpr ⟨hu₁v₂.symm, hu₂v₂.symm⟩)
          · exact decide_eq_true (Or.inr trivial)
          · exact decide_eq_false (not_or.mpr ⟨hv₁v₂.symm, hu₂v₂.symm⟩)
          · exact decide_eq_true (Or.inr trivial) }

/-- Exact cross-edge formula for common neighbors of two distinct non-adjacent edges `s(u₁, v₁)`
and `s(u₂, v₂)` in `G.lineGraph`. -/
theorem card_commonNeighbors_lineGraph_of_not_adj {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) (hna : ¬ G.lineGraph.Adj e₁ e₂)
    [Fintype (G.lineGraph.commonNeighbors e₁ e₂)]
    {u₁ v₁ u₂ v₂ : V} (h₁ : (e₁ : Sym2 V) = s(u₁, v₁)) (h₂ : (e₂ : Sym2 V) = s(u₂, v₂)) :
    Fintype.card (G.lineGraph.commonNeighbors e₁ e₂) =
      (by classical exact
        (if G.Adj u₁ u₂ then 1 else 0) + (if G.Adj u₁ v₂ then 1 else 0) +
        (if G.Adj v₁ u₂ then 1 else 0) + (if G.Adj v₁ v₂ then 1 else 0)) := by
  classical
  rw [Fintype.card_congr (lineGraphCommonNeighborsNotAdjEquiv hne hna h₁ h₂)]
  have hcard : Fintype.card {p : Bool × Bool // G.Adj (cond p.1 v₁ u₁) (cond p.2 v₂ u₂)} =
      ∑ p : Bool × Bool, if G.Adj (cond p.1 v₁ u₁) (cond p.2 v₂ u₂) then 1 else 0 := by
    rw [Fintype.card_subtype]
    simp only [Finset.card_filter]
  rw [hcard, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
  omega

/-- Any two distinct non-adjacent vertices of `G.lineGraph` have at most `4` common neighbors. -/
theorem card_commonNeighbors_lineGraph_le_four {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) (hna : ¬ G.lineGraph.Adj e₁ e₂)
    [Fintype (G.lineGraph.commonNeighbors e₁ e₂)] :
    Fintype.card (G.lineGraph.commonNeighbors e₁ e₂) ≤ 4 := by
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction s₂ using Sym2.ind with
    | _ u₂ v₂ =>
      rw [card_commonNeighbors_lineGraph_of_not_adj hne hna rfl rfl]
      split_ifs <;> omega

end LineGraphAPI

/-! ### 2. Edge-Regularity of the Line Graph (Theorem 9.1 / `\label{27}`) -/

section EdgeRegularLineGraph

private lemma adj_of_reachable_of_k12Free {V : Type*} {G : SimpleGraph V}
    (hk12 : ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj a c → b ≠ c → G.Adj b c)
    {u v : V} (hr : G.Reachable u v) (hne : u ≠ v) : G.Adj u v := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hne rfl).elim
  | @head a b hab _ ih =>
    by_cases hbv : b = v
    · subst hbv; exact hab
    · exact hk12 hab.symm (ih hbv) hne

/-- For a finite `k`-regular graph `G` with `0 < k` (`Nonempty V`), `G.lineGraph` is edge-regular
if and only if either `G` is `K₃`-free or every connected component is complete (`K_{1,2}`-free). -/
theorem isEdgeRegular_lineGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} [Nonempty V] (hk : 0 < k) (hreg : G.IsRegularOfDegree k)
    [DecidableRel G.lineGraph.Adj] :
    G.lineGraph.IsEdgeRegular ↔
      G.CliqueFree 3 ∨ ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj a c → b ≠ c → G.Adj b c := by
  classical
  have hmpos : 0 < Fintype.card G.edgeSet := by
    have hmul := two_mul_card_edgeSet_eq_of_regular hreg
    have hnv : 0 < Fintype.card V := Fintype.card_pos
    nlinarith
  refine ⟨fun ⟨m, k', l', hL⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hcf : G.CliqueFree 3
    · exact Or.inl hcf
    · right
      intro w c d hwc hwd hcd
      by_contra hncd
      rw [CliqueFree] at hcf
      push Not at hcf
      obtain ⟨s, hs⟩ := hcf
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
      have hxy' : G.Adj x y := hs.isClique (by simp) (by simp) hxy
      have hxz' : G.Adj x z := hs.isClique (by simp) (by simp) hxz
      have hyz' : G.Adj y z := hs.isClique (by simp) (by simp) hyz
      have hl₁ := hL.card_commonNeighbors_eq
        (x := (⟨s(x, y), hxy'⟩ : G.edgeSet)) (y := ⟨s(x, z), hxz'⟩)
        ((lineGraph_adj_mk_iff hxy' hxz').mpr ⟨by simp [hyz, hxz], Or.inl rfl⟩)
      have hl₂ := hL.card_commonNeighbors_eq
        (x := (⟨s(w, c), hwc⟩ : G.edgeSet)) (y := ⟨s(w, d), hwd⟩)
        ((lineGraph_adj_mk_iff hwc hwd).mpr ⟨by simp [hcd, hwd.ne], Or.inl rfl⟩)
      rw [card_commonNeighbors_lineGraph_of_adj hyz hxy' hxz' rfl rfl, hreg x] at hl₁
      split_ifs at hl₁
      rw [card_commonNeighbors_lineGraph_of_adj hcd hwc hwd rfl rfl, hreg w] at hl₂
      split_ifs at hl₂
      have hk2 : 2 ≤ k := by
        rw [← hreg x, ← card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨y, (mem_neighborFinset G x y).mpr hxy', z, (mem_neighborFinset G x z).mpr hxz', hyz⟩
      omega
  · rcases h with hcf | hk12
    · refine ⟨Fintype.card G.edgeSet, 2 * k - 2, k - 2,
        ⟨rfl, hmpos, isRegularOfDegree_lineGraph hreg, fun e₁ e₂ hadj ↦ ?_⟩⟩
      obtain ⟨w, a, b, _, _, hab, hwa, hwb, he₁, he₂⟩ := exists_eq_mk_of_lineGraph_adj hadj
      rw [card_commonNeighbors_lineGraph_of_adj hab hwa hwb he₁ he₂, hreg w]
      have hnab : ¬ G.Adj a b := fun h' ↦
        hcf {w, a, b} (is3Clique_triple_iff.mpr ⟨hwa, hwb, h'⟩)
      split_ifs; omega
    · refine ⟨Fintype.card G.edgeSet, 2 * k - 2, k - 1,
        ⟨rfl, hmpos, isRegularOfDegree_lineGraph hreg, fun e₁ e₂ hadj ↦ ?_⟩⟩
      obtain ⟨w, a, b, _, _, hab, hwa, hwb, he₁, he₂⟩ := exists_eq_mk_of_lineGraph_adj hadj
      rw [card_commonNeighbors_lineGraph_of_adj hab hwa hwb he₁ he₂, hreg w]
      have hab_adj : G.Adj a b := hk12 hwa hwb hab
      have hk2 : 2 ≤ k := by
        rw [← hreg w, ← card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨a, (mem_neighborFinset G w a).mpr hwa, b, (mem_neighborFinset G w b).mpr hwb, hab⟩
      split_ifs; omega

/-- If `G` is `(n, k, l)`-edge-regular with `0 < k`, then `G.lineGraph` is edge-regular iff `G`
is `K₃`-free or `K_{1,2}`-free. -/
theorem isEdgeRegular_lineGraph_iff_of_isEdgeRegularWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k l : ℕ} (hG : G.IsEdgeRegularWith n k l) (hk : 0 < k)
    [DecidableRel G.lineGraph.Adj] :
    G.lineGraph.IsEdgeRegular ↔
      G.CliqueFree 3 ∨ ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj a c → b ≠ c → G.Adj b c :=
  have _ : Nonempty V := hG.nonempty
  isEdgeRegular_lineGraph_iff hk hG.regular

/-- If `G` is `(n, k, l)`-edge-regular with `0 < k` and `K₃`-free, then `G.lineGraph` is
edge-regular with parameters `(n * k / 2, 2 * k - 2, k - 2)`. -/
theorem isEdgeRegularWith_lineGraph_of_cliqueFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k l : ℕ} (hG : G.IsEdgeRegularWith n k l) (hk : 0 < k) (hcf : G.CliqueFree 3)
    [DecidableRel G.lineGraph.Adj] :
    G.lineGraph.IsEdgeRegularWith (n * k / 2) (2 * k - 2) (k - 2) := by
  classical
  have _ : Nonempty V := hG.nonempty
  have hm : Fintype.card G.edgeSet = n * k / 2 := by
    rw [card_edgeSet_eq_div_two_of_regular hG.regular, hG.card_eq]
  have hmpos : 0 < n * k / 2 := by
    have hmul := two_mul_card_edgeSet_eq_of_regular hG.regular
    rw [hG.card_eq] at hmul
    have hpos_nk : 0 < n * k := Nat.mul_pos hG.pos hk
    omega
  refine ⟨hm, hmpos, isRegularOfDegree_lineGraph hG.regular, fun e₁ e₂ hadj ↦ ?_⟩
  obtain ⟨w, a, b, _, _, hab, hwa, hwb, he₁, he₂⟩ := exists_eq_mk_of_lineGraph_adj hadj
  rw [card_commonNeighbors_lineGraph_of_adj hab hwa hwb he₁ he₂, hG.degree_eq w]
  have hnab : ¬ G.Adj a b := fun h' ↦ hcf {w, a, b} (is3Clique_triple_iff.mpr ⟨hwa, hwb, h'⟩)
  split_ifs; omega

/-- If `G` is `(n, k, l)`-edge-regular with `0 < k` and `K_{1,2}`-free, then `G.lineGraph` is
edge-regular with parameters `(n * k / 2, 2 * k - 2, k - 1)`. -/
theorem isEdgeRegularWith_lineGraph_of_k12Free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k l : ℕ} (hG : G.IsEdgeRegularWith n k l) (hk : 0 < k)
    (hk12 : ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj a c → b ≠ c → G.Adj b c)
    [DecidableRel G.lineGraph.Adj] :
    G.lineGraph.IsEdgeRegularWith (n * k / 2) (2 * k - 2) (k - 1) := by
  classical
  have _ : Nonempty V := hG.nonempty
  have hm : Fintype.card G.edgeSet = n * k / 2 := by
    rw [card_edgeSet_eq_div_two_of_regular hG.regular, hG.card_eq]
  have hmpos : 0 < n * k / 2 := by
    have hmul := two_mul_card_edgeSet_eq_of_regular hG.regular
    rw [hG.card_eq] at hmul
    have hpos_nk : 0 < n * k := Nat.mul_pos hG.pos hk
    omega
  refine ⟨hm, hmpos, isRegularOfDegree_lineGraph hG.regular, fun e₁ e₂ hadj ↦ ?_⟩
  obtain ⟨w, a, b, _, _, hab, hwa, hwb, he₁, he₂⟩ := exists_eq_mk_of_lineGraph_adj hadj
  rw [card_commonNeighbors_lineGraph_of_adj hab hwa hwb he₁ he₂, hG.degree_eq w]
  have hab_adj : G.Adj a b := hk12 hwa hwb hab
  have hk2 : 2 ≤ k := by
    rw [← hG.degree_eq w, ← card_neighborFinset_eq_degree]
    exact Finset.one_lt_card.mpr
      ⟨a, (mem_neighborFinset G w a).mpr hwa, b, (mem_neighborFinset G w b).mpr hwb, hab⟩
  split_ifs; omega

/-- If `G` is connected and `(n, k, l)`-edge-regular with `0 < k`, then `G.lineGraph` is
edge-regular iff `G` is `K₃`-free or `G = ⊤`. -/
theorem isEdgeRegular_lineGraph_iff_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k l : ℕ} (hG : G.IsEdgeRegularWith n k l) (hk : 0 < k) (hconn : G.Connected)
    [DecidableRel G.lineGraph.Adj] :
    G.lineGraph.IsEdgeRegular ↔ G.CliqueFree 3 ∨ G = ⊤ := by
  rw [isEdgeRegular_lineGraph_iff_of_isEdgeRegularWith hG hk]
  refine or_congr Iff.rfl ⟨fun hk12 ↦ ?_, fun htop a b c hab hac hbc ↦ ?_⟩
  · ext u v
    exact ⟨fun huv ↦ (top_adj u v).mpr huv.ne,
      fun huv ↦ adj_of_reachable_of_k12Free hk12 (hconn u v) ((top_adj u v).mp huv)⟩
  · rw [htop, top_adj]; exact hbc

/-- For a connected `(n, k, l)`-edge-regular graph with `0 < k`, edge-regularity of `G.lineGraph`
forces the extreme values `l = 0` or `l = n - 2`. -/
theorem eq_zero_or_eq_sub_two_of_isEdgeRegular_lineGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k l : ℕ} (hG : G.IsEdgeRegularWith n k l) (hk : 0 < k) (hconn : G.Connected)
    [DecidableRel G.lineGraph.Adj] (hL : G.lineGraph.IsEdgeRegular) : l = 0 ∨ l = n - 2 := by
  classical
  have _ : Nonempty V := hG.nonempty
  rcases (isEdgeRegular_lineGraph_iff_of_connected hG hk hconn).mp hL with hcf | htop
  · left
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hG.degree_eq v]; exact hk)
    rw [← hG.card_commonNeighbors_eq hvw, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ hcf {v, w, u} (is3Clique_triple_iff.mpr ⟨hvw, hu.1, hu.2⟩)⟩
  · right
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hG.degree_eq v]; exact hk)
    rw [← hG.card_commonNeighbors_eq hvw]
    have htop_card : Fintype.card (G.commonNeighbors v w) =
        Fintype.card ((⊤ : SimpleGraph V).commonNeighbors v w) :=
      Fintype.card_congr (by subst htop; exact Equiv.refl _)
    rw [htop_card, card_commonNeighbors_top hvw.ne, hG.card_eq]

/-- Positive `K₃`-free witness: `(cycleGraph 4).lineGraph` is `(4, 2, 0)`-edge-regular. -/
theorem isEdgeRegularWith_lineGraph_cycleGraph_four :
    (cycleGraph 4).lineGraph.IsEdgeRegularWith 4 2 0 := by
  have hcf : (cycleGraph 4).CliqueFree 3 := fun t ht ↦ by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    have h1 : (cycleGraph 4).Adj a b := ht.isClique (by simp) (by simp) hab
    have h2 : (cycleGraph 4).Adj a c := ht.isClique (by simp) (by simp) hac
    have h3 : (cycleGraph 4).Adj b c := ht.isClique (by simp) (by simp) hbc
    revert a b c h1 h2 h3
    decide
  simpa using isEdgeRegularWith_lineGraph_of_cliqueFree isEdgeRegularWith_cycleGraph_four
    (by decide) hcf

/-- Positive complete witness: `(⊤ : SimpleGraph (Fin 4)).lineGraph` is `(6, 4, 2)`-edge-regular. -/
theorem isEdgeRegularWith_lineGraph_top_four :
    (⊤ : SimpleGraph (Fin 4)).lineGraph.IsEdgeRegularWith 6 4 2 := by
  have htop : (⊤ : SimpleGraph (Fin 4)).IsEdgeRegularWith 4 3 2 :=
    ⟨rfl, by decide, IsRegularOfDegree.top, fun x y hxy ↦ by
      rw [card_commonNeighbors_top hxy.ne]; decide⟩
  have hk12 : ∀ ⦃a b c : Fin 4⦄,
      (⊤ : SimpleGraph (Fin 4)).Adj a b → (⊤ : SimpleGraph (Fin 4)).Adj a c → b ≠ c →
        (⊤ : SimpleGraph (Fin 4)).Adj b c := fun _ _ _ _ _ hbc ↦ (top_adj _ _).mpr hbc
  simpa using isEdgeRegularWith_lineGraph_of_k12Free htop (by decide) hk12

/-- Disconnected counterexample graph `2K₃` (`K₃ ⊕g K₃`) is `(6, 2, 1)`-edge-regular. -/
theorem isEdgeRegularWith_twoKThree :
    ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsEdgeRegularWith 6 2 1 := by
  refine ⟨by decide, by decide, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [← card_neighborFinset_eq_degree]
    revert x
    decide
  · rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
    revert x y hxy
    decide

/-- Disconnected `2K₃` witness: `L(2K₃)` is `(6, 2, 1)`-edge-regular (with `0 < k = 2` and
`l = 1 ∉ {0, 6 - 2}`), even though `2K₃` is neither `K₃`-free nor complete. -/
theorem isEdgeRegularWith_lineGraph_twoKThree :
    ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).lineGraph.IsEdgeRegularWith
      6 2 1 := by
  have hk12 : ∀ ⦃a b c : Fin 3 ⊕ Fin 3⦄,
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj a b →
        ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj a c →
        b ≠ c → ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj b c := by
    rintro (a | a) (b | b) (c | c) hab hac hbc
    · exact sum_adj_inl.mpr (by simpa [Sum.inl.injEq] using hbc)
    · simp at hac
    · simp at hab
    · simp at hab
    · simp at hab
    · simp at hab
    · simp at hac
    · exact sum_adj_inr.mpr (by simpa [Sum.inr.injEq] using hbc)
  simpa using isEdgeRegularWith_lineGraph_of_k12Free isEdgeRegularWith_twoKThree (by decide) hk12

/-- `2K₃` is not `K₃`-free. -/
theorem not_cliqueFree_three_twoKThree :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).CliqueFree 3 := by
  intro hcf
  exact hcf {.inl 0, .inl 1, .inl 2} (by decide)

/-- `2K₃` is not complete. -/
theorem ne_top_twoKThree :
    ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) ≠ ⊤ := by
  intro h
  have hadj : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).Adj (.inl 0) (.inr 0) :=
    h ▸ (top_adj (Sum.inl (0 : Fin 3)) (Sum.inr (0 : Fin 3))).mpr (by decide)
  simp at hadj

/-- Zero-degree boundary witness: `⊥₂` is `(2, 0, 0)`-edge-regular and `K₃`-free, yet
`(⊥₂).lineGraph` has `0` vertices and hence is not edge-regular. -/
theorem not_isEdgeRegular_lineGraph_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsEdgeRegularWith 2 0 0 ∧
      (⊥ : SimpleGraph (Fin 2)).CliqueFree 3 ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).lineGraph.IsEdgeRegular := by
  refine ⟨⟨rfl, by decide, IsRegularOfDegree.bot, fun _ _ h ↦ h.elim⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, b, _, hab, _, _, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    exact ht.isClique (by simp) (by simp) hab
  · rintro ⟨m, _, _, hm⟩
    have h0 : Fintype.card (⊥ : SimpleGraph (Fin 2)).edgeSet = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨s, hs⟩ ↦ by
        induction s using Sym2.ind with
        | _ a b => exact (⊥ : SimpleGraph (Fin 2)).mem_edgeSet.mp hs⟩
    have := hm.pos
    have := hm.card_eq
    omega

end EdgeRegularLineGraph

/-! ### 3. Upper Bound `μ ≤ 4` for Pseudo Strongly Regular Line Graphs (Lemma `\label{37}`) -/

section MuLeFour

private def commonNeighborsIsoEquiv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (x y : V₁) :
    G₁.commonNeighbors x y ≃ G₂.commonNeighbors (φ x) (φ y) where
  toFun z := ⟨φ z.1, φ.map_adj_iff.mpr z.2.1, φ.map_adj_iff.mpr z.2.2⟩
  invFun w := ⟨φ.symm w.1, by simpa using φ.symm.map_adj_iff.mpr w.2.1,
    by simpa using φ.symm.map_adj_iff.mpr w.2.2⟩
  left_inv z := by simp
  right_inv w := by simp

/-- If a non-complete graph `H ≠ ⊤` is `(m, k, μ)`-pseudo strongly regular and isomorphic to
`G.lineGraph`, then `μ ≤ 4`. -/
theorem isPseudoSRGWith_mu_le_four_of_iso_lineGraph {W V : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {m k μ : ℕ} (hH : H.IsPseudoSRGWith m k μ) (htop : H ≠ ⊤)
    (hiso : Nonempty (H ≃g G.lineGraph)) : μ ≤ 4 := by
  obtain ⟨φ⟩ := hiso
  obtain ⟨u, v, hne, hna⟩ := ne_top_iff_exists_not_adj.mp htop
  have hcnt := hH.card_commonNeighbors_eq_of_not_adj hne hna
  let _ : Fintype (G.lineGraph.commonNeighbors (φ u) (φ v)) :=
    Fintype.ofEquiv _ (commonNeighborsIsoEquiv φ u v)
  rw [Fintype.card_congr (commonNeighborsIsoEquiv φ u v)] at hcnt
  have hle := card_commonNeighbors_lineGraph_le_four (G := G)
    (e₁ := φ u) (e₂ := φ v) (φ.injective.ne hne) (mt φ.map_adj_iff.mp hna)
  omega

/-- If `G.lineGraph ≠ ⊤` is `(m, k', μ)`-pseudo strongly regular, then `μ ≤ 4`. -/
theorem lineGraph_isPseudoSRGWith_mu_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {instL : DecidableRel G.lineGraph.Adj}
    {m k' μ : ℕ} (hL : G.lineGraph.IsPseudoSRGWith m k' μ) (htop : G.lineGraph ≠ ⊤) :
    μ ≤ 4 :=
  isPseudoSRGWith_mu_le_four_of_iso_lineGraph hL htop ⟨Iso.refl (G := G.lineGraph)⟩

end MuLeFour

/-! ### 4. The `μ = 0` Characterization and Non-Regular Preimage Witnesses (`K_{1,n}`) -/

section MuZeroAndStar

/-- In a `k`-regular graph with `0 < k`, if `G.lineGraph` is `(m, k', 0)`-pseudo strongly regular,
then `k = 1` or `k = 2` and adjacency in `G` is transitive on distinct vertices. -/
theorem deg_eq_one_or_two_of_lineGraph_psrg_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m k' : ℕ} [Nonempty V] (hk : 0 < k) (hreg : G.IsRegularOfDegree k)
    [DecidableRel G.lineGraph.Adj] (hL : G.lineGraph.IsPseudoSRGWith m k' 0) :
    k = 1 ∨ (k = 2 ∧ ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c) := by
  classical
  have htrans := hL.adj_transitive_of_zero
  by_cases hk1 : k = 1
  · exact Or.inl hk1
  · have hk_le_2 : k ≤ 2 := by
      by_contra! hk3
      obtain ⟨v⟩ := ‹Nonempty V›
      have hnb : 2 < (G.neighborFinset v).card := by
        rw [card_neighborFinset_eq_degree, hreg v]; exact hk3
      obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hnb
      obtain ⟨w₁, w₂, w₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp htcard
      have hw₁ : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp (htsub (by simp))
      have hw₂ : G.Adj v w₂ := (mem_neighborFinset G v w₂).mp (htsub (by simp))
      have hw₃ : G.Adj v w₃ := (mem_neighborFinset G v w₃).mp (htsub (by simp))
      have hdeg_w₁ : 1 < (G.neighborFinset w₁).card := by
        rw [card_neighborFinset_eq_degree, hreg w₁]; omega
      obtain ⟨u, hu⟩ := Finset.exists_mem_ne hdeg_w₁ v
      have hwu : G.Adj w₁ u := (mem_neighborFinset G w₁ u).mp hu.1
      have huv : u ≠ v := hu.2
      obtain ⟨w, hvw, hww₁, hwu'⟩ : ∃ w, G.Adj v w ∧ w ≠ w₁ ∧ w ≠ u :=
        if hu₂ : u = w₂ then ⟨w₃, hw₃, h13.symm, fun h ↦ h23 (hu₂.symm.trans h.symm)⟩
        else ⟨w₂, hw₂, h12.symm, fun h ↦ hu₂ h.symm⟩
      have hcross := htrans
        ((lineGraph_adj_mk_iff hwu hw₁).mpr ⟨by simp [huv, hw₁.ne.symm], Or.inr (Or.inl rfl)⟩)
        (lineGraph_adj_mk_left hw₁ hvw hww₁.symm)
        (mk_edge_ne_of_not_mem hwu hvw hw₁.ne.symm hww₁.symm)
      obtain ⟨_, z, hz₁, hz₂⟩ := lineGraph_adj_iff.mp hcross
      simp only [Sym2.mem_iff] at hz₁ hz₂
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
      exacts [hw₁.ne rfl, hww₁ rfl, huv rfl, hwu' rfl]
    have hk_eq : k = 2 := by omega
    refine Or.inr ⟨hk_eq, fun a b c hab hbc hac ↦ ?_⟩
    by_contra hnac
    have hdeg_a : 1 < (G.neighborFinset a).card := by
      rw [card_neighborFinset_eq_degree, hreg a, hk_eq]; decide
    obtain ⟨u, hu⟩ := Finset.exists_mem_ne hdeg_a b
    have hau : G.Adj a u := (mem_neighborFinset G a u).mp hu.1
    have huc : u ≠ c := by rintro rfl; exact hnac hau
    have hcross := htrans (lineGraph_adj_mk_right hau.symm hab hu.2)
      (lineGraph_adj_mk_right hab hbc hac) (mk_edge_ne_of_not_mem hau.symm hbc hu.2 huc)
    obtain ⟨_, z, hz₁, hz₂⟩ := lineGraph_adj_iff.mp hcross
    simp only [Sym2.mem_iff] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
    exacts [hu.2 rfl, huc rfl, hab.ne rfl, hac rfl]

private lemma adj_mem_pair_of_deg_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg2 : ∀ v : V, G.degree v = 2)
    {x y z : V} (hxy : x ≠ y) (hzx : G.Adj z x) (hzy : G.Adj z y)
    {u : V} (hzu : G.Adj z u) : u = x ∨ u = y := by
  classical
  have hsub : {x, y} ⊆ G.neighborFinset z := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(mem_neighborFinset G z x).mpr hzx, (mem_neighborFinset G z y).mpr hzy⟩
  have heq : G.neighborFinset z = {x, y} :=
    (Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair hxy, card_neighborFinset_eq_degree, hdeg2 z])).symm
  have hu : u ∈ ({x, y} : Finset V) := heq ▸ (mem_neighborFinset G z u).mpr hzu
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hu

/-- Exact characterization of `μ' = 0` for the line graph of a finite `k`-regular graph with
`0 < k` (including every `(n, k, μ)`-pseudo strongly regular graph with `0 < k`): `G.lineGraph` is
`(m, k', 0)`-pseudo strongly regular for some `m, k'` iff `G` is a disjoint union of edges or
triangles. -/
theorem exists_isPseudoSRGWith_zero_lineGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} [Nonempty V] (hk : 0 < k) (hreg : G.IsRegularOfDegree k)
    [DecidableRel G.lineGraph.Adj] :
    (∃ m k', G.lineGraph.IsPseudoSRGWith m k' 0) ↔
      ∀ c : G.ConnectedComponent, G.IsClique c.supp ∧ (c.supp.ncard = 2 ∨ c.supp.ncard = 3) := by
  classical
  have hmpos : 0 < Fintype.card G.edgeSet := by
    have := two_mul_card_edgeSet_eq_of_regular hreg; have := Fintype.card_pos (α := V); nlinarith
  refine ⟨fun ⟨m, k', hL⟩ ↦ ?_, fun hcomp ↦ ?_⟩
  · rcases deg_eq_one_or_two_of_lineGraph_psrg_zero hk hreg hL with rfl | ⟨rfl, htrans⟩
    · have hnb_of : ∀ x y : V, G.Adj x y → G.neighborFinset x = {y} := fun x y hxy ↦
        Finset.eq_singleton_iff_unique_mem.mpr ⟨(mem_neighborFinset G x y).mpr hxy, fun z hz ↦ by
          by_contra hzy
          have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨hz, Finset.singleton_subset_iff.mpr ((mem_neighborFinset G x y).mpr hxy)⟩)
          rw [Finset.card_pair hzy, card_neighborFinset_eq_degree, hreg x] at hle; omega⟩
      intro c
      obtain ⟨v, hv⟩ := c.nonempty_supp
      have hmk : G.connectedComponentMk v = c := hv
      obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hreg v]; omega)
      have hsupp : c.supp = ({v, w} : Set V) := by
        ext x
        rw [← hmk, ConnectedComponent.mem_supp_iff, eq_comm, ConnectedComponent.eq]
        refine ⟨fun hr ↦ ?_, fun hx ↦ ?_⟩
        · rw [reachable_iff_reflTransGen] at hr
          induction hr with
          | refl => exact Or.inl rfl
          | tail _ hbc ih =>
            rcases ih with hbv | hbw
            · have hb := (mem_neighborFinset G v _).mpr (hbv ▸ hbc)
              rw [hnb_of v w hvw, Finset.mem_singleton] at hb; exact Or.inr hb
            · have hb := (mem_neighborFinset G w _).mpr (hbw ▸ hbc)
              rw [hnb_of w v hvw.symm, Finset.mem_singleton] at hb; exact Or.inl hb
        · rcases hx with rfl | rfl; exacts [Reachable.refl _, hvw.reachable]
      rw [hsupp]
      exact ⟨isClique_pair.mpr (fun _ ↦ hvw), Or.inl (Set.ncard_pair hvw.ne)⟩
    · have h0 : G.IsPseudoSRGWith (Fintype.card V) 2 0 :=
        (isPseudoSRGWith_zero_iff rfl Fintype.card_pos hreg).mpr htrans
      exact fun c ↦ ⟨h0.isClique_connectedComponent_of_zero c,
        Or.inr (h0.ncard_connectedComponent_of_zero c)⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    rcases hcomp (G.connectedComponentMk v₀) with ⟨hcl₀, hsz₀⟩
    have hk_eq : k = (G.connectedComponentMk v₀).supp.ncard - 1 := by
      have hsupp : (G.connectedComponentMk v₀).supp =
          ((insert v₀ (G.neighborFinset v₀) : Finset V) : Set V) := by
        ext w
        simp only [ConnectedComponent.mem_supp_iff, Finset.coe_insert, Set.mem_insert_iff,
          Finset.mem_coe, mem_neighborFinset]
        exact ⟨fun hr ↦ by_cases (fun hwv : w = v₀ ↦ Or.inl hwv)
          (fun hwv ↦ Or.inr (hcl₀ rfl hr (Ne.symm hwv))),
          fun hw ↦ hw.elim (fun h ↦ h ▸ rfl) fun hadj ↦
            ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm⟩
      rw [hsupp, Set.ncard_coe_finset, Finset.card_insert_of_notMem
        (G.notMem_neighborFinset_self v₀), card_neighborFinset_eq_degree, hreg v₀]; omega
    rcases hsz₀ with hsz2 | hsz3
    · have hk1 : k = 1 := by omega
      subst hk1
      refine ⟨Fintype.card G.edgeSet, 0,
        (isPseudoSRGWith_zero_iff rfl hmpos (isRegularOfDegree_lineGraph hreg)).mpr
          fun e₁ e₂ e₃ h₁₂ _ _ ↦ ?_⟩
      obtain ⟨w, a, b, _, _, hab, hwa, hwb, _, _⟩ := exists_eq_mk_of_lineGraph_adj h₁₂
      have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨(mem_neighborFinset G w a).mpr hwa,
          Finset.singleton_subset_iff.mpr ((mem_neighborFinset G w b).mpr hwb)⟩)
      rw [Finset.card_pair hab, card_neighborFinset_eq_degree, hreg w] at hle; omega
    · have hk2 : k = 2 := by omega
      subst hk2
      have htrans_G : ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a ≠ c → G.Adj a c :=
        fun a b c hab hbc hac ↦ (hcomp (G.connectedComponentMk b)).1
          (ConnectedComponent.eq.mpr hab.reachable)
          (ConnectedComponent.eq.mpr hbc.symm.reachable) hac
      refine ⟨Fintype.card G.edgeSet, 2,
        (isPseudoSRGWith_zero_iff rfl hmpos (by simpa using isRegularOfDegree_lineGraph hreg)).mpr
          fun e₁ e₂ e₃ h₁₂ h₂₃ h₁₃ ↦ ?_⟩
      obtain ⟨b, a, c, hba, _, hac, hadj_ba, hadj_bc, he₁, he₂⟩ :=
        exists_eq_mk_of_lineGraph_adj h₁₂
      have hadj_ac : G.Adj a c := htrans_G hadj_ba.symm hadj_bc hac
      obtain ⟨_, z, hz₂, hz₃⟩ := lineGraph_adj_iff.mp h₂₃
      rcases Sym2.mem_iff.mp (he₂ ▸ hz₂ : z ∈ s(b, c)) with hzb | hzc
      · have hb₃ : b ∈ (e₃ : Sym2 V) := hzb ▸ hz₃
        have he₃_other := Sym2.other_spec hb₃
        have hbu : G.Adj b (Sym2.Mem.other hb₃) := G.mem_edgeSet.mp (he₃_other.symm ▸ e₃.2)
        rcases adj_mem_pair_of_deg_two hreg hac hadj_ba hadj_bc hbu with hua | huc
        · exact (h₁₃ (Subtype.ext (by rw [he₁, ← he₃_other, hua]))).elim
        · exact (h₂₃.ne (Subtype.ext (by rw [he₂, ← he₃_other, huc]))).elim
      · have hc₃ : c ∈ (e₃ : Sym2 V) := hzc ▸ hz₃
        have he₃_other := Sym2.other_spec hc₃
        have hcu : G.Adj c (Sym2.Mem.other hc₃) := G.mem_edgeSet.mp (he₃_other.symm ▸ e₃.2)
        rcases adj_mem_pair_of_deg_two hreg hba.symm hadj_ac.symm hadj_bc.symm hcu with hua | hub
        · exact lineGraph_adj_iff.mpr ⟨h₁₃, a, by simp [he₁], by rw [← he₃_other, hua]; simp⟩
        · exact (h₂₃.ne (Subtype.ext (by rw [he₂, ← he₃_other, hub, Sym2.eq_swap]))).elim

/-- The line graph of a star graph `starGraph r` is isomorphic to the complete graph on
`{v : V // v ≠ r}`. -/
noncomputable def starGraphLineGraphIsoTop {V : Type*} (r : V) :
    (starGraph r).lineGraph ≃g (⊤ : SimpleGraph {v : V // v ≠ r}) where
  toFun e :=
    have hr : r ∈ (e : Sym2 V) := by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet, starGraph_adj] at hs
        rcases hs.2 with rfl | rfl <;> simp
    ⟨Sym2.Mem.other hr, fun hEq ↦ by
      have hadj : (starGraph r).Adj r (Sym2.Mem.other hr) :=
        (starGraph r).mem_edgeSet.mp ((Sym2.other_spec hr).symm ▸ e.2)
      exact (starGraph r).irrefl (hEq ▸ hadj)⟩
  invFun v := ⟨s(r, v.1), starGraph_center_adj v.2.symm⟩
  left_inv e := by
    apply Subtype.ext
    exact Sym2.other_spec _
  right_inv v := by
    apply Subtype.ext
    exact Sym2.congr_right.mp (Sym2.other_spec (by simp : r ∈ s(r, v.1)))
  map_rel_iff' {e₁ e₂} := by
    have hr_of : ∀ e : (starGraph r).edgeSet, r ∈ (e : Sym2 V) := fun e ↦ by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b => rw [mem_edgeSet, starGraph_adj] at hs; rcases hs.2 with rfl | rfl <;> simp
    refine ⟨fun hne ↦ ?_, fun hadj ↦ ?_⟩
    · rw [top_adj] at hne
      have hr₁ := hr_of e₁
      have hr₂ := hr_of e₂
      refine lineGraph_adj_iff.mpr ⟨fun hEq ↦ hne ?_, r, hr₁, hr₂⟩
      apply Subtype.ext
      have hspec₁ := Sym2.other_spec hr₁
      have hspec₂ := Sym2.other_spec hr₂
      have h_other : Sym2.Mem.other hr₁ = Sym2.Mem.other hr₂ :=
        Sym2.congr_right.mp (hspec₁.trans (hEq ▸ hspec₂.symm))
      exact h_other
    · obtain ⟨hne, _, _, _⟩ := lineGraph_adj_iff.mp hadj
      rw [top_adj]
      intro hEq
      apply hne
      apply Subtype.ext
      have hv_val : Sym2.Mem.other (hr_of e₁) = Sym2.Mem.other (hr_of e₂) :=
        congrArg Subtype.val hEq
      have h₁ := Sym2.other_spec (hr_of e₁)
      have h₂ := Sym2.other_spec (hr_of e₂)
      rw [← h₁, ← h₂, hv_val]

/-- Non-regularity of `starGraph` on `Fin (n + 1)` when `2 ≤ n` (witnesses for `K_{1,n}`). -/
theorem not_isRegular_starGraph {n : ℕ} (hn : 2 ≤ n) (r : Fin (n + 1)) :
    ¬ ∃ k, (starGraph r).IsRegularOfDegree k := by
  rintro ⟨k, hreg⟩
  have h1 : ∃ v : Fin (n + 1), v ≠ r := by
    by_contra hemp
    push Not at hemp
    have hcard : Fintype.card (Fin (n + 1)) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (hemp a).trans (hemp b).symm
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨v, hvr⟩ := h1
  have hr := hreg r
  have hv := hreg v
  rw [degree_starGraph_center, Fintype.card_fin] at hr
  rw [degree_starGraph_of_ne_center hvr] at hv
  omega

/-- The line graph `(starGraph r).lineGraph` on `Fin (n + 1)` (`1 ≤ n`) is strongly regular
`(n, n - 1, n - 2, μ)` and pseudo strongly regular `(n, n - 1, μ)`, even though `starGraph r` is
not regular for `2 ≤ n`. -/
theorem isSRGWith_lineGraph_starGraph {n : ℕ} (r : Fin (n + 1)) (μ : ℕ) :
    (starGraph r).lineGraph.IsSRGWith n (n - 1) (n - 2) μ := by
  have hcard : Fintype.card {v : Fin (n + 1) // v ≠ r} = n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq r,
      Nat.add_sub_cancel]
  have hiso := starGraphLineGraphIsoTop r
  have htop : (⊤ : SimpleGraph {v : Fin (n + 1) // v ≠ r}).IsSRGWith n (n - 1) (n - 2) μ := by
    simpa [hcard] using (IsSRGWith.top (V := {v : Fin (n + 1) // v ≠ r}) (μ := μ))
  exact (hiso.isSRGWith_iff).mpr htop

/-- Pseudo strong regularity of `(starGraph r).lineGraph` on `Fin (n + 1)` (`1 ≤ n`). -/
theorem isPseudoSRGWith_lineGraph_starGraph {n : ℕ} (hn : 1 ≤ n) (r : Fin (n + 1)) (μ : ℕ) :
    (starGraph r).lineGraph.IsPseudoSRGWith n (n - 1) μ :=
  (isSRGWith_lineGraph_starGraph r μ).isPseudoSRGWith hn

end MuZeroAndStar

/-! ### 5. Nonexistence of Pseudo Strongly Regular Line Graphs with `μ = 3` (Lemma 9.2) -/

section NonexistenceMuThree

private lemma cross_of_not_of_sum_three {p₁ p₂ p₃ p₄ : Prop} [Decidable p₁] [Decidable p₂]
    [Decidable p₃] [Decidable p₄] (hnp₂ : ¬ p₂)
    (hsum : (if p₁ then 1 else 0) + (if p₂ then 1 else 0) +
      (if p₃ then 1 else 0) + (if p₄ then 1 else 0) = 3) : p₃ ∧ p₄ := by
  by_cases h1 : p₁ <;> by_cases h3 : p₃ <;> by_cases h4 : p₄ <;> simp_all

/-- Four cross-adjacency indicators sum to `4` iff all four hold. -/
theorem cross_of_sum_four {p₁ p₂ p₃ p₄ : Prop} [Decidable p₁] [Decidable p₂]
    [Decidable p₃] [Decidable p₄]
    (hsum : (if p₁ then 1 else 0) + (if p₂ then 1 else 0) +
      (if p₃ then 1 else 0) + (if p₄ then 1 else 0) = 4) : p₁ ∧ p₂ ∧ p₃ ∧ p₄ := by
  by_cases h1 : p₁ <;> by_cases h2 : p₂ <;> by_cases h3 : p₃ <;> by_cases h4 : p₄ <;> simp_all

/-- If the cross-adjacency sum between two disjoint edges `a ~ b` and `c ~ d` equals `3`, then
`a, b, c, d` span a diamond configuration. -/
theorem exists_diamond_of_cross_sum_three {V : Type*} {G : SimpleGraph V}
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac_ne : a ≠ c) (had_ne : a ≠ d) (hbc_ne : b ≠ c) (hbd_ne : b ≠ d)
    (hsum : (by classical exact
      (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
      (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0)) = 3) :
    ∃ u₁ u₂ u₃ u₄ : V,
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₁ ≠ u₄ ∧ u₂ ≠ u₃ ∧ u₂ ≠ u₄ ∧ u₃ ≠ u₄ ∧
      G.Adj u₁ u₂ ∧ G.Adj u₁ u₃ ∧ G.Adj u₂ u₃ ∧ G.Adj u₂ u₄ ∧ G.Adj u₃ u₄ ∧
      ¬ G.Adj u₁ u₄ := by
  classical
  by_cases hac : G.Adj a c <;> by_cases had : G.Adj a d <;>
    by_cases hbc : G.Adj b c <;> by_cases hbd : G.Adj b d
  all_goals (simp only [hac, had, hbc, hbd, ↓reduceIte] at hsum; try omega)
  · exact ⟨b, a, c, d, hab.ne.symm, hbc_ne, hbd_ne, hac_ne, had_ne, hcd.ne,
      hab.symm, hbc, hac, had, hcd, hbd⟩
  · exact ⟨b, a, d, c, hab.ne.symm, hbd_ne, hbc_ne, had_ne, hac_ne, hcd.ne.symm,
      hab.symm, hbd, had, hac, hcd.symm, hbc⟩
  · exact ⟨a, b, c, d, hab.ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd.ne,
      hab, hac, hbc, hbd, hcd, had⟩
  · exact ⟨a, b, d, c, hab.ne, had_ne, hac_ne, hbd_ne, hbc_ne, hcd.ne.symm,
      hab, had, hbd, hbc, hcd.symm, hac⟩

/-- When `G.lineGraph` is `(m, k', μ)`-pseudo strongly regular, the cross-adjacency count between
any two vertex-disjoint edges `a ~ b` and `c ~ d` equals `μ`. -/
theorem lineGraph_cross_sum_eq_mu {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {instL : DecidableRel G.lineGraph.Adj}
    {m k' μ : ℕ} (hL : G.lineGraph.IsPseudoSRGWith m k' μ)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (by classical exact
      (if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) +
      (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0)) = μ := by
  classical
  have hne : (⟨s(a, b), hab⟩ : G.edgeSet) ≠ ⟨s(c, d), hcd⟩ := by
    intro hEq
    have h' : s(a, b) = s(c, d) := Subtype.ext_iff.mp hEq
    have hmem : a ∈ s(c, d) := by rw [← h']; simp
    rcases Sym2.mem_iff.mp hmem with rfl | rfl <;> contradiction
  have hna : ¬ G.lineGraph.Adj ⟨s(a, b), hab⟩ ⟨s(c, d), hcd⟩ := by
    intro hadj
    obtain ⟨_, z, hz₁, hz₂⟩ := lineGraph_adj_iff.mp hadj
    simp only [Sym2.mem_iff] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;> contradiction
  have hcnt := hL.card_commonNeighbors_eq_of_not_adj hne hna
  rw [card_commonNeighbors_lineGraph_of_not_adj hne hna rfl rfl] at hcnt
  convert hcnt

/-- Nonexistence of `(m, k', 3)`-pseudo strong regularity for regular line graphs: no regular
finite graph `G` with `G.lineGraph ≠ ⊤` has `G.lineGraph` pseudo strongly regular with parameter
`μ' = 3`. -/
theorem not_isPseudoSRGWith_three_lineGraph_of_regular {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m k' : ℕ} (hreg : G.IsRegularOfDegree k) (htop : G.lineGraph ≠ ⊤)
    [DecidableRel G.lineGraph.Adj] :
    ¬ G.lineGraph.IsPseudoSRGWith m k' 3 := by
  classical
  intro hL
  obtain ⟨e₁, e₂, hne, hna⟩ := ne_top_iff_exists_not_adj.mp htop
  rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with | _ a b =>
  induction s₂ using Sym2.ind with | _ c d =>
  have hdisj := disjoint_endpoints_of_not_lineGraph_adj hne hna rfl rfl
  rcases hdisj with ⟨_, _, hac_ne, had_ne, hbc_ne, hbd_ne⟩
  have hcnt := hL.card_commonNeighbors_eq_of_not_adj hne hna
  rw [card_commonNeighbors_lineGraph_of_not_adj hne hna rfl rfl] at hcnt
  obtain ⟨u₁, u₂, u₃, u₄, h12, h13, h14, h23, h24, h34,
    hu12, hu13, hu23, hu24, hu34, hnu14⟩ := exists_diamond_of_cross_sum_three
      (G.mem_edgeSet.mp hs₁) (G.mem_edgeSet.mp hs₂) hac_ne had_ne hbc_ne hbd_ne (by convert hcnt)
  have hdeg2 : 3 ≤ G.degree u₂ := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : {u₁, u₃, u₄} ⊆ G.neighborFinset u₂ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxu1 | hxu3 | hxu4
      · exact (mem_neighborFinset G u₂ _).mpr (hxu1 ▸ hu12.symm)
      · exact (mem_neighborFinset G u₂ _).mpr (hxu3 ▸ hu23)
      · exact (mem_neighborFinset G u₂ _).mpr (hxu4 ▸ hu24)
    have hc3 : ({u₁, u₃, u₄} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h13, h14]), Finset.card_pair h34]
    exact hc3 ▸ Finset.card_le_card hsub
  have hlt : ({u₂, u₃} : Finset V).card < (G.neighborFinset u₁).card := by
    rw [Finset.card_pair h23, card_neighborFinset_eq_degree, hreg u₁, ← hreg u₂]; omega
  obtain ⟨u₅, hu₅_mem, hu₅_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hu15 : G.Adj u₁ u₅ := (mem_neighborFinset G u₁ u₅).mp hu₅_mem
  have h52 : u₅ ≠ u₂ := fun h ↦ hu₅_not (by simp [h])
  have h53 : u₅ ≠ u₃ := fun h ↦ hu₅_not (by simp [h])
  have h54 : u₅ ≠ u₄ := by rintro rfl; exact hnu14 hu15
  obtain ⟨hu53, hu54⟩ := cross_of_not_of_sum_three hnu14
    (lineGraph_cross_sum_eq_mu hL hu15 hu34 h13 h14 h53 h54)
  obtain ⟨hu52, _⟩ := cross_of_not_of_sum_three hnu14
    (lineGraph_cross_sum_eq_mu hL hu15 hu24 h12 h14 h52 h54)
  have hsum_k4 := lineGraph_cross_sum_eq_mu hL hu23 hu54.symm h24 h52.symm h34 h53.symm
  simp only [hu24, hu52.symm, hu34, hu53.symm, ↓reduceIte] at hsum_k4
  omega

/-- No pseudo strongly regular graph `G` with `G.lineGraph ≠ ⊤` has `G.lineGraph` pseudo
strongly regular with parameter `μ' = 3`. -/
theorem not_isPseudoSRGWith_three_lineGraph_of_isPseudoSRGWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k μ m k' : ℕ} (hG : G.IsPseudoSRGWith n k μ) (htop : G.lineGraph ≠ ⊤)
    [DecidableRel G.lineGraph.Adj] :
    ¬ G.lineGraph.IsPseudoSRGWith m k' 3 :=
  not_isPseudoSRGWith_three_lineGraph_of_regular hG.regular htop

end NonexistenceMuThree

end Papers.arxiv_2110_02101
