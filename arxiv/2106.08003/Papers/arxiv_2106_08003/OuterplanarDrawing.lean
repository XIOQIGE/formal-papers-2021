module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2106_08003.QueueRainbow

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Outerplanar Envelope Drawings and Lemma `lem:side-top`

This module formalizes Sections 3.1 (`sec:outerplanar-outline`) and 4.1 (`sec:outerplanar-refine`)
of Bekos, Gronemann, and Raftopoulou, *On the Queue Number of Planar Graphs* (`arXiv:2106.08003`).

## Main definitions

* `Papers.arxiv_2106_08003.TriangulatedPolygon`: a biconnected maximal outerplane graph on
  `Fin n` (`3 ≤ n`) with outer cycle `0 - 1 - ⋯ - (n - 1) - 0` and noncrossing chords triangulating
  its interior.
* `Papers.arxiv_2106_08003.InnerTriangle`: an interior triangular face `(a, b, c)` (`a < b < c`)
  of a `TriangulatedPolygon`.
* `Papers.arxiv_2106_08003.OuterplanarEnvelopeDrawing`: a straight-line outerplanar drawing
  `(x, y)` satisfying Invariants `(O.1)`–`(O.3)` (strictly `x`-monotone upper envelope, single-edge
  lower envelope `(0, n - 1)`, edge `y`-span `1` or `2`, every interior triangle apex strictly
  above its base segment).
* `Papers.arxiv_2106_08003.OuterplanarEnvelopeDrawing.topVertex`, `midVertex`, `botVertex`:
  the top, middle (side), and bottom vertices of an interior triangular face.

## Main results

* `Papers.arxiv_2106_08003.TriangulatedPolygon.exists_outerplanarEnvelopeDrawing`: recursive
  construction of an `OuterplanarEnvelopeDrawing` satisfying `(O.1)`–`(O.3)`.
* `Papers.arxiv_2106_08003.OuterplanarEnvelopeDrawing.isPlanarDrawing`: every
  `OuterplanarEnvelopeDrawing` defines a genuine crossing-free straight-line `IsPlanarDrawing` in
  `ℂ`.
* `Papers.arxiv_2106_08003.lemma_side_top` (`lem:side-top`): in any `OuterplanarEnvelopeDrawing`,
  every vertex is the top vertex of at most two interior triangular faces and the middle (side)
  vertex of at most two interior triangular faces.
* `Papers.arxiv_2106_08003.span2_formula_source_note_witness`: concrete arithmetic witness for
  the Section 3.1 (`main.tex:216`) span-`2` weight-swap note.
-/

public section

namespace Papers.arxiv_2106_08003

open SimpleGraph

/-! ### 1. Triangulated Polygons (Biconnected Maximal Outerplane Graphs) -/

/-- A biconnected maximal outerplane graph on `Fin n` (`3 ≤ n`) presented in outer-cycle order
`0, 1, …, n - 1`: edges are noncrossing, the outer cycle edges `(i, i + 1)` and `(0, n - 1)` are
present, and every chord/base edge `(i, j)` (`i + 2 ≤ j`) bounds an interior triangle `(i, k, j)`
with `i < k < j`. -/
structure TriangulatedPolygon (n : ℕ) (G : SimpleGraph (Fin n)) : Prop where
  /-- At least three vertices. -/
  three_le : 3 ≤ n
  /-- No two edges cross in the cyclic order `0, …, n - 1`. -/
  hasNoncrossing : HasNoncrossingPolygonEdges G
  /-- Consecutive upper-envelope edges `(i, i + 1)`. -/
  adj_succ : ∀ (i : Fin n) (hi : i.val + 1 < n), G.Adj i ⟨i.val + 1, hi⟩
  /-- Single lower-envelope base edge `(0, n - 1)`. -/
  adj_base : G.Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  /-- Every edge `(i, j)` spanning at least one vertex has an interior apex `k ∈ (i, j)`. -/
  exists_apex : ∀ ⦃i j : Fin n⦄, i.val + 2 ≤ j.val → G.Adj i j →
    ∃ k : Fin n, i < k ∧ k < j ∧ G.Adj i k ∧ G.Adj k j

/-- An interior triangular face `(a, b, c)` (`a < b < c`) of a graph `G : SimpleGraph (Fin n)`. -/
@[ext]
structure InnerTriangle {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- Leftmost vertex index. -/
  a : Fin n
  /-- Middle vertex index. -/
  b : Fin n
  /-- Rightmost vertex index. -/
  c : Fin n
  /-- `a < b`. -/
  hab : a < b
  /-- `b < c`. -/
  hbc : b < c
  /-- Edge `(a, b)`. -/
  adj_ab : G.Adj a b
  /-- Edge `(b, c)`. -/
  adj_bc : G.Adj b c
  /-- Base edge `(a, c)`. -/
  adj_ac : G.Adj a c

instance {n : ℕ} (G : SimpleGraph (Fin n)) : DecidableEq (InnerTriangle G) := fun t₁ t₂ ↦
  if h : t₁.a = t₂.a ∧ t₁.b = t₂.b ∧ t₁.c = t₂.c then
    isTrue (by cases t₁; cases t₂; simp_all)
  else
    isFalse (fun heq ↦ h (by subst heq; exact ⟨rfl, rfl, rfl⟩))

instance {n : ℕ} (G : SimpleGraph (Fin n)) : Finite (InnerTriangle G) :=
  Finite.of_injective (fun t : InnerTriangle G ↦ (t.a, t.b, t.c)) fun t₁ t₂ h ↦ by
    cases t₁; cases t₂; simp_all

namespace TriangulatedPolygon

/-- For any edge `(i, j)` with `i + 2 ≤ j`, the interior apex `k ∈ (i, j)` is unique. -/
theorem apex_unique {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    {i j k₁ k₂ : Fin n} (hi₁ : i < k₁) (h₁j : k₁ < j) (hi₂ : i < k₂) (h₂j : k₂ < j)
    (hik₁ : G.Adj i k₁) (hk₁j : G.Adj k₁ j) (hik₂ : G.Adj i k₂) (hk₂j : G.Adj k₂ j) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hlt
  · exact (T.hasNoncrossing.not_adj_of_lt hi₁ hlt h₂j hik₂ hk₁j).elim
  · rfl
  · exact (T.hasNoncrossing.not_adj_of_lt hi₂ hlt h₁j hik₁ hk₂j).elim

/-- Any edge inside `[i, j]` other than `(i, j)` lies entirely in `[i, k]` or entirely in `[k, j]`,
where `k` is the apex of `(i, j)`. -/
theorem adj_split_at_apex {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    {i k j a b : Fin n} (hik : i < k) (hadj_ik : G.Adj i k) (hadj_kj : G.Adj k j)
    (hia : i ≤ a) (hbj : b ≤ j) (hG : G.Adj a b) :
    (a = i ∧ b = j) ∨ b ≤ k ∨ k ≤ a := by
  by_contra h
  push Not at h
  rcases h with ⟨hnot, hkb, hak⟩
  by_cases ha : i < a
  · exact T.hasNoncrossing.not_adj_of_lt ha hak hkb hadj_ik hG
  · have hai : a = i := le_antisymm (not_lt.mp ha) hia
    subst hai
    have hbj_lt : b < j := lt_of_le_of_ne hbj fun hbe ↦ hnot rfl hbe
    exact T.hasNoncrossing.not_adj_of_lt hik hkb hbj_lt hG hadj_kj

/-- No vertex `u` strictly inside `(i, k)` can be adjacent to a vertex strictly outside `[i, k]`. -/
theorem mem_Icc_of_adj_of_mem_Ioo {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    {i j u w : Fin n} (hij : G.Adj i j) (hiu : i < u) (huj : u < j) (huw : G.Adj u w) :
    i ≤ w ∧ w ≤ j := by
  by_contra h
  push Not at h
  rcases lt_or_ge w i with hwi | hiw
  · exact T.hasNoncrossing.not_adj_of_lt hwi hiu huj huw.symm hij
  · have hjw : j < w := h hiw
    exact T.hasNoncrossing.not_adj_of_lt hiu huj hjw hij huw

/-- Every edge `(p, q)` (`p < q`) belongs to at most two `InnerTriangle`s of `T`: at most one
"above" (`p < k < q`) and at most one "below" (`k < p` or `q < k`). -/
theorem card_innerTriangles_containing_edge_le_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (T : TriangulatedPolygon n G) [Fintype (InnerTriangle G)] {p q : Fin n} (hpq : p < q) :
    (Finset.univ.filter fun t : InnerTriangle G ↦
      (t.a = p ∧ t.b = q) ∨ (t.b = p ∧ t.c = q) ∨ (t.a = p ∧ t.c = q)).card ≤ 2 := by
  classical
  let S_above : Finset (InnerTriangle G) :=
    Finset.univ.filter fun t : InnerTriangle G ↦ t.a = p ∧ t.c = q
  let S_below : Finset (InnerTriangle G) :=
    Finset.univ.filter fun t : InnerTriangle G ↦ (t.a = p ∧ t.b = q) ∨ (t.b = p ∧ t.c = q)
  have hsub : (Finset.univ.filter fun t : InnerTriangle G ↦
      (t.a = p ∧ t.b = q) ∨ (t.b = p ∧ t.c = q) ∨ (t.a = p ∧ t.c = q)) ⊆ S_above ∪ S_below := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_above,
      S_below] at ht ⊢
    tauto
  have h1 : S_above.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    simp only [S_above, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    have hb : t₁.b = t₂.b := T.apex_unique (ht₁.1 ▸ t₁.hab) (ht₁.2 ▸ t₁.hbc)
      (ht₂.1 ▸ t₂.hab) (ht₂.2 ▸ t₂.hbc)
      (ht₁.1 ▸ t₁.adj_ab) (ht₁.2 ▸ t₁.adj_bc) (ht₂.1 ▸ t₂.adj_ab) (ht₂.2 ▸ t₂.adj_bc)
    exact InnerTriangle.ext (ht₁.1.trans ht₂.1.symm) hb (ht₁.2.trans ht₂.2.symm)
  have h2 : S_below.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    simp only [S_below, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    rcases ht₁ with ⟨ha₁, hb₁⟩ | ⟨hb₁, hc₁⟩ <;> rcases ht₂ with ⟨ha₂, hb₂⟩ | ⟨hb₂, hc₂⟩
    · rcases lt_trichotomy t₁.c t₂.c with hlt | hce | hlt
      · exact (T.hasNoncrossing.not_adj_of_lt hpq (hb₁ ▸ t₁.hbc) hlt
          (ha₁ ▸ t₁.adj_ac) (hb₂ ▸ t₂.adj_bc)).elim
      · exact InnerTriangle.ext (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm) hce
      · exact (T.hasNoncrossing.not_adj_of_lt hpq (hb₂ ▸ t₂.hbc) hlt
          (ha₂ ▸ t₂.adj_ac) (hb₁ ▸ t₁.adj_bc)).elim
    · exact (T.hasNoncrossing.not_adj_of_lt (hb₂ ▸ t₂.hab) hpq (hb₁ ▸ t₁.hbc)
        (hc₂ ▸ t₂.adj_ac) (ha₁ ▸ t₁.adj_ac)).elim
    · exact (T.hasNoncrossing.not_adj_of_lt (hb₁ ▸ t₁.hab) hpq (hb₂ ▸ t₂.hbc)
        (hc₁ ▸ t₁.adj_ac) (ha₂ ▸ t₂.adj_ac)).elim
    · rcases lt_trichotomy t₁.a t₂.a with hlt | hae | hlt
      · exact (T.hasNoncrossing.not_adj_of_lt hlt (hb₂ ▸ t₂.hab) hpq
          (hb₁ ▸ t₁.adj_ab) (hc₂ ▸ t₂.adj_ac)).elim
      · exact InnerTriangle.ext hae (hb₁.trans hb₂.symm) (hc₁.trans hc₂.symm)
      · exact (T.hasNoncrossing.not_adj_of_lt hlt (hb₁ ▸ t₁.hab) hpq
          (hb₂ ▸ t₂.adj_ab) (hc₁ ▸ t₁.adj_ac)).elim
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

end TriangulatedPolygon

/-! ### 2. Straight-Line Outerplanar Envelope Drawings (Invariants (O.1)–(O.3)) -/

private lemma abs_sub_eq_one_iff (a b : ℤ) : |a - b| = 1 ↔ a - b = 1 ∨ b - a = 1 := by
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

private lemma abs_sub_eq_two_iff (a b : ℤ) : |a - b| = 2 ↔ a - b = 2 ∨ b - a = 2 := by
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)]; omega

/-- A straight-line outerplanar drawing `(x, y)` of a `TriangulatedPolygon n G` satisfying
Invariants `(O.1)`–`(O.3)` (`main.tex:190-193, 353-355`):
* `(O.1)` & `(O.3)`: the outer cycle splits into the strictly `x`-monotone upper envelope
  `0 → 1 → ⋯ → n - 1` and the single-edge lower envelope `(0, n - 1)`, with every interior
  triangle `(i, k, j)` having `k` strictly above the segment `(i, j)`.
* `(O.2)`: every edge has `y`-span `1` or `2`. -/
structure OuterplanarEnvelopeDrawing {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- Horizontal `x`-coordinates of vertices. -/
  x : Fin n → ℝ
  /-- Vertical integer `y`-coordinates of vertices. -/
  y : Fin n → ℤ
  /-- Invariant `(O.1)` & `(O.3)`: upper envelope is strictly `x`-monotone. -/
  strictMono_x : StrictMono x
  /-- Invariant `(O.2)`: every edge has `y`-span `1` or `2`. -/
  edge_span : ∀ ⦃u v : Fin n⦄, G.Adj u v → |y u - y v| = 1 ∨ |y u - y v| = 2
  /-- Outerplanar upper-envelope geometry: for every interior triangle `(i < k < j)`, vertex `k`
  lies strictly above the straight segment `(i, j)`. -/
  above_base : ∀ ⦃i k j : Fin n⦄, i < k → k < j →
    G.Adj i k → G.Adj k j → G.Adj i j →
    ((y j : ℝ) - y i) * (x k - x i) < ((y k : ℝ) - y i) * (x j - x i)

/-- **Section 3.1 (`main.tex:216`) source-note witness**: on the base triangle
`y = (0, 1)`, `z = (1, 2)`, `x = (2, 0)` and span-`2` upper-envelope edge `(z, x)`, the printed
formula `x(v) = (3 * x(z) + x(x)) / 4 = 5/4` places `v = (5/4, 1)` strictly *below* segment `zx`,
whereas `(x(z) + 3 * x(x)) / 4 = 7/4` places `v = (7/4, 1)` strictly *above* segment `zx`. -/
theorem span2_formula_source_note_witness :
    let xz : ℝ := 1; let yz : ℝ := 2
    let xx : ℝ := 2; let yx : ℝ := 0
    let yv : ℝ := yz - 1
    let xv_printed : ℝ := (3 * xz + xx) / 4
    let xv_repaired : ℝ := (xz + 3 * xx) / 4
    ((yv - yz) * (xx - xz) < (yx - yz) * (xv_printed - xz)) ∧
      ((yx - yz) * (xv_repaired - xz) < (yv - yz) * (xx - xz)) := by
  norm_num

namespace OuterplanarEnvelopeDrawing

/-- Forced `y`-coordinate law on any interior triangle `(i < k < j)`: `min (y i) (y j) < y k`. -/
theorem min_y_lt_apex {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    {i k j : Fin n} (hik : i < k) (hkj : k < j)
    (hadj_ik : G.Adj i k) (hadj_kj : G.Adj k j) (hadj_ij : G.Adj i j) :
    min (D.y i) (D.y j) < D.y k := by
  have hx1 : D.x i < D.x k := D.strictMono_x hik
  have hx2 : D.x k < D.x j := D.strictMono_x hkj
  have hab := D.above_base hik hkj hadj_ik hadj_kj hadj_ij
  have hreal : ((min (D.y i) (D.y j) : ℤ) : ℝ) < (D.y k : ℝ) := by
    by_cases hle : D.y i ≤ D.y j
    · rw [min_eq_left hle]
      have hcast : (D.y i : ℝ) ≤ D.y j := by exact_mod_cast hle
      nlinarith
    · push Not at hle
      rw [min_eq_right (le_of_lt hle)]
      have hcast : (D.y j : ℝ) < D.y i := by exact_mod_cast hle
      nlinarith
  exact_mod_cast hreal

/-- Exact `y`-coordinate forced on apex `k` when base edge `(i, j)` has span `1` or `2`. -/
theorem apex_y_cases {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    {i k j : Fin n} (hik : i < k) (hkj : k < j)
    (hadj_ik : G.Adj i k) (hadj_kj : G.Adj k j) (hadj_ij : G.Adj i j) :
    (|D.y i - D.y j| = 1 ∧ D.y k = max (D.y i) (D.y j) + 1) ∨
      (|D.y i - D.y j| = 2 ∧ D.y k = min (D.y i) (D.y j) + 1) := by
  have hmin := D.min_y_lt_apex hik hkj hadj_ik hadj_kj hadj_ij
  have hs_ij := D.edge_span hadj_ij
  have hs_ik := D.edge_span hadj_ik
  have hs_kj := D.edge_span hadj_kj
  rw [abs_sub_eq_one_iff, abs_sub_eq_two_iff] at hs_ik hs_kj
  rcases hs_ij with h1 | h2
  · left
    refine ⟨h1, ?_⟩
    rw [abs_sub_eq_one_iff] at h1
    omega
  · right
    refine ⟨h2, ?_⟩
    rw [abs_sub_eq_two_iff] at h2
    omega

/-- Every interior triangle has three distinct `y`-coordinates differing by `1`, `1`, and `2`. -/
theorem triangle_y_triple {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) :
    ∃ (top mid bot : Fin n),
      ({top, mid, bot} : Set (Fin n)) = {t.a, t.b, t.c} ∧
      D.y top = D.y mid + 1 ∧ D.y mid = D.y bot + 1 := by
  rcases D.apex_y_cases t.hab t.hbc t.adj_ab t.adj_bc t.adj_ac with ⟨h1, hy⟩ | ⟨h2, hy⟩
  · rw [abs_sub_eq_one_iff] at h1
    by_cases hlt : D.y t.a ≤ D.y t.c
    · refine ⟨t.b, t.c, t.a, ?_, by omega, by omega⟩
      ext u; simp; tauto
    · refine ⟨t.b, t.a, t.c, ?_, by omega, by omega⟩
      ext u; simp; tauto
  · rw [abs_sub_eq_two_iff] at h2
    by_cases hlt : D.y t.a ≤ D.y t.c
    · refine ⟨t.c, t.b, t.a, ?_, by omega, by omega⟩
      ext u; simp; tauto
    · refine ⟨t.a, t.b, t.c, ?_, by omega, by omega⟩
      ext u; simp

/-- The **top** vertex of an interior triangle `t` (unique vertex maximizing `D.y`). -/
def topVertex {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) : Fin n :=
  if D.y t.b ≥ D.y t.a ∧ D.y t.b ≥ D.y t.c then t.b
  else if D.y t.a ≥ D.y t.c then t.a else t.c

/-- The **middle (side)** vertex of an interior triangle `t`. -/
def midVertex {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) : Fin n :=
  if (D.y t.a < D.y t.b ∧ D.y t.b < D.y t.c) ∨ (D.y t.c < D.y t.b ∧ D.y t.b < D.y t.a) then t.b
  else if (D.y t.b < D.y t.a ∧ D.y t.a < D.y t.c) ∨ (D.y t.c < D.y t.a ∧ D.y t.a < D.y t.b) then t.a
  else t.c

/-- The **bottom** vertex of an interior triangle `t` (unique vertex minimizing `D.y`). -/
def botVertex {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) : Fin n :=
  if D.y t.b ≤ D.y t.a ∧ D.y t.b ≤ D.y t.c then t.b
  else if D.y t.a ≤ D.y t.c then t.a else t.c

/-- Exact characterization of `topVertex`, `midVertex`, and `botVertex`. -/
theorem top_mid_bot_spec {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) :
    ({D.topVertex t, D.midVertex t, D.botVertex t} : Set (Fin n)) = {t.a, t.b, t.c} ∧
      D.y (D.topVertex t) = D.y (D.midVertex t) + 1 ∧
      D.y (D.midVertex t) = D.y (D.botVertex t) + 1 := by
  rcases D.apex_y_cases t.hab t.hbc t.adj_ab t.adj_bc t.adj_ac with ⟨h1, hy⟩ | ⟨h2, hy⟩
  · rw [abs_sub_eq_one_iff] at h1
    by_cases hlt : D.y t.a ≤ D.y t.c
    · have htop : D.topVertex t = t.b := by
        dsimp only [topVertex]; split_ifs <;> first | rfl | omega
      have hmid : D.midVertex t = t.c := by
        dsimp only [midVertex]; split_ifs <;> first | rfl | omega
      have hbot : D.botVertex t = t.a := by
        dsimp only [botVertex]; split_ifs <;> first | rfl | omega
      rw [htop, hmid, hbot]; refine ⟨by ext u; simp; tauto, by omega, by omega⟩
    · have htop : D.topVertex t = t.b := by
        dsimp only [topVertex]; split_ifs <;> first | rfl | omega
      have hmid : D.midVertex t = t.a := by
        dsimp only [midVertex]; split_ifs <;> first | rfl | omega
      have hbot : D.botVertex t = t.c := by
        dsimp only [botVertex]; split_ifs <;> first | rfl | omega
      rw [htop, hmid, hbot]; refine ⟨by ext u; simp; tauto, by omega, by omega⟩
  · rw [abs_sub_eq_two_iff] at h2
    by_cases hlt : D.y t.a ≤ D.y t.c
    · have htop : D.topVertex t = t.c := by
        dsimp only [topVertex]; split_ifs <;> first | rfl | omega
      have hmid : D.midVertex t = t.b := by
        dsimp only [midVertex]; split_ifs <;> first | rfl | omega
      have hbot : D.botVertex t = t.a := by
        dsimp only [botVertex]; split_ifs <;> first | rfl | omega
      rw [htop, hmid, hbot]; refine ⟨by ext u; simp; tauto, by omega, by omega⟩
    · have htop : D.topVertex t = t.a := by
        dsimp only [topVertex]; split_ifs <;> first | rfl | omega
      have hmid : D.midVertex t = t.b := by
        dsimp only [midVertex]; split_ifs <;> first | rfl | omega
      have hbot : D.botVertex t = t.c := by
        dsimp only [botVertex]; split_ifs <;> first | rfl | omega
      rw [htop, hmid, hbot]; refine ⟨by ext u; simp, by omega, by omega⟩

/-- The top, middle, and bottom vertices of an interior triangle are pairwise adjacent in `G`. -/
theorem top_mid_bot_adj {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) :
    G.Adj (D.topVertex t) (D.midVertex t) ∧
      G.Adj (D.midVertex t) (D.botVertex t) ∧
      G.Adj (D.topVertex t) (D.botVertex t) := by
  have ⟨hset, htm, hmb⟩ := D.top_mid_bot_spec t
  have hadj_mem : ∀ u v : Fin n, u ∈ ({t.a, t.b, t.c} : Set (Fin n)) →
      v ∈ ({t.a, t.b, t.c} : Set (Fin n)) → u ≠ v → G.Adj u v := by
    intro u v hu hv hne
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact t.adj_ab
    · exact t.adj_ac
    · exact t.adj_ab.symm
    · exact (hne rfl).elim
    · exact t.adj_bc
    · exact t.adj_ac.symm
    · exact t.adj_bc.symm
    · exact (hne rfl).elim
  have ht_mem : D.topVertex t ∈ ({t.a, t.b, t.c} : Set (Fin n)) := by rw [← hset]; simp
  have hm_mem : D.midVertex t ∈ ({t.a, t.b, t.c} : Set (Fin n)) := by rw [← hset]; simp
  have hb_mem : D.botVertex t ∈ ({t.a, t.b, t.c} : Set (Fin n)) := by rw [← hset]; simp
  exact ⟨hadj_mem _ _ ht_mem hm_mem (fun h ↦ by rw [h] at htm; omega),
    hadj_mem _ _ hm_mem hb_mem (fun h ↦ by rw [h] at hmb; omega),
    hadj_mem _ _ ht_mem hb_mem (fun h ↦ by rw [h] at htm; omega)⟩

/-- Every vertex strictly inside an interval `(i, j)` of an edge `(i, j)` lies strictly above the
line through `(i, j)`. -/
theorem strictly_above_chord {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) :
    ∀ (d : ℕ) (i j : Fin n), j.val - i.val = d → i < j → G.Adj i j →
      ∀ m : Fin n, i < m → m < j →
        ((D.y j : ℝ) - D.y i) * (D.x m - D.x i) < ((D.y m : ℝ) - D.y i) * (D.x j - D.x i) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hd hij hadj_ij m him hmj
    have hij2 : i.val + 2 ≤ j.val := by
      have : i.val < m.val := him; have : m.val < j.val := hmj; omega
    obtain ⟨k, hik, hkj, hadj_ik, hadj_kj⟩ := T.exists_apex hij2 hadj_ij
    have hab_k := D.above_base hik hkj hadj_ik hadj_kj hadj_ij
    have hxi_k : D.x i < D.x k := D.strictMono_x hik
    have hxk_j : D.x k < D.x j := D.strictMono_x hkj
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · have ihm := ih (k.val - i.val) (by have : k.val < j.val := hkj; omega)
        i k rfl hik hadj_ik m him hmk
      have hxi_m : D.x i < D.x m := D.strictMono_x him
      -- `m` is above segment `(i, k)` and `k` is above segment `(i, j)`.
      nlinarith
    · exact hab_k
    · have ihm := ih (j.val - k.val) (by have : i.val < k.val := hik; omega)
        k j rfl hkj hadj_kj m hkm hmj
      have hxm_j : D.x m < D.x j := D.strictMono_x hmj
      -- `m` is above segment `(k, j)` and `k` is above segment `(i, j)`.
      nlinarith

/-- Open interior of an `InnerTriangle t` in `ℝ × ℝ`, defined as strict convex combinations of its
three vertices. -/
def openTri {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) : Set (ℝ × ℝ) :=
  {p | ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ 0 < t₂ ∧ 0 < t₃ ∧ t₁ + t₂ + t₃ = 1 ∧
    p.1 = t₁ * D.x t.a + t₂ * D.x t.b + t₃ * D.x t.c ∧
    p.2 = t₁ * D.y t.a + t₂ * D.y t.b + t₃ * D.y t.c}

/-- Any permutation of `(t.a, t.b, t.c)` describes the same open triangle interior. -/
theorem mem_openTri_of_triple {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) {u v w : Fin n}
    (hset : ({u, v, w} : Set (Fin n)) = {t.a, t.b, t.c})
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    {s₁ s₂ s₃ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : 0 < s₃) (hsum : s₁ + s₂ + s₃ = 1) :
    (s₁ * D.x u + s₂ * D.x v + s₃ * D.x w,
      s₁ * D.y u + s₂ * D.y v + s₃ * D.y w) ∈ D.openTri t := by
  have hu : u = t.a ∨ u = t.b ∨ u = t.c := by
    have : u ∈ ({t.a, t.b, t.c} : Set (Fin n)) := by rw [← hset]; simp
    simpa using this
  have hv : v = t.a ∨ v = t.b ∨ v = t.c := by
    have : v ∈ ({t.a, t.b, t.c} : Set (Fin n)) := by rw [← hset]; simp
    simpa using this
  have hw : w = t.a ∨ w = t.b ∨ w = t.c := by
    have : w ∈ ({t.a, t.b, t.c} : Set (Fin n)) := by rw [← hset]; simp
    simpa using this
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl
  · exact (huv rfl).elim
  · exact (huv rfl).elim
  · exact (huv rfl).elim
  · exact (huw rfl).elim
  · exact (hvw rfl).elim
  · exact ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hsum, rfl, rfl⟩
  · exact (huw rfl).elim
  · exact ⟨s₁, s₃, s₂, hs₁, hs₃, hs₂, by linarith, by dsimp; ring, by dsimp; ring⟩
  · exact (hvw rfl).elim
  · exact (hvw rfl).elim
  · exact (huw rfl).elim
  · exact ⟨s₂, s₁, s₃, hs₂, hs₁, hs₃, by linarith, by dsimp; ring, by dsimp; ring⟩
  · exact (huv rfl).elim
  · exact (huv rfl).elim
  · exact (huv rfl).elim
  · exact ⟨s₃, s₁, s₂, hs₃, hs₁, hs₂, by linarith, by dsimp; ring, by dsimp; ring⟩
  · exact (huw rfl).elim
  · exact (hvw rfl).elim
  · exact (hvw rfl).elim
  · exact ⟨s₂, s₃, s₁, hs₂, hs₃, hs₁, by linarith, by dsimp; ring, by dsimp; ring⟩
  · exact (huw rfl).elim
  · exact ⟨s₃, s₂, s₁, hs₃, hs₂, hs₁, by linarith, by dsimp; ring, by dsimp; ring⟩
  · exact (hvw rfl).elim
  · exact (huw rfl).elim
  · exact (huv rfl).elim
  · exact (huv rfl).elim
  · exact (huv rfl).elim

/-- Every point in `openTri D t` lies strictly above the base segment `(t.a, t.c)` and strictly
below both upper edges `(t.a, t.b)` and `(t.b, t.c)`. -/
theorem openTri_bounds {n : ℕ} {G : SimpleGraph (Fin n)} (D : OuterplanarEnvelopeDrawing G)
    (t : InnerTriangle G) {p : ℝ × ℝ} (hp : p ∈ D.openTri t) :
    D.x t.a < p.1 ∧ p.1 < D.x t.c ∧
      ((D.y t.c : ℝ) - D.y t.a) * (p.1 - D.x t.a) < (p.2 - D.y t.a) * (D.x t.c - D.x t.a) ∧
      (p.2 - D.y t.a) * (D.x t.b - D.x t.a) < ((D.y t.b : ℝ) - D.y t.a) * (p.1 - D.x t.a) ∧
      (p.2 - D.y t.b) * (D.x t.c - D.x t.b) < ((D.y t.c : ℝ) - D.y t.b) * (p.1 - D.x t.b) := by
  rcases hp with ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, hsum, hpx, hpy⟩
  have h1 : D.x t.a < D.x t.b := D.strictMono_x t.hab
  have h2 : D.x t.b < D.x t.c := D.strictMono_x t.hbc
  have hab := D.above_base t.hab t.hbc t.adj_ab t.adj_bc t.adj_ac
  set Δ : ℝ := ((D.y t.b : ℝ) - D.y t.a) * (D.x t.c - D.x t.a) -
      ((D.y t.c : ℝ) - D.y t.a) * (D.x t.b - D.x t.a)
  have hΔ : 0 < Δ := sub_pos.mpr hab
  have ht₁_eq : t₁ = 1 - t₂ - t₃ := by linarith
  have h1' : D.x t.a < p.1 := by
    rw [hpx, ht₁_eq]
    have hp2 : 0 < t₂ * (D.x t.b - D.x t.a) := mul_pos ht₂ (sub_pos.mpr h1)
    have hp3 : 0 < t₃ * (D.x t.c - D.x t.a) := mul_pos ht₃ (sub_pos.mpr (lt_trans h1 h2))
    linarith
  have h2' : p.1 < D.x t.c := by
    have ht₃_eq : t₃ = 1 - t₁ - t₂ := by linarith
    rw [hpx, ht₃_eq]
    have hp1 : 0 < t₁ * (D.x t.c - D.x t.a) := mul_pos ht₁ (sub_pos.mpr (lt_trans h1 h2))
    have hp2 : 0 < t₂ * (D.x t.c - D.x t.b) := mul_pos ht₂ (sub_pos.mpr h2)
    linarith
  have h3' : ((D.y t.c : ℝ) - D.y t.a) * (p.1 - D.x t.a) <
      (p.2 - D.y t.a) * (D.x t.c - D.x t.a) := by
    have hid : (p.2 - D.y t.a) * (D.x t.c - D.x t.a) -
        ((D.y t.c : ℝ) - D.y t.a) * (p.1 - D.x t.a) = t₂ * Δ := by
      rw [hpx, hpy, ht₁_eq]; dsimp only [Δ]; ring
    linarith [mul_pos ht₂ hΔ]
  have h4' : (p.2 - D.y t.a) * (D.x t.b - D.x t.a) <
      ((D.y t.b : ℝ) - D.y t.a) * (p.1 - D.x t.a) := by
    have hid : ((D.y t.b : ℝ) - D.y t.a) * (p.1 - D.x t.a) -
        (p.2 - D.y t.a) * (D.x t.b - D.x t.a) = t₃ * Δ := by
      rw [hpx, hpy, ht₁_eq]; dsimp only [Δ]; ring
    linarith [mul_pos ht₃ hΔ]
  have h5' : (p.2 - D.y t.b) * (D.x t.c - D.x t.b) <
      ((D.y t.c : ℝ) - D.y t.b) * (p.1 - D.x t.b) := by
    have hid : ((D.y t.c : ℝ) - D.y t.b) * (p.1 - D.x t.b) -
        (p.2 - D.y t.b) * (D.x t.c - D.x t.b) = t₁ * Δ := by
      have ht₂_eq : t₂ = 1 - t₁ - t₃ := by linarith
      rw [hpx, hpy, ht₂_eq]; dsimp only [Δ]; ring
    linarith [mul_pos ht₁ hΔ]
  exact ⟨h1', h2', h3', h4', h5'⟩

/-- Every point of `openTri D t` for a triangle `t` inside `[i, j]` (`i ≤ t.a`, `t.c ≤ j`) lies
strictly inside the vertical strip `(x i, x j)` and strictly above the segment `(i, j)`. -/
theorem openTri_above_enclosing {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) {i j : Fin n} (hij : i < j) (hadj_ij : G.Adj i j)
    {t : InnerTriangle G} (hia : i ≤ t.a) (hcj : t.c ≤ j) {p : ℝ × ℝ} (hp : p ∈ D.openTri t) :
    D.x i < p.1 ∧ p.1 < D.x j ∧
      ((D.y j : ℝ) - D.y i) * (p.1 - D.x i) < (p.2 - D.y i) * (D.x j - D.x i) := by
  rcases hp with ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, hsum, hpx, hpy⟩
  have hge : ∀ u : Fin n, i ≤ u → u ≤ j →
      ((D.y j : ℝ) - D.y i) * (D.x u - D.x i) ≤ ((D.y u : ℝ) - D.y i) * (D.x j - D.x i) := by
    intro u hiu huj
    rcases eq_or_lt_of_le hiu with rfl | hiu'
    · simp
    · rcases eq_or_lt_of_le huj with rfl | huj'
      · simp
      · exact le_of_lt (strictly_above_chord T D (j.val - i.val) i j rfl hij hadj_ij u hiu' huj')
  have hb_strict : ((D.y j : ℝ) - D.y i) * (D.x t.b - D.x i) <
      ((D.y t.b : ℝ) - D.y i) * (D.x j - D.x i) :=
    strictly_above_chord T D (j.val - i.val) i j rfl hij hadj_ij t.b
      (lt_of_le_of_lt hia t.hab) (lt_of_lt_of_le t.hbc hcj)
  have ha_ge := hge t.a hia (le_of_lt (lt_trans t.hab (lt_of_lt_of_le t.hbc hcj)))
  have hc_ge := hge t.c (le_of_lt (lt_of_le_of_lt hia (lt_trans t.hab t.hbc))) hcj
  have hxa : D.x i ≤ D.x t.a := D.strictMono_x.monotone hia
  have hxb : D.x i < D.x t.b := D.strictMono_x (lt_of_le_of_lt hia t.hab)
  have hxb2 : D.x t.b < D.x j := D.strictMono_x (lt_of_lt_of_le t.hbc hcj)
  have hxc : D.x t.c ≤ D.x j := D.strictMono_x.monotone hcj
  have hxc_gt : D.x i < D.x t.c := D.strictMono_x (lt_of_le_of_lt hia (lt_trans t.hab t.hbc))
  have hxa_lt : D.x t.a < D.x j := D.strictMono_x (lt_trans t.hab (lt_of_lt_of_le t.hbc hcj))
  have hpx_lo : D.x i < p.1 := by
    have h1 := mul_nonneg (le_of_lt ht₁) (sub_nonneg.mpr hxa)
    have h2 := mul_pos ht₂ (sub_pos.mpr hxb)
    have h3 := mul_pos ht₃ (sub_pos.mpr hxc_gt)
    have hid : p.1 - D.x i = t₁ * (D.x t.a - D.x i) + t₂ * (D.x t.b - D.x i) +
        t₃ * (D.x t.c - D.x i) := by rw [hpx]; linear_combination D.x i * hsum
    linarith
  have hpx_hi : p.1 < D.x j := by
    have h1 := mul_pos ht₁ (sub_pos.mpr hxa_lt)
    have h2 := mul_pos ht₂ (sub_pos.mpr hxb2)
    have h3 := mul_nonneg (le_of_lt ht₃) (sub_nonneg.mpr hxc)
    have hid : D.x j - p.1 = t₁ * (D.x j - D.x t.a) + t₂ * (D.x j - D.x t.b) +
        t₃ * (D.x j - D.x t.c) := by rw [hpx]; linear_combination -D.x j * hsum
    linarith
  refine ⟨hpx_lo, hpx_hi, ?_⟩
  have h1 : t₁ * (((D.y j : ℝ) - D.y i) * (D.x t.a - D.x i)) ≤
      t₁ * (((D.y t.a : ℝ) - D.y i) * (D.x j - D.x i)) :=
    mul_le_mul_of_nonneg_left ha_ge (le_of_lt ht₁)
  have h2 : t₂ * (((D.y j : ℝ) - D.y i) * (D.x t.b - D.x i)) <
      t₂ * (((D.y t.b : ℝ) - D.y i) * (D.x j - D.x i)) :=
    mul_lt_mul_of_pos_left hb_strict ht₂
  have h3 : t₃ * (((D.y j : ℝ) - D.y i) * (D.x t.c - D.x i)) ≤
      t₃ * (((D.y t.c : ℝ) - D.y i) * (D.x j - D.x i)) :=
    mul_le_mul_of_nonneg_left hc_ge (le_of_lt ht₃)
  have hid1 : p.1 - D.x i = t₁ * (D.x t.a - D.x i) + t₂ * (D.x t.b - D.x i) +
      t₃ * (D.x t.c - D.x i) := by rw [hpx]; linear_combination D.x i * hsum
  have hid2 : p.2 - D.y i = t₁ * ((D.y t.a : ℝ) - D.y i) + t₂ * ((D.y t.b : ℝ) - D.y i) +
      t₃ * ((D.y t.c : ℝ) - D.y i) := by rw [hpy]; linear_combination (D.y i : ℝ) * hsum
  rw [hid1, hid2]; linarith

/-- Distinct interior triangles of an `OuterplanarEnvelopeDrawing` have disjoint open interiors. -/
theorem disjoint_openTri {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) {t₁ t₂ : InnerTriangle G} (hne : t₁ ≠ t₂) :
    Disjoint (D.openTri t₁) (D.openTri t₂) := by
  have hrec : ∀ (d : ℕ) (i j : Fin n), j.val - i.val = d → i < j → G.Adj i j →
      ∀ (s₁ s₂ : InnerTriangle G), i ≤ s₁.a → s₁.c ≤ j → i ≤ s₂.a → s₂.c ≤ j → s₁ ≠ s₂ →
        Disjoint (D.openTri s₁) (D.openTri s₂) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hd hij hadj_ij s₁ s₂ h1a h1c h2a h2c hsne
      have hij2 : i.val + 2 ≤ j.val := by
        have : i.val ≤ s₁.a.val := h1a
        have : s₁.a.val < s₁.b.val := s₁.hab
        have : s₁.b.val < s₁.c.val := s₁.hbc
        have : s₁.c.val ≤ j.val := h1c
        omega
      obtain ⟨k, hik, hkj, hadj_ik, hadj_kj⟩ := T.exists_apex hij2 hadj_ij
      have hpos : ∀ s : InnerTriangle G, i ≤ s.a → s.c ≤ j →
          (s.a = i ∧ s.b = k ∧ s.c = j) ∨ s.c ≤ k ∨ k ≤ s.a := by
        intro s hsa hsc
        rcases T.adj_split_at_apex hik hadj_ik hadj_kj hsa hsc
            s.adj_ac with ⟨rfl, rfl⟩ | hle | hge
        · left
          exact ⟨rfl, T.apex_unique s.hab s.hbc hik hkj s.adj_ab s.adj_bc hadj_ik hadj_kj, rfl⟩
        · exact Or.inr (Or.inl hle)
        · exact Or.inr (Or.inr hge)
      rcases hpos s₁ h1a h1c with ⟨h1a', h1b', h1c'⟩ | h1L | h1R <;>
        rcases hpos s₂ h2a h2c with ⟨h2a', h2b', h2c'⟩ | h2L | h2R
      · exact (hsne (InnerTriangle.ext (h1a'.trans h2a'.symm) (h1b'.trans h2b'.symm)
          (h1c'.trans h2c'.symm))).elim
      · rw [Set.disjoint_left]; intro p hp1 hp2
        have hb1 := D.openTri_bounds s₁ hp1
        have hb2 := openTri_above_enclosing T D hik hadj_ik h2a h2L hp2
        rw [h1a', h1b'] at hb1
        linarith
      · rw [Set.disjoint_left]; intro p hp1 hp2
        have hb1 := D.openTri_bounds s₁ hp1
        have hb2 := openTri_above_enclosing T D hkj hadj_kj h2R h2c hp2
        rw [h1b', h1c'] at hb1
        linarith
      · rw [Set.disjoint_left]; intro p hp1 hp2
        have hb1 := openTri_above_enclosing T D hik hadj_ik h1a h1L hp1
        have hb2 := D.openTri_bounds s₂ hp2
        rw [h2a', h2b'] at hb2
        linarith
      · exact ih (k.val - i.val) (by have : k.val < j.val := hkj; omega)
          i k rfl hik hadj_ik s₁ s₂ h1a h1L h2a h2L hsne
      · rw [Set.disjoint_left]; intro p hp1 hp2
        have hb1 := openTri_above_enclosing T D hik hadj_ik h1a h1L hp1
        have hb2 := openTri_above_enclosing T D hkj hadj_kj h2R h2c hp2
        linarith
      · rw [Set.disjoint_left]; intro p hp1 hp2
        have hb1 := openTri_above_enclosing T D hkj hadj_kj h1R h1c hp1
        have hb2 := D.openTri_bounds s₂ hp2
        rw [h2b', h2c'] at hb2
        linarith
      · rw [Set.disjoint_left]; intro p hp1 hp2
        have hb1 := openTri_above_enclosing T D hkj hadj_kj h1R h1c hp1
        have hb2 := openTri_above_enclosing T D hik hadj_ik h2a h2L hp2
        linarith
      · exact ih (j.val - k.val) (by have : i.val < k.val := hik; omega)
          k j rfl hkj hadj_kj s₁ s₂ h1R h1c h2R h2c hsne
  have h3 := T.three_le
  exact hrec (n - 1 - 0) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ rfl (Fin.mk_lt_mk.mpr (by omega))
    T.adj_base t₁ t₂ (Nat.zero_le _) (Nat.le_sub_one_of_lt t₁.c.isLt)
    (Nat.zero_le _) (Nat.le_sub_one_of_lt t₂.c.isLt) hne

/-- Every `OuterplanarEnvelopeDrawing` defines a genuine crossing-free straight-line planar drawing
`SimpleGraph.IsPlanarDrawing` in `ℂ`. -/
theorem isPlanarDrawing {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) :
    let ν : Fin n → ℂ := fun v ↦ (D.x v : ℂ) + (D.y v : ℂ) * Complex.I
    G.IsPlanarDrawing ν (fun _ _ _ ↦ _root_.Path.segment _ _) := by
  intro ν
  have hν_re : ∀ v : Fin n, (ν v).re = D.x v := fun v ↦ by simp [ν]
  have hν_im : ∀ v : Fin n, (ν v).im = (D.y v : ℝ) := fun v ↦ by simp [ν]
  have hν_inj : Function.Injective ν := fun u v h ↦
    D.strictMono_x.injective (by simpa [hν_re] using congrArg Complex.re h)
  have hseg_eval : ∀ (u v : Fin n) (t : unitInterval),
      ((_root_.Path.segment (ν u) (ν v) t).re = (1 - (t : ℝ)) * D.x u + (t : ℝ) * D.x v) ∧
      ((_root_.Path.segment (ν u) (ν v) t).im = (1 - (t : ℝ)) * D.y u + (t : ℝ) * D.y v) := by
    intro u v t
    have hval : _root_.Path.segment (ν u) (ν v) t =
        (1 - (t : ℝ)) • ν u + (t : ℝ) • ν v := by
      have h1 := _root_.Path.eqOn_extend_segment (ν u) (ν v) t.2
      simp only [_root_.Path.extend_apply, t.2, AffineMap.lineMap_apply_module] at h1
      exact h1
    rw [hval]
    simp [hν_re, hν_im]
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨hν_inj, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact _root_.Path.segment_injective_of_ne (hν_inj.ne huv.ne)
  · intro u v huv
    rw [_root_.Path.range_segment, _root_.Path.range_segment, segment_symm]
  · have havoid_lt : ∀ {u v : Fin n}, u < v → G.Adj u v → ∀ w : Fin n,
        ∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 →
          _root_.Path.segment (ν u) (ν v) t = ν w → False := by
      intro u v hlt huv w t ht0' ht1' hteq
      have hre := congrArg Complex.re hteq
      have him := congrArg Complex.im hteq
      rw [(hseg_eval u v t).1, hν_re] at hre
      rw [(hseg_eval u v t).2, hν_im] at him
      have hxu_v : D.x u < D.x v := D.strictMono_x hlt
      have hxw_gt : D.x u < D.x w := by nlinarith
      have hxw_lt : D.x w < D.x v := by nlinarith
      have huw : u < w := D.strictMono_x.lt_iff_lt.mp hxw_gt
      have hwv : w < v := D.strictMono_x.lt_iff_lt.mp hxw_lt
      have hab := strictly_above_chord T D (v.val - u.val) u v rfl hlt huv w huw hwv
      have heq_cross : ((D.y v : ℝ) - D.y u) * (D.x w - D.x u) =
          ((D.y w : ℝ) - D.y u) * (D.x v - D.x u) := by
        linear_combination ((D.y v : ℝ) - D.y u) * (-hre) + (D.x v - D.x u) * him
      linarith
    intro u v huv w hw
    rcases hw with ⟨t, ⟨ht0, ht1⟩, hteq⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    rcases lt_or_gt_of_ne huv.ne with hlt | hgt
    · exact havoid_lt hlt huv w t ht0' ht1' hteq
    · let t' : unitInterval := ⟨1 - (t : ℝ), ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
      have ht'eq : _root_.Path.segment (ν v) (ν u) t' = ν w := by
        rw [← hteq]
        apply Complex.ext
        · rw [(hseg_eval v u t').1, (hseg_eval u v t).1]; dsimp [t']; ring
        · rw [(hseg_eval v u t').2, (hseg_eval u v t).2]; dsimp [t']; ring
      exact havoid_lt hgt huv.symm w t' (by dsimp [t']; linarith)
        (by dsimp [t']; linarith) ht'eq
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ⟨ht₁0, ht₁1⟩, rfl⟩ ⟨t₂, ⟨ht₂0, ht₂1⟩, heq⟩
    have ht₁0' : (0 : ℝ) < (t₁ : ℝ) := ht₁0
    have ht₁1' : (t₁ : ℝ) < 1 := ht₁1
    have ht₂0' : (0 : ℝ) < (t₂ : ℝ) := ht₂0
    have ht₂1' : (t₂ : ℝ) < 1 := ht₂1
    -- Normalize both edges to `u₁ < v₁` and `u₂ < v₂`.
    have hnorm : ∀ {a b : Fin n} (hab : G.Adj a b) (t : unitInterval),
        (0 : ℝ) < t → (t : ℝ) < 1 →
        ∃ (p q : Fin n) (s : unitInterval),
          p < q ∧ s(p, q) = s(a, b) ∧ G.Adj p q ∧ (0 : ℝ) < s ∧ (s : ℝ) < 1 ∧
          _root_.Path.segment (ν p) (ν q) s = _root_.Path.segment (ν a) (ν b) t := by
      intro a b hab t ht0 ht1
      rcases lt_or_gt_of_ne hab.ne with hlt | hgt
      · exact ⟨a, b, t, hlt, rfl, hab, ht0, ht1, rfl⟩
      · refine ⟨b, a, ⟨1 - (t : ℝ), ⟨by linarith, by linarith⟩⟩, hgt, Sym2.eq_swap, hab.symm,
          by dsimp; linarith, by dsimp; linarith, ?_⟩
        apply Complex.ext
        · rw [(hseg_eval b a _).1, (hseg_eval a b t).1]; dsimp; ring
        · rw [(hseg_eval b a _).2, (hseg_eval a b t).2]; dsimp; ring
    obtain ⟨a₁, b₁, s₁, hlt₁, hsym₁, hadj₁, hs₁0, hs₁1, hseg₁⟩ := hnorm h₁ t₁ ht₁0' ht₁1'
    obtain ⟨a₂, b₂, s₂, hlt₂, hsym₂, hadj₂, hs₂0, hs₂1, hseg₂⟩ := hnorm h₂ t₂ ht₂0' ht₂1'
    have hpair_ne : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ by
      cases h; exact hne (hsym₁.symm.trans hsym₂)
    have hre := congrArg Complex.re (hseg₁.trans (heq.symm.trans hseg₂.symm))
    have him := congrArg Complex.im (hseg₁.trans (heq.symm.trans hseg₂.symm))
    rw [(hseg_eval a₁ b₁ s₁).1, (hseg_eval a₂ b₂ s₂).1] at hre
    rw [(hseg_eval a₁ b₁ s₁).2, (hseg_eval a₂ b₂ s₂).2] at him
    have hnested : ∀ {p q c d : Fin n} {sp sc : unitInterval},
        p < q → c < d → G.Adj p q → (p, q) ≠ (c, d) → p ≤ c → d ≤ q →
        (0 : ℝ) < sp → (sp : ℝ) < 1 → (0 : ℝ) < sc → (sc : ℝ) < 1 →
        (1 - (sp : ℝ)) * D.x p + (sp : ℝ) * D.x q =
          (1 - (sc : ℝ)) * D.x c + (sc : ℝ) * D.x d →
        (1 - (sp : ℝ)) * D.y p + (sp : ℝ) * D.y q =
          (1 - (sc : ℝ)) * D.y c + (sc : ℝ) * D.y d → False := by
      intro p q c d sp sc hpq hcd hadj_pq hpne hpc hdq hsp0 hsp1 hsc0 hsc1 hx_eq hy_eq
      have hge_pt : ∀ u : Fin n, p ≤ u → u ≤ q →
          ((D.y q : ℝ) - D.y p) * (D.x u - D.x p) ≤ ((D.y u : ℝ) - D.y p) * (D.x q - D.x p) := by
        intro u hpu huq
        rcases eq_or_lt_of_le hpu with rfl | hpu'
        · simp
        · rcases eq_or_lt_of_le huq with rfl | huq'
          · simp
          · exact le_of_lt (strictly_above_chord T D (q.val - p.val) p q rfl hpq
              hadj_pq u hpu' huq')
      have hstrict_one :
          ((D.y q : ℝ) - D.y p) * (D.x c - D.x p) < ((D.y c : ℝ) - D.y p) * (D.x q - D.x p) ∨
          ((D.y q : ℝ) - D.y p) * (D.x d - D.x p) < ((D.y d : ℝ) - D.y p) * (D.x q - D.x p) := by
        rcases eq_or_lt_of_le hpc with rfl | hpc'
        · right
          have hdq' : d < q := lt_of_le_of_ne hdq fun h ↦ hpne (by rw [h])
          exact strictly_above_chord T D (q.val - p.val) p q rfl hpq hadj_pq d hcd hdq'
        · left
          exact strictly_above_chord T D (q.val - p.val) p q rfl hpq hadj_pq c hpc'
            (lt_of_lt_of_le hcd hdq)
      have hc_ge := hge_pt c hpc (le_of_lt (lt_of_lt_of_le hcd hdq))
      have hd_ge := hge_pt d (le_of_lt (lt_of_le_of_lt hpc hcd)) hdq
      have hcross_eq :
          (1 - (sc : ℝ)) * (((D.y q : ℝ) - D.y p) * (D.x c - D.x p)) +
            (sc : ℝ) * (((D.y q : ℝ) - D.y p) * (D.x d - D.x p)) =
          (1 - (sc : ℝ)) * (((D.y c : ℝ) - D.y p) * (D.x q - D.x p)) +
            (sc : ℝ) * (((D.y d : ℝ) - D.y p) * (D.x q - D.x p)) := by
        linear_combination ((D.y q : ℝ) - D.y p) * (-hx_eq) + (D.x q - D.x p) * hy_eq
      rcases hstrict_one with hc_st | hd_st
      · have h1 : (1 - (sc : ℝ)) * (((D.y q : ℝ) - D.y p) * (D.x c - D.x p)) <
            (1 - (sc : ℝ)) * (((D.y c : ℝ) - D.y p) * (D.x q - D.x p)) :=
          mul_lt_mul_of_pos_left hc_st (by linarith)
        have h2 : (sc : ℝ) * (((D.y q : ℝ) - D.y p) * (D.x d - D.x p)) ≤
            (sc : ℝ) * (((D.y d : ℝ) - D.y p) * (D.x q - D.x p)) :=
          mul_le_mul_of_nonneg_left hd_ge (le_of_lt hsc0)
        linarith
      · have h1 : (1 - (sc : ℝ)) * (((D.y q : ℝ) - D.y p) * (D.x c - D.x p)) ≤
            (1 - (sc : ℝ)) * (((D.y c : ℝ) - D.y p) * (D.x q - D.x p)) :=
          mul_le_mul_of_nonneg_left hc_ge (by linarith)
        have h2 : (sc : ℝ) * (((D.y q : ℝ) - D.y p) * (D.x d - D.x p)) <
            (sc : ℝ) * (((D.y d : ℝ) - D.y p) * (D.x q - D.x p)) :=
          mul_lt_mul_of_pos_left hd_st hsc0
        linarith
    -- Compare intervals `[a₁, b₁]` and `[a₂, b₂]` using `T.hasNoncrossing`.
    rcases le_or_gt b₁ a₂ with hdisj | h1
    · have : D.x b₁ ≤ D.x a₂ := D.strictMono_x.monotone hdisj
      have : D.x a₁ < D.x b₁ := D.strictMono_x hlt₁
      have : D.x a₂ < D.x b₂ := D.strictMono_x hlt₂
      nlinarith
    · rcases le_or_gt b₂ a₁ with hdisj | h2
      · have : D.x b₂ ≤ D.x a₁ := D.strictMono_x.monotone hdisj
        have : D.x a₁ < D.x b₁ := D.strictMono_x hlt₁
        have : D.x a₂ < D.x b₂ := D.strictMono_x hlt₂
        nlinarith
      · rcases le_or_gt a₁ a₂ with ha | ha
        · rcases le_or_gt b₂ b₁ with hb | hb
          · exact hnested hlt₁ hlt₂ hadj₁ hpair_ne ha hb hs₁0 hs₁1 hs₂0 hs₂1 hre him
          · rcases eq_or_lt_of_le ha with rfl | ha'
            · exact hnested hlt₂ hlt₁ hadj₂ hpair_ne.symm le_rfl (le_of_lt hb)
                hs₂0 hs₂1 hs₁0 hs₁1 hre.symm him.symm
            · exact T.hasNoncrossing.not_adj_of_lt ha' h1 hb hadj₁ hadj₂
        · rcases le_or_gt b₁ b₂ with hb | hb
          · exact hnested hlt₂ hlt₁ hadj₂ hpair_ne.symm (le_of_lt ha) hb
              hs₂0 hs₂1 hs₁0 hs₁1 hre.symm him.symm
          · exact T.hasNoncrossing.not_adj_of_lt ha h2 hb hadj₂ hadj₁

end OuterplanarEnvelopeDrawing

/-! ### 3. Recursive Construction of an `OuterplanarEnvelopeDrawing` -/

section ConstructDrawing

private theorem exists_interval_drawing {n : ℕ} {G : SimpleGraph (Fin n)}
    (T : TriangulatedPolygon n G) :
    ∀ (d : ℕ) (i j : Fin n), j.val - i.val = d → i < j → G.Adj i j →
      ∀ (xi xj : ℝ) (yi yj : ℤ), xi < xj → (|yi - yj| = 1 ∨ |yi - yj| = 2) →
      ∃ (x : Fin n → ℝ) (y : Fin n → ℤ),
        x i = xi ∧ x j = xj ∧ y i = yi ∧ y j = yj ∧
        (∀ a b : Fin n, i ≤ a → a < b → b ≤ j → x a < x b) ∧
        (∀ a b : Fin n, i ≤ a → a < b → b ≤ j → G.Adj a b →
          |y a - y b| = 1 ∨ |y a - y b| = 2) ∧
        (∀ a c b : Fin n, i ≤ a → a < c → c < b → b ≤ j →
          G.Adj a c → G.Adj c b → G.Adj a b →
          ((y b : ℝ) - y a) * (x c - x a) < ((y c : ℝ) - y a) * (x b - x a)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hd hij hadj_ij xi xj yi yj hxij hspan
    by_cases h1 : j.val = i.val + 1
    · let x : Fin n → ℝ := fun u ↦ if u = i then xi else if u = j then xj else 0
      let y : Fin n → ℤ := fun u ↦ if u = i then yi else if u = j then yj else 0
      have hne : j ≠ i := ne_of_gt hij
      refine ⟨x, y, by simp [x], by simp [x, hne], by simp [y], by simp [y, hne], ?_, ?_, ?_⟩
      · intro a b hia hab hbj
        have ha : a = i := Fin.ext (by have : i.val ≤ a.val := hia; have : a.val < b.val := hab
                                       have : b.val ≤ j.val := hbj; omega)
        have hb : b = j := Fin.ext (by have : i.val ≤ a.val := hia; have : a.val < b.val := hab
                                       have : b.val ≤ j.val := hbj; omega)
        subst ha; subst hb; simpa [x, hne] using hxij
      · intro a b hia hab hbj _
        have ha : a = i := Fin.ext (by have : i.val ≤ a.val := hia; have : a.val < b.val := hab
                                       have : b.val ≤ j.val := hbj; omega)
        have hb : b = j := Fin.ext (by have : i.val ≤ a.val := hia; have : a.val < b.val := hab
                                       have : b.val ≤ j.val := hbj; omega)
        subst ha; subst hb; simpa [y, hne] using hspan
      · intro a c b hia hac hcb hbj
        have : i.val ≤ a.val := hia; have : a.val < c.val := hac
        have : c.val < b.val := hcb; have : b.val ≤ j.val := hbj; omega
    · have hij2 : i.val + 2 ≤ j.val := by have : i.val < j.val := hij; omega
      obtain ⟨k, hik, hkj, hadj_ik, hadj_kj⟩ := T.exists_apex hij2 hadj_ij
      -- Choose `(xk, yk)` using the span-1 / repaired span-2 rule.
      have hchoice : ∃ (xk : ℝ) (yk : ℤ),
          xi < xk ∧ xk < xj ∧
          (|yi - yk| = 1 ∨ |yi - yk| = 2) ∧ (|yk - yj| = 1 ∨ |yk - yj| = 2) ∧
          ((yj : ℝ) - yi) * (xk - xi) < ((yk : ℝ) - yi) * (xj - xi) := by
        rcases hspan with hs1 | hs2
        · rw [abs_sub_eq_one_iff] at hs1
          refine ⟨(xi + xj) / 2, max yi yj + 1, by linarith, by linarith, ?_, ?_, ?_⟩
          · rw [abs_sub_eq_one_iff, abs_sub_eq_two_iff]; omega
          · rw [abs_sub_eq_one_iff, abs_sub_eq_two_iff]; omega
          · by_cases hle : yi ≤ yj
            · have hmax : max yi yj = yj := max_eq_right hle
              have hyj_eq : yj = yi + 1 := by omega
              rw [hmax, hyj_eq]; push_cast; nlinarith
            · have hmax : max yi yj = yi := max_eq_left (le_of_not_ge hle)
              have hyi_eq : yi = yj + 1 := by omega
              rw [hmax, hyi_eq]; push_cast; nlinarith
        · rw [abs_sub_eq_two_iff] at hs2
          by_cases hle : yi ≤ yj
          · have hyj_eq : yj = yi + 2 := by omega
            refine ⟨(3 * xi + xj) / 4, yi + 1, by linarith, by linarith,
              Or.inl (by rw [abs_sub_eq_one_iff]; omega),
              Or.inl (by rw [abs_sub_eq_one_iff]; omega), ?_⟩
            rw [hyj_eq]; push_cast; nlinarith
          · have hyi_eq : yi = yj + 2 := by omega
            refine ⟨(xi + 3 * xj) / 4, yj + 1, by linarith, by linarith,
              Or.inl (by rw [abs_sub_eq_one_iff]; omega),
              Or.inl (by rw [abs_sub_eq_one_iff]; omega), ?_⟩
            rw [hyi_eq]; push_cast; nlinarith
      obtain ⟨xk, yk, hxik, hxkj, hs_ik, hs_kj, hab_k⟩ := hchoice
      obtain ⟨xL, yL, hxLi, hxLk, hyLi, hyLk, hmonoL, hspanL, habL⟩ :=
        ih (k.val - i.val) (by have : k.val < j.val := hkj; omega)
          i k rfl hik hadj_ik xi xk yi yk hxik hs_ik
      obtain ⟨xR, yR, hxRk, hxRj, hyRk, hyRj, hmonoR, hspanR, habR⟩ :=
        ih (j.val - k.val) (by have : i.val < k.val := hik; omega)
          k j rfl hkj hadj_kj xk xj yk yj hxkj hs_kj
      let x : Fin n → ℝ := fun u ↦ if u ≤ k then xL u else xR u
      let y : Fin n → ℤ := fun u ↦ if u ≤ k then yL u else yR u
      have hx_le : ∀ u : Fin n, u ≤ k → x u = xL u := fun u hu ↦ by simp [x, hu]
      have hx_ge : ∀ u : Fin n, k ≤ u → x u = xR u := fun u hu ↦ by
        rcases eq_or_lt_of_le hu with rfl | hlt
        · simp [x, hxLk, hxRk]
        · simp [x, not_le_of_gt hlt]
      have hy_le : ∀ u : Fin n, u ≤ k → y u = yL u := fun u hu ↦ by simp [y, hu]
      have hy_ge : ∀ u : Fin n, k ≤ u → y u = yR u := fun u hu ↦ by
        rcases eq_or_lt_of_le hu with rfl | hlt
        · simp [y, hyLk, hyRk]
        · simp [y, not_le_of_gt hlt]
      refine ⟨x, y, by rw [hx_le i (le_of_lt hik), hxLi], by rw [hx_ge j (le_of_lt hkj), hxRj],
        by rw [hy_le i (le_of_lt hik), hyLi], by rw [hy_ge j (le_of_lt hkj), hyRj], ?_, ?_, ?_⟩
      · intro a b hia hab hbj
        rcases le_or_gt b k with hbk | hkb
        · rw [hx_le a (le_of_lt (lt_of_lt_of_le hab hbk)), hx_le b hbk]
          exact hmonoL a b hia hab hbk
        · rcases le_or_gt k a with hka | hak
          · rw [hx_ge a hka, hx_ge b (le_of_lt (lt_of_le_of_lt hka hab))]
            exact hmonoR a b hka hab hbj
          · rw [hx_le a (le_of_lt hak), hx_ge b (le_of_lt hkb)]
            exact lt_trans (hxLk ▸ hmonoL a k hia hak le_rfl) (hxRk ▸ hmonoR k b le_rfl hkb hbj)
      · intro a b hia hab hbj hG
        rcases T.adj_split_at_apex hik hadj_ik hadj_kj hia hbj hG with
            ⟨hai, hbj'⟩ | hbk | hka
        · rw [hai, hbj', hy_le i (le_of_lt hik), hy_ge j (le_of_lt hkj), hyLi, hyRj]; exact hspan
        · rw [hy_le a (le_of_lt (lt_of_lt_of_le hab hbk)), hy_le b hbk]
          exact hspanL a b hia hab hbk hG
        · rw [hy_ge a hka, hy_ge b (le_of_lt (lt_of_le_of_lt hka hab))]
          exact hspanR a b hka hab hbj hG
      · intro a c b hia hac hcb hbj h_ac h_cb h_ab
        rcases T.adj_split_at_apex hik hadj_ik hadj_kj hia hbj h_ab with
            ⟨hai, hbj'⟩ | hbk | hka
        · subst hai; subst hbj'
          have hck : c = k := T.apex_unique hac hcb hik hkj h_ac h_cb hadj_ik hadj_kj
          subst hck
          rw [hx_le a (le_of_lt hik), hx_le c le_rfl, hx_ge b (le_of_lt hkj),
            hy_le a (le_of_lt hik), hy_le c le_rfl, hy_ge b (le_of_lt hkj),
            hxLi, hxLk, hxRj, hyLi, hyLk, hyRj]
          exact hab_k
        · rw [hx_le a (le_of_lt (lt_of_lt_of_le (lt_trans hac hcb) hbk)),
            hx_le c (le_of_lt (lt_of_lt_of_le hcb hbk)), hx_le b hbk,
            hy_le a (le_of_lt (lt_of_lt_of_le (lt_trans hac hcb) hbk)),
            hy_le c (le_of_lt (lt_of_lt_of_le hcb hbk)), hy_le b hbk]
          exact habL a c b hia hac hcb hbk h_ac h_cb h_ab
        · rw [hx_ge a hka, hx_ge c (le_of_lt (lt_of_le_of_lt hka hac)),
            hx_ge b (le_of_lt (lt_of_le_of_lt hka (lt_trans hac hcb))),
            hy_ge a hka, hy_ge c (le_of_lt (lt_of_le_of_lt hka hac)),
            hy_ge b (le_of_lt (lt_of_le_of_lt hka (lt_trans hac hcb)))]
          exact habR a c b hka hac hcb hbj h_ac h_cb h_ab

/-- **Existence of an `OuterplanarEnvelopeDrawing` (§4.1, `main.tex:351-358`)**: every
`TriangulatedPolygon n G` admits an `OuterplanarEnvelopeDrawing` with base edge `0` at `(0, 1)` and
`n - 1` at `(2, 0)` satisfying Invariants `(O.1)`–`(O.3)`. -/
theorem TriangulatedPolygon.exists_outerplanarEnvelopeDrawing {n : ℕ} {G : SimpleGraph (Fin n)}
    (T : TriangulatedPolygon n G) : Nonempty (OuterplanarEnvelopeDrawing G) := by
  have h3 := T.three_le
  obtain ⟨x, y, _, _, _, _, hmono, hspan, hab⟩ :=
    exists_interval_drawing T (n - 1 - 0) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ rfl
      (Fin.mk_lt_mk.mpr (by omega)) T.adj_base 0 2 1 0 (by norm_num) (Or.inl (by norm_num))
  refine ⟨⟨x, y, fun a b hlt ↦ hmono a b (Nat.zero_le _) hlt (Nat.le_sub_one_of_lt b.isLt),
    ?_, ?_⟩⟩
  · intro u v huv
    rcases lt_or_gt_of_ne huv.ne with hlt | hgt
    · exact hspan u v (Nat.zero_le _) hlt (Nat.le_sub_one_of_lt v.isLt) huv
    · simpa [abs_sub_comm] using
        hspan v u (Nat.zero_le _) hgt (Nat.le_sub_one_of_lt u.isLt) huv.symm
  · intro i k j hik hkj h1 h2 h3'
    exact hab i k j (Nat.zero_le _) hik hkj (Nat.le_sub_one_of_lt j.isLt) h1 h2 h3'

end ConstructDrawing

/-! ### 4. Lemma `lem:side-top` (`main.tex:363-374`) -/

section LemmaSideTop

private theorem down_span2_interval {n : ℕ} {G : SimpleGraph (Fin n)}
    (T : TriangulatedPolygon n G) (D : OuterplanarEnvelopeDrawing G) :
    ∀ (d : ℕ) (i j : Fin n), j.val - i.val = d → i < j → G.Adj i j →
      (∀ u : Fin n, i < u → u < j →
        ∀ w₁ w₂ : Fin n, i ≤ w₁ → w₁ ≤ j → i ≤ w₂ → w₂ ≤ j →
          G.Adj u w₁ → D.y w₁ = D.y u - 2 → G.Adj u w₂ → D.y w₂ = D.y u - 2 → w₁ = w₂) ∧
      (∀ w : Fin n, i < w → w < j → G.Adj i w → D.y w ≠ D.y i - 2) ∧
      (∀ w : Fin n, i < w → w < j → G.Adj j w → D.y w ≠ D.y j - 2) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hd hij hadj_ij
    by_cases h1 : j.val = i.val + 1
    · refine ⟨fun u hiu huj ↦ by omega, fun w hiw hwj ↦ by omega, fun w hiw hwj ↦ by omega⟩
    · have hij2 : i.val + 2 ≤ j.val := by have : i.val < j.val := hij; omega
      obtain ⟨k, hik, hkj, hadj_ik, hadj_kj⟩ := T.exists_apex hij2 hadj_ij
      obtain ⟨hL1, hL2, hL3⟩ :=
        ih (k.val - i.val) (by have : k.val < j.val := hkj; omega) i k rfl hik hadj_ik
      obtain ⟨hR1, hR2, hR3⟩ :=
        ih (j.val - k.val) (by have : i.val < k.val := hik; omega) k j rfl hkj hadj_kj
      have hcases := D.apex_y_cases hik hkj hadj_ik hadj_kj hadj_ij
      have hki_ne : D.y k ≠ D.y i - 2 := by
        rcases hcases with ⟨h1, hy⟩ | ⟨h2, hy⟩
        · rw [abs_sub_eq_one_iff] at h1; omega
        · rw [abs_sub_eq_two_iff] at h2; omega
      have hkj_ne : D.y k ≠ D.y j - 2 := by
        rcases hcases with ⟨h1, hy⟩ | ⟨h2, hy⟩
        · rw [abs_sub_eq_one_iff] at h1; omega
        · rw [abs_sub_eq_two_iff] at h2; omega
      have h2 : ∀ w : Fin n, i < w → w < j → G.Adj i w → D.y w ≠ D.y i - 2 := by
        intro w hiw hwj hadj
        rcases lt_trichotomy w k with hwk | rfl | hkw
        · exact hL2 w hiw hwk hadj
        · exact hki_ne
        · exact (T.hasNoncrossing.not_adj_of_lt hik hkw hwj hadj hadj_kj).elim
      have h3 : ∀ w : Fin n, i < w → w < j → G.Adj j w → D.y w ≠ D.y j - 2 := by
        intro w hiw hwj hadj
        rcases lt_trichotomy w k with hwk | rfl | hkw
        · exact (T.hasNoncrossing.not_adj_of_lt hiw hwk hkj hadj_ik hadj.symm).elim
        · exact hkj_ne
        · exact hR3 w hkw hwj hadj
      refine ⟨?_, h2, h3⟩
      intro u hiu huj w₁ w₂ hiw₁ hw₁j hiw₂ hw₂j hadj₁ hy₁ hadj₂ hy₂
      rcases lt_trichotomy u k with huk | huk_eq | hku
      · have hw₁k : w₁ ≤ k := (T.mem_Icc_of_adj_of_mem_Ioo hadj_ik hiu huk hadj₁).2
        have hw₂k : w₂ ≤ k := (T.mem_Icc_of_adj_of_mem_Ioo hadj_ik hiu huk hadj₂).2
        exact hL1 u hiu huk w₁ w₂ hiw₁ hw₁k hiw₂ hw₂k hadj₁ hy₁ hadj₂ hy₂
      · -- `u = k`: any downward span-2 neighbor must be in `{i, j}`.
        subst huk_eq
        have hmem_ij : ∀ w : Fin n, i ≤ w → w ≤ j → G.Adj u w → D.y w = D.y u - 2 →
            w = i ∨ w = j := by
          intro w hiw hwj hadj hyw
          rcases eq_or_lt_of_le hiw with rfl | hiw'
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le hwj with rfl | hwj'
            · exact Or.inr rfl
            · rcases lt_trichotomy w u with hwk | rfl | hkw
              · exact (hL3 w hiw' hwk hadj hyw).elim
              · exact (hadj.ne rfl).elim
              · exact (hR2 w hkw hwj' hadj hyw).elim
        rcases hmem_ij w₁ hiw₁ hw₁j hadj₁ hy₁ with rfl | rfl <;>
          rcases hmem_ij w₂ hiw₂ hw₂j hadj₂ hy₂ with rfl | rfl
        · rfl
        · rcases hcases with ⟨h1, hy⟩ | ⟨h2, hy⟩
          · rw [abs_sub_eq_one_iff] at h1; omega
          · rw [abs_sub_eq_two_iff] at h2; omega
        · rcases hcases with ⟨h1, hy⟩ | ⟨h2, hy⟩
          · rw [abs_sub_eq_one_iff] at h1; omega
          · rw [abs_sub_eq_two_iff] at h2; omega
        · rfl
      · have hkw₁ : k ≤ w₁ := (T.mem_Icc_of_adj_of_mem_Ioo hadj_kj hku huj hadj₁).1
        have hkw₂ : k ≤ w₂ := (T.mem_Icc_of_adj_of_mem_Ioo hadj_kj hku huj hadj₂).1
        exact hR1 u hku huj w₁ w₂ hkw₁ hw₁j hkw₂ hw₂j hadj₁ hy₁ hadj₂ hy₂

/-- Every vertex in an `OuterplanarEnvelopeDrawing` is incident to at most one downward span-`2`
edge (`D.y w = D.y u - 2`). -/
theorem OuterplanarEnvelopeDrawing.down_span2_unique {n : ℕ} {G : SimpleGraph (Fin n)}
    (T : TriangulatedPolygon n G) (D : OuterplanarEnvelopeDrawing G) (u : Fin n)
    {w₁ w₂ : Fin n} (h₁ : G.Adj u w₁) (hy₁ : D.y w₁ = D.y u - 2)
    (h₂ : G.Adj u w₂) (hy₂ : D.y w₂ = D.y u - 2) : w₁ = w₂ := by
  have h3 := T.three_le
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨n - 1, by omega⟩
  have hle0 : ∀ v : Fin n, i0 ≤ v := fun v ↦ Nat.zero_le v.val
  have hlen : ∀ v : Fin n, v ≤ j0 := fun v ↦ Nat.le_sub_one_of_lt v.isLt
  obtain ⟨hmid, hleft, hright⟩ :=
    down_span2_interval T D (n - 1 - 0) i0 j0 rfl (Fin.mk_lt_mk.mpr (by omega)) T.adj_base
  rcases eq_or_lt_of_le (hle0 u) with hu_eq | hu0
  · rw [← hu_eq] at h₁ hy₁ h₂ hy₂
    have hlast : ∀ w : Fin n, G.Adj i0 w → D.y w = D.y i0 - 2 → w = j0 := by
      intro w hw hyw
      rcases eq_or_lt_of_le (hlen w) with hw_eq | hwj
      · exact hw_eq
      · have h0w : i0 < w := lt_of_le_of_ne (hle0 w) hw.ne
        exact (hleft w h0w hwj hw hyw).elim
    exact (hlast w₁ h₁ hy₁).trans (hlast w₂ h₂ hy₂).symm
  · rcases eq_or_lt_of_le (hlen u) with hu_eq | hun
    · rw [hu_eq] at h₁ hy₁ h₂ hy₂
      have hfirst : ∀ w : Fin n, G.Adj j0 w → D.y w = D.y j0 - 2 → w = i0 := by
        intro w hw hyw
        rcases eq_or_lt_of_le (hle0 w) with hw_eq | h0w
        · exact hw_eq.symm
        · have hwj : w < j0 := lt_of_le_of_ne (hlen w) hw.ne.symm
          exact (hright w h0w hwj hw hyw).elim
      exact (hfirst w₁ h₁ hy₁).trans (hfirst w₂ h₂ hy₂).symm
    · exact hmid u hu0 hun w₁ w₂ (hle0 w₁) (hlen w₁) (hle0 w₂) (hlen w₂) h₁ hy₁ h₂ hy₂

/-- **Lemma `lem:side-top` Part (a) (`main.tex:363-366`)**: in any outerplanar drawing satisfying
Invariants `(O.1)`–`(O.3)`, every vertex `u` is the top vertex of at most two triangular faces. -/
theorem lemma_side_top_part_a {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) [Fintype (InnerTriangle G)] (u : Fin n) :
    (Finset.univ.filter fun t : InnerTriangle G ↦ D.topVertex t = u).card ≤ 2 := by
  classical
  let S := Finset.univ.filter fun t : InnerTriangle G ↦ D.topVertex t = u
  by_cases hne : S.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have htop₀ : D.topVertex t₀ = u := (Finset.mem_filter.mp ht₀).2
    let w := D.botVertex t₀
    have hadj₀ : G.Adj u w := htop₀ ▸ (D.top_mid_bot_adj t₀).2.2
    have hy₀ : D.y w = D.y u - 2 := by
      have ⟨_, h1, h2⟩ := D.top_mid_bot_spec t₀
      rw [htop₀] at h1
      dsimp only [w]; omega
    have hsub_all : ∀ t ∈ S, D.botVertex t = w := fun t ht ↦ by
      have htop : D.topVertex t = u := (Finset.mem_filter.mp ht).2
      have hadj : G.Adj u (D.botVertex t) := htop ▸ (D.top_mid_bot_adj t).2.2
      have hy : D.y (D.botVertex t) = D.y u - 2 := by
        have ⟨_, h1, h2⟩ := D.top_mid_bot_spec t; rw [htop] at h1; omega
      exact D.down_span2_unique T u hadj hy hadj₀ hy₀
    rcases lt_or_gt_of_ne hadj₀.ne with huw | hwu
    · refine (Finset.card_le_card (s := S) ?_).trans
        (T.card_innerTriangles_containing_edge_le_two huw)
      intro t ht
      have htop : D.topVertex t = u := (Finset.mem_filter.mp ht).2
      have hbot : D.botVertex t = w := hsub_all t ht
      have ⟨hset, _, _⟩ := D.top_mid_bot_spec t
      have hu_mem : u ∈ ({t.a, t.b, t.c} : Set (Fin n)) := by rw [← hset, ← htop]; simp
      have hw_mem : w ∈ ({t.a, t.b, t.c} : Set (Fin n)) := by rw [← hset, ← hbot]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hab := t.hab; have hbc := t.hbc
      rcases hu_mem with hu | hu | hu <;> rcases hw_mem with hw | hw | hw <;>
        rw [hu, hw] at huw ⊢ <;>
        first | exact absurd huw (lt_irrefl _) | exact absurd (lt_trans huw hab) (lt_irrefl _) |
          exact absurd (lt_trans huw hbc) (lt_irrefl _) |
          exact absurd (lt_trans huw (lt_trans hab hbc)) (lt_irrefl _) | tauto
    · refine (Finset.card_le_card (s := S) ?_).trans
        (T.card_innerTriangles_containing_edge_le_two hwu)
      intro t ht
      have htop : D.topVertex t = u := (Finset.mem_filter.mp ht).2
      have hbot : D.botVertex t = w := hsub_all t ht
      have ⟨hset, _, _⟩ := D.top_mid_bot_spec t
      have hu_mem : u ∈ ({t.a, t.b, t.c} : Set (Fin n)) := by rw [← hset, ← htop]; simp
      have hw_mem : w ∈ ({t.a, t.b, t.c} : Set (Fin n)) := by rw [← hset, ← hbot]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hab := t.hab; have hbc := t.hbc
      rcases hw_mem with hw | hw | hw <;> rcases hu_mem with hu | hu | hu <;>
        rw [hw, hu] at hwu ⊢ <;>
        first | exact absurd hwu (lt_irrefl _) | exact absurd (lt_trans hwu hab) (lt_irrefl _) |
          exact absurd (lt_trans hwu hbc) (lt_irrefl _) |
          exact absurd (lt_trans hwu (lt_trans hab hbc)) (lt_irrefl _) | tauto
  · change S.card ≤ 2; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Horizontal midpoint `(x(top) + x(bot)) / 2` where the horizontal line `y = y(mid)` crosses the
opposite span-`2` edge of an interior triangle `t`. -/
@[expose]
noncomputable def OuterplanarEnvelopeDrawing.span2MidX {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : OuterplanarEnvelopeDrawing G) (t : InnerTriangle G) : ℝ :=
  (D.x (D.topVertex t) + D.x (D.botVertex t)) / 2

/-- Value characterization of `span2MidX`. -/
theorem OuterplanarEnvelopeDrawing.span2MidX_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : OuterplanarEnvelopeDrawing G) (t : InnerTriangle G) :
    D.span2MidX t = (D.x (D.topVertex t) + D.x (D.botVertex t)) / 2 := rfl

/-- For every interior triangle `t`, `span2MidX D t ≠ D.x (D.midVertex t)`, and every point strictly
between `(D.x (D.midVertex t), D.y (D.midVertex t))` and `(span2MidX D t, D.y (D.midVertex t))`
lies in `D.openTri t`. -/
theorem OuterplanarEnvelopeDrawing.horizontal_slice_mem_openTri {n : ℕ} {G : SimpleGraph (Fin n)}
    (D : OuterplanarEnvelopeDrawing G) (t : InnerTriangle G) :
    D.span2MidX t ≠ D.x (D.midVertex t) ∧
      ∀ lam : ℝ, 0 < lam → lam < 1 →
        (D.x (D.midVertex t) + lam * (D.span2MidX t - D.x (D.midVertex t)),
          (D.y (D.midVertex t) : ℝ)) ∈ D.openTri t := by
  have ⟨hset, htm, hmb⟩ := D.top_mid_bot_spec t
  have hne_tm : D.topVertex t ≠ D.midVertex t := fun h ↦ by rw [h] at htm; omega
  have hne_mb : D.midVertex t ≠ D.botVertex t := fun h ↦ by rw [h] at hmb; omega
  have hne_tb : D.topVertex t ≠ D.botVertex t := fun h ↦ by rw [h] at htm; omega
  have hmem : ∀ lam : ℝ, 0 < lam → lam < 1 →
      (D.x (D.midVertex t) + lam * (D.span2MidX t - D.x (D.midVertex t)),
        (D.y (D.midVertex t) : ℝ)) ∈ D.openTri t := by
    intro lam hlam0 hlam1
    have hpt := D.mem_openTri_of_triple t hset hne_tm hne_mb hne_tb
      (s₁ := lam / 2) (s₂ := 1 - lam) (s₃ := lam / 2) (by linarith) (by linarith) (by linarith)
      (by linarith)
    convert hpt using 1
    apply Prod.ext
    · dsimp [OuterplanarEnvelopeDrawing.span2MidX]; ring
    · have h1 : (D.y (D.topVertex t) : ℝ) = (D.y (D.midVertex t) : ℝ) + 1 := by exact_mod_cast htm
      have h2 : (D.y (D.botVertex t) : ℝ) = (D.y (D.midVertex t) : ℝ) - 1 := by
        have : D.y (D.botVertex t) = D.y (D.midVertex t) - 1 := by omega
        exact_mod_cast this
      rw [h1, h2]; ring
  refine ⟨?_, hmem⟩
  intro heq
  have hp := hmem (1 / 2) (by norm_num) (by norm_num)
  rw [heq, sub_self, mul_zero, add_zero] at hp
  have hb := D.openTri_bounds t hp
  have hm_mem : D.midVertex t ∈ ({t.a, t.b, t.c} : Set (Fin n)) := by rw [← hset]; simp
  rcases hm_mem with hma | hmb' | hmc
  · rw [hma] at hb; linarith
  · rw [hmb'] at hb; linarith
  · rw [hmc] at hb; linarith

/-- **Lemma `lem:side-top` Part (b) (`main.tex:363-367, 373`)**: in any outerplanar drawing
satisfying Invariants `(O.1)`–`(O.3)`, every vertex `u` is the middle (side) vertex of at most two
triangular faces. -/
theorem lemma_side_top_part_b {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) [Fintype (InnerTriangle G)] (u : Fin n) :
    (Finset.univ.filter fun t : InnerTriangle G ↦ D.midVertex t = u).card ≤ 2 := by
  classical
  let S_left : Finset (InnerTriangle G) :=
    Finset.univ.filter fun t : InnerTriangle G ↦ D.midVertex t = u ∧ D.span2MidX t < D.x u
  let S_right : Finset (InnerTriangle G) :=
    Finset.univ.filter fun t : InnerTriangle G ↦ D.midVertex t = u ∧ D.x u < D.span2MidX t
  have hsub : (Finset.univ.filter fun t : InnerTriangle G ↦ D.midVertex t = u) ⊆
      S_left ∪ S_right := by
    intro t ht
    have hmid : D.midVertex t = u := (Finset.mem_filter.mp ht).2
    have hne : D.span2MidX t ≠ D.x u := hmid ▸ (D.horizontal_slice_mem_openTri t).1
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_left, S_right]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hmid, hlt⟩
    · exact Or.inr ⟨hmid, hgt⟩
  have hL : S_left.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    by_contra hne
    have h1 := (Finset.mem_filter.mp ht₁).2
    have h2 := (Finset.mem_filter.mp ht₂).2
    let δ : ℝ := min (D.x u - D.span2MidX t₁) (D.x u - D.span2MidX t₂) / 2
    have hδ0 : 0 < δ := by
      dsimp [δ]; apply div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
    have hδ1 : δ < D.x u - D.span2MidX t₁ := by
      have : min (D.x u - D.span2MidX t₁) (D.x u - D.span2MidX t₂) ≤ D.x u - D.span2MidX t₁ :=
        min_le_left _ _
      dsimp [δ]; linarith
    have hδ2 : δ < D.x u - D.span2MidX t₂ := by
      have : min (D.x u - D.span2MidX t₁) (D.x u - D.span2MidX t₂) ≤ D.x u - D.span2MidX t₂ :=
        min_le_right _ _
      dsimp [δ]; linarith
    have hp1 : (D.x u - δ, (D.y u : ℝ)) ∈ D.openTri t₁ := by
      have hmem := (D.horizontal_slice_mem_openTri t₁).2 (δ / (D.x u - D.span2MidX t₁))
        (div_pos hδ0 (by linarith)) ((div_lt_one (by linarith)).mpr hδ1)
      rw [h1.1] at hmem
      convert hmem using 1
      apply Prod.ext
      · field_simp [show D.x u - D.span2MidX t₁ ≠ 0 by linarith]; ring
      · rfl
    have hp2 : (D.x u - δ, (D.y u : ℝ)) ∈ D.openTri t₂ := by
      have hmem := (D.horizontal_slice_mem_openTri t₂).2 (δ / (D.x u - D.span2MidX t₂))
        (div_pos hδ0 (by linarith)) ((div_lt_one (by linarith)).mpr hδ2)
      rw [h2.1] at hmem
      convert hmem using 1
      apply Prod.ext
      · field_simp [show D.x u - D.span2MidX t₂ ≠ 0 by linarith]; ring
      · rfl
    exact Set.disjoint_left.mp (D.disjoint_openTri T hne) hp1 hp2
  have hR : S_right.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    by_contra hne
    have h1 := (Finset.mem_filter.mp ht₁).2
    have h2 := (Finset.mem_filter.mp ht₂).2
    let δ : ℝ := min (D.span2MidX t₁ - D.x u) (D.span2MidX t₂ - D.x u) / 2
    have hδ0 : 0 < δ := by
      dsimp [δ]; apply div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
    have hδ1 : δ < D.span2MidX t₁ - D.x u := by
      have : min (D.span2MidX t₁ - D.x u) (D.span2MidX t₂ - D.x u) ≤ D.span2MidX t₁ - D.x u :=
        min_le_left _ _
      dsimp [δ]; linarith
    have hδ2 : δ < D.span2MidX t₂ - D.x u := by
      have : min (D.span2MidX t₁ - D.x u) (D.span2MidX t₂ - D.x u) ≤ D.span2MidX t₂ - D.x u :=
        min_le_right _ _
      dsimp [δ]; linarith
    have hp1 : (D.x u + δ, (D.y u : ℝ)) ∈ D.openTri t₁ := by
      have hmem := (D.horizontal_slice_mem_openTri t₁).2 (δ / (D.span2MidX t₁ - D.x u))
        (div_pos hδ0 (by linarith)) ((div_lt_one (by linarith)).mpr hδ1)
      rw [h1.1] at hmem
      convert hmem using 1
      apply Prod.ext
      · field_simp [show D.span2MidX t₁ - D.x u ≠ 0 by linarith]
      · rfl
    have hp2 : (D.x u + δ, (D.y u : ℝ)) ∈ D.openTri t₂ := by
      have hmem := (D.horizontal_slice_mem_openTri t₂).2 (δ / (D.span2MidX t₂ - D.x u))
        (div_pos hδ0 (by linarith)) ((div_lt_one (by linarith)).mpr hδ2)
      rw [h2.1] at hmem
      convert hmem using 1
      apply Prod.ext
      · field_simp [show D.span2MidX t₂ - D.x u ≠ 0 by linarith]
      · rfl
    exact Set.disjoint_left.mp (D.disjoint_openTri T hne) hp1 hp2
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- **Lemma `lem:side-top` (`main.tex:363-369`)**: in any outerplanar drawing satisfying Invariants
`(O.1)`–`(O.3)` of a biconnected maximal outerplane graph `G`, every vertex `u` is (a) the top
vertex of at most two triangular faces and (b) the middle (side) vertex of at most two triangular
faces. -/
theorem lemma_side_top {n : ℕ} {G : SimpleGraph (Fin n)} (T : TriangulatedPolygon n G)
    (D : OuterplanarEnvelopeDrawing G) [Fintype (InnerTriangle G)] (u : Fin n) :
    (Finset.univ.filter fun t : InnerTriangle G ↦ D.topVertex t = u).card ≤ 2 ∧
      (Finset.univ.filter fun t : InnerTriangle G ↦ D.midVertex t = u).card ≤ 2 :=
  ⟨lemma_side_top_part_a T D u, lemma_side_top_part_b T D u⟩

end LemmaSideTop

end Papers.arxiv_2106_08003
