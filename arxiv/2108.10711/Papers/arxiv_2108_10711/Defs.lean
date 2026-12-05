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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Graphs and Rectangle Contact Representations

Core definitions for Martin Nöllenburg, Anaïs Villedieu, and Jules Wulms,
*Layered Area-Proportional Rectangle Contact Representations* (`arXiv:2108.10711`,
`main.tex`, Section 1, lines 114–138).

## Main definitions

* `Papers.arxiv_2108_10711.LayeredGraph`: an internally triangulated layered planar graph on `L`
  rows with positive rectangle widths `width : Vertex → ℝ`.
* `Papers.arxiv_2108_10711.Representation`: a placement `x : Vertex → ℝ` of unit-height
  axis-aligned rectangles `[x v, x v + width v] × [i, i + 1]`.
* `Papers.arxiv_2108_10711.Representation.IsValid`: non-overlapping embedding-preserving valid
  representation (horizontal non-overlap plus the `F_L` / `F_R` non-adjacency order constraints of
  `main.tex:253–257`, `349`, `372–376`).
* `Papers.arxiv_2108_10711.Representation.totalGapLength`: total width of horizontal gaps across
  all layers.
* `Papers.arxiv_2108_10711.Representation.realizedContacts`: number of graph edges realized as
  horizontal or vertical contacts of length at least `ε`.

## Main results

* `Papers.arxiv_2108_10711.TriangulatedStrip.exists_strip_iff_isInternallyTriangulated`:
  equivalence between the monotone interval encoding `(lo, hi)` and the planar non-crossing
  internally triangulated strip axioms.
* `Papers.arxiv_2108_10711.Representation.noFalseAdjacency_of_isValid`: every valid
  representation has zero false adjacencies.
* `Papers.arxiv_2108_10711.Representation.totalGapLength_eq_span_sub_widths`: algebraic
  expression of total gap length in terms of row endpoints and widths.
-/

public section

namespace Papers.arxiv_2108_10711

open Finset

/-! ### Internally triangulated strips -/

/-- A bipartite inter-layer relation `adj` between two horizontal paths `Fin m` and `Fin n` is
*internally triangulated* if it is non-crossing, every vertex on each path has at least one
neighbor on the other path, and every horizontal edge on either path forms a triangle with a
common neighbor on the opposite path. -/
structure IsInternallyTriangulatedStrip {m n : ℕ} (adj : Fin m → Fin n → Prop) : Prop where
  /-- Inter-layer edges do not cross. -/
  noncrossing : ∀ {a₁ a₂ : Fin m} {b₁ b₂ : Fin n},
    a₁.1 < a₂.1 → adj a₁ b₁ → adj a₂ b₂ → b₁.1 ≤ b₂.1
  /-- Every bottom vertex has at least one top neighbor. -/
  left_total : ∀ a : Fin m, ∃ b : Fin n, adj a b
  /-- Every top vertex has at least one bottom neighbor. -/
  right_total : ∀ b : Fin n, ∃ a : Fin m, adj a b
  /-- Every bottom horizontal edge lies in a triangle with a common top neighbor. -/
  bottom_tri : ∀ (a : ℕ) (ha : a + 1 < m),
    ∃ b : Fin n, adj ⟨a, by omega⟩ b ∧ adj ⟨a + 1, ha⟩ b
  /-- Every top horizontal edge lies in a triangle with a common bottom neighbor. -/
  top_tri : ∀ (b : ℕ) (hb : b + 1 < n),
    ∃ a : Fin m, adj a ⟨b, by omega⟩ ∧ adj a ⟨b + 1, hb⟩

/-- Monotone interval encoding of an internally triangulated strip between `m` bottom vertices and
`n` top vertices (`m, n > 0`): each bottom vertex `j` connects to the contiguous interval
`[lo j, hi j]` of top vertices, with `lo 0 = 0`, `hi (m - 1) = n - 1`, and `lo (j + 1) = hi j`. -/
@[ext]
structure TriangulatedStrip (m n : ℕ) (hm : 0 < m) (hn : 0 < n) where
  /-- Leftmost upper neighbor of each bottom vertex. -/
  lo : Fin m → Fin n
  /-- Rightmost upper neighbor of each bottom vertex. -/
  hi : Fin m → Fin n
  /-- Each upper neighborhood is nonempty. -/
  lo_le_hi : ∀ j : Fin m, (lo j).1 ≤ (hi j).1
  /-- The leftmost bottom vertex connects to the leftmost top vertex. -/
  lo_zero : (lo ⟨0, hm⟩).1 = 0
  /-- The rightmost bottom vertex connects to the rightmost top vertex. -/
  hi_last : (hi ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).1 = n - 1
  /-- Adjacent bottom vertices share exactly their boundary upper neighbor. -/
  lo_succ : ∀ (j : ℕ) (hj : j + 1 < m),
    (lo ⟨j + 1, hj⟩).1 = (hi ⟨j, by omega⟩).1

namespace TriangulatedStrip

variable {m n : ℕ} {hm : 0 < m} {hn : 0 < n}

/-- The inter-layer adjacency relation induced by a triangulated strip. -/
def adj (S : TriangulatedStrip m n hm hn) (j : Fin m) (k : Fin n) : Prop :=
  (S.lo j).1 ≤ k.1 ∧ k.1 ≤ (S.hi j).1

theorem adj_iff (S : TriangulatedStrip m n hm hn) (j : Fin m) (k : Fin n) :
    S.adj j k ↔ (S.lo j).1 ≤ k.1 ∧ k.1 ≤ (S.hi j).1 := by
  rfl

instance instDecidableAdj (S : TriangulatedStrip m n hm hn) (j : Fin m) (k : Fin n) :
    Decidable (S.adj j k) :=
  inferInstanceAs (Decidable ((S.lo j).1 ≤ k.1 ∧ k.1 ≤ (S.hi j).1))

/-- Monotonicity of `hi` across indices. -/
theorem hi_mono (S : TriangulatedStrip m n hm hn) {j₁ j₂ : Fin m} (h : j₁.1 ≤ j₂.1) :
    (S.hi j₁).1 ≤ (S.hi j₂).1 := by
  obtain ⟨j₁, hj₁⟩ := j₁
  obtain ⟨j₂, hj₂⟩ := j₂
  dsimp at h ⊢
  induction j₂ with
  | zero =>
    have hj : j₁ = 0 := Nat.le_zero.mp h
    subst hj
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (Nat.le_of_lt_succ hlt)
      have h2 : (S.hi ⟨k, by omega⟩).1 = (S.lo ⟨k + 1, hj₂⟩).1 := (S.lo_succ k hj₂).symm
      exact le_trans h1 (h2 ▸ S.lo_le_hi ⟨k + 1, hj₂⟩)

/-- Monotonicity of `lo` across indices. -/
theorem lo_mono (S : TriangulatedStrip m n hm hn) {j₁ j₂ : Fin m} (h : j₁.1 ≤ j₂.1) :
    (S.lo j₁).1 ≤ (S.lo j₂).1 := by
  obtain ⟨j₁, hj₁⟩ := j₁
  obtain ⟨j₂, hj₂⟩ := j₂
  dsimp at h ⊢
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · cases j₂ with
    | zero => omega
    | succ k =>
      have h1 : (S.lo ⟨j₁, hj₁⟩).1 ≤ (S.hi ⟨j₁, hj₁⟩).1 := S.lo_le_hi ⟨j₁, hj₁⟩
      have h2 : (S.hi ⟨j₁, hj₁⟩).1 ≤ (S.hi ⟨k, by omega⟩).1 :=
        S.hi_mono (show j₁ ≤ k by omega)
      have h3 : (S.hi ⟨k, by omega⟩).1 = (S.lo ⟨k + 1, hj₂⟩).1 := (S.lo_succ k hj₂).symm
      omega

/-- Strictly larger bottom index has `lo` at least the earlier `hi`. -/
theorem hi_le_lo_of_lt (S : TriangulatedStrip m n hm hn) {j₁ j₂ : Fin m} (h : j₁.1 < j₂.1) :
    (S.hi j₁).1 ≤ (S.lo j₂).1 := by
  have h1 : (S.hi j₁).1 = (S.lo ⟨j₁.1 + 1, by omega⟩).1 := (S.lo_succ j₁.1 (by omega)).symm
  have h2 : (S.lo ⟨j₁.1 + 1, by omega⟩).1 ≤ (S.lo j₂).1 :=
    S.lo_mono (show j₁.1 + 1 ≤ j₂.1 by omega)
  omega

/-- Every top vertex `k` lies in `[lo j, hi j]` for some bottom vertex `j`. -/
theorem exists_adj_right (S : TriangulatedStrip m n hm hn) (k : Fin n) :
    ∃ j : Fin m, S.adj j k := by
  suffices ∀ (r : ℕ) (hr : r < m), k.1 ≤ (S.hi ⟨r, hr⟩).1 →
      ∃ j : Fin m, S.adj j k by
    exact this (m - 1) (Nat.sub_lt hm Nat.one_pos) (by rw [S.hi_last]; omega)
  intro r
  induction r with
  | zero =>
    intro hr hle
    exact ⟨⟨0, hr⟩, by rw [S.lo_zero]; exact Nat.zero_le _, hle⟩
  | succ r ih =>
    intro hr hle
    by_cases hlo : (S.lo ⟨r + 1, hr⟩).1 ≤ k.1
    · exact ⟨⟨r + 1, hr⟩, hlo, hle⟩
    · have hprev : k.1 ≤ (S.hi ⟨r, by omega⟩).1 := by
        have := S.lo_succ r hr
        omega
      exact ih (by omega) hprev

/-- Every `TriangulatedStrip` satisfies `IsInternallyTriangulatedStrip`. -/
theorem isInternallyTriangulated (S : TriangulatedStrip m n hm hn) :
    IsInternallyTriangulatedStrip S.adj where
  noncrossing {a₁ a₂ b₁ b₂} hlt h₁ h₂ := by
    have hmid := S.hi_le_lo_of_lt hlt
    exact le_trans h₁.2 (le_trans hmid h₂.1)
  left_total a := ⟨S.lo a, le_rfl, S.lo_le_hi a⟩
  right_total b := S.exists_adj_right b
  bottom_tri a ha :=
    ⟨S.hi ⟨a, by omega⟩, ⟨S.lo_le_hi _, le_rfl⟩,
      ⟨by rw [S.lo_succ a ha], by rw [← S.lo_succ a ha]; exact S.lo_le_hi _⟩⟩
  top_tri b hb := by
    suffices ∀ (r : ℕ) (hr : r < m), b + 1 ≤ (S.hi ⟨r, hr⟩).1 →
        ∃ a : Fin m, S.adj a ⟨b, by omega⟩ ∧ S.adj a ⟨b + 1, hb⟩ by
      exact this (m - 1) (Nat.sub_lt hm Nat.one_pos) (by rw [S.hi_last]; omega)
    intro r
    induction r with
    | zero =>
      intro hr hle
      refine ⟨⟨0, hr⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · dsimp; rw [S.lo_zero]; exact Nat.zero_le _
      · dsimp; omega
      · dsimp; rw [S.lo_zero]; exact Nat.zero_le _
      · exact hle
    | succ r ih =>
      intro hr hle
      by_cases hlo : (S.lo ⟨r + 1, hr⟩).1 ≤ b
      · refine ⟨⟨r + 1, hr⟩, ⟨hlo, ?_⟩, ⟨?_, hle⟩⟩
        · dsimp; omega
        · dsimp; omega
      · have hprev : b + 1 ≤ (S.hi ⟨r, by omega⟩).1 := by
          have := S.lo_succ r hr
          omega
        exact ih (by omega) hprev

/-- Characterization theorem: a relation `adj : Fin m → Fin n → Prop` (`m, n > 0`) is internally
triangulated if and only if it is induced by a `TriangulatedStrip`. -/
theorem exists_strip_iff_isInternallyTriangulated {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (adj : Fin m → Fin n → Prop) :
    (∃ S : TriangulatedStrip m n hm hn, ∀ a b, adj a b ↔ S.adj a b) ↔
      IsInternallyTriangulatedStrip adj := by
  classical
  constructor
  · rintro ⟨S, hS⟩
    have hT := S.isInternallyTriangulated
    exact
      { noncrossing := fun hlt h1 h2 ↦ hT.noncrossing hlt ((hS _ _).1 h1) ((hS _ _).1 h2)
        left_total := fun a ↦ let ⟨b, hb⟩ := hT.left_total a; ⟨b, (hS _ _).2 hb⟩
        right_total := fun b ↦ let ⟨a, ha⟩ := hT.right_total b; ⟨a, (hS _ _).2 ha⟩
        bottom_tri := fun a ha ↦
          let ⟨b, h1, h2⟩ := hT.bottom_tri a ha; ⟨b, (hS _ _).2 h1, (hS _ _).2 h2⟩
        top_tri := fun b hb ↦
          let ⟨a, h1, h2⟩ := hT.top_tri b hb; ⟨a, (hS _ _).2 h1, (hS _ _).2 h2⟩ }
  · intro hT
    let nbrs : Fin m → Finset (Fin n) := fun a ↦ Finset.univ.filter (fun b ↦ adj a b)
    have hne : ∀ a : Fin m, (nbrs a).Nonempty := fun a ↦ by
      obtain ⟨b, hb⟩ := hT.left_total a
      exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩
    let lo : Fin m → Fin n := fun a ↦ (nbrs a).min' (hne a)
    let hi : Fin m → Fin n := fun a ↦ (nbrs a).max' (hne a)
    have hlo_adj : ∀ a, adj a (lo a) := fun a ↦
      (Finset.mem_filter.1 (Finset.min'_mem (nbrs a) (hne a))).2
    have hhi_adj : ∀ a, adj a (hi a) := fun a ↦
      (Finset.mem_filter.1 (Finset.max'_mem (nbrs a) (hne a))).2
    have hlo_le : ∀ a b, adj a b → (lo a).1 ≤ b.1 := fun a b hab ↦
      Finset.min'_le (nbrs a) b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩)
    have hle_hi : ∀ a b, adj a b → b.1 ≤ (hi a).1 := fun a b hab ↦
      Finset.le_max' (nbrs a) b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩)
    have hlo_zero : (lo ⟨0, hm⟩).1 = 0 := by
      obtain ⟨a, ha⟩ := hT.right_total ⟨0, hn⟩
      by_cases ha0 : a.1 = 0
      · have heq : a = ⟨0, hm⟩ := Fin.ext ha0
        rw [heq] at ha
        exact Nat.le_zero.mp (hlo_le ⟨0, hm⟩ ⟨0, hn⟩ ha)
      · have hle := hT.noncrossing (a₁ := ⟨0, hm⟩) (a₂ := a) (show 0 < a.1 by omega)
          (hlo_adj ⟨0, hm⟩) ha
        exact Nat.le_zero.mp hle
    have hhi_last : (hi ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).1 = n - 1 := by
      obtain ⟨a, ha⟩ := hT.right_total ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      by_cases hal : a.1 = m - 1
      · have heq : a = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := Fin.ext hal
        rw [heq] at ha
        have h1 : n - 1 ≤ (hi ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).1 :=
          hle_hi ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
            ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ha
        have h2 := (hi ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).2
        omega
      · have hlt : a.1 < m - 1 := by have := a.2; omega
        have hle : n - 1 ≤ (hi ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).1 :=
          hT.noncrossing (a₁ := a) (a₂ := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
            hlt ha (hhi_adj _)
        have h2 := (hi ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).2
        omega
    have hlo_succ : ∀ (j : ℕ) (hj : j + 1 < m),
        (lo ⟨j + 1, hj⟩).1 = (hi ⟨j, by omega⟩).1 := by
      intro j hj
      obtain ⟨b, hb1, hb2⟩ := hT.bottom_tri j hj
      have h1 : b.1 ≤ (hi ⟨j, by omega⟩).1 := hle_hi _ _ hb1
      have h2 : (lo ⟨j + 1, hj⟩).1 ≤ b.1 := hlo_le _ _ hb2
      have h3 : (hi ⟨j, by omega⟩).1 ≤ (lo ⟨j + 1, hj⟩).1 :=
        hT.noncrossing (a₁ := ⟨j, by omega⟩) (a₂ := ⟨j + 1, hj⟩) (show j < j + 1 by omega)
          (hhi_adj _) (hlo_adj _)
      omega
    refine ⟨⟨lo, hi, fun j ↦ hlo_le j (hi j) (hhi_adj j), hlo_zero, hhi_last, hlo_succ⟩, ?_⟩
    intro a b
    constructor
    · intro hab
      exact ⟨hlo_le a b hab, hle_hi a b hab⟩
    · rintro ⟨h1, h2⟩
      dsimp at h1 h2
      by_cases hlt : b.1 < (hi a).1
      · obtain ⟨a', ha'1, ha'2⟩ := hT.top_tri b.1 (by have := (hi a).2; omega)
        have ha'_ge : a.1 ≤ a'.1 := by
          by_contra hcon
          have hnc : b.1 + 1 ≤ (lo a).1 :=
            hT.noncrossing (a₁ := a') (a₂ := a) (by omega) ha'2 (hlo_adj a)
          omega
        have ha'_le : a'.1 ≤ a.1 := by
          by_contra hcon
          have hnc : (hi a).1 ≤ b.1 :=
            hT.noncrossing (a₁ := a) (a₂ := a') (by omega) (hhi_adj a) ha'1
          omega
        have heq : a' = a := Fin.ext (le_antisymm ha'_le ha'_ge)
        exact heq ▸ ha'1
      · have hbe : b = hi a := Fin.ext (by omega)
        exact hbe ▸ hhi_adj a

end TriangulatedStrip

/-! ### Layered graphs -/

/-- A layered, embedded planar graph with positive vertex widths, horizontal path edges on each
row, and internally triangulated inter-layer strips (`main.tex:114–116`). -/
structure LayeredGraph where
  /-- Number of layers `L ≥ 1`. -/
  numLayers : ℕ
  /-- At least one layer exists. -/
  numLayers_pos : 0 < numLayers
  /-- Number of vertices `n_i ≥ 1` on layer `i`. -/
  layerSize : Fin numLayers → ℕ
  /-- Every layer is nonempty. -/
  layerSize_pos : ∀ i : Fin numLayers, 0 < layerSize i
  /-- Positive rectangle width `w_{i,j} > 0` for each vertex. -/
  width : (i : Fin numLayers) → Fin (layerSize i) → ℝ
  /-- All widths are strictly positive. -/
  width_pos : ∀ (i : Fin numLayers) (j : Fin (layerSize i)), 0 < width i j
  /-- Internally triangulated inter-layer strip between layer `s` and layer `s + 1`. -/
  strip : ∀ s : Fin (numLayers - 1),
    TriangulatedStrip
      (layerSize ⟨s.1, by omega⟩)
      (layerSize ⟨s.1 + 1, by omega⟩)
      (layerSize_pos ⟨s.1, by omega⟩)
      (layerSize_pos ⟨s.1 + 1, by omega⟩)

namespace LayeredGraph

/-- The bottom layer index of strip `s`. -/
abbrev stripBot (G : LayeredGraph) (s : Fin (G.numLayers - 1)) : Fin G.numLayers :=
  ⟨s.1, by omega⟩

theorem stripBot_val (G : LayeredGraph) (s : Fin (G.numLayers - 1)) :
    (G.stripBot s).1 = s.1 := rfl

/-- The top layer index of strip `s`. -/
abbrev stripTop (G : LayeredGraph) (s : Fin (G.numLayers - 1)) : Fin G.numLayers :=
  ⟨s.1 + 1, by omega⟩

theorem stripTop_val (G : LayeredGraph) (s : Fin (G.numLayers - 1)) :
    (G.stripTop s).1 = s.1 + 1 := rfl

/-- The vertex type of a layered graph: pairs `(i, j)` with `i : Fin L` and `j : Fin n_i`. -/
abbrev Vertex (G : LayeredGraph) : Type :=
  Σ i : Fin G.numLayers, Fin (G.layerSize i)

theorem card_vertex (G : LayeredGraph) :
    Fintype.card G.Vertex = ∑ i : Fin G.numLayers, G.layerSize i := by
  simp [Vertex, Fintype.card_sigma]

/-- Width of a vertex `v = ⟨i, j⟩`. -/
def vWidth (G : LayeredGraph) (v : G.Vertex) : ℝ :=
  G.width v.1 v.2

@[simp]
theorem vWidth_mk (G : LayeredGraph) (i : Fin G.numLayers) (j : Fin (G.layerSize i)) :
    G.vWidth ⟨i, j⟩ = G.width i j := by rfl

theorem vWidth_pos (G : LayeredGraph) (v : G.Vertex) : 0 < G.vWidth v :=
  G.width_pos v.1 v.2

/-- Total sum of all rectangle widths across all layers `∑_{v ∈ V} w_v`. -/
def totalWidth (G : LayeredGraph) : ℝ :=
  ∑ v : G.Vertex, G.vWidth v

theorem totalWidth_eq_sum (G : LayeredGraph) :
    G.totalWidth = ∑ v : G.Vertex, G.vWidth v := by rfl

theorem totalWidth_nonneg (G : LayeredGraph) : 0 ≤ G.totalWidth :=
  Finset.sum_nonneg fun v _ ↦ le_of_lt (G.vWidth_pos v)

theorem totalWidth_pos (G : LayeredGraph) : 0 < G.totalWidth := by
  have hv : G.Vertex := ⟨⟨0, G.numLayers_pos⟩, ⟨0, G.layerSize_pos _⟩⟩
  exact Finset.sum_pos (fun v _ ↦ G.vWidth_pos v) ⟨hv, Finset.mem_univ hv⟩

/-- Maximum number of vertices per layer `K = max_i n_i`. -/
def maxLayerSize (G : LayeredGraph) : ℕ :=
  Finset.univ.sup G.layerSize

theorem layerSize_le_maxLayerSize (G : LayeredGraph) (i : Fin G.numLayers) :
    G.layerSize i ≤ G.maxLayerSize :=
  Finset.le_sup (f := G.layerSize) (Finset.mem_univ i)

theorem maxLayerSize_le_iff (G : LayeredGraph) (k : ℕ) :
    G.maxLayerSize ≤ k ↔ ∀ i : Fin G.numLayers, G.layerSize i ≤ k := by
  dsimp [maxLayerSize]
  simp

/-- Maximum rectangle width `w_max = max_v w_v`. -/
noncomputable def maxWidth (G : LayeredGraph) : ℝ :=
  (Finset.univ.image G.vWidth).max' (by
    have hv : G.Vertex := ⟨⟨0, G.numLayers_pos⟩, ⟨0, G.layerSize_pos _⟩⟩
    exact ⟨G.vWidth hv, Finset.mem_image_of_mem _ (Finset.mem_univ hv)⟩)

theorem vWidth_le_maxWidth (G : LayeredGraph) (v : G.Vertex) :
    G.vWidth v ≤ G.maxWidth :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))

theorem maxWidth_le_iff (G : LayeredGraph) (M : ℝ) :
    G.maxWidth ≤ M ↔ ∀ v : G.Vertex, G.vWidth v ≤ M := by
  dsimp [maxWidth]
  constructor
  · intro h v
    exact le_trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))) h
  · intro h
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hy
    exact h v

/-- Horizontal edges `(v_{i,j}, v_{i,j+1})` indexed by layer `i` and left index `j`. -/
abbrev HorizEdge (G : LayeredGraph) : Type :=
  Σ i : Fin G.numLayers, Fin (G.layerSize i - 1)

/-- Left endpoint of a horizontal edge. -/
def horizLeft (G : LayeredGraph) (e : G.HorizEdge) : G.Vertex :=
  ⟨e.1, ⟨e.2.1, by have := G.layerSize_pos e.1; omega⟩⟩

@[simp]
theorem horizLeft_mk (G : LayeredGraph) (i : Fin G.numLayers) (j : Fin (G.layerSize i - 1)) :
    G.horizLeft ⟨i, j⟩ = ⟨i, ⟨j.1, by have := G.layerSize_pos i; omega⟩⟩ := by rfl

/-- Right endpoint of a horizontal edge. -/
def horizRight (G : LayeredGraph) (e : G.HorizEdge) : G.Vertex :=
  ⟨e.1, ⟨e.2.1 + 1, by have := G.layerSize_pos e.1; omega⟩⟩

@[simp]
theorem horizRight_mk (G : LayeredGraph) (i : Fin G.numLayers) (j : Fin (G.layerSize i - 1)) :
    G.horizRight ⟨i, j⟩ = ⟨i, ⟨j.1 + 1, by have := G.layerSize_pos i; omega⟩⟩ := by rfl

/-- An inter-layer vertical edge `(v_{s,j}, v_{s+1,j'})` belonging to strip `s`. -/
@[ext]
structure VertEdge (G : LayeredGraph) where
  /-- Strip index `s ∈ Fin (L - 1)`. -/
  stripIdx : Fin (G.numLayers - 1)
  /-- Bottom endpoint position on layer `s`. -/
  botIdx : Fin (G.layerSize (G.stripBot stripIdx))
  /-- Top endpoint position on layer `s + 1`. -/
  topIdx : Fin (G.layerSize (G.stripTop stripIdx))
  /-- Adjacency certificate in strip `s`. -/
  isAdj : (G.strip stripIdx).adj botIdx topIdx

/-- Equivalence between `VertEdge G` and the sigma-subtype encoding for `Fintype` / `DecidableEq`.
-/
def vertEdgeEquiv (G : LayeredGraph) :
    G.VertEdge ≃
      Σ s : Fin (G.numLayers - 1),
        { p : Fin (G.layerSize (G.stripBot s)) × Fin (G.layerSize (G.stripTop s)) //
          (G.strip s).adj p.1 p.2 } where
  toFun e := ⟨e.stripIdx, ⟨(e.botIdx, e.topIdx), e.isAdj⟩⟩
  invFun x := ⟨x.1, x.2.1.1, x.2.1.2, x.2.2⟩
  left_inv e := by cases e; rfl
  right_inv x := by rcases x with ⟨s, ⟨⟨a, b⟩, h⟩⟩; rfl

instance instDecidableEqVertEdge (G : LayeredGraph) : DecidableEq G.VertEdge :=
  (G.vertEdgeEquiv).decidableEq

instance instFintypeVertEdge (G : LayeredGraph) : Fintype G.VertEdge :=
  let _ : ∀ s : Fin (G.numLayers - 1),
      Fintype { p : Fin (G.layerSize (G.stripBot s)) × Fin (G.layerSize (G.stripTop s)) //
        (G.strip s).adj p.1 p.2 } := fun s ↦
    Fintype.subtype (Finset.univ.filter fun p ↦ (G.strip s).adj p.1 p.2) (by simp)
  Fintype.ofEquiv _ (G.vertEdgeEquiv).symm

/-- Bottom endpoint of a vertical edge. -/
def vertBot (G : LayeredGraph) (e : G.VertEdge) : G.Vertex :=
  ⟨G.stripBot e.stripIdx, e.botIdx⟩

@[simp]
theorem vertBot_mk (G : LayeredGraph) (s : Fin (G.numLayers - 1))
    (a : Fin (G.layerSize (G.stripBot s))) (b : Fin (G.layerSize (G.stripTop s)))
    (h : (G.strip s).adj a b) :
    G.vertBot ⟨s, a, b, h⟩ = ⟨G.stripBot s, a⟩ := by rfl

/-- Top endpoint of a vertical edge. -/
def vertTop (G : LayeredGraph) (e : G.VertEdge) : G.Vertex :=
  ⟨G.stripTop e.stripIdx, e.topIdx⟩

@[simp]
theorem vertTop_mk (G : LayeredGraph) (s : Fin (G.numLayers - 1))
    (a : Fin (G.layerSize (G.stripBot s))) (b : Fin (G.layerSize (G.stripTop s)))
    (h : (G.strip s).adj a b) :
    G.vertTop ⟨s, a, b, h⟩ = ⟨G.stripTop s, b⟩ := by rfl

/-- Total number of edges `|E| = |E_H| + |E_V|`. -/
def numEdges (G : LayeredGraph) : ℕ :=
  Fintype.card G.HorizEdge + Fintype.card G.VertEdge

theorem numEdges_eq (G : LayeredGraph) :
    G.numEdges = Fintype.card G.HorizEdge + Fintype.card G.VertEdge := by rfl

/-- The underlying undirected simple graph `G = (V, E)`. -/
def toSimpleGraph (G : LayeredGraph) : SimpleGraph G.Vertex where
  Adj u v :=
    (∃ e : G.HorizEdge,
      (u = G.horizLeft e ∧ v = G.horizRight e) ∨
      (v = G.horizLeft e ∧ u = G.horizRight e)) ∨
    (∃ e : G.VertEdge,
      (u = G.vertBot e ∧ v = G.vertTop e) ∨
      (v = G.vertBot e ∧ u = G.vertTop e))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨e, h | h⟩ | ⟨e, h | h⟩
    · exact Or.inl ⟨e, Or.inr h⟩
    · exact Or.inl ⟨e, Or.inl h⟩
    · exact Or.inr ⟨e, Or.inr h⟩
    · exact Or.inr ⟨e, Or.inl h⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hEq : G.horizLeft e = G.horizRight e := h1.symm.trans h2
      have hFin := congrArg (fun x : G.Vertex ↦ x.2.1) hEq
      dsimp [horizLeft, horizRight] at hFin
      omega
    · have hEq : G.horizLeft e = G.horizRight e := h1.symm.trans h2
      have hFin := congrArg (fun x : G.Vertex ↦ x.2.1) hEq
      dsimp [horizLeft, horizRight] at hFin
      omega
    · have hEq : G.vertBot e = G.vertTop e := h1.symm.trans h2
      have hLay := congrArg (fun x : G.Vertex ↦ x.1.1) hEq
      dsimp [vertBot, vertTop, stripBot, stripTop] at hLay
      omega
    · have hEq : G.vertBot e = G.vertTop e := h1.symm.trans h2
      have hLay := congrArg (fun x : G.Vertex ↦ x.1.1) hEq
      dsimp [vertBot, vertTop, stripBot, stripTop] at hLay
      omega⟩

/-- Left boundary false-adjacency pairs `F_L` (`main.tex:253, 349`): `(v_{s,j}, v_{s+1, k-1})` where
`k = lo(s, j) > 0`. -/
def isFL (G : LayeredGraph) (s : Fin (G.numLayers - 1))
    (j : Fin (G.layerSize (G.stripBot s))) (j' : Fin (G.layerSize (G.stripTop s))) : Prop :=
  j'.1 + 1 = ((G.strip s).lo j).1

theorem isFL_iff (G : LayeredGraph) (s : Fin (G.numLayers - 1))
    (j : Fin (G.layerSize (G.stripBot s))) (j' : Fin (G.layerSize (G.stripTop s))) :
    G.isFL s j j' ↔ j'.1 + 1 = ((G.strip s).lo j).1 := by rfl

/-- Right boundary false-adjacency pairs `F_R` (`main.tex:253, 349`): `(v_{s,j}, v_{s+1, l+1})`
where `l = hi(s, j)` and `l + 1 < n_{s+1}`. -/
def isFR (G : LayeredGraph) (s : Fin (G.numLayers - 1))
    (j : Fin (G.layerSize (G.stripBot s))) (j' : Fin (G.layerSize (G.stripTop s))) : Prop :=
  j'.1 = ((G.strip s).hi j).1 + 1

theorem isFR_iff (G : LayeredGraph) (s : Fin (G.numLayers - 1))
    (j : Fin (G.layerSize (G.stripBot s))) (j' : Fin (G.layerSize (G.stripTop s))) :
    G.isFR s j j' ↔ j'.1 = ((G.strip s).hi j).1 + 1 := by rfl

instance instDecidableIsFL (G : LayeredGraph) (s : Fin (G.numLayers - 1))
    (j : Fin (G.layerSize (G.stripBot s))) (j' : Fin (G.layerSize (G.stripTop s))) :
    Decidable (G.isFL s j j') :=
  inferInstanceAs (Decidable (j'.1 + 1 = ((G.strip s).lo j).1))

instance instDecidableIsFR (G : LayeredGraph) (s : Fin (G.numLayers - 1))
    (j : Fin (G.layerSize (G.stripBot s))) (j' : Fin (G.layerSize (G.stripTop s))) :
    Decidable (G.isFR s j j') :=
  inferInstanceAs (Decidable (j'.1 = ((G.strip s).hi j).1 + 1))

end LayeredGraph

/-! ### Rectangle contact representations -/

/-- A rectangle representation `ℛ` of a layered graph `G`, assigning bottom-left `x`-coordinates
to every vertex (`main.tex:115–117`). Rectangle `R_{i,j}` is
`[x(i,j), x(i,j) + w_{i,j}] × [i, i + 1]`. -/
@[ext]
structure Representation (G : LayeredGraph) where
  /-- Bottom-left `x`-coordinate of each vertex rectangle. -/
  x : G.Vertex → ℝ

namespace Representation

variable {G : LayeredGraph}

/-- Right `x`-coordinate `x(v) + w(v)` of rectangle `v`. -/
def rightX (R : Representation G) (v : G.Vertex) : ℝ :=
  R.x v + G.vWidth v

theorem rightX_eq (R : Representation G) (v : G.Vertex) :
    R.rightX v = R.x v + G.vWidth v := by rfl

/-- Horizontal non-overlap on every layer: `x_{i,j} + w_{i,j} ≤ x_{i,j+1}`. -/
def NoHorizOverlap (R : Representation G) : Prop :=
  ∀ e : G.HorizEdge, R.rightX (G.horizLeft e) ≤ R.x (G.horizRight e)

theorem noHorizOverlap_iff (R : Representation G) :
    R.NoHorizOverlap ↔ ∀ e : G.HorizEdge, R.rightX (G.horizLeft e) ≤ R.x (G.horizRight e) := by
  rfl

/-- Horizontal non-overlap is monotone along a layer: if `j₁ < j₂` then
`x_{i,j₁} + w_{i,j₁} ≤ x_{i,j₂}`. -/
theorem rightX_le_x_of_lt {R : Representation G} (h : R.NoHorizOverlap)
    (i : Fin G.numLayers) {j₁ j₂ : Fin (G.layerSize i)} (hlt : j₁.1 < j₂.1) :
    R.rightX ⟨i, j₁⟩ ≤ R.x ⟨i, j₂⟩ := by
  obtain ⟨j₁, hj₁⟩ := j₁
  obtain ⟨j₂, hj₂⟩ := j₂
  dsimp at hlt ⊢
  induction j₂ with
  | zero => omega
  | succ k ih =>
    have hstep : R.rightX ⟨i, ⟨k, by omega⟩⟩ ≤ R.x ⟨i, ⟨k + 1, hj₂⟩⟩ :=
      h ⟨i, ⟨k, by omega⟩⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
    · exact hstep
    · have hprev := ih (by omega) hlt'
      have hw : 0 < G.vWidth ⟨i, ⟨k, by omega⟩⟩ := G.vWidth_pos _
      dsimp [rightX] at hprev hstep ⊢
      linarith

/-- Right endpoints are monotone along a layer. -/
theorem rightX_le_rightX_of_le {R : Representation G} (h : R.NoHorizOverlap)
    (i : Fin G.numLayers) {j₁ j₂ : Fin (G.layerSize i)} (hle : j₁.1 ≤ j₂.1) :
    R.rightX ⟨i, j₁⟩ ≤ R.rightX ⟨i, j₂⟩ := by
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · have : j₁ = j₂ := Fin.ext heq
    subst this
    exact le_rfl
  · have h1 := rightX_le_x_of_lt h i hlt
    have hw := G.vWidth_pos ⟨i, j₂⟩
    dsimp [rightX] at h1 ⊢
    linarith

/-- Left endpoints are monotone along a layer. -/
theorem x_le_x_of_le {R : Representation G} (h : R.NoHorizOverlap)
    (i : Fin G.numLayers) {j₁ j₂ : Fin (G.layerSize i)} (hle : j₁.1 ≤ j₂.1) :
    R.x ⟨i, j₁⟩ ≤ R.x ⟨i, j₂⟩ := by
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · have : j₁ = j₂ := Fin.ext heq
    subst this
    exact le_rfl
  · have h1 := rightX_le_x_of_lt h i hlt
    have hw := G.vWidth_pos ⟨i, j₁⟩
    dsimp [rightX] at h1 ⊢
    linarith

/-- Length of horizontal overlap between two rectangles `u` and `v` (positive iff their
`x`-intervals intersect in an interval of positive length). -/
def xOverlapLen (R : Representation G) (u v : G.Vertex) : ℝ :=
  min (R.rightX u) (R.rightX v) - max (R.x u) (R.x v)

theorem xOverlapLen_eq (R : Representation G) (u v : G.Vertex) :
    R.xOverlapLen u v = min (R.rightX u) (R.rightX v) - max (R.x u) (R.x v) := by rfl

/-- Two rectangles on adjacent layers have a positive-length vertical contact. -/
def HasPosVertOverlap (R : Representation G) (u v : G.Vertex) : Prop :=
  0 < R.xOverlapLen u v

theorem hasPosVertOverlap_iff (R : Representation G) (u v : G.Vertex) :
    R.HasPosVertOverlap u v ↔ 0 < R.xOverlapLen u v := by rfl

/-- Literal absence of false adjacencies: no non-adjacent pair of vertices on adjacent layers
intersects in positive length (`main.tex:120, 131`). -/
def NoFalseAdjacency (R : Representation G) : Prop :=
  ∀ (s : Fin (G.numLayers - 1)) (j : Fin (G.layerSize (G.stripBot s)))
    (j' : Fin (G.layerSize (G.stripTop s))),
    ¬ (G.strip s).adj j j' → ¬ R.HasPosVertOverlap ⟨G.stripBot s, j⟩ ⟨G.stripTop s, j'⟩

theorem noFalseAdjacency_iff (R : Representation G) :
    R.NoFalseAdjacency ↔
      ∀ (s : Fin (G.numLayers - 1)) (j : Fin (G.layerSize (G.stripBot s)))
        (j' : Fin (G.layerSize (G.stripTop s))),
        ¬ (G.strip s).adj j j' → ¬ R.HasPosVertOverlap ⟨G.stripBot s, j⟩ ⟨G.stripTop s, j'⟩ := by
  rfl

/-- Embedding-preserving non-adjacency (`F_L` and `F_R` constraints, `main.tex:253–257, 349`):
every `v_{s+1, j'}` left of `N^+(v_{s,j})` stays left of `R_{s,j}`, and every `v_{s+1, j'}` right
of `N^+(v_{s,j})` stays right of `R_{s,j}`. -/
def RespectsFLFR (R : Representation G) : Prop :=
  (∀ s j j', G.isFL s j j' → R.rightX ⟨G.stripTop s, j'⟩ ≤ R.x ⟨G.stripBot s, j⟩) ∧
  (∀ s j j', G.isFR s j j' → R.rightX ⟨G.stripBot s, j⟩ ≤ R.x ⟨G.stripTop s, j'⟩)

/-- A representation is *valid* (embedding-preserving and free of overlaps and false adjacencies) if
it satisfies horizontal non-overlap and the `F_L` / `F_R` constraints. -/
structure IsValid (R : Representation G) : Prop where
  /-- Rectangles on each layer do not overlap in interior and respect left-to-right order. -/
  noHorizOverlap : R.NoHorizOverlap
  /-- Left false-adjacency separation (`F_L`, Eq. 6). -/
  fl : ∀ s j j', G.isFL s j j' → R.rightX ⟨G.stripTop s, j'⟩ ≤ R.x ⟨G.stripBot s, j⟩
  /-- Right false-adjacency separation (`F_R`, Eq. 7). -/
  fr : ∀ s j j', G.isFR s j j' → R.rightX ⟨G.stripBot s, j⟩ ≤ R.x ⟨G.stripTop s, j'⟩

/-- In a valid representation, every top vertex strictly left of `lo(s, j)` ends at or before
`x(s, j)`. -/
theorem fl_all_of_isValid {R : Representation G} (hR : R.IsValid)
    (s : Fin (G.numLayers - 1)) (j : Fin (G.layerSize (G.stripBot s)))
    (j' : Fin (G.layerSize (G.stripTop s))) (hlt : j'.1 < ((G.strip s).lo j).1) :
    R.rightX ⟨G.stripTop s, j'⟩ ≤ R.x ⟨G.stripBot s, j⟩ := by
  let k : Fin (G.layerSize (G.stripTop s)) :=
    ⟨((G.strip s).lo j).1 - 1, by
      have hlt2 := ((G.strip s).lo j).2
      dsimp [LayeredGraph.stripTop] at hlt2 ⊢
      omega⟩
  have hle : j'.1 ≤ k.1 := by dsimp [k]; omega
  have h1 := rightX_le_rightX_of_le hR.noHorizOverlap (G.stripTop s) hle
  have h2 := hR.fl s j k (by dsimp [LayeredGraph.isFL, k]; omega)
  exact le_trans h1 h2

/-- In a valid representation, every top vertex strictly right of `hi(s, j)` starts at or after
`rightX(s, j)`. -/
theorem fr_all_of_isValid {R : Representation G} (hR : R.IsValid)
    (s : Fin (G.numLayers - 1)) (j : Fin (G.layerSize (G.stripBot s)))
    (j' : Fin (G.layerSize (G.stripTop s))) (hlt : ((G.strip s).hi j).1 < j'.1) :
    R.rightX ⟨G.stripBot s, j⟩ ≤ R.x ⟨G.stripTop s, j'⟩ := by
  let k : Fin (G.layerSize (G.stripTop s)) :=
    ⟨((G.strip s).hi j).1 + 1, by have := j'.2; omega⟩
  have hle : k.1 ≤ j'.1 := by dsimp [k]; omega
  have h1 := hR.fr s j k (by dsimp [LayeredGraph.isFR, k])
  have h2 := x_le_x_of_le hR.noHorizOverlap (G.stripTop s) hle
  exact le_trans h1 h2

/-- Every valid representation has zero false adjacencies (`main.tex:349`). -/
theorem noFalseAdjacency_of_isValid {R : Representation G} (hR : R.IsValid) :
    R.NoFalseAdjacency := by
  intro s j j' hna hpos
  dsimp [HasPosVertOverlap, xOverlapLen] at hpos
  have hlt1 : R.x ⟨G.stripBot s, j⟩ < R.rightX ⟨G.stripTop s, j'⟩ := by
    have hm1 : R.x ⟨G.stripBot s, j⟩ ≤ max (R.x ⟨G.stripBot s, j⟩) (R.x ⟨G.stripTop s, j'⟩) :=
      le_max_left _ _
    have hm2 : min (R.rightX ⟨G.stripBot s, j⟩) (R.rightX ⟨G.stripTop s, j'⟩) ≤
        R.rightX ⟨G.stripTop s, j'⟩ := min_le_right _ _
    linarith
  have hlt2 : R.x ⟨G.stripTop s, j'⟩ < R.rightX ⟨G.stripBot s, j⟩ := by
    have hm1 : R.x ⟨G.stripTop s, j'⟩ ≤ max (R.x ⟨G.stripBot s, j⟩) (R.x ⟨G.stripTop s, j'⟩) :=
      le_max_right _ _
    have hm2 : min (R.rightX ⟨G.stripBot s, j⟩) (R.rightX ⟨G.stripTop s, j'⟩) ≤
        R.rightX ⟨G.stripBot s, j⟩ := min_le_left _ _
    linarith
  dsimp [TriangulatedStrip.adj] at hna
  by_cases h1 : j'.1 < ((G.strip s).lo j).1
  · linarith [fl_all_of_isValid hR s j j' h1]
  · have h2 : ((G.strip s).hi j).1 < j'.1 := by omega
    linarith [fr_all_of_isValid hR s j j' h2]

/-- Shifting all rectangles uniformly by `c` preserves validity. -/
def shift (R : Representation G) (c : ℝ) : Representation G :=
  ⟨fun v ↦ R.x v + c⟩

@[simp]
theorem shift_x (R : Representation G) (c : ℝ) (v : G.Vertex) :
    (R.shift c).x v = R.x v + c := by rfl

theorem shift_rightX (R : Representation G) (c : ℝ) (v : G.Vertex) :
    (R.shift c).rightX v = R.rightX v + c := by
  dsimp [rightX, shift]
  ring

theorem shift_isValid {R : Representation G} (hR : R.IsValid) (c : ℝ) :
    (R.shift c).IsValid where
  noHorizOverlap e := by
    have h := hR.noHorizOverlap e
    dsimp [shift, rightX] at h ⊢
    linarith
  fl s j j' hfl := by
    have h := hR.fl s j j' hfl
    dsimp [shift, rightX] at h ⊢
    linarith
  fr s j j' hfr := by
    have h := hR.fr s j j' hfr
    dsimp [shift, rightX] at h ⊢
    linarith

/-! ### Gap width and area minimization -/

/-- Gap width between horizontally consecutive rectangles `e = (v_{i,j}, v_{i,j+1})`. -/
def gapWidth (R : Representation G) (e : G.HorizEdge) : ℝ :=
  R.x (G.horizRight e) - R.rightX (G.horizLeft e)

theorem gapWidth_eq (R : Representation G) (e : G.HorizEdge) :
    R.gapWidth e = R.x (G.horizRight e) - R.rightX (G.horizLeft e) := by rfl

theorem gapWidth_nonneg {R : Representation G} (hR : R.NoHorizOverlap) (e : G.HorizEdge) :
    0 ≤ R.gapWidth e :=
  sub_nonneg.2 (hR e)

/-- Total gap length of a representation across all layers (`main.tex:131`). -/
def totalGapLength (R : Representation G) : ℝ :=
  ∑ e : G.HorizEdge, R.gapWidth e

theorem totalGapLength_eq (R : Representation G) :
    R.totalGapLength = ∑ e : G.HorizEdge, R.gapWidth e := by rfl

theorem totalGapLength_nonneg {R : Representation G} (hR : R.NoHorizOverlap) :
    0 ≤ R.totalGapLength :=
  Finset.sum_nonneg fun e _ ↦ gapWidth_nonneg hR e

theorem totalGapLength_shift (R : Representation G) (c : ℝ) :
    (R.shift c).totalGapLength = R.totalGapLength := by
  dsimp [totalGapLength, gapWidth, shift, rightX]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- Helper telescoping identity for gaps along a single row `i`. -/
theorem sum_gapWidth_layer (R : Representation G) (i : Fin G.numLayers) :
    (∑ j : Fin (G.layerSize i - 1), R.gapWidth ⟨i, j⟩) =
      R.x ⟨i, ⟨G.layerSize i - 1, Nat.sub_lt (G.layerSize_pos i) Nat.one_pos⟩⟩ -
      R.x ⟨i, ⟨0, G.layerSize_pos i⟩⟩ -
      ∑ j : Fin (G.layerSize i - 1),
        G.width i ⟨j.1, by have := G.layerSize_pos i; omega⟩ := by
  have hpos := G.layerSize_pos i
  suffices ∀ (k : ℕ) (hk : k ≤ G.layerSize i - 1),
      (∑ j : Fin k,
        (R.x ⟨i, ⟨j.1 + 1, by omega⟩⟩ - R.x ⟨i, ⟨j.1, by omega⟩⟩ -
          G.width i ⟨j.1, by omega⟩)) =
      R.x ⟨i, ⟨k, by omega⟩⟩ - R.x ⟨i, ⟨0, hpos⟩⟩ -
        ∑ j : Fin k, G.width i ⟨j.1, by omega⟩ by
    have hmain := this (G.layerSize i - 1) le_rfl
    have hL : (∑ j : Fin (G.layerSize i - 1), R.gapWidth ⟨i, j⟩) =
        ∑ j : Fin (G.layerSize i - 1),
          (R.x ⟨i, ⟨j.1 + 1, by omega⟩⟩ - R.x ⟨i, ⟨j.1, by omega⟩⟩ -
            G.width i ⟨j.1, by omega⟩) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [gapWidth, rightX, LayeredGraph.horizLeft, LayeredGraph.horizRight,
        LayeredGraph.vWidth]
      ring
    rw [hL]
    exact hmain
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hprev := ih (by omega)
    have hcast1 :
        (∑ j : Fin k,
          (R.x ⟨i, ⟨j.castSucc.1 + 1, by omega⟩⟩ -
            R.x ⟨i, ⟨j.castSucc.1, by omega⟩⟩ -
            G.width i ⟨j.castSucc.1, by omega⟩)) =
        ∑ j : Fin k,
          (R.x ⟨i, ⟨j.1 + 1, by omega⟩⟩ - R.x ⟨i, ⟨j.1, by omega⟩⟩ -
            G.width i ⟨j.1, by omega⟩) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.val_castSucc]
    have hcast2 :
        (∑ j : Fin k, G.width i ⟨j.castSucc.1, by omega⟩) =
        ∑ j : Fin k, G.width i ⟨j.1, by omega⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.val_castSucc]
    rw [hcast1, hcast2, hprev]
    simp only [Fin.val_last]
    ring

/-- Algebraic expression of total gap length: sum of row spans minus internal widths. -/
theorem totalGapLength_eq_span_sub_widths (R : Representation G) :
    R.totalGapLength =
      ∑ i : Fin G.numLayers,
        (R.x ⟨i, ⟨G.layerSize i - 1, Nat.sub_lt (G.layerSize_pos i) Nat.one_pos⟩⟩ -
         R.x ⟨i, ⟨0, G.layerSize_pos i⟩⟩ -
         ∑ j : Fin (G.layerSize i - 1),
           G.width i ⟨j.1, by have := G.layerSize_pos i; omega⟩) := by
  dsimp [totalGapLength]
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ sum_gapWidth_layer R i

/-- A representation fits inside `[0, B]` if every rectangle lies in `[0, B]`. -/
def FitsInBox (R : Representation G) (B : ℝ) : Prop :=
  ∀ v : G.Vertex, 0 ≤ R.x v ∧ R.rightX v ≤ B

theorem fitsInBox_iff (R : Representation G) (B : ℝ) :
    R.FitsInBox B ↔ ∀ v : G.Vertex, 0 ≤ R.x v ∧ R.rightX v ≤ B := by rfl

/-- A representation is *area-minimal* if it is valid and minimizes total gap length among all
valid representations (`main.tex:131, 158`). -/
def IsAreaMinimal (R : Representation G) : Prop :=
  R.IsValid ∧ ∀ R' : Representation G, R'.IsValid → R.totalGapLength ≤ R'.totalGapLength

theorem isAreaMinimal_iff (R : Representation G) :
    R.IsAreaMinimal ↔
      R.IsValid ∧ ∀ R' : Representation G, R'.IsValid → R.totalGapLength ≤ R'.totalGapLength := by
  rfl

/-! ### Realized contacts and contact maximization -/

/-- A horizontal edge `e = (v_{i,j}, v_{i,j+1})` is realized iff the two rectangles touch along
their shared unit-height vertical boundary (`x_{i,j} + w_{i,j} = x_{i,j+1}`). -/
def RealizesHoriz (R : Representation G) (e : G.HorizEdge) : Prop :=
  R.rightX (G.horizLeft e) = R.x (G.horizRight e)

theorem realizesHoriz_iff (R : Representation G) (e : G.HorizEdge) :
    R.RealizesHoriz e ↔ R.rightX (G.horizLeft e) = R.x (G.horizRight e) := by rfl

/-- A vertical edge `e = (v_{s,j}, v_{s+1,j'})` is realized with minimum contact length `ε` iff
the horizontal overlap length of the two rectangles is at least `ε`. -/
def RealizesVert (R : Representation G) (ε : ℝ) (e : G.VertEdge) : Prop :=
  ε ≤ R.xOverlapLen (G.vertBot e) (G.vertTop e)

theorem realizesVert_iff (R : Representation G) (ε : ℝ) (e : G.VertEdge) :
    R.RealizesVert ε e ↔ ε ≤ R.xOverlapLen (G.vertBot e) (G.vertTop e) := by rfl

/-- Equivalence between `RealizesVert` and the two linear overlap inequalities when both
rectangles have width at least `ε`. -/
theorem realizesVert_iff_ineqs (R : Representation G) {ε : ℝ} (e : G.VertEdge)
    (h1 : ε ≤ G.vWidth (G.vertBot e)) (h2 : ε ≤ G.vWidth (G.vertTop e)) :
    R.RealizesVert ε e ↔
      R.x (G.vertTop e) ≤ R.rightX (G.vertBot e) - ε ∧
      R.x (G.vertBot e) ≤ R.rightX (G.vertTop e) - ε := by
  dsimp [RealizesVert, xOverlapLen, rightX] at *
  constructor
  · intro h
    have hle1 : min (R.x (G.vertBot e) + G.vWidth (G.vertBot e))
        (R.x (G.vertTop e) + G.vWidth (G.vertTop e)) ≤
        R.x (G.vertBot e) + G.vWidth (G.vertBot e) := min_le_left _ _
    have hle2 : min (R.x (G.vertBot e) + G.vWidth (G.vertBot e))
        (R.x (G.vertTop e) + G.vWidth (G.vertTop e)) ≤
        R.x (G.vertTop e) + G.vWidth (G.vertTop e) := min_le_right _ _
    have hge1 : R.x (G.vertBot e) ≤ max (R.x (G.vertBot e)) (R.x (G.vertTop e)) :=
      le_max_left _ _
    have hge2 : R.x (G.vertTop e) ≤ max (R.x (G.vertBot e)) (R.x (G.vertTop e)) :=
      le_max_right _ _
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    have hmin : ε + max (R.x (G.vertBot e)) (R.x (G.vertTop e)) ≤
        min (R.x (G.vertBot e) + G.vWidth (G.vertBot e))
            (R.x (G.vertTop e) + G.vWidth (G.vertTop e)) := by
      refine le_min ?_ ?_
      · refine add_le_of_le_sub_left ?_
        exact max_le (by linarith) (by linarith)
      · refine add_le_of_le_sub_left ?_
        exact max_le (by linarith) (by linarith)
    linarith

/-- Total number of realized contacts (horizontal plus vertical contacts of length at least `ε`). -/
noncomputable def realizedContacts (R : Representation G) (ε : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (R.RealizesHoriz)).card +
    (Finset.univ.filter (R.RealizesVert ε)).card

theorem realizedContacts_eq_card_add (R : Representation G) (ε : ℝ)
    [DecidablePred R.RealizesHoriz] [DecidablePred (R.RealizesVert ε)] :
    R.realizedContacts ε =
      (Finset.univ.filter R.RealizesHoriz).card +
        (Finset.univ.filter (R.RealizesVert ε)).card := by
  dsimp [realizedContacts]
  congr 1 <;> exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

theorem realizedContacts_le_numEdges (R : Representation G) (ε : ℝ) :
    R.realizedContacts ε ≤ G.numEdges := by
  classical
  dsimp [realizedContacts, LayeredGraph.numEdges]
  exact Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)

theorem realizesHoriz_shift_iff (R : Representation G) (c : ℝ) (e : G.HorizEdge) :
    (R.shift c).RealizesHoriz e ↔ R.RealizesHoriz e := by
  dsimp [RealizesHoriz, shift, rightX]
  constructor <;> intro h <;> linarith

theorem realizesVert_shift_iff (R : Representation G) (ε c : ℝ) (e : G.VertEdge) :
    (R.shift c).RealizesVert ε e ↔ R.RealizesVert ε e := by
  dsimp [RealizesVert, xOverlapLen, shift, rightX]
  have h1 : R.x (G.vertBot e) + c + G.vWidth (G.vertBot e) =
      R.x (G.vertBot e) + G.vWidth (G.vertBot e) + c := by ring
  have h2 : R.x (G.vertTop e) + c + G.vWidth (G.vertTop e) =
      R.x (G.vertTop e) + G.vWidth (G.vertTop e) + c := by ring
  rw [h1, h2, min_add_add_right, max_add_add_right]
  constructor <;> intro h <;> linarith

theorem realizedContacts_shift (R : Representation G) (ε c : ℝ) :
    (R.shift c).realizedContacts ε = R.realizedContacts ε := by
  classical
  dsimp [realizedContacts]
  congr 1
  · refine Finset.card_bij (fun e _ ↦ e) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨Finset.mem_univ _, (realizesHoriz_shift_iff R c e).1 he.2⟩
    · intro e he
      rw [Finset.mem_filter] at he
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, (realizesHoriz_shift_iff R c e).2 he.2⟩,
        rfl⟩
  · refine Finset.card_bij (fun e _ ↦ e) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨Finset.mem_univ _, (realizesVert_shift_iff R ε c e).1 he.2⟩
    · intro e he
      rw [Finset.mem_filter] at he
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, (realizesVert_shift_iff R ε c e).2 he.2⟩,
        rfl⟩

/-- A representation is *contact-maximal* (for minimum contact length `ε`) if it is valid and
maximizes the number of realized contacts among all valid representations (`main.tex:131, 203`). -/
def IsContactMaximal (R : Representation G) (ε : ℝ) : Prop :=
  R.IsValid ∧ ∀ R' : Representation G, R'.IsValid →
    R'.realizedContacts ε ≤ R.realizedContacts ε

theorem isContactMaximal_iff (R : Representation G) (ε : ℝ) :
    R.IsContactMaximal ε ↔
      R.IsValid ∧ ∀ R' : Representation G, R'.IsValid →
        R'.realizedContacts ε ≤ R.realizedContacts ε := by
  rfl

end Representation

end Papers.arxiv_2108_10711
