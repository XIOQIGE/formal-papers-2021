module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2108_07441.Defs
public import Papers.arxiv_2108_07441.ParabolicBridge
public import Papers.arxiv_2108_07441.PolygonDiagonal

import PaperLib.Combinatorics.StructuralDecomposition.PlanarCycle
import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
import PaperLib.Topology.JordanCurve.ThetaCurve.Basic
import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.JordanCurve.ThetaCurve.Planar
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Outer Face and Elementary Cells of Planar Grid Drawings

This module establishes the topological structure of any hyperbolic straight-line planar drawing of
the `n × n` grid graph `gridGraph n` (`n ≥ 3`):
- `gridGraph n` is 2-vertex-connected, so its parabolic image admits a simple outer cycle `C`;
- every non-outer elementary 4-cycle cell `Q_{a,b}` is empty and pairwise interior-disjoint;
- by three applications of the Theta-Curve Theorem (`IsThetaTriad.crosscut_trichotomy`), either
  `C` is an elementary 4-cycle (`|C| = 4`) or no interior vertex lies on `C` (`|C| ≤ 4(n - 1)`),
  so in all cases `|C| ≤ 4(n - 1)` and at least `(n - 2)^2 - 4` degree-4 interior vertices lie
  strictly inside `C`.

Used in `GridGraphs.lean` for Theorem 5 (`thm:grid`).
-/

open Set Metric UpperHalfPlane
open TauCeti
open ChenYuPlanar
open SimpleGraph (walkPath)

namespace Papers.arxiv_2108_07441

public section

/-! ### 1. Grid Adjacency, Straight-Line Grid Walks, and 2-Vertex-Connectivity -/

/-- Explicit adjacency characterization of `gridGraph n`. -/
theorem gridGraph_adj {n : ℕ} {p q : Fin n × Fin n} :
    (gridGraph n).Adj p q ↔
      (((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2) ∨
       (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val))) := by
  change (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n).Adj p q ↔ _
  simp only [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  tauto

private lemma mem_cycleEdgeSet_iff_local {V : Type*} {C : List V} {e : Sym2 V} :
    e ∈ cycleEdgeSet C ↔
      ∃ (i : ℕ) (hi : i < C.length),
        e = s(C[i], C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := Iff.rfl

/-- Horizontal walk along row `r` from `(r, c₁)` to `(r, c₂)` staying entirely in row `r`. -/
private def gridRowWalkInc (n : ℕ) (r : Fin n) :
    ∀ (d : ℕ) (c : ℕ) (h : c + d < n),
      (gridGraph n).Walk (r, ⟨c, by omega⟩) (r, ⟨c + d, h⟩)
  | 0, _, _ => .nil
  | d + 1, c, h =>
      @SimpleGraph.Walk.cons _ (gridGraph n)
        (r, ⟨c, by omega⟩) (r, ⟨c + 1, by omega⟩) (r, ⟨c + (d + 1), h⟩)
        (gridGraph_adj.mpr (Or.inr ⟨rfl, Or.inl rfl⟩))
        (SimpleGraph.Walk.copy (gridRowWalkInc n r d (c + 1) (by omega))
          rfl (by ext <;> simp; omega))

private lemma gridRowWalkInc_support (n : ℕ) (r : Fin n) :
    ∀ (d c : ℕ) (h : c + d < n) (v : Fin n × Fin n),
      v ∈ (gridRowWalkInc n r d c h).support → v.1 = r
  | 0, _, _, v, hv => by
      simp only [gridRowWalkInc, SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
      rw [hv]
  | d + 1, c, h, v, hv => by
      simp only [gridRowWalkInc, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · rfl
      · rw [SimpleGraph.Walk.support_copy] at hv'
        exact gridRowWalkInc_support n r d (c + 1) (by omega) v hv'

private def gridRowWalk (n : ℕ) (r c₁ c₂ : Fin n) : (gridGraph n).Walk (r, c₁) (r, c₂) :=
  if h : c₁.val ≤ c₂.val then
    (gridRowWalkInc n r (c₂.val - c₁.val) c₁.val (by have := c₂.isLt; omega)).copy
      (by ext <;> simp) (by ext <;> simp [Nat.add_sub_of_le h])
  else
    ((gridRowWalkInc n r (c₁.val - c₂.val) c₂.val (by have := c₁.isLt; omega)).copy
      (by ext <;> simp) (by ext <;> simp [Nat.add_sub_of_le (le_of_not_ge h)])).reverse

private lemma gridRowWalk_support {n : ℕ} (r c₁ c₂ : Fin n) {v : Fin n × Fin n}
    (hv : v ∈ (gridRowWalk n r c₁ c₂).support) : v.1 = r := by
  dsimp only [gridRowWalk] at hv
  split_ifs at hv with h
  · rw [SimpleGraph.Walk.support_copy] at hv
    exact gridRowWalkInc_support n r _ _ _ v hv
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at hv
    exact gridRowWalkInc_support n r _ _ _ v hv

/-- Vertical walk along column `c` from `(r₁, c)` to `(r₂, c)` staying entirely in column `c`. -/
private def gridColWalkInc (n : ℕ) (c : Fin n) :
    ∀ (d : ℕ) (r : ℕ) (h : r + d < n),
      (gridGraph n).Walk (⟨r, by omega⟩, c) (⟨r + d, h⟩, c)
  | 0, _, _ => .nil
  | d + 1, r, h =>
      @SimpleGraph.Walk.cons _ (gridGraph n)
        (⟨r, by omega⟩, c) (⟨r + 1, by omega⟩, c) (⟨r + (d + 1), h⟩, c)
        (gridGraph_adj.mpr (Or.inl ⟨Or.inl rfl, rfl⟩))
        (SimpleGraph.Walk.copy (gridColWalkInc n c d (r + 1) (by omega))
          rfl (by ext <;> simp; omega))

private lemma gridColWalkInc_support (n : ℕ) (c : Fin n) :
    ∀ (d r : ℕ) (h : r + d < n) (v : Fin n × Fin n),
      v ∈ (gridColWalkInc n c d r h).support → v.2 = c
  | 0, _, _, v, hv => by
      simp only [gridColWalkInc, SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
      rw [hv]
  | d + 1, r, h, v, hv => by
      simp only [gridColWalkInc, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · rfl
      · rw [SimpleGraph.Walk.support_copy] at hv'
        exact gridColWalkInc_support n c d (r + 1) (by omega) v hv'

private def gridColWalk (n : ℕ) (r₁ r₂ c : Fin n) : (gridGraph n).Walk (r₁, c) (r₂, c) :=
  if h : r₁.val ≤ r₂.val then
    (gridColWalkInc n c (r₂.val - r₁.val) r₁.val (by have := r₂.isLt; omega)).copy
      (by ext <;> simp) (by ext <;> simp [Nat.add_sub_of_le h])
  else
    ((gridColWalkInc n c (r₁.val - r₂.val) r₂.val (by have := r₁.isLt; omega)).copy
      (by ext <;> simp) (by ext <;> simp [Nat.add_sub_of_le (le_of_not_ge h)])).reverse

private lemma gridColWalk_support {n : ℕ} (r₁ r₂ c : Fin n) {v : Fin n × Fin n}
    (hv : v ∈ (gridColWalk n r₁ r₂ c).support) : v.2 = c := by
  dsimp only [gridColWalk] at hv
  split_ifs at hv with h
  · rw [SimpleGraph.Walk.support_copy] at hv
    exact gridColWalkInc_support n c _ _ _ v hv
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_copy] at hv
    exact gridColWalkInc_support n c _ _ _ v hv

/-- Lift a walk in `G` avoiding a forbidden set `S` into `G.induce Sᶜ`. -/
private def liftWalkAvoid {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v) (h : ∀ x ∈ p.support, x ∉ S),
      (G.induce Sᶜ).Walk ⟨u, h u p.start_mem_support⟩ ⟨v, h v p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ huv p, h =>
      @SimpleGraph.Walk.cons _ (G.induce Sᶜ)
        ⟨u, h u (List.mem_cons_self)⟩
        ⟨w, h w (List.mem_cons_of_mem _ p.start_mem_support)⟩
        ⟨_, h _ (List.mem_cons_of_mem _ p.end_mem_support)⟩
        huv
        (liftWalkAvoid p fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

/-- Helper: given any subset `A ⊆ Fin n` of size `≤ 2` and `3 ≤ n`, there exists `x : Fin n`
outside `A`. -/
private lemma exists_fin_notMem_pair {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    ∃ x : Fin n, x ≠ a ∧ x ≠ b := by
  have hlt : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    calc ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      _ < n := by omega
      _ = (Finset.univ : Finset (Fin n)).card := by simp
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨x, hx.1, hx.2⟩

/-- For `n ≥ 3`, `gridGraph n` is 2-vertex-connected. -/
theorem isVertexConnected_two_gridGraph {n : ℕ} (hn : 3 ≤ n) :
    (gridGraph n).IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have hcard : ENat.card (Fin n × Fin n) = (n * n : ℕ) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h9 : 3 ≤ n * n := by nlinarith
    exact_mod_cast h9
  · have hsub : s.Subsingleton := by
      rw [← Set.encard_le_one_iff_subsingleton]
      exact Order.le_of_lt_add_one (show s.encard < 1 + 1 from hs)
    -- Pick a target hub `(r, c)` whose row and column both avoid `s`.
    have hex_rc : ∃ r c : Fin n, ∀ z ∈ s, z.1 ≠ r ∧ z.2 ≠ c := by
      by_cases hne : s.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        obtain ⟨r, hr, _⟩ := exists_fin_notMem_pair hn z₀.1 z₀.1
        obtain ⟨c, hc, _⟩ := exists_fin_notMem_pair hn z₀.2 z₀.2
        exact ⟨r, c, fun z hz ↦ by rw [hsub hz hz₀]; exact ⟨hr.symm, hc.symm⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, fun _ hz ↦ (hne ▸ hz).elim⟩
    obtain ⟨r, c, hrc⟩ := hex_rc
    have hrc_not : (r, c) ∉ s := fun h ↦ (hrc (r, c) h).1 rfl
    have hreach_rc : ∀ u : ↥sᶜ, (gridGraph n |>.induce sᶜ).Reachable u ⟨(r, c), hrc_not⟩ := by
      intro ⟨u, hu⟩
      by_cases hu1 : ∀ z ∈ s, u.1 ≠ z.1
      · let p := (gridRowWalk n u.1 u.2 c).append (gridColWalk n u.1 r c)
        have havoid : ∀ x ∈ p.support, x ∉ s := by
          intro x hx hxs
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
          rcases hx with h1 | h2
          · exact hu1 x hxs (gridRowWalk_support _ _ _ h1).symm
          · exact (hrc x hxs).2 (gridColWalk_support _ _ _ (List.mem_of_mem_tail h2))
        exact ⟨liftWalkAvoid p havoid⟩
      · push Not at hu1
        obtain ⟨z₀, hz₀, hu1_eq⟩ := hu1
        have hu2 : ∀ z ∈ s, u.2 ≠ z.2 := by
          intro z hz heq
          rw [hsub hz hz₀] at heq
          exact hu (by convert hz₀ using 1; exact Prod.ext hu1_eq heq)
        let p := (gridColWalk n u.1 r u.2).append (gridRowWalk n r u.2 c)
        have havoid : ∀ x ∈ p.support, x ∉ s := by
          intro x hx hxs
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
          rcases hx with h1 | h2
          · exact hu2 x hxs (gridColWalk_support _ _ _ h1).symm
          · exact (hrc x hxs).1 (gridRowWalk_support _ _ _ (List.mem_of_mem_tail h2))
        exact ⟨liftWalkAvoid p havoid⟩
    intro u v
    exact (hreach_rc u).trans (hreach_rc v).symm

/-! ### 2. Elementary Grid 4-Cells and Disjoint Empty Interiors -/

/-- The 4-cycle vertex list of the elementary grid square at `(a, b) : Fin (n - 1) × Fin (n - 1)`.
-/
def gridCellList {n : ℕ} (hn : 3 ≤ n) (a b : Fin (n - 1)) : List (Fin n × Fin n) :=
  [(⟨a.val, by omega⟩, ⟨b.val, by omega⟩),
   (⟨a.val + 1, by omega⟩, ⟨b.val, by omega⟩),
   (⟨a.val + 1, by omega⟩, ⟨b.val + 1, by omega⟩),
   (⟨a.val, by omega⟩, ⟨b.val + 1, by omega⟩)]

/-- Membership characterization for `gridCellList`. -/
theorem mem_gridCellList_iff {n : ℕ} (hn : 3 ≤ n) {a b : Fin (n - 1)} {v : Fin n × Fin n} :
    v ∈ gridCellList hn a b ↔
      (v.1.val = a.val ∨ v.1.val = a.val + 1) ∧ (v.2.val = b.val ∨ v.2.val = b.val + 1) := by
  simp only [gridCellList, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff]
  omega

/-- Every elementary grid square is a simple 4-cycle of `gridGraph n`. -/
theorem isSimpleCycle_gridCellList {n : ℕ} (hn : 3 ≤ n) (a b : Fin (n - 1)) :
    IsSimpleCycle (gridGraph n) (gridCellList hn a b) := by
  refine ⟨?_, by simp [gridCellList], fun i hi ↦ ?_⟩
  · simp [gridCellList, Prod.ext_iff, Fin.ext_iff]
  · simp only [gridCellList, List.length_cons, List.length_nil] at hi ⊢
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;> (rw [gridGraph_adj]; simp)

/-- Removing an elementary 4-cell leaves `gridGraph n` connected (`n ≥ 3`). -/
private lemma exists_walk_avoiding_gridCell {n : ℕ} (hn : 3 ≤ n) (a b : Fin (n - 1))
    {u v : Fin n × Fin n} (hu : u ∉ gridCellList hn a b) (hv : v ∉ gridCellList hn a b) :
    ∃ p : (gridGraph n).Walk u v, ∀ x ∈ p.support, x ∉ gridCellList hn a b := by
  let a0 : Fin n := ⟨a.val, by omega⟩
  let a1 : Fin n := ⟨a.val + 1, by omega⟩
  let b0 : Fin n := ⟨b.val, by omega⟩
  let b1 : Fin n := ⟨b.val + 1, by omega⟩
  obtain ⟨r, hr0, hr1⟩ := exists_fin_notMem_pair hn a0 a1
  obtain ⟨c, hc0, hc1⟩ := exists_fin_notMem_pair hn b0 b1
  have hr_ne : r.val ≠ a.val ∧ r.val ≠ a.val + 1 :=
    ⟨fun h ↦ hr0 (Fin.ext h), fun h ↦ hr1 (Fin.ext h)⟩
  have hc_ne : c.val ≠ b.val ∧ c.val ≠ b.val + 1 :=
    ⟨fun h ↦ hc0 (Fin.ext h), fun h ↦ hc1 (Fin.ext h)⟩
  have hto_rc : ∀ w : Fin n × Fin n, w ∉ gridCellList hn a b →
      ∃ q : (gridGraph n).Walk w (r, c), ∀ x ∈ q.support, x ∉ gridCellList hn a b := by
    intro w hw
    rw [mem_gridCellList_iff] at hw
    by_cases hw1 : w.1.val = a.val ∨ w.1.val = a.val + 1
    · have hw2 : ¬ (w.2.val = b.val ∨ w.2.val = b.val + 1) := fun h ↦ hw ⟨hw1, h⟩
      refine ⟨(gridColWalk n w.1 r w.2).append (gridRowWalk n r w.2 c), fun x hx hxQ ↦ ?_⟩
      rw [mem_gridCellList_iff] at hxQ
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with h1 | h2
      · have hcol := gridColWalk_support _ _ _ h1
        exact hw2 (hcol ▸ hxQ.2)
      · have hrow := gridRowWalk_support _ _ _ (List.mem_of_mem_tail h2)
        rcases hxQ.1 with h | h <;> simp [hrow] at h <;> omega
    · refine ⟨(gridRowWalk n w.1 w.2 c).append (gridColWalk n w.1 r c), fun x hx hxQ ↦ ?_⟩
      rw [mem_gridCellList_iff] at hxQ
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
      rcases hx with h1 | h2
      · have hrow := gridRowWalk_support _ _ _ h1
        exact hw1 (hrow ▸ hxQ.1)
      · have hcol := gridColWalk_support _ _ _ (List.mem_of_mem_tail h2)
        rcases hxQ.2 with h | h <;> simp [hcol] at h <;> omega
  obtain ⟨p₁, hp₁⟩ := hto_rc u hu
  obtain ⟨p₂, hp₂⟩ := hto_rc v hv
  refine ⟨p₁.append p₂.reverse, fun x hx ↦ ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
  rcases hx with h1 | h2
  · exact hp₁ x h1
  · have h2' := List.mem_of_mem_tail h2
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2'
    exact hp₂ x h2'

/-- Every elementary 4-cell that omits at least one vertex of the outer cycle `C` has every non-cell
vertex in its `jordanOutside` (hence its `jordanInside` contains no grid vertex). -/
private lemma gridCell_nonmem_jordanOutside {n : ℕ} (hn : 3 ≤ n) {ν : Fin n × Fin n → ℂ}
    {γ : ∀ ⦃u v : Fin n × Fin n⦄, (gridGraph n).Adj u v → _root_.Path (ν u) (ν v)}
    {C : List (Fin n × Fin n)} (hOut : IsOuterCycleDrawing (gridGraph n) ν γ C)
    {a b : Fin (n - 1)} (hex_out : ∃ x ∈ C, x ∉ gridCellList hn a b) :
    ∀ w : Fin n × Fin n, w ∉ gridCellList hn a b →
      ν w ∈ jordanOutside (cycleCurve ν γ (gridCellList hn a b)) := by
  obtain ⟨x₀, hx₀C, hx₀Q⟩ := hex_out
  have hQ := isSimpleCycle_gridCellList hn a b
  have hx₀_out := hOut.mem_jordanOutside_of_mem_parentCycle_of_notMem hQ hx₀C hx₀Q
  intro w hw
  obtain ⟨p, hp⟩ := exists_walk_avoiding_gridCell hn a b hx₀Q hw
  exact ChenYuPlanar.IsPlanarDrawing.mem_jordanOutside_of_walk_avoiding hOut.drawing hQ p hx₀_out hp

/-- Any two distinct non-outer elementary 4-cells have disjoint `jordanInside` regions. -/
private lemma gridCell_disjoint_jordanInside {n : ℕ} (hn : 3 ≤ n) {ν : Fin n × Fin n → ℂ}
    {γ : ∀ ⦃u v : Fin n × Fin n⦄, (gridGraph n).Adj u v → _root_.Path (ν u) (ν v)}
    {C : List (Fin n × Fin n)} (hOut : IsOuterCycleDrawing (gridGraph n) ν γ C)
    {a₁ b₁ a₂ b₂ : Fin (n - 1)} (hne : (a₁, b₁) ≠ (a₂, b₂))
    (hout₁ : ∃ x ∈ C, x ∉ gridCellList hn a₁ b₁)
    (hout₂ : ∃ x ∈ C, x ∉ gridCellList hn a₂ b₂) :
    Disjoint (jordanInside (cycleCurve ν γ (gridCellList hn a₁ b₁)))
      (jordanInside (cycleCurve ν γ (gridCellList hn a₂ b₂))) := by
  set Q₁ := gridCellList hn a₁ b₁
  set Q₂ := gridCellList hn a₂ b₂
  have hQ₁ := isSimpleCycle_gridCellList hn a₁ b₁
  have hQ₂ := isSimpleCycle_gridCellList hn a₂ b₂
  have hJ₁ := IsPlanarDrawing.isJordanCurve_cycleCurve hOut.drawing hQ₁
  have hJ₂ := IsPlanarDrawing.isJordanCurve_cycleCurve hOut.drawing hQ₂
  have hno_vert₁ := gridCell_nonmem_jordanOutside hn hOut hout₁
  have hno_vert₂ := gridCell_nonmem_jordanOutside hn hOut hout₂
  -- No point of `cycleCurve Q₂` lies in `jordanInside (cycleCurve Q₁)`.
  have hdisj_c2_in1 : Disjoint (cycleCurve ν γ Q₂) (jordanInside (cycleCurve ν γ Q₁)) := by
    rw [Set.disjoint_left]
    intro z hz2 hz1
    rw [mem_cycleCurve_iff] at hz2
    obtain ⟨u, v, huv, he2, t, rfl⟩ := hz2
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : unitInterval)) (b := 1) t.2 with
      rfl | rfl | ht
    · rw [(γ huv).source] at hz1
      by_cases hu : u ∈ Q₁
      · exact (disjoint_jordanInside_self _).notMem_of_mem_left hz1 (hQ₁.vertex_mem_cycleCurve hu)
      · exact (disjoint_jordanInside_jordanOutside _).notMem_of_mem_left hz1 (hno_vert₁ u hu)
    · rw [(γ huv).target] at hz1
      by_cases hv : v ∈ Q₁
      · exact (disjoint_jordanInside_self _).notMem_of_mem_left hz1 (hQ₁.vertex_mem_cycleCurve hv)
      · exact (disjoint_jordanInside_jordanOutside _).notMem_of_mem_left hz1 (hno_vert₁ v hv)
    · by_cases he1 : s(u, v) ∈ cycleEdgeSet Q₁
      · exact (disjoint_jordanInside_self _).notMem_of_mem_left hz1
          (edge_range_subset_cycleCurve huv he1 (mem_range_self t))
      · -- Since `Q₁` is an induced 4-cycle of `gridGraph n`, some endpoint of `(u, v)` is `∉ Q₁`.
        have hex_not : u ∉ Q₁ ∨ v ∉ Q₁ := by
          by_contra hboth; push Not at hboth
          have huQ := (mem_gridCellList_iff hn).mp hboth.1
          have hvQ := (mem_gridCellList_iff hn).mp hboth.2
          have hadj := gridGraph_adj.mp huv
          apply he1
          -- Any grid edge between two vertices of `Q₁` is one of the 4 cycle edges of `Q₁`.
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hvQ.2 with hb | hb
            · refine ⟨0, by simp [Q₁, gridCellList], ?_⟩
              simp only [Q₁, gridCellList, List.length_cons, List.length_nil,
                List.getElem_cons_zero,
                List.getElem_cons_succ, Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff]
              omega
            · refine ⟨2, by simp [Q₁, gridCellList], ?_⟩
              simp only [Q₁, gridCellList, List.length_cons, List.length_nil,
                List.getElem_cons_zero,
                List.getElem_cons_succ, Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff]
              omega
          · rcases hvQ.1 with ha | ha
            · refine ⟨3, by simp [Q₁, gridCellList], ?_⟩
              simp [Q₁, gridCellList, Prod.ext_iff, Fin.ext_iff]
              omega
            · refine ⟨1, by simp [Q₁, gridCellList], ?_⟩
              simp [Q₁, gridCellList, Prod.ext_iff, Fin.ext_iff]
              omega
        have hioo_disj := IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hOut.drawing huv he1
        have hconn : IsPreconnected (γ huv '' Ioo (0 : unitInterval) 1) :=
          (isConnected_Ioo (by norm_num : (0 : unitInterval) < 1)).isPreconnected.image _
            (γ huv).continuous.continuousOn
        rcases hJ₁.subset_jordanInside_or_jordanOutside hconn hioo_disj with hin | hout
        · have hcl : range (γ huv) ⊆ filledHull (cycleCurve ν γ Q₁) := by
            rw [← hJ₁.closure_jordanInside]
            have hcl_ioo : closure (γ huv '' Ioo (0 : unitInterval) 1) ⊆
                closure (jordanInside (cycleCurve ν γ Q₁)) :=
              closure_mono hin
            have hcl_unit : closure (Ioo (0 : unitInterval) 1) = Set.univ := by
              rw [Set.eq_univ_iff_forall]
              intro s
              rw [mem_closure_iff_seq_limit]
              refine ⟨fun k ↦ ⟨((k : ℝ) + 1) / ((k : ℝ) + 2) * (s : ℝ) +
                  1 / (2 * ((k : ℝ) + 2)), ?_, ?_⟩, fun k ↦ ?_, ?_⟩
              · have hs0 : (0 : ℝ) ≤ s := s.2.1; positivity
              · have hs1 : (s : ℝ) ≤ 1 := s.2.2
                have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
                have hle : ((k : ℝ) + 1) / ((k : ℝ) + 2) * (s : ℝ) + 1 / (2 * ((k : ℝ) + 2)) ≤
                    ((k : ℝ) + 1) / ((k : ℝ) + 2) * 1 + 1 / (2 * ((k : ℝ) + 2)) := by
                  gcongr
                have h2 : ((k : ℝ) + 1) / ((k : ℝ) + 2) * 1 + 1 / (2 * ((k : ℝ) + 2)) ≤ 1 := by
                  field_simp [hk.ne']; linarith
                exact hle.trans h2
              · constructor
                · exact Subtype.mk_lt_mk.mpr (by have hs0 : (0 : ℝ) ≤ s := s.2.1; positivity)
                · exact Subtype.mk_lt_mk.mpr (by
                    have hs1 : (s : ℝ) ≤ 1 := s.2.2
                    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
                    have hle : ((k : ℝ) + 1) / ((k : ℝ) + 2) * (s : ℝ) + 1 / (2 * ((k : ℝ) + 2)) ≤
                        ((k : ℝ) + 1) / ((k : ℝ) + 2) * 1 + 1 / (2 * ((k : ℝ) + 2)) := by gcongr
                    have h2 : ((k : ℝ) + 1) / ((k : ℝ) + 2) * 1 + 1 / (2 * ((k : ℝ) + 2)) < 1 := by
                      field_simp [hk.ne']; linarith
                    exact hle.trans_lt h2)
              · rw [tendsto_subtype_rng]
                have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2))
                    Filter.atTop (nhds 0) := by
                  have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                    (Filter.tendsto_add_atTop_nat 1)
                  refine h0.congr fun k ↦ ?_
                  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
                  ring
                have h2 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2))
                    Filter.atTop (nhds 1) := by
                  have hsub : (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
                      (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) := by
                    ext k; have hk : (k : ℝ) + 2 ≠ 0 := by positivity
                    field_simp [hk]; ring
                  rw [hsub]; simpa using tendsto_const_nhds.sub h1
                have h3 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 * ((k : ℝ) + 2)))
                    Filter.atTop (nhds 0) := by
                  have hmul : (fun k : ℕ ↦ (1 : ℝ) / (2 * ((k : ℝ) + 2))) =
                      (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 2))) := by
                    ext k; have hk : (k : ℝ) + 2 ≠ 0 := by positivity
                    field_simp [hk]
                  rw [hmul]; simpa using tendsto_const_nhds.mul h1
                simpa using (h2.mul tendsto_const_nhds).add h3
            intro y hy
            rcases hy with ⟨s, rfl⟩
            have hs_cl : s ∈ closure (Ioo (0 : unitInterval) 1) := by rw [hcl_unit]; trivial
            exact hcl_ioo (image_closure_subset_closure_image (γ huv).continuous
              ⟨s, hs_cl, rfl⟩)
          rcases hex_not with hu_not | hv_not
          · exact mem_jordanOutside_iff.mp (hno_vert₁ u hu_not) (hcl (γ huv).source_mem_range)
          · exact mem_jordanOutside_iff.mp (hno_vert₁ v hv_not) (hcl (γ huv).target_mem_range)
        · exact (disjoint_jordanInside_jordanOutside _).notMem_of_mem_left hz1 (hout ⟨t, ht, rfl⟩)
  -- Since `jordanInside Q₁` is connected and disjoint from `cycleCurve Q₂`, either it lies inside
  -- `jordanOutside Q₂` (done!) or inside `jordanInside Q₂` (impossible since `Q₁` has a vertex
  -- outside `Q₂`).
  rcases hJ₂.subset_jordanInside_or_jordanOutside hJ₁.isConnected_jordanInside.isPreconnected
      hdisj_c2_in1.symm with hin | hout
  · exfalso
    have hfh_sub : filledHull (cycleCurve ν γ Q₁) ⊆ filledHull (cycleCurve ν γ Q₂) := by
      rw [← hJ₁.closure_jordanInside, ← hJ₂.closure_jordanInside]
      exact closure_mono hin
    -- Every vertex of `Q₁` lies in `filledHull Q₂`, hence in `Q₂`, contradicting `(a₁, b₁) ≠ (a₂,
    -- b₂)`.
    have hsub_v : ∀ w ∈ Q₁, w ∈ Q₂ := fun w hw ↦ by
      by_contra hw2
      exact mem_jordanOutside_iff.mp (hno_vert₂ w hw2)
        (hfh_sub (subset_filledHull (hQ₁.vertex_mem_cycleCurve hw)))
    have hv00 := (mem_gridCellList_iff hn).mp (hsub_v (⟨a₁.val, by omega⟩, ⟨b₁.val, by omega⟩)
      ((mem_gridCellList_iff hn).mpr ⟨Or.inl rfl, Or.inl rfl⟩))
    have hv11 := (mem_gridCellList_iff hn).mp (hsub_v (⟨a₁.val + 1, by omega⟩, ⟨b₁.val +
      1, by omega⟩)
      ((mem_gridCellList_iff hn).mpr ⟨Or.inr rfl, Or.inr rfl⟩))
    simp only at hv00 hv11
    exact hne (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · exact Set.disjoint_left.mpr fun z h1 h2 ↦
      (disjoint_jordanInside_jordanOutside _).notMem_of_mem_left h2 (hout h1)

/-! ### 3. Three-Step Theta-Curve Proof That Interior Vertices Avoid Non-Cell Outer Cycles -/

/-- Helper: in a planar drawing, if three internally vertex-disjoint and edge-disjoint paths
`P₁, γ_p, P₂ : G.Walk a b` have `P₁` containing a vertex outside `filledHull (P₂ ∪ γ_p)` and `P₂`
containing a vertex outside `filledHull (P₁ ∪ γ_p)`, then `γ_p` is the crosscut of `P₁ ∪ P₂` and
`filledHull (P₁ ∪ P₂) = filledHull (P₁ ∪ γ_p) ∪ filledHull (P₂ ∪ γ_p)`. -/
private lemma theta_crosscut_of_two_outside {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {a b : V} {P₁ γ_p P₂ : G.Walk a b}
    (hT : IsThetaTriad (walkPath γ P₁) (walkPath γ γ_p) (walkPath γ P₂))
    {z₁ z₂ : ℂ}
    (hz₁_mem : z₁ ∈ range (walkPath γ P₁))
    (hz₁_out : z₁ ∉ filledHull (range (walkPath γ P₂) ∪ range (walkPath γ γ_p)))
    (hz₂_mem : z₂ ∈ range (walkPath γ P₂))
    (hz₂_out : z₂ ∉ filledHull (range (walkPath γ P₁) ∪ range (walkPath γ γ_p))) :
    (walkPath γ γ_p '' Ioo (0 : unitInterval) 1 ⊆
      jordanInside (range (walkPath γ P₁) ∪ range (walkPath γ P₂))) ∧
    filledHull (range (walkPath γ P₁) ∪ range (walkPath γ P₂)) =
      filledHull (range (walkPath γ P₁) ∪ range (walkPath γ γ_p)) ∪
      filledHull (range (walkPath γ P₂) ∪ range (walkPath γ γ_p)) := by
  have hcross : walkPath γ γ_p '' Ioo (0 : unitInterval) 1 ⊆
      filledHull (range (walkPath γ P₁) ∪ range (walkPath γ P₂)) \
        (range (walkPath γ P₁) ∪ range (walkPath γ P₂)) := by
    rcases hT.crosscut_trichotomy with hmid | hright | hleft
    · exact hmid
    · exfalso
      have hfh := hT.symm₂₃.filledHull_eq_union_of_crosscut hright
      have hsub : range (walkPath γ P₂) ⊆
          filledHull (range (walkPath γ P₁) ∪ range (walkPath γ γ_p)) := by
        intro z hz
        rcases hz with ⟨t, rfl⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : unitInterval)) (b := 1) t.2 with
          rfl | rfl | ht
        · rw [(walkPath γ P₂).source]
          exact subset_filledHull (Or.inl (walkPath γ P₁).source_mem_range)
        · rw [(walkPath γ P₂).target]
          exact subset_filledHull (Or.inl (walkPath γ P₁).target_mem_range)
        · exact (hright ⟨t, ht, rfl⟩).1
      exact hz₂_out (hsub hz₂_mem)
    · exfalso
      have hsub : range (walkPath γ P₁) ⊆
          filledHull (range (walkPath γ P₂) ∪ range (walkPath γ γ_p)) := by
        intro z hz
        rcases hz with ⟨t, rfl⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : unitInterval)) (b := 1) t.2 with
          rfl | rfl | ht
        · rw [(walkPath γ P₁).source]
          exact subset_filledHull (Or.inl (walkPath γ P₂).source_mem_range)
        · rw [(walkPath γ P₁).target]
          exact subset_filledHull (Or.inl (walkPath γ P₂).target_mem_range)
        · have h1 := (hleft ⟨t, ht, rfl⟩).1
          rwa [Set.union_comm] at h1
      exact hz₁_out (hsub hz₁_mem)
  exact ⟨by rw [jordanInside_def]; exact hcross, hT.filledHull_eq_union_of_crosscut hcross⟩

/-- Helper: range of the union of two paths `P₁, P₂ : G.Walk a b` equals `cycleCurve` of the
simple cycle formed by `P₁.support.dropLast ++ P₂.reverse.support.dropLast`. -/
private lemma range_union_eq_cycleCurve {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {a b : V} {P₁ P₂ : G.Walk a b} {C : List V} (hC : IsSimpleCycle G C)
    (hE : ∀ e : Sym2 V, e ∈ cycleEdgeSet C ↔ e ∈ P₁.edges ∨ e ∈ P₂.edges) :
    range (walkPath γ P₁) ∪ range (walkPath γ P₂) = cycleCurve ν γ C := by
  ext z
  simp only [Set.mem_union, mem_range_walkPath_iff_edges hD, mem_cycleCurve_iff]
  constructor
  · rintro ((rfl | ⟨u, v, huv, he, hz⟩) | (rfl | ⟨u, v, huv, he, hz⟩))
    · have haC : a ∈ C := by
        have hlen : 0 < C.length := by have := hC.2.1; omega
        rcases P₁ with _ | ⟨hab, _⟩
        · -- If `P₁` is nil, `a = b`, and `C` has edges from `P₂` starting at `a`.
          rcases P₂ with _ | ⟨hab', _⟩
          · exfalso
            have he0 : s(C[0], C[1 % C.length]'(Nat.mod_lt _ hlen)) ∈ cycleEdgeSet C :=
              ⟨0, hlen, rfl⟩
            simpa using (hE _).mp he0
          · exact (mem_of_mem_cycleEdgeSet ((hE _).mpr (Or.inr (List.mem_cons_self ..)))).1
        · exact (mem_of_mem_cycleEdgeSet ((hE _).mpr (Or.inl (List.mem_cons_self ..)))).1
      exact mem_cycleCurve_iff.mp (hC.vertex_mem_cycleCurve haC)
    · exact ⟨u, v, huv, (hE _).mpr (Or.inl he), hz⟩
    · have haC : a ∈ C := by
        have hlen : 0 < C.length := by have := hC.2.1; omega
        rcases P₂ with _ | ⟨hab', _⟩
        · rcases P₁ with _ | ⟨hab, _⟩
          · exfalso
            have he0 : s(C[0], C[1 % C.length]'(Nat.mod_lt _ hlen)) ∈ cycleEdgeSet C :=
              ⟨0, hlen, rfl⟩
            simpa using (hE _).mp he0
          · exact (mem_of_mem_cycleEdgeSet ((hE _).mpr (Or.inl (List.mem_cons_self ..)))).1
        · exact (mem_of_mem_cycleEdgeSet ((hE _).mpr (Or.inr (List.mem_cons_self ..)))).1
      exact mem_cycleCurve_iff.mp (hC.vertex_mem_cycleCurve haC)
    · exact ⟨u, v, huv, (hE _).mpr (Or.inr he), hz⟩
  · rintro ⟨u, v, huv, he, hz⟩
    rcases (hE _).mp he with h1 | h2
    · exact Or.inl (Or.inr ⟨u, v, huv, h1, hz⟩)
    · exact Or.inr (Or.inr ⟨u, v, huv, h2, hz⟩)

/-- If every elementary 4-cell of `gridGraph n` omits at least one vertex of the outer cycle `C`,
then NO interior vertex `(i, j)` (`0 < i.val`, `i.val + 1 < n`, `0 < j.val`, `j.val + 1 < n`)
can lie on `C`. -/
private lemma interior_notMem_outer_of_all_cells_nonouter {n : ℕ} (hn : 3 ≤ n)
    {ν : Fin n × Fin n → ℂ}
    {γ : ∀ ⦃u v : Fin n × Fin n⦄, (gridGraph n).Adj u v → _root_.Path (ν u) (ν v)}
    {C : List (Fin n × Fin n)} (hOut : IsOuterCycleDrawing (gridGraph n) ν γ C)
    (hall : ∀ a b : Fin (n - 1), ∃ x ∈ C, x ∉ gridCellList hn a b)
    {i j : Fin n} (hi0 : 0 < i.val) (hi1 : i.val + 1 < n)
    (hj0 : 0 < j.val) (hj1 : j.val + 1 < n) :
    (i, j) ∉ C := by
  let im : Fin n := ⟨i.val - 1, by omega⟩
  let ip : Fin n := ⟨i.val + 1, hi1⟩
  let jm : Fin n := ⟨j.val - 1, by omega⟩
  let jp : Fin n := ⟨j.val + 1, hj1⟩
  -- The 9 vertices of the 2×2 block centered at `(i, j)`.
  let sw : Fin n × Fin n := (im, jm)
  let s_ : Fin n × Fin n := (i, jm)
  let se : Fin n × Fin n := (ip, jm)
  let w_ : Fin n × Fin n := (im, j)
  let o_ : Fin n × Fin n := (i, j)
  let e_ : Fin n × Fin n := (ip, j)
  let nw : Fin n × Fin n := (im, jp)
  let n_ : Fin n × Fin n := (i, jp)
  let ne_ : Fin n × Fin n := (ip, jp)
  -- Adjacencies inside the 2×2 block.
  have h_s_sw : (gridGraph n).Adj s_ sw :=
    gridGraph_adj.mpr (Or.inl ⟨Or.inr (by dsimp [s_, sw, im]; omega), rfl⟩)
  have h_sw_w : (gridGraph n).Adj sw w_ :=
    gridGraph_adj.mpr (Or.inr ⟨rfl, Or.inl (by dsimp [sw, w_, jm]; omega)⟩)
  have h_w_o : (gridGraph n).Adj w_ o_ :=
    gridGraph_adj.mpr (Or.inl ⟨Or.inl (by dsimp [w_, o_, im]; omega), rfl⟩)
  have h_s_o : (gridGraph n).Adj s_ o_ :=
    gridGraph_adj.mpr (Or.inr ⟨rfl, Or.inl (by dsimp [s_, o_, jm]; omega)⟩)
  have h_s_se : (gridGraph n).Adj s_ se := gridGraph_adj.mpr (Or.inl ⟨Or.inl rfl, rfl⟩)
  have h_se_e : (gridGraph n).Adj se e_ :=
    gridGraph_adj.mpr (Or.inr ⟨rfl, Or.inl (by dsimp [se, e_, jm]; omega)⟩)
  have h_e_o : (gridGraph n).Adj e_ o_ := gridGraph_adj.mpr (Or.inl ⟨Or.inr rfl, rfl⟩)
  have h_o_n : (gridGraph n).Adj o_ n_ := gridGraph_adj.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
  have h_w_nw : (gridGraph n).Adj w_ nw := gridGraph_adj.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
  have h_nw_n : (gridGraph n).Adj nw n_ :=
    gridGraph_adj.mpr (Or.inl ⟨Or.inl (by dsimp [nw, n_, im]; omega), rfl⟩)
  have h_e_ne : (gridGraph n).Adj e_ ne_ := gridGraph_adj.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
  have h_ne_n : (gridGraph n).Adj ne_ n_ := gridGraph_adj.mpr (Or.inl ⟨Or.inr rfl, rfl⟩)
  -- The 4 elementary cells around `(i, j)`.
  let aM : Fin (n - 1) := ⟨i.val - 1, by omega⟩
  let aP : Fin (n - 1) := ⟨i.val, by omega⟩
  let bM : Fin (n - 1) := ⟨j.val - 1, by omega⟩
  let bP : Fin (n - 1) := ⟨j.val, by omega⟩
  have houtSW := gridCell_nonmem_jordanOutside hn hOut (hall aM bM)
  have houtSE := gridCell_nonmem_jordanOutside hn hOut (hall aP bM)
  have houtNW := gridCell_nonmem_jordanOutside hn hOut (hall aM bP)
  have houtNE := gridCell_nonmem_jordanOutside hn hOut (hall aP bP)
  -- Step 1: bottom 2 cells `Q_SW` and `Q_SE` glue to `S_bot`.
  let P_sw : (gridGraph n).Walk s_ o_ := .cons h_s_sw (.cons h_sw_w (.cons h_w_o .nil))
  let P_so : (gridGraph n).Walk s_ o_ := .cons h_s_o .nil
  let P_se : (gridGraph n).Walk s_ o_ := .cons h_s_se (.cons h_se_e (.cons h_e_o .nil))
  have hT_bot : IsThetaTriad (walkPath γ P_sw) (walkPath γ P_so) (walkPath γ P_se) := by
    refine ChenYuPlanar.IsPlanarDrawing.isThetaTriad_of_paths hOut.drawing
      (by intro h; simp [s_, o_, jm, Prod.ext_iff, Fin.ext_iff] at h; omega)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [SimpleGraph.Walk.isPath_def]
      simp [P_sw, s_, sw, w_, o_, im, jm, Prod.ext_iff, Fin.ext_iff]; grind
    · rw [SimpleGraph.Walk.isPath_def]; simp [P_so, s_, o_, jm, Prod.ext_iff, Fin.ext_iff]; omega
    · rw [SimpleGraph.Walk.isPath_def]
      simp [P_se, s_, se, e_, o_, ip, jm, Prod.ext_iff, Fin.ext_iff]; grind
    · intro x _ h2; simpa [P_so] using h2
    · intro x h1 _; simpa [P_so] using h1
    · intro x h1 h2
      simp only [P_sw, P_se, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h | h <;>
        (simp [s_, sw, w_, o_, se, e_, im, ip, jm, Prod.ext_iff, Fin.ext_iff] at h ⊢) <;> grind
    · intro e h1 h2
      simp only [P_sw, P_so, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;>
        (simp [s_, sw, w_, o_, im, jm, Prod.ext_iff, Fin.ext_iff] at h2; grind)
    · intro e h1 h2
      simp only [P_so, P_se, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h2 with rfl | rfl | rfl <;>
        simp [s_, se, e_, o_, ip, jm, Prod.ext_iff, Fin.ext_iff] at h1
    · intro e h1 h2
      simp only [P_sw, P_se, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        simp [s_, sw, w_, o_, se, e_, im, ip, jm, Prod.ext_iff, Fin.ext_iff] at h
  have hSW_eq : range (walkPath γ P_sw) ∪ range (walkPath γ P_so) =
      cycleCurve ν γ (gridCellList hn aM bM) := by
    refine range_union_eq_cycleCurve hOut.drawing (isSimpleCycle_gridCellList hn aM bM) fun e ↦ ?_
    simp only [mem_cycleEdgeSet_iff_local, gridCellList, P_sw, P_so, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      List.length_cons, List.length_nil]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk4 with rfl | rfl | rfl | rfl <;>
        (simp [s_, sw, w_, o_, im, jm, aM, bM, Prod.ext_iff, Fin.ext_iff]; omega)
    · rintro ((rfl | rfl | rfl) | rfl)
      · exact ⟨0, by omega, by simp [s_, sw, im, jm, aM, bM, Prod.ext_iff, Fin.ext_iff]; omega⟩
      · exact ⟨3, by omega, by simp [sw, w_, im, jm, aM, bM, Prod.ext_iff, Fin.ext_iff]; omega⟩
      · exact ⟨2, by omega, by simp [w_, o_, im, aM, bM, Prod.ext_iff, Fin.ext_iff]; omega⟩
      · exact ⟨1, by omega, by simp [s_, o_, jm, aM, bM, Prod.ext_iff, Fin.ext_iff]; omega⟩
  have hSE_eq : range (walkPath γ P_se) ∪ range (walkPath γ P_so) =
      cycleCurve ν γ (gridCellList hn aP bM) := by
    refine range_union_eq_cycleCurve hOut.drawing (isSimpleCycle_gridCellList hn aP bM) fun e ↦ ?_
    simp only [mem_cycleEdgeSet_iff_local, gridCellList, P_se, P_so, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      List.length_cons, List.length_nil]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk4 with rfl | rfl | rfl | rfl
      · simp [s_, se, e_, o_, ip, jm, aP, bM, Prod.ext_iff, Fin.ext_iff]
      · simp [s_, se, e_, o_, ip, jm, aP, bM, Prod.ext_iff, Fin.ext_iff]; omega
      · simp [s_, se, e_, o_, ip, jm, aP, bM, Prod.ext_iff, Fin.ext_iff]; omega
      · simp [s_, se, e_, o_, ip, jm, aP, bM, Prod.ext_iff, Fin.ext_iff]; omega
    · rintro ((rfl | rfl | rfl) | rfl)
      · exact ⟨0, by omega, by simp [s_, se, ip, jm, aP, bM]⟩
      · exact ⟨1, by omega, by simp [se, e_, ip, jm, aP, bM, Prod.ext_iff, Fin.ext_iff]; omega⟩
      · exact ⟨2, by omega, by simp [e_, o_, ip, aP, bM, Prod.ext_iff, Fin.ext_iff]; omega⟩
      · exact ⟨3, by omega, by simp [s_, o_, jm, aP, bM, Prod.ext_iff, Fin.ext_iff]; omega⟩
  have hbot_fh : filledHull (range (walkPath γ P_sw) ∪ range (walkPath γ P_se)) =
      filledHull (cycleCurve ν γ (gridCellList hn aM bM)) ∪
      filledHull (cycleCurve ν γ (gridCellList hn aP bM)) := by
    have hsw_out : ν sw ∉ filledHull (range (walkPath γ P_se) ∪ range (walkPath γ P_so)) := by
      rw [hSE_eq]; exact mem_jordanOutside_iff.mp (houtSE sw (by
        rw [mem_gridCellList_iff]; simp [sw, im, jm, aP, bM]; omega))
    have hse_out : ν se ∉ filledHull (range (walkPath γ P_sw) ∪ range (walkPath γ P_so)) := by
      rw [hSW_eq]; exact mem_jordanOutside_iff.mp (houtSW se (by
        rw [mem_gridCellList_iff]; simp [se, ip, jm, aM, bM]; omega))
    have hres := (theta_crosscut_of_two_outside hT_bot
      (vertex_mem_range_walkPath hOut.drawing P_sw (by simp [P_sw])) hsw_out
      (vertex_mem_range_walkPath hOut.drawing P_se (by simp [P_se])) hse_out).2
    rw [hSW_eq, hSE_eq] at hres; exact hres
  -- Step 2: top 2 cells `Q_NW` and `Q_NE` glue to `S_top`.
  let P_nw : (gridGraph n).Walk o_ n_ := .cons h_w_o.symm (.cons h_w_nw (.cons h_nw_n .nil))
  let P_on : (gridGraph n).Walk o_ n_ := .cons h_o_n .nil
  let P_ne : (gridGraph n).Walk o_ n_ := .cons h_e_o.symm (.cons h_e_ne (.cons h_ne_n .nil))
  have hT_top : IsThetaTriad (walkPath γ P_nw) (walkPath γ P_on) (walkPath γ P_ne) := by
    refine ChenYuPlanar.IsPlanarDrawing.isThetaTriad_of_paths hOut.drawing
      (by intro h; simp [o_, n_, jp, Prod.ext_iff, Fin.ext_iff] at h)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [SimpleGraph.Walk.isPath_def]
      simp [P_nw, o_, w_, nw, n_, im, jp, Prod.ext_iff, Fin.ext_iff]; grind
    · rw [SimpleGraph.Walk.isPath_def]; simp [P_on, o_, n_, jp, Prod.ext_iff, Fin.ext_iff]
    · rw [SimpleGraph.Walk.isPath_def]
      simp [P_ne, o_, e_, ne_, n_, ip, jp, Prod.ext_iff, Fin.ext_iff]
    · intro x _ h2; simpa [P_on] using h2
    · intro x h1 _; simpa [P_on] using h1
    · intro x h1 h2
      simp only [P_nw, P_ne, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h | h <;>
        (simp [o_, w_, nw, n_, e_, ne_, im, ip, jp, Prod.ext_iff, Fin.ext_iff] at h ⊢) <;>
        grind
    · intro e h1 h2
      simp only [P_nw, P_on, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · simp [o_, w_, n_, im, jp, Prod.ext_iff, Fin.ext_iff] at h2
      · simp [o_, w_, nw, n_, im, jp, Prod.ext_iff, Fin.ext_iff] at h2; omega
      · simp [o_, nw, n_, im, jp, Prod.ext_iff, Fin.ext_iff] at h2
    · intro e h1 h2
      simp only [P_on, P_ne, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h2 with rfl | rfl | rfl <;>
        simp [o_, e_, ne_, n_, ip, jp, Prod.ext_iff, Fin.ext_iff] at h1
    · intro e h1 h2
      simp only [P_nw, P_ne, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        simp [o_, w_, nw, n_, e_, ne_, im, ip, jp, Prod.ext_iff, Fin.ext_iff] at h
  have hNW_eq : range (walkPath γ P_nw) ∪ range (walkPath γ P_on) =
      cycleCurve ν γ (gridCellList hn aM bP) := by
    refine range_union_eq_cycleCurve hOut.drawing (isSimpleCycle_gridCellList hn aM bP) fun e ↦ ?_
    simp only [mem_cycleEdgeSet_iff_local, gridCellList, P_nw, P_on, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      List.length_cons, List.length_nil]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk4 with rfl | rfl | rfl | rfl
      · simp [o_, w_, nw, n_, im, jp, aM, bP, Prod.ext_iff, Fin.ext_iff]; omega
      · simp [o_, w_, nw, n_, im, jp, aM, bP, Prod.ext_iff, Fin.ext_iff]; omega
      · simp [o_, w_, nw, n_, im, jp, aM, bP, Prod.ext_iff, Fin.ext_iff]; omega
      · simp [o_, w_, nw, n_, im, jp, aM, bP, Prod.ext_iff, Fin.ext_iff]
    · rintro ((rfl | rfl | rfl) | rfl)
      · exact ⟨0, by omega, by simp [o_, w_, im, aM, bP, Prod.ext_iff, Fin.ext_iff]; omega⟩
      · exact ⟨3, by omega, by simp [w_, nw, im, jp, aM, bP]⟩
      · exact ⟨2, by omega, by simp [nw, n_, im, jp, aM, bP, Prod.ext_iff, Fin.ext_iff]; omega⟩
      · exact ⟨1, by omega, by simp [o_, n_, jp, aM, bP, Prod.ext_iff, Fin.ext_iff]; omega⟩
  have hNE_eq : range (walkPath γ P_ne) ∪ range (walkPath γ P_on) =
      cycleCurve ν γ (gridCellList hn aP bP) := by
    refine range_union_eq_cycleCurve hOut.drawing (isSimpleCycle_gridCellList hn aP bP) fun e ↦ ?_
    simp only [mem_cycleEdgeSet_iff_local, gridCellList, P_ne, P_on, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      List.length_cons, List.length_nil]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk4 with rfl | rfl | rfl | rfl <;>
        simp [o_, e_, ne_, n_, ip, jp, aP, bP, Prod.ext_iff, Fin.ext_iff]
    · rintro ((rfl | rfl | rfl) | rfl)
      · exact ⟨0, by omega, by simp [o_, e_, ip, aP, bP]⟩
      · exact ⟨1, by omega, by simp [e_, ne_, ip, jp, aP, bP]⟩
      · exact ⟨2, by omega, by simp [ne_, n_, ip, jp, aP, bP]⟩
      · exact ⟨3, by omega, by simp [o_, n_, jp, aP, bP]⟩
  have htop_fh : filledHull (range (walkPath γ P_nw) ∪ range (walkPath γ P_ne)) =
      filledHull (cycleCurve ν γ (gridCellList hn aM bP)) ∪
      filledHull (cycleCurve ν γ (gridCellList hn aP bP)) := by
    have hnw_out : ν nw ∉ filledHull (range (walkPath γ P_ne) ∪ range (walkPath γ P_on)) := by
      rw [hNE_eq]; exact mem_jordanOutside_iff.mp (houtNE nw (by
        rw [mem_gridCellList_iff]; simp [nw, im, jp, aP, bP]; omega))
    have hne_out : ν ne_ ∉ filledHull (range (walkPath γ P_nw) ∪ range (walkPath γ P_on)) := by
      rw [hNW_eq]; exact mem_jordanOutside_iff.mp (houtNW ne_ (by
        rw [mem_gridCellList_iff]; simp [ne_, ip, jp, aM, bP]; omega))
    have hres := (theta_crosscut_of_two_outside hT_top
      (vertex_mem_range_walkPath hOut.drawing P_nw (by simp [P_nw])) hnw_out
      (vertex_mem_range_walkPath hOut.drawing P_ne (by simp [P_ne])) hne_out).2
    rw [hNW_eq, hNE_eq] at hres; exact hres
  -- Step 3: glue `S_bot` and `S_top` along the horizontal path `w_ → o_ → e_` into the 8-cycle
  -- `W_v`!
  let B_bot : (gridGraph n).Walk w_ e_ :=
    .cons h_sw_w.symm (.cons h_s_sw.symm (.cons h_s_se (.cons h_se_e .nil)))
  let B_mid : (gridGraph n).Walk w_ e_ := .cons h_w_o (.cons h_e_o.symm .nil)
  let B_top : (gridGraph n).Walk w_ e_ :=
    .cons h_w_nw (.cons h_nw_n (.cons h_ne_n.symm (.cons h_e_ne.symm .nil)))
  let tag : Fin n × Fin n → ℕ :=
    fun p ↦ (p.1.val + 1 - i.val) + 3 * (p.2.val + 1 - j.val)
  have htag_vals : tag sw = 0 ∧ tag s_ = 1 ∧ tag se = 2 ∧ tag w_ = 3 ∧ tag o_ = 4 ∧
      tag e_ = 5 ∧ tag nw = 6 ∧ tag n_ = 7 ∧ tag ne_ = 8 := by
    simp only [tag, sw, s_, se, w_, o_, e_, nw, n_, ne_, im, ip, jm, jp]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega⟩
  have hT_full : IsThetaTriad (walkPath γ B_bot) (walkPath γ B_mid) (walkPath γ B_top) := by
    refine ChenYuPlanar.IsPlanarDrawing.isThetaTriad_of_paths hOut.drawing
      (by intro h; have := congrArg tag h; omega)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [SimpleGraph.Walk.isPath_def]
      refine List.Nodup.of_map tag ?_
      simp only [B_bot, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.map_cons, List.map_nil, htag_vals]; decide
    · rw [SimpleGraph.Walk.isPath_def]
      refine List.Nodup.of_map tag ?_
      simp only [B_mid, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.map_cons, List.map_nil, htag_vals]; decide
    · rw [SimpleGraph.Walk.isPath_def]
      refine List.Nodup.of_map tag ?_
      simp only [B_top, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.map_cons, List.map_nil, htag_vals]; decide
    · intro x h1 h2
      simp only [B_bot, B_mid, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases h2 with h | h | h <;> (have := congrArg tag h; omega)
      · rcases h2 with h | h | h <;> (have := congrArg tag h; omega)
      · rcases h2 with h | h | h <;> (have := congrArg tag h; omega)
      · exact Or.inr rfl
    · intro x h1 h2
      simp only [B_mid, B_top, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases h2 with h | h | h | h | h <;> (have := congrArg tag h; omega)
      · exact Or.inr rfl
    · intro x h1 h2
      simp only [B_bot, B_top, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases h2 with h | h | h | h | h <;> (have := congrArg tag h; omega)
      · rcases h2 with h | h | h | h | h <;> (have := congrArg tag h; omega)
      · rcases h2 with h | h | h | h | h <;> (have := congrArg tag h; omega)
      · exact Or.inr rfl
    · intro e h1 h2
      have hlo : ∃ p ∈ e, p.2.val < j.val := by
        simp only [B_bot, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl
        · exact ⟨sw, by simp, by dsimp [sw, jm]; omega⟩
        · exact ⟨sw, by simp, by dsimp [sw, jm]; omega⟩
        · exact ⟨s_, by simp, by dsimp [s_, jm]; omega⟩
        · exact ⟨se, by simp, by dsimp [se, jm]; omega⟩
      have hge : ∀ p ∈ e, p.2.val = j.val := by
        simp only [B_mid, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;> intro p hp <;> simp only [Sym2.mem_iff] at hp <;>
          rcases hp with rfl | rfl <;> rfl
      obtain ⟨p, hp, hlt⟩ := hlo; linarith [hge p hp]
    · intro e h1 h2
      have hhi : ∃ p ∈ e, j.val < p.2.val := by
        simp only [B_top, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl
        · exact ⟨nw, by simp, by dsimp [nw, jp]; omega⟩
        · exact ⟨nw, by simp, by dsimp [nw, jp]; omega⟩
        · exact ⟨n_, by simp, by dsimp [n_, jp]; omega⟩
        · exact ⟨ne_, by simp, by dsimp [ne_, jp]; omega⟩
      have hge : ∀ p ∈ e, p.2.val = j.val := by
        simp only [B_mid, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> intro p hp <;> simp only [Sym2.mem_iff] at hp <;>
          rcases hp with rfl | rfl <;> rfl
      obtain ⟨p, hp, hgt⟩ := hhi; linarith [hge p hp]
    · intro e h1 h2
      have hlo : ∃ p ∈ e, p.2.val < j.val := by
        simp only [B_bot, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl
        · exact ⟨sw, by simp, by dsimp [sw, jm]; omega⟩
        · exact ⟨sw, by simp, by dsimp [sw, jm]; omega⟩
        · exact ⟨s_, by simp, by dsimp [s_, jm]; omega⟩
        · exact ⟨se, by simp, by dsimp [se, jm]; omega⟩
      have hge : ∀ p ∈ e, j.val ≤ p.2.val := by
        simp only [B_top, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl <;> intro p hp <;> simp only [Sym2.mem_iff] at hp <;>
          rcases hp with rfl | rfl <;> (dsimp [w_, nw, n_, ne_, e_, jp]; omega)
      obtain ⟨p, hp, hlt⟩ := hlo; linarith [hge p hp]
  -- Identify `B_bot ∪ B_mid = P_sw ∪ P_se` and `B_top ∪ B_mid = P_nw ∪ P_ne` by edge-set equality!
  have hSbot_eq : range (walkPath γ B_bot) ∪ range (walkPath γ B_mid) =
      range (walkPath γ P_sw) ∪ range (walkPath γ P_se) := by
    ext z
    simp only [Set.mem_union, mem_range_walkPath_iff_edges hOut.drawing]
    constructor
    · rintro ((rfl | ⟨u, v, huv, he, hz⟩) | (rfl | ⟨u, v, huv, he, hz⟩))
      · exact Or.inl ((mem_range_walkPath_iff_edges hOut.drawing P_sw).mp
          (vertex_mem_range_walkPath hOut.drawing P_sw (x := w_) (by simp [P_sw])))
      · simp only [B_bot, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with h | h | h | h
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [P_sw], hz⟩)
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [P_sw], hz⟩)
        · exact Or.inr (Or.inr ⟨u, v, huv, by rw [h]; simp [P_se], hz⟩)
        · exact Or.inr (Or.inr ⟨u, v, huv, by rw [h]; simp [P_se], hz⟩)
      · exact Or.inl ((mem_range_walkPath_iff_edges hOut.drawing P_sw).mp
          (vertex_mem_range_walkPath hOut.drawing P_sw (x := w_) (by simp [P_sw])))
      · simp only [B_mid, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with h | h
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h]; simp [P_sw], hz⟩)
        · exact Or.inr (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [P_se], hz⟩)
    · rintro ((rfl | ⟨u, v, huv, he, hz⟩) | (rfl | ⟨u, v, huv, he, hz⟩))
      · exact Or.inl ((mem_range_walkPath_iff_edges hOut.drawing B_bot).mp
          (vertex_mem_range_walkPath hOut.drawing B_bot (x := s_) (by simp [B_bot])))
      · simp only [P_sw, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with h | h | h
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [B_bot], hz⟩)
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [B_bot], hz⟩)
        · exact Or.inr (Or.inr ⟨u, v, huv, by rw [h]; simp [B_mid], hz⟩)
      · exact Or.inl ((mem_range_walkPath_iff_edges hOut.drawing B_bot).mp
          (vertex_mem_range_walkPath hOut.drawing B_bot (x := s_) (by simp [B_bot])))
      · simp only [P_se, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with h | h | h
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h]; simp [B_bot], hz⟩)
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h]; simp [B_bot], hz⟩)
        · exact Or.inr (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [B_mid], hz⟩)
  have hStop_eq : range (walkPath γ B_top) ∪ range (walkPath γ B_mid) =
      range (walkPath γ P_nw) ∪ range (walkPath γ P_ne) := by
    ext z
    simp only [Set.mem_union, mem_range_walkPath_iff_edges hOut.drawing]
    constructor
    · rintro ((rfl | ⟨u, v, huv, he, hz⟩) | (rfl | ⟨u, v, huv, he, hz⟩))
      · exact Or.inl ((mem_range_walkPath_iff_edges hOut.drawing P_nw).mp
          (vertex_mem_range_walkPath hOut.drawing P_nw (x := w_) (by simp [P_nw])))
      · simp only [B_top, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with h | h | h | h
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h]; simp [P_nw], hz⟩)
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h]; simp [P_nw], hz⟩)
        · exact Or.inr (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [P_ne], hz⟩)
        · exact Or.inr (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [P_ne], hz⟩)
      · exact Or.inl ((mem_range_walkPath_iff_edges hOut.drawing P_nw).mp
          (vertex_mem_range_walkPath hOut.drawing P_nw (x := w_) (by simp [P_nw])))
      · simp only [B_mid, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with h | h
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [P_nw], hz⟩)
        · exact Or.inr (Or.inr ⟨u, v, huv, by rw [h]; simp [P_ne], hz⟩)
    · rintro ((rfl | ⟨u, v, huv, he, hz⟩) | (rfl | ⟨u, v, huv, he, hz⟩))
      · exact Or.inr ((mem_range_walkPath_iff_edges hOut.drawing B_mid).mp
          (vertex_mem_range_walkPath hOut.drawing B_mid (x := o_) (by simp [B_mid])))
      · simp only [P_nw, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with h | h | h
        · exact Or.inr (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [B_mid], hz⟩)
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h]; simp [B_top], hz⟩)
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h]; simp [B_top], hz⟩)
      · exact Or.inr ((mem_range_walkPath_iff_edges hOut.drawing B_mid).mp
          (vertex_mem_range_walkPath hOut.drawing B_mid (x := o_) (by simp [B_mid])))
      · simp only [P_ne, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with h | h | h
        · exact Or.inr (Or.inr ⟨u, v, huv, by rw [h]; simp [B_mid], hz⟩)
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [B_top], hz⟩)
        · exact Or.inl (Or.inr ⟨u, v, huv, by rw [h, Sym2.eq_swap]; simp [B_top], hz⟩)
  have hs_out : ν s_ ∉ filledHull (range (walkPath γ B_top) ∪ range (walkPath γ B_mid)) := by
    rw [hStop_eq, htop_fh]
    rintro (h1 | h2)
    · exact mem_jordanOutside_iff.mp
        (houtNW s_ (by rw [mem_gridCellList_iff]; simp [s_, jm, aM, bP]; omega)) h1
    · exact mem_jordanOutside_iff.mp
        (houtNE s_ (by rw [mem_gridCellList_iff]; simp [s_, jm, aP, bP]; omega)) h2
  have hn_out : ν n_ ∉ filledHull (range (walkPath γ B_bot) ∪ range (walkPath γ B_mid)) := by
    rw [hSbot_eq, hbot_fh]
    rintro (h1 | h2)
    · exact mem_jordanOutside_iff.mp
        (houtSW n_ (by rw [mem_gridCellList_iff]; simp [n_, jp, aM, bM]; omega)) h1
    · exact mem_jordanOutside_iff.mp
        (houtSE n_ (by rw [mem_gridCellList_iff]; simp [n_, jp, aP, bM]; omega)) h2
  have hmid_in := (theta_crosscut_of_two_outside hT_full
    (vertex_mem_range_walkPath hOut.drawing B_bot (by simp [B_bot])) hs_out
    (vertex_mem_range_walkPath hOut.drawing B_top (by simp [B_top])) hn_out).1
  -- The 8-cycle `W_v = [w_, sw, s_, se, e_, ne_, n_, nw]` has `cycleCurve W_v = B_bot ∪ B_top`.
  let W_v : List (Fin n × Fin n) := [w_, sw, s_, se, e_, ne_, n_, nw]
  have hW_cycle : IsSimpleCycle (gridGraph n) W_v := by
    refine ⟨?_, by simp [W_v], fun k hk ↦ ?_⟩
    · refine List.Nodup.of_map tag ?_
      simp only [W_v, List.map_cons, List.map_nil, htag_vals]; decide
    · simp only [W_v, List.length_cons, List.length_nil] at hk ⊢
      have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_sw_w.symm
      · exact h_s_sw.symm
      · exact h_s_se
      · exact h_se_e
      · exact h_e_ne
      · exact h_ne_n
      · exact h_nw_n.symm
      · exact h_w_nw.symm
  have hW_eq : range (walkPath γ B_bot) ∪ range (walkPath γ B_top) = cycleCurve ν γ W_v := by
    refine range_union_eq_cycleCurve hOut.drawing hW_cycle fun e ↦ ?_
    simp only [mem_cycleEdgeSet_iff_local, W_v, B_bot, B_top, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      List.length_cons, List.length_nil]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl Sym2.eq_swap)
    · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl))
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨7, by omega, Sym2.eq_swap⟩
      · exact ⟨6, by omega, Sym2.eq_swap⟩
      · exact ⟨5, by omega, Sym2.eq_swap⟩
      · exact ⟨4, by omega, Sym2.eq_swap⟩
  -- `ν o_` lies on `walkPath γ B_mid '' Ioo 0 1 ⊆ jordanInside (cycleCurve W_v)`!
  have ho_in : ν o_ ∈ jordanInside (cycleCurve ν γ W_v) := by
    rw [← hW_eq]
    have ho_range : ν o_ ∈ range (walkPath γ B_mid) :=
      vertex_mem_range_walkPath hOut.drawing B_mid (by simp [B_mid])
    obtain ⟨t, ht⟩ := ho_range
    have ht_ioo : t ∈ Ioo (0 : unitInterval) 1 := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : unitInterval)) (b := 1) t.2 with
        rfl | rfl | h
      · rw [(walkPath γ B_mid).source] at ht
        have := hOut.drawing.injective_vertex ht
        simp [w_, o_, im, Prod.ext_iff, Fin.ext_iff] at this; omega
      · rw [(walkPath γ B_mid).target] at ht
        have := hOut.drawing.injective_vertex ht
        simp [e_, o_, ip, Prod.ext_iff, Fin.ext_iff] at this
      · exact h
    exact hmid_in ⟨t, ht_ioo, ht⟩
  intro hoC
  exact hOut.notMem_jordanInside_of_mem_parentCycle hW_cycle hoC ho_in

/-! ### 4. Main Export: Outer Polygon and Disjoint 4-Cells for Hyperbolic Grid Drawings -/

/-- A simple cycle `C` of `G` in a straight-line planar drawing `ν` induces a straight-line
drawing of `polyCycleGraph C.length` with the exact same boundary curve `polyCurve = cycleCurve`. -/
private lemma polyCurve_of_simpleCycle {V : Type*} {G : SimpleGraph V} {ν : V → ℂ}
    (hE : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {C : List V} (hC : IsSimpleCycle G C) :
    let m := C.length
    let hm : 3 ≤ m := hC.2.1
    let cVert : Fin m → V := fun i ↦ C[i.val]
    let P : Fin m → ℂ := fun i ↦ ν (cVert i)
    Function.Injective cVert ∧
    (∀ i j : Fin m, (polyCycleGraph m).Adj i j → G.Adj (cVert i) (cVert j)) ∧
    (polyCycleGraph m).IsPlanarDrawing P (fun u v _ ↦ _root_.Path.segment (P u) (P v)) ∧
    polyCurve hm P = cycleCurve (G := G) ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) C := by
  intro m hm cVert P
  have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
  have hinj : Function.Injective cVert := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hC.1).mp hij)
  have hadj : ∀ i j : Fin m, (polyCycleGraph m).Adj i j → G.Adj (cVert i) (cVert j) := by
    intro i j hij
    rcases (polyCycleGraph_adj.mp hij).2 with h1 | h2
    · have hj : j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
      rw [hj]; exact hC.2.2 i.val i.isLt
    · have hi : i = ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
      rw [hi]; exact (hC.2.2 j.val j.isLt).symm
  have hP : (polyCycleGraph m).IsPlanarDrawing P (fun u v _ ↦ _root_.Path.segment (P u) (P v)) := by
    rw [SimpleGraph.isPlanarDrawing_iff]
    refine ⟨hiff.1.comp hinj, fun u v huv ↦ hiff.2.1 (hadj u v huv),
      fun u v huv ↦ hiff.2.2.1 (hadj u v huv),
      fun u v huv w ↦ hiff.2.2.2.1 (hadj u v huv) (cVert w),
      fun u v u' v' huv hu'v' hne ↦ hiff.2.2.2.2 (hadj u v huv) (hadj u' v' hu'v') (by
        intro h; apply hne
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hinj h1, hinj h2]
        · rw [hinj h1, hinj h2, Sym2.eq_swap])⟩
  have hcurve : polyCurve hm P =
      cycleCurve (G := G) ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) C := by
    ext z
    rw [mem_polyCurve_iff hm, mem_cycleCurve_iff]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨cVert i, cVert ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
        hC.2.2 i.val i.isLt, ⟨i.val, i.isLt, rfl⟩, ?_⟩
      rw [_root_.Path.range_segment]; exact hi
    · rintro ⟨u, v, huv, ⟨k, hk, hsym⟩, hz⟩
      rw [_root_.Path.range_segment] at hz
      refine ⟨⟨k, hk⟩, ?_⟩
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz
      · rwa [segment_symm]
  exact ⟨hinj, hadj, hP, hcurve⟩

/-- **Outer polygon and cell decomposition of any hyperbolic planar grid drawing**:
for `3 ≤ n` and any straight-line planar hyperbolic drawing `p : Fin n × Fin n → ℍ` of
`gridGraph n`, its parabolic image `ν := parabolaMap ∘ p` has an outer simple `m`-gon
`cVert : Fin m → Fin n × Fin n` with `3 ≤ m ≤ 4 * (n - 1)` enclosing all vertices and edges of
`gridGraph n`, `(n - 1)^2 - 1` pairwise interior-disjoint elementary 4-cells inside the outer
polygon, and at least `(n - 2)^2 - 4` degree-4 interior vertices strictly inside `jordanInside`. -/
theorem exists_grid_outer_polygon {n : ℕ} (hn : 3 ≤ n) {p : Fin n × Fin n → ℍ}
    (hD : IsHyperbolicPlanarDrawing (gridGraph n) p) :
    let ν : Fin n × Fin n → ℂ := fun v ↦ parabolaMap (p v)
    ∃ (m : ℕ) (hm : 3 ≤ m) (cVert : Fin m → Fin n × Fin n)
      (cells : Fin ((n - 1) ^ 2 - 1) → Fin (n - 1) × Fin (n - 1)),
      m ≤ 4 * (n - 1) ∧
      Function.Injective cVert ∧
      (∀ i j : Fin m, (polyCycleGraph m).Adj i j → (gridGraph n).Adj (cVert i) (cVert j)) ∧
      (polyCycleGraph m).IsPlanarDrawing (ν ∘ cVert)
        (fun u v _ ↦ _root_.Path.segment (ν (cVert u)) (ν (cVert v))) ∧
      (∀ v : Fin n × Fin n, ν v ∈ filledHull (polyCurve hm (ν ∘ cVert))) ∧
      (∀ v : Fin n × Fin n, v ∉ Set.range cVert → ν v ∈ jordanInside (polyCurve hm (ν ∘ cVert))) ∧
      (∀ u v : Fin n × Fin n, (gridGraph n).Adj u v →
        segment ℝ (ν u) (ν v) ⊆ filledHull (polyCurve hm (ν ∘ cVert))) ∧
      Function.Injective cells ∧
      (∀ k : Fin ((n - 1) ^ 2 - 1),
        let Q := gridCellList hn (cells k).1 (cells k).2
        let qVert : Fin 4 → Fin n × Fin n := fun i ↦ Q[i.val]'(by simp [Q, gridCellList])
        (polyCycleGraph 4).IsPlanarDrawing (ν ∘ qVert)
          (fun u v _ ↦ _root_.Path.segment (ν (qVert u)) (ν (qVert v))) ∧
        (∀ i j : Fin 4, (polyCycleGraph 4).Adj i j → (gridGraph n).Adj (qVert i) (qVert j)) ∧
        jordanInside (polyCurve (by omega) (ν ∘ qVert)) ⊆ jordanInside (polyCurve hm (ν ∘ cVert))) ∧
      (Pairwise fun k₁ k₂ : Fin ((n - 1) ^ 2 - 1) ↦
        let Q₁ := gridCellList hn (cells k₁).1 (cells k₁).2
        let Q₂ := gridCellList hn (cells k₂).1 (cells k₂).2
        let q₁ : Fin 4 → Fin n × Fin n := fun i ↦ Q₁[i.val]'(by simp [Q₁, gridCellList])
        let q₂ : Fin 4 → Fin n × Fin n := fun i ↦ Q₂[i.val]'(by simp [Q₂, gridCellList])
        Disjoint (jordanInside (polyCurve (by omega) (ν ∘ q₁)))
          (jordanInside (polyCurve (by omega) (ν ∘ q₂)))) ∧
      ((n - 2) ^ 2 - 4 ≤
        (Finset.univ.filter fun v : Fin n × Fin n ↦
          0 < v.1.val ∧ v.1.val + 1 < n ∧ 0 < v.2.val ∧ v.2.val + 1 < n ∧
          v ∉ Set.range cVert).card) := by
  classical
  intro ν
  have hE : (gridGraph n).IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
    isHyperbolicPlanarDrawing_iff_parabola.mp hD
  obtain ⟨C, hOut⟩ := exists_isOuterCycleDrawing (isVertexConnected_two_gridGraph hn) hE
  obtain ⟨hcInj, hcAdj, hcDraw, hcCurve⟩ := polyCurve_of_simpleCycle hE hOut.cycle
  set m := C.length
  have hm : 3 ≤ m := hOut.cycle.2.1
  let cVert : Fin m → Fin n × Fin n := fun i ↦ C[i.val]
  have hrange_cVert : ∀ v : Fin n × Fin n, v ∈ Set.range cVert ↔ v ∈ C := fun v ↦ by
    constructor
    · rintro ⟨i, rfl⟩; exact List.getElem_mem i.isLt
    · intro hv; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv; exact ⟨⟨k, hk⟩, rfl⟩
  -- Non-outer cells: cells omitting at least one vertex of `C`.
  let nonOuter : Finset (Fin (n - 1) × Fin (n - 1)) :=
    Finset.univ.filter fun ab ↦ ∃ x ∈ C, x ∉ gridCellList hn ab.1 ab.2
  -- At most one elementary 4-cell can contain all vertices of `C` (since `C.length ≥ 3` and two
  -- distinct cells share at most 2 vertices!).
  have hcard_compl : (Finset.univ \ nonOuter).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro ab₁ ab₂ h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, nonOuter, Finset.mem_filter,
      not_exists, not_and, Classical.not_not] at h1 h2
    -- Every vertex of `C` belongs to both `Q₁` and `Q₂`, so `C.length ≤ (Q₁ ∩ Q₂).card`.
    by_contra hne
    have hsub : C.toFinset ⊆ (gridCellList hn ab₁.1 ab₁.2).toFinset ∩
        (gridCellList hn ab₂.1 ab₂.2).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (h1 x hx), List.mem_toFinset.mpr (h2 x hx)⟩
    have hcard_C : 3 ≤ C.toFinset.card := by
      rw [List.toFinset_card_of_nodup hOut.cycle.1]; exact hm
    have hinter_le2 : ((gridCellList hn ab₁.1 ab₁.2).toFinset ∩
        (gridCellList hn ab₂.1 ab₂.2).toFinset).card ≤ 2 := by
      -- Since `ab₁ ≠ ab₂`, either `ab₁.1 ≠ ab₂.1` or `ab₁.2 ≠ ab₂.2`; in either case at most 1
      -- coordinate value matches on that axis and at most 2 on the other!
      have hsub_prod : (gridCellList hn ab₁.1 ab₁.2).toFinset ∩
          (gridCellList hn ab₂.1 ab₂.2).toFinset ⊆
            (({⟨ab₁.1.val, by omega⟩, ⟨ab₁.1.val + 1, by omega⟩} : Finset (Fin n)) ∩
             ({⟨ab₂.1.val, by omega⟩, ⟨ab₂.1.val + 1, by omega⟩} : Finset (Fin n))) ×ˢ
            (({⟨ab₁.2.val, by omega⟩, ⟨ab₁.2.val + 1, by omega⟩} : Finset (Fin n)) ∩
             ({⟨ab₂.2.val, by omega⟩, ⟨ab₂.2.val + 1, by omega⟩} : Finset (Fin n))) := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨h1', h2'⟩
        rw [List.mem_toFinset, mem_gridCellList_iff] at h1' h2'
        simp only [Finset.mem_product, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff]
        exact ⟨⟨h1'.1, h2'.1⟩, ⟨h1'.2, h2'.2⟩⟩
      calc _ ≤ _ := Finset.card_le_card hsub_prod
        _ = _ * _ := Finset.card_product _ _
        _ ≤ 2 := by
          have ha_le : (({⟨ab₁.1.val, by omega⟩, ⟨ab₁.1.val + 1, by omega⟩} : Finset (Fin n)) ∩
              ({⟨ab₂.1.val, by omega⟩, ⟨ab₂.1.val + 1, by omega⟩} : Finset (Fin n))).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
          have hb_le : (({⟨ab₁.2.val, by omega⟩, ⟨ab₁.2.val + 1, by omega⟩} : Finset (Fin n)) ∩
              ({⟨ab₂.2.val, by omega⟩, ⟨ab₂.2.val + 1, by omega⟩} : Finset (Fin n))).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_le_two
          by_cases h1eq : ab₁.1 = ab₂.1
          · have h2ne : ab₁.2 ≠ ab₂.2 := fun h ↦ hne (Prod.ext h1eq h)
            have hb_le1 : (({⟨ab₁.2.val, by omega⟩, ⟨ab₁.2.val + 1, by omega⟩} : Finset (Fin n)) ∩
                ({⟨ab₂.2.val, by omega⟩, ⟨ab₂.2.val + 1, by omega⟩} : Finset (Fin n))).card ≤
                  1 := by
              rw [Finset.card_le_one_iff]
              intro x y hx hy
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                Fin.ext_iff] at hx hy
              have hval_ne : ab₁.2.val ≠ ab₂.2.val := fun h ↦ h2ne (Fin.ext h)
              exact Fin.ext (by omega)
            nlinarith
          · have ha_le1 : (({⟨ab₁.1.val, by omega⟩, ⟨ab₁.1.val + 1, by omega⟩} : Finset (Fin n)) ∩
                ({⟨ab₂.1.val, by omega⟩, ⟨ab₂.1.val + 1, by omega⟩} : Finset (Fin n))).card ≤
                  1 := by
              rw [Finset.card_le_one_iff]
              intro x y hx hy
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                Fin.ext_iff] at hx hy
              have hval_ne : ab₁.1.val ≠ ab₂.1.val := fun h ↦ h1eq (Fin.ext h)
              exact Fin.ext (by omega)
            nlinarith
    have := (Finset.card_le_card hsub).trans hinter_le2
    omega
  have hnonOuter_card : (n - 1) ^ 2 - 1 ≤ nonOuter.card := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ nonOuter)
    have huniv : (Finset.univ : Finset (Fin (n - 1) × Fin (n - 1))).card = (n - 1) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    rw [huniv] at hsdiff; omega
  -- Pick an injection `cells : Fin ((n - 1)^2 - 1) → Fin (n - 1) × Fin (n - 1)` into `nonOuter`.
  let eNon : Fin nonOuter.card ≃ nonOuter :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe nonOuter)).symm
  let cells : Fin ((n - 1) ^ 2 - 1) → Fin (n - 1) × Fin (n - 1) :=
    fun k ↦ (eNon ⟨k.val, lt_of_lt_of_le k.isLt hnonOuter_card⟩).1
  have hcells_inj : Function.Injective cells := fun k₁ k₂ h ↦ by
    have hsub : eNon ⟨k₁.val, lt_of_lt_of_le k₁.isLt hnonOuter_card⟩ =
        eNon ⟨k₂.val, lt_of_lt_of_le k₂.isLt hnonOuter_card⟩ := Subtype.ext h
    have := congrArg Fin.val (eNon.injective hsub)
    exact Fin.ext this
  have hcells_mem : ∀ k, ∃ x ∈ C, x ∉ gridCellList hn (cells k).1 (cells k).2 := fun k ↦
    (Finset.mem_filter.mp (eNon ⟨k.val, lt_of_lt_of_le k.isLt hnonOuter_card⟩).2).2
  -- Bound `m ≤ 4 * (n - 1)` and interior vertex count!
  let interiorSet : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun v : Fin n × Fin n ↦
      0 < v.1.val ∧ v.1.val + 1 < n ∧ 0 < v.2.val ∧ v.2.val + 1 < n
  have hinterior_card : interiorSet.card = (n - 2) ^ 2 := by
    let eInt : Fin (n - 2) × Fin (n - 2) ≃ interiorSet :=
      { toFun := fun ⟨x, y⟩ ↦ ⟨(⟨x.val + 1, by omega⟩, ⟨y.val + 1, by omega⟩), by
          simp only [interiorSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
        invFun := fun ⟨v, hv⟩ ↦ by
          simp only [interiorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact (⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩)
        left_inv := fun ⟨x, y⟩ ↦ by ext <;> simp
        right_inv := fun ⟨v, hv⟩ ↦ by
          simp only [interiorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          ext <;> simp <;> omega }
    rw [← Fintype.card_coe, ← Fintype.card_congr eInt, Fintype.card_prod, Fintype.card_fin, sq]
  have hm_and_int : m ≤ 4 * (n - 1) ∧
      (n - 2) ^ 2 - 4 ≤
        (Finset.univ.filter fun v : Fin n × Fin n ↦
          0 < v.1.val ∧ v.1.val + 1 < n ∧ 0 < v.2.val ∧ v.2.val + 1 < n ∧
          v ∉ Set.range cVert).card := by
    by_cases hall : ∀ a b : Fin (n - 1), ∃ x ∈ C, x ∉ gridCellList hn a b
    · -- Case 2: no cell contains `C`, so NO interior vertex lies on `C`!
      have hno_int : ∀ v ∈ interiorSet, v ∉ C := by
        intro v hv
        simp only [interiorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact interior_notMem_outer_of_all_cells_nonouter hn hOut hall hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
      have hC_sub : C.toFinset ⊆ Finset.univ \ interiorSet := by
        intro v hv
        rw [List.mem_toFinset] at hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi ↦ hno_int v hi hv⟩
      have hm_le : m ≤ 4 * (n - 1) := by
        have h1 : m = C.toFinset.card := (List.toFinset_card_of_nodup hOut.cycle.1).symm
        have h2 := Finset.card_le_card hC_sub
        have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ interiorSet)
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hinterior_card] at h3
        have hsq : n * n = (n - 2) ^ 2 + 4 * (n - 1) := by
          zify [show 2 ≤ n by omega, show 1 ≤ n by omega]; ring
        omega
      have hint_eq : (Finset.univ.filter fun v : Fin n × Fin n ↦
          0 < v.1.val ∧ v.1.val + 1 < n ∧ 0 < v.2.val ∧ v.2.val + 1 < n ∧
          v ∉ Set.range cVert) = interiorSet := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, interiorSet, hrange_cVert]
        constructor
        · rintro ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨h1, h2, h3, h4, hno_int v (by simp [interiorSet, h1, h2, h3, h4])⟩
      rw [hint_eq, hinterior_card]
      exact ⟨hm_le, by omega⟩
    · -- Case 1: some cell `Q_{a,b}` contains all of `C`, so `m ≤ 4 ≤ 4 * (n - 1)`!
      push Not at hall
      obtain ⟨a₀, b₀, hC_sub_Q⟩ := hall
      have hm_le4 : m ≤ 4 := by
        have hsub : C.toFinset ⊆ (gridCellList hn a₀ b₀).toFinset := fun v hv ↦
          List.mem_toFinset.mpr (hC_sub_Q v (List.mem_toFinset.mp hv))
        have h1 : m = C.toFinset.card := (List.toFinset_card_of_nodup hOut.cycle.1).symm
        have h2 : (gridCellList hn a₀ b₀).toFinset.card ≤ 4 :=
          (List.toFinset_card_le _).trans (by simp [gridCellList])
        exact h1 ▸ (Finset.card_le_card hsub).trans h2
      have hflt_eq : (Finset.univ.filter fun v : Fin n × Fin n ↦
          0 < v.1.val ∧ v.1.val + 1 < n ∧ 0 < v.2.val ∧ v.2.val + 1 < n ∧
          v ∉ Set.range cVert) = interiorSet \ C.toFinset := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, interiorSet,
          List.mem_toFinset, hrange_cVert]
        tauto
      rw [hflt_eq]
      have hcard_ge : (n - 2) ^ 2 - 4 ≤ (interiorSet \ C.toFinset).card := by
        have h1 := Finset.card_sdiff_add_card_inter interiorSet C.toFinset
        have h2 : (interiorSet ∩ C.toFinset).card ≤ 4 :=
          (Finset.card_le_card Finset.inter_subset_right).trans
            ((List.toFinset_card_of_nodup hOut.cycle.1).le.trans hm_le4)
        rw [hinterior_card] at h1; omega
      exact ⟨by omega, hcard_ge⟩
  have hcCurve' : polyCurve hm (ν ∘ cVert) =
      cycleCurve (G := gridGraph n) ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) C := hcCurve
  refine ⟨m, hm, cVert, cells, hm_and_int.1, hcInj, hcAdj, hcDraw, ?_, ?_, ?_, hcells_inj, ?_, ?_,
    hm_and_int.2⟩
  · intro v; rw [hcCurve']; exact hOut.vertex_mem_filledHull v
  · intro v hv; rw [hcCurve']
    exact hOut.vertex_mem_jordanInside_of_notMem (mt (hrange_cVert v).mpr hv)
  · intro u v huv; rw [hcCurve', ← _root_.Path.range_segment]
    exact hOut.edge_subset_filledHull huv
  · intro k
    set Q := gridCellList hn (cells k).1 (cells k).2
    have hQ := isSimpleCycle_gridCellList hn (cells k).1 (cells k).2
    obtain ⟨_, hqAdj, hqDraw, hqCurve⟩ := polyCurve_of_simpleCycle hE hQ
    have hlenQ : (gridCellList hn (cells k).1 (cells k).2).length = 4 := by simp [gridCellList]
    -- Convert `polyCurve` from `Fin Q.length` to `Fin 4`.
    have hpoly_eq : polyCurve (by omega : 3 ≤ 4)
        (ν ∘ fun i : Fin 4 ↦ Q[i.val]'(by simp [Q, gridCellList])) =
        cycleCurve (G := gridGraph n) ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) Q := by
      rw [← hqCurve]; ext z; simp only [mem_polyCurve_iff]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨⟨i.val, by rw [hlenQ]; exact i.isLt⟩, by simpa [Q, hlenQ] using hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨⟨i.val, by rw [← hlenQ]; exact i.isLt⟩, by simpa [Q, hlenQ] using hi⟩
    refine ⟨?_, ?_, ?_⟩
    · let hIso : polyCycleGraph 4 ≃g
          polyCycleGraph (gridCellList hn (cells k).1 (cells k).2).length :=
        { toEquiv := finCongr hlenQ.symm
          map_rel_iff' := fun {a b} ↦ by simp [polyCycleGraph_adj, hlenQ] }
      have h1 := hqDraw.comap_copy hIso.toCopy
      simpa [Function.comp_def, hIso, finCongr, Q] using h1
    · intro i j hij
      exact hqAdj ⟨i.val, by rw [hlenQ]; exact i.isLt⟩ ⟨j.val, by rw [hlenQ]; exact j.isLt⟩
        (by rw [polyCycleGraph_adj] at hij ⊢; simpa [hlenQ, Fin.ext_iff] using hij)
    · rw [hpoly_eq, hcCurve']
      have hC_sub : cycleCurve (G := gridGraph n) ν
          (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) Q ⊆
          filledHull (cycleCurve (G := gridGraph n) ν
            (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) C) := by
        intro z hz; rw [mem_cycleCurve_iff] at hz
        obtain ⟨u, v, huv, _, hzuv⟩ := hz
        exact hOut.edge_subset_filledHull huv hzuv
      have hfh_sub := subset_filledHull_iff.mp hC_sub
      rw [← hOut.isJordanCurve.interior_closure_jordanInside,
        hOut.isJordanCurve.closure_jordanInside]
      exact interior_maximal ((jordanInside_subset_filledHull _).trans hfh_sub)
        (IsPlanarDrawing.isJordanCurve_cycleCurve hOut.drawing hQ).isOpen_jordanInside
  · intro k₁ k₂ hne
    dsimp only
    set Q₁ := gridCellList hn (cells k₁).1 (cells k₁).2
    set Q₂ := gridCellList hn (cells k₂).1 (cells k₂).2
    have hQ₁ := isSimpleCycle_gridCellList hn (cells k₁).1 (cells k₁).2
    have hQ₂ := isSimpleCycle_gridCellList hn (cells k₂).1 (cells k₂).2
    have hpoly1 : polyCurve (by omega : 3 ≤ 4)
        (ν ∘ fun i : Fin 4 ↦ Q₁[i.val]'(by simp [Q₁, gridCellList])) =
        cycleCurve (G := gridGraph n) ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) Q₁ := by
      have hq := (polyCurve_of_simpleCycle hE hQ₁).2.2.2
      have hlen : (gridCellList hn (cells k₁).1 (cells k₁).2).length = 4 := by simp [gridCellList]
      rw [← hq]; ext z; simp only [mem_polyCurve_iff]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨⟨i.val, by rw [hlen]; exact i.isLt⟩, by simpa [Q₁, hlen] using hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨⟨i.val, by rw [← hlen]; exact i.isLt⟩, by simpa [Q₁, hlen] using hi⟩
    have hpoly2 : polyCurve (by omega : 3 ≤ 4)
        (ν ∘ fun i : Fin 4 ↦ Q₂[i.val]'(by simp [Q₂, gridCellList])) =
        cycleCurve (G := gridGraph n) ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) Q₂ := by
      have hq := (polyCurve_of_simpleCycle hE hQ₂).2.2.2
      have hlen : (gridCellList hn (cells k₂).1 (cells k₂).2).length = 4 := by simp [gridCellList]
      rw [← hq]; ext z; simp only [mem_polyCurve_iff]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨⟨i.val, by rw [hlen]; exact i.isLt⟩, by simpa [Q₂, hlen] using hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨⟨i.val, by rw [← hlen]; exact i.isLt⟩, by simpa [Q₂, hlen] using hi⟩
    rw [hpoly1, hpoly2]
    exact gridCell_disjoint_jordanInside hn hOut (hcells_inj.ne hne)
      (hcells_mem k₁) (hcells_mem k₂)

end

end Papers.arxiv_2108_07441
