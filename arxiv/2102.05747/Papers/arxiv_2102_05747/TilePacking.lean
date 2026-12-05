module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Matthew Maat, "A better
   lower bound for Lower-Left Anchored Rectangle Packing", arXiv:2102.05747,
   https://arxiv.org/abs/2102.05747. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05747.Staircase

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Real

/-!
# The `TilePacking` Algorithm and Dumitrescu–Tóth Lemmas

This module formalizes the `TilePacking` tiling of Section 2 (`main.tex:228-253`), its exact
staircase decomposition, and the three foundational lemmas from Dumitrescu and Tóth (2015) recalled
in `arXiv:2102.05747` (all proved unconditionally under standard Lean axioms):

- `lemma_tilepacking` (``, `main.tex:249-253`): for every `p ∈ S`,
  `GreedyPacking` adds an anchored rectangle of area at least that added by `TilePacking`.
- `lemma_DT3_1` (``, `main.tex:358-363`): any `β`-tile with height `h` and width
  `w` satisfies `area(t) < (β / exp (β - 1)) * h * w`.
- `lemma_DT3_3_delta` / `lemma_DT3_3_gamma` (``, `main.tex:503-506`): for every
  `i`, the interiors of `Δ_i` and `Γ_i` are disjoint from `S`.

## Main definitions

- `quadrant`, `tileSet`, `tileArea`, `rightRayEnd`, `upRayEnd`, `tileCeiling`.
- `tileStaircase`: explicit `Staircase` decomposition of every positive-area tile.
- `IsTilePacking`, `tileMaxRectArea`, `IsBetaTile`.
- `deltaTriangle`, `gammaTriangle`: the support triangles `Δ_i` and `Γ_i`.
-/

namespace Papers.arxiv_2102_05747

open MeasureTheory Set

public section

/-! ### Exact Quadrant-Difference Tiling for `TilePacking` -/

/-- The half-open upper-right quadrant `[p.1, 1) × [p.2, 1)` inside `[0, 1)^2`. -/
@[expose] def quadrant (p : ℝ × ℝ) : Set (ℝ × ℝ) := Ico p.1 1 ×ˢ Ico p.2 1

/-- Membership characterization for the half-open upper-right quadrant `[p.1, 1) × [p.2, 1)`. -/
theorem mem_quadrant_iff (p q : ℝ × ℝ) :
    q ∈ quadrant p ↔ (p.1 ≤ q.1 ∧ q.1 < 1) ∧ (p.2 ≤ q.2 ∧ q.2 < 1) :=
  Iff.rfl

/-- The half-open unit square `[0, 1) × [0, 1)`. -/
@[expose] def unitSquareHO : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1

/-- The half-open tile `t_k` assigned to `order[k]` by the `TilePacking` ray-casting algorithm
(Section 2, `main.tex:228-237`), equivalently given by subtracting earlier upper-right quadrants. -/
def tileSet (order : List (ℝ × ℝ)) (k : Fin order.length) : Set (ℝ × ℝ) :=
  quadrant order[k.1] \ ⋃ (j : Fin order.length) (_ : j.1 < k.1), quadrant order[j.1]

/-- The 2D Lebesgue area of `tileSet order k`. -/
noncomputable def tileArea (order : List (ℝ × ℝ)) (k : Fin order.length) : ℝ :=
  (volume (tileSet order k)).toReal

/-- Measurability of `quadrant p`. -/
@[measurability] theorem measurableSet_quadrant (p : ℝ × ℝ) : MeasurableSet (quadrant p) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- Measurability of `tileSet order k`. -/
@[measurability] theorem measurableSet_tileSet (order : List (ℝ × ℝ)) (k : Fin order.length) :
    MeasurableSet (tileSet order k) :=
  (measurableSet_quadrant _).diff
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_quadrant _)

/-- Tiles of distinct indices in `order` are pairwise disjoint. -/
theorem tileSet_pairwise_disjoint (order : List (ℝ × ℝ)) :
    Pairwise (fun i j : Fin order.length ↦ Disjoint (tileSet order i) (tileSet order j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro q hqi hqj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact hqj.2 (mem_iUnion₂.mpr ⟨i, hlt, hqi.1⟩)
  · exact hqi.2 (mem_iUnion₂.mpr ⟨j, hlt, hqj.1⟩)

/-- Every tile lies inside `unitSquareHO = [0, 1)^2`. -/
theorem tileSet_subset_unitSquareHO {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsPointOrder S order) (k : Fin order.length) :
    tileSet order k ⊆ unitSquareHO := by
  intro q hq
  have hpU := S.subset_unitSquare order[k.1] (hord.getElem_mem k.2)
  rw [mem_unitSquare_iff] at hpU
  exact ⟨⟨le_trans hpU.1.1 hq.1.1.1, hq.1.1.2⟩, ⟨le_trans hpU.2.1 hq.1.2.1, hq.1.2.2⟩⟩

/-- The tiles partition the half-open unit square `[0, 1)^2`. -/
theorem iUnion_tileSet_eq_unitSquareHO {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsPointOrder S order) :
    (⋃ k : Fin order.length, tileSet order k) = unitSquareHO := by
  ext q
  constructor
  · intro hq
    rcases mem_iUnion.mp hq with ⟨k, hk⟩
    exact tileSet_subset_unitSquareHO hord k hk
  · intro hq
    classical
    obtain ⟨k0, hk0, hget0⟩ := List.getElem_of_mem ((hord.mem_iff (0, 0)).mpr S.origin_mem)
    have hq_quad0 : q ∈ quadrant order[k0] := by
      rw [hget0]
      exact hq
    have hex : ∃ n : ℕ, ∃ hn : n < order.length, q ∈ quadrant order[n] :=
      ⟨k0, hk0, hq_quad0⟩
    let n := Nat.find hex
    obtain ⟨hn_lt, hq_in⟩ := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨⟨n, hn_lt⟩, hq_in, ?_⟩
    intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨j, hjk, hqj⟩
    exact Nat.find_min hex hjk ⟨j.2, hqj⟩

/-- The sum of the areas of all tiles equals `1`. -/
theorem sum_tileArea_eq_one {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsPointOrder S order) :
    ∑ k : Fin order.length, tileArea order k = 1 := by
  have hunion : volume (⋃ k : Fin order.length, tileSet order k) =
      ∑ k : Fin order.length, volume (tileSet order k) := by
    rw [measure_iUnion (tileSet_pairwise_disjoint order) (measurableSet_tileSet order),
      tsum_fintype]
  have hvolU : volume unitSquareHO = 1 := by
    rw [unitSquareHO, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    norm_num
  rw [iUnion_tileSet_eq_unitSquareHO hord, hvolU] at hunion
  have hfin : ∀ k : Fin order.length, volume (tileSet order k) ≠ ⊤ := fun k ↦ by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← hvolU]
    exact measure_mono (tileSet_subset_unitSquareHO hord k)
  unfold tileArea
  rw [← ENNReal.toReal_sum (fun k _ ↦ hfin k), ← hunion]
  simp

/-- Every tile has nonnegative area. -/
theorem tileArea_nonneg (order : List (ℝ × ℝ)) (k : Fin order.length) :
    0 ≤ tileArea order k :=
  ENNReal.toReal_nonneg

/-! ### Explicit Ray Endpoints and Tile Ceiling Function -/

/-- The x-coordinate where the rightward ray from `order[k]` stops (either `1` or the x-coordinate
of the closest earlier point with `y_j ≤ y_k`). -/
noncomputable def rightRayEnd (order : List (ℝ × ℝ)) (k : Fin order.length) : ℝ := by
  classical
  exact (insert (1 : ℝ) ((Finset.univ.filter fun j : Fin order.length ↦
      j.1 < k.1 ∧ order[j.1].2 ≤ order[k.1].2).image fun j ↦ order[j.1].1)).min'
    (Finset.insert_nonempty 1 _)

/-- The y-coordinate where the upward ray from `order[k]` stops (either `1` or the y-coordinate
of the closest earlier point with `x_j ≤ x_k`). -/
noncomputable def upRayEnd (order : List (ℝ × ℝ)) (k : Fin order.length) : ℝ := by
  classical
  exact (insert (1 : ℝ) ((Finset.univ.filter fun j : Fin order.length ↦
      j.1 < k.1 ∧ order[j.1].1 ≤ order[k.1].1).image fun j ↦ order[j.1].2)).min'
    (Finset.insert_nonempty 1 _)

/-- The upper staircase ceiling height `h_k(x)` of tile `k` at x-coordinate `x`. -/
noncomputable def tileCeiling (order : List (ℝ × ℝ)) (k : Fin order.length) (x : ℝ) : ℝ := by
  classical
  exact (insert (1 : ℝ) ((Finset.univ.filter fun j : Fin order.length ↦
      j.1 < k.1 ∧ order[j.1].1 ≤ x).image fun j ↦ order[j.1].2)).min'
    (Finset.insert_nonempty 1 _)

/-- `rightRayEnd` is at most `1`. -/
theorem rightRayEnd_le_one (order : List (ℝ × ℝ)) (k : Fin order.length) :
    rightRayEnd order k ≤ 1 := by
  classical
  unfold rightRayEnd
  exact Finset.min'_le _ 1 (Finset.mem_insert_self _ _)

/-- `upRayEnd` is at most `1`. -/
theorem upRayEnd_le_one (order : List (ℝ × ℝ)) (k : Fin order.length) :
    upRayEnd order k ≤ 1 := by
  classical
  unfold upRayEnd
  exact Finset.min'_le _ 1 (Finset.mem_insert_self _ _)

/-- `tileCeiling` is at most `1`. -/
theorem tileCeiling_le_one (order : List (ℝ × ℝ)) (k : Fin order.length) (x : ℝ) :
    tileCeiling order k x ≤ 1 := by
  classical
  unfold tileCeiling
  exact Finset.min'_le _ 1 (Finset.mem_insert_self _ _)

/-- Lower bound characterization of `rightRayEnd`. -/
theorem le_rightRayEnd_iff (order : List (ℝ × ℝ)) (k : Fin order.length) (r : ℝ) :
    r ≤ rightRayEnd order k ↔
      r ≤ 1 ∧ ∀ j : Fin order.length, j.1 < k.1 → order[j.1].2 ≤ order[k.1].2 →
        r ≤ order[j.1].1 := by
  classical
  unfold rightRayEnd
  rw [Finset.le_min'_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨h 1 (Or.inl rfl), fun j hjk hy ↦ h _ (Or.inr ⟨j, ⟨hjk, hy⟩, rfl⟩)⟩
  · rintro ⟨h1, hall⟩ x (rfl | ⟨j, ⟨hjk, hy⟩, rfl⟩)
    · exact h1
    · exact hall j hjk hy

/-- Lower bound characterization of `upRayEnd`. -/
theorem le_upRayEnd_iff (order : List (ℝ × ℝ)) (k : Fin order.length) (r : ℝ) :
    r ≤ upRayEnd order k ↔
      r ≤ 1 ∧ ∀ j : Fin order.length, j.1 < k.1 → order[j.1].1 ≤ order[k.1].1 →
        r ≤ order[j.1].2 := by
  classical
  unfold upRayEnd
  rw [Finset.le_min'_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨h 1 (Or.inl rfl), fun j hjk hx ↦ h _ (Or.inr ⟨j, ⟨hjk, hx⟩, rfl⟩)⟩
  · rintro ⟨h1, hall⟩ y (rfl | ⟨j, ⟨hjk, hx⟩, rfl⟩)
    · exact h1
    · exact hall j hjk hx

/-- Lower bound characterization of `tileCeiling`. -/
theorem le_tileCeiling_iff (order : List (ℝ × ℝ)) (k : Fin order.length) (x r : ℝ) :
    r ≤ tileCeiling order k x ↔
      r ≤ 1 ∧ ∀ j : Fin order.length, j.1 < k.1 → order[j.1].1 ≤ x → r ≤ order[j.1].2 := by
  classical
  unfold tileCeiling
  rw [Finset.le_min'_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨h 1 (Or.inl rfl), fun j hjk hx ↦ h _ (Or.inr ⟨j, ⟨hjk, hx⟩, rfl⟩)⟩
  · rintro ⟨h1, hall⟩ y (rfl | ⟨j, ⟨hjk, hx⟩, rfl⟩)
    · exact h1
    · exact hall j hjk hx

/-- Strict upper bound characterization of `tileCeiling`. -/
theorem lt_tileCeiling_iff (order : List (ℝ × ℝ)) (k : Fin order.length) (x r : ℝ) :
    r < tileCeiling order k x ↔
      r < 1 ∧ ∀ j : Fin order.length, j.1 < k.1 → order[j.1].1 ≤ x → r < order[j.1].2 := by
  classical
  unfold tileCeiling
  rw [Finset.lt_min'_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨h 1 (Or.inl rfl), fun j hjk hx ↦ h _ (Or.inr ⟨j, ⟨hjk, hx⟩, rfl⟩)⟩
  · rintro ⟨h1, hall⟩ y (rfl | ⟨j, ⟨hjk, hx⟩, rfl⟩)
    · exact h1
    · exact hall j hjk hx

/-- Strict upper bound characterization of `rightRayEnd`. -/
theorem lt_rightRayEnd_iff (order : List (ℝ × ℝ)) (k : Fin order.length) (r : ℝ) :
    r < rightRayEnd order k ↔
      r < 1 ∧ ∀ j : Fin order.length, j.1 < k.1 → order[j.1].2 ≤ order[k.1].2 →
        r < order[j.1].1 := by
  classical
  unfold rightRayEnd
  rw [Finset.lt_min'_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨h 1 (Or.inl rfl), fun j hjk hy ↦ h _ (Or.inr ⟨j, ⟨hjk, hy⟩, rfl⟩)⟩
  · rintro ⟨h1, hall⟩ x (rfl | ⟨j, ⟨hjk, hy⟩, rfl⟩)
    · exact h1
    · exact hall j hjk hy

/-- Strict upper bound characterization of `upRayEnd`. -/
theorem lt_upRayEnd_iff (order : List (ℝ × ℝ)) (k : Fin order.length) (r : ℝ) :
    r < upRayEnd order k ↔
      r < 1 ∧ ∀ j : Fin order.length, j.1 < k.1 → order[j.1].1 ≤ order[k.1].1 →
        r < order[j.1].2 := by
  classical
  unfold upRayEnd
  rw [Finset.lt_min'_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨h 1 (Or.inl rfl), fun j hjk hx ↦ h _ (Or.inr ⟨j, ⟨hjk, hx⟩, rfl⟩)⟩
  · rintro ⟨h1, hall⟩ y (rfl | ⟨j, ⟨hjk, hx⟩, rfl⟩)
    · exact h1
    · exact hall j hjk hx

/-- `tileCeiling` is antitone (non-increasing) in `x`. -/
theorem tileCeiling_antitone (order : List (ℝ × ℝ)) (k : Fin order.length) :
    Antitone (tileCeiling order k) := by
  intro x1 x2 hx
  rw [le_tileCeiling_iff]
  refine ⟨tileCeiling_le_one order k x2, fun j hjk hxj ↦ ?_⟩
  exact (le_tileCeiling_iff order k x2 _).mp le_rfl |>.2 j hjk (le_trans hxj hx)

/-- At `x = order[k].1`, `tileCeiling` equals `upRayEnd`. -/
theorem tileCeiling_at_anchor (order : List (ℝ × ℝ)) (k : Fin order.length) :
    tileCeiling order k order[k.1].1 = upRayEnd order k := by
  apply le_antisymm
  · rw [le_upRayEnd_iff]
    exact (le_tileCeiling_iff order k order[k.1].1 _).mp le_rfl
  · rw [le_tileCeiling_iff]
    exact (le_upRayEnd_iff order k _).mp le_rfl

/-- In a sum-ordered sequence, `order[k].1 ≤ rightRayEnd order k`. -/
theorem anchor_le_rightRayEnd {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) :
    order[k.1].1 ≤ rightRayEnd order k := by
  rw [le_rightRayEnd_iff]
  refine ⟨(mem_unitSquare_iff.mp
      (S.subset_unitSquare _ (hord.isPointOrder.getElem_mem k.2))).1.2,
    fun j hjk hy ↦ ?_⟩
  by_contra h
  push Not at h
  exact hord.not_quadrant_of_lt j.2 k.2 hjk ⟨h.le, hy⟩

/-- In a sum-ordered sequence, if `order[k].1 < 1` then `order[k].1 < rightRayEnd order k`. -/
theorem anchor_lt_rightRayEnd {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (hx : order[k.1].1 < 1) :
    order[k.1].1 < rightRayEnd order k := by
  rw [lt_rightRayEnd_iff]
  refine ⟨hx, fun j hjk hy ↦ ?_⟩
  by_contra h
  push Not at h
  exact hord.not_quadrant_of_lt j.2 k.2 hjk ⟨h, hy⟩

/-- In a sum-ordered sequence, if `order[k].2 < 1` then `order[k].2 < upRayEnd order k`. -/
theorem anchor_lt_upRayEnd {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (hy : order[k.1].2 < 1) :
    order[k.1].2 < upRayEnd order k := by
  rw [lt_upRayEnd_iff]
  refine ⟨hy, fun j hjk hx ↦ ?_⟩
  by_contra h
  push Not at h
  exact hord.not_quadrant_of_lt j.2 k.2 hjk ⟨hx, h⟩

/-- Exact coordinate characterization of `tileSet order k`. -/
theorem mem_tileSet_iff {order : List (ℝ × ℝ)} {k : Fin order.length} {q : ℝ × ℝ} :
    q ∈ tileSet order k ↔
      order[k.1].1 ≤ q.1 ∧ q.1 < rightRayEnd order k ∧
      order[k.1].2 ≤ q.2 ∧ q.2 < tileCeiling order k q.1 := by
  rw [tileSet, mem_sdiff, lt_rightRayEnd_iff, lt_tileCeiling_iff]
  constructor
  · rintro ⟨hqk, hnot⟩
    simp only [quadrant, mem_prod, mem_Ico] at hqk
    refine ⟨hqk.1.1, ⟨hqk.1.2, fun j hjk hyj ↦ ?_⟩, hqk.2.1, ⟨hqk.2.2, fun j hjk hxj ↦ ?_⟩⟩
    · by_contra h
      push Not at h
      exact hnot (mem_iUnion₂.mpr ⟨j, hjk, ⟨⟨h, hqk.1.2⟩, ⟨le_trans hyj hqk.2.1, hqk.2.2⟩⟩⟩)
    · by_contra h
      push Not at h
      exact hnot (mem_iUnion₂.mpr ⟨j, hjk, ⟨⟨hxj, hqk.1.2⟩, ⟨h, hqk.2.2⟩⟩⟩)
  · rintro ⟨hx1, ⟨hx2, _⟩, hy1, ⟨hy2, hceil⟩⟩
    refine ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ?_⟩
    intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨j, hjk, hqj⟩
    simp only [quadrant, mem_prod, mem_Ico] at hqj
    exact not_le.mpr (hceil j hjk hqj.1.1) hqj.2.1

/-- For every `x < rightRayEnd order k` with `order[k].2 < 1`, the ceiling `tileCeiling order k x`
lies strictly above `order[k].2`. -/
theorem anchor_lt_tileCeiling {order : List (ℝ × ℝ)} {k : Fin order.length}
    (hy : order[k.1].2 < 1) {x : ℝ} (hx : x < rightRayEnd order k) :
    order[k.1].2 < tileCeiling order k x := by
  rw [lt_tileCeiling_iff]
  refine ⟨hy, fun j hjk hxj ↦ ?_⟩
  by_contra h
  push Not at h
  have hle := (lt_rightRayEnd_iff order k x).mp hx |>.2 j hjk h
  linarith

/-! ### Explicit Staircase Decomposition of Every Positive-Area Tile -/

/-- The finite set of strict ceiling-drop x-coordinates inside
`(order[k].1, rightRayEnd order k)`. -/
noncomputable def tileDropXs (order : List (ℝ × ℝ)) (k : Fin order.length) : Finset ℝ := by
  classical
  exact (Finset.univ.filter fun j : Fin order.length ↦
      j.1 < k.1 ∧ order[k.1].1 < order[j.1].1 ∧ order[j.1].1 < rightRayEnd order k ∧
      order[j.1].2 < 1 ∧
      ∀ j' : Fin order.length, j'.1 < k.1 → order[j'.1].1 < order[j.1].1 →
        order[j.1].2 < order[j'.1].2).image fun j ↦ order[j.1].1

/-- The sorted breakpoint list `X_0 < X_1 < ... < X_m` for a non-boundary tile `k`. -/
noncomputable def tileBreakpoints (order : List (ℝ × ℝ)) (k : Fin order.length) : List ℝ := by
  classical
  exact (insert order[k.1].1 (insert (rightRayEnd order k) (tileDropXs order k))).sort (· ≤ ·)

private theorem tileBreakpoints_nodup (order : List (ℝ × ℝ)) (k : Fin order.length) :
    (tileBreakpoints order k).Nodup := by
  classical
  exact Finset.sort_nodup _ _

private theorem tileBreakpoints_sorted (order : List (ℝ × ℝ)) (k : Fin order.length) :
    (tileBreakpoints order k).Pairwise (· < ·) := by
  classical
  have hle : (tileBreakpoints order k).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hle) i j hi hj hij)
      (fun h ↦ (ne_of_lt hij) ((List.Nodup.getElem_inj_iff (tileBreakpoints_nodup order k)).mp h)))

private theorem mem_tileBreakpoints_iff (order : List (ℝ × ℝ)) (k : Fin order.length) (x : ℝ) :
    x ∈ tileBreakpoints order k ↔
      x = order[k.1].1 ∨ x = rightRayEnd order k ∨ x ∈ tileDropXs order k := by
  classical
  simp [tileBreakpoints]

private theorem tileDropXs_mem_Ioo (order : List (ℝ × ℝ)) (k : Fin order.length)
    {x : ℝ} (hx : x ∈ tileDropXs order k) :
    order[k.1].1 < x ∧ x < rightRayEnd order k := by
  classical
  simp only [tileDropXs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨j, ⟨_, h1, h2, _, _⟩, rfl⟩
  exact ⟨h1, h2⟩

private theorem tileBreakpoints_bounds {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (hx : order[k.1].1 < 1)
    {x : ℝ} (hmem : x ∈ tileBreakpoints order k) :
    order[k.1].1 ≤ x ∧ x ≤ rightRayEnd order k := by
  have hlt := anchor_lt_rightRayEnd hord k hx
  rw [mem_tileBreakpoints_iff] at hmem
  rcases hmem with rfl | rfl | hdrop
  · exact ⟨le_rfl, hlt.le⟩
  · exact ⟨hlt.le, le_rfl⟩
  · have h := tileDropXs_mem_Ioo order k hdrop
    exact ⟨h.1.le, h.2.le⟩

private theorem tileBreakpoints_length_ge_two {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (hx : order[k.1].1 < 1) :
    2 ≤ (tileBreakpoints order k).length := by
  have hlt := anchor_lt_rightRayEnd hord k hx
  have hm1 : order[k.1].1 ∈ tileBreakpoints order k :=
    (mem_tileBreakpoints_iff order k _).mpr (Or.inl rfl)
  have hm2 : rightRayEnd order k ∈ tileBreakpoints order k :=
    (mem_tileBreakpoints_iff order k _).mpr (Or.inr (Or.inl rfl))
  obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem hm1
  obtain ⟨i2, hi2, hg2⟩ := List.getElem_of_mem hm2
  have hne : i1 ≠ i2 := by
    intro h
    subst h
    exact hlt.ne (hg1.symm.trans hg2)
  omega

private theorem tileBreakpoints_head {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (hx : order[k.1].1 < 1) :
    (tileBreakpoints order k)[0]'(by have := tileBreakpoints_length_ge_two hord k hx; omega) =
      order[k.1].1 := by
  have hlen := tileBreakpoints_length_ge_two hord k hx
  have hm : order[k.1].1 ∈ tileBreakpoints order k :=
    (mem_tileBreakpoints_iff order k _).mpr (Or.inl rfl)
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hm
  have hbounds0 := tileBreakpoints_bounds hord k hx
    (List.getElem_mem (n := 0) (by omega))
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact hgi
  · have hlt := (List.pairwise_iff_getElem.mp (tileBreakpoints_sorted order k)) 0 i
      (by omega) hi hpos
    linarith [hbounds0.1, hgi]

private theorem tileBreakpoints_last {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (hx : order[k.1].1 < 1) :
    (tileBreakpoints order k)[(tileBreakpoints order k).length - 1]'(by
        have := tileBreakpoints_length_ge_two hord k hx; omega) =
      rightRayEnd order k := by
  have hlen := tileBreakpoints_length_ge_two hord k hx
  have hm : rightRayEnd order k ∈ tileBreakpoints order k :=
    (mem_tileBreakpoints_iff order k _).mpr (Or.inr (Or.inl rfl))
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hm
  have hboundslast := tileBreakpoints_bounds hord k hx
    (List.getElem_mem (n := (tileBreakpoints order k).length - 1) (by omega))
  by_cases heq : i = (tileBreakpoints order k).length - 1
  · simpa [heq] using hgi
  · have hlt := (List.pairwise_iff_getElem.mp (tileBreakpoints_sorted order k)) i
      ((tileBreakpoints order k).length - 1) hi (by omega) (by omega)
    linarith [hboundslast.2, hgi]

private theorem tileCeiling_eq_on_step {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (hx : order[k.1].1 < 1)
    {r : ℕ} (hr : r + 1 < (tileBreakpoints order k).length) {x : ℝ}
    (hx1 : (tileBreakpoints order k)[r]'(by omega) ≤ x)
    (hx2 : x < (tileBreakpoints order k)[r + 1]'hr) :
    tileCeiling order k x = tileCeiling order k ((tileBreakpoints order k)[r]'(by omega)) := by
  classical
  set Xr := (tileBreakpoints order k)[r]'(by omega)
  set Xr1 := (tileBreakpoints order k)[r + 1]'hr
  have hle : tileCeiling order k x ≤ tileCeiling order k Xr := tileCeiling_antitone order k hx1
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  let cand : Finset (Fin order.length) := Finset.univ.filter fun j ↦
    j.1 < k.1 ∧ Xr < order[j.1].1 ∧ order[j.1].1 ≤ x ∧ order[j.1].2 < tileCeiling order k Xr
  have hcand_ne : cand.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hge : tileCeiling order k Xr ≤ tileCeiling order k x := by
      rw [le_tileCeiling_iff]
      refine ⟨tileCeiling_le_one order k Xr, fun j hjk hxj ↦ ?_⟩
      by_cases hxr : order[j.1].1 ≤ Xr
      · exact (le_tileCeiling_iff order k Xr _).mp le_rfl |>.2 j hjk hxr
      · push Not at hxr
        by_contra hy
        push Not at hy
        have hmem : j ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hxr, hxj, hy⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
    linarith
  obtain ⟨j0, hj0_mem, hj0_minx⟩ := Finset.exists_min_image cand (fun j ↦ order[j.1].1) hcand_ne
  let candY : Finset (Fin order.length) := cand.filter fun j ↦ order[j.1].1 = order[j0.1].1
  have hcandY_ne : candY.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨hj0_mem, rfl⟩⟩
  obtain ⟨j1, hj1_mem, _⟩ := Finset.exists_min_image candY (fun j ↦ order[j.1].2) hcandY_ne
  have hj1_cand := (Finset.mem_filter.mp hj1_mem).1
  have hj1_eqx : order[j1.1].1 = order[j0.1].1 := (Finset.mem_filter.mp hj1_mem).2
  have hj1_prop := (Finset.mem_filter.mp hj1_cand).2
  have hXr_ge : order[k.1].1 ≤ Xr :=
    (tileBreakpoints_bounds hord k hx (List.getElem_mem (by omega))).1
  have hXr1_le : Xr1 ≤ rightRayEnd order k :=
    (tileBreakpoints_bounds hord k hx (List.getElem_mem hr)).2
  have hdrop : order[j1.1].1 ∈ tileDropXs order k := by
    simp only [tileDropXs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨j1, ⟨hj1_prop.1, lt_of_le_of_lt hXr_ge hj1_prop.2.1,
      lt_of_le_of_lt hj1_prop.2.2.1 (lt_of_lt_of_le hx2 hXr1_le),
      lt_of_lt_of_le hj1_prop.2.2.2 (tileCeiling_le_one order k Xr), fun j' hj'k hj'x ↦ ?_⟩, rfl⟩
    by_cases hxr' : order[j'.1].1 ≤ Xr
    · exact lt_of_lt_of_le hj1_prop.2.2.2
        ((le_tileCeiling_iff order k Xr _).mp le_rfl |>.2 j' hj'k hxr')
    · push Not at hxr'
      by_contra hle'
      push Not at hle'
      have hj'_cand : j' ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'k, hxr',
        le_trans hj'x.le hj1_prop.2.2.1, lt_of_le_of_lt hle' hj1_prop.2.2.2⟩
      have hmin := hj0_minx j' hj'_cand
      linarith [hj1_eqx]
  have hmem_bp : order[j1.1].1 ∈ tileBreakpoints order k :=
    (mem_tileBreakpoints_iff order k _).mpr (Or.inr (Or.inr hdrop))
  obtain ⟨s, hs, hgs⟩ := List.getElem_of_mem hmem_bp
  have hsort := tileBreakpoints_sorted order k
  have hrs : r < s := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with rfl | hsr
    · linarith [hj1_prop.2.1, hgs]
    · have := (List.pairwise_iff_getElem.mp hsort) s r hs (by omega) hsr
      linarith [hj1_prop.2.1, hgs]
  have hsr1 : s < r + 1 := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with rfl | hr1s
    · linarith [hj1_prop.2.2.1, hx2, hgs]
    · have := (List.pairwise_iff_getElem.mp hsort) (r + 1) s hr hs hr1s
      linarith [hj1_prop.2.2.1, hx2, hgs]
  omega

private theorem tileBreakpoints_interior_corner {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (hx : order[k.1].1 < 1)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r + 1 < (tileBreakpoints order k).length) :
    ∃ j : Fin order.length, j.1 < k.1 ∧
      order[j.1] = ((tileBreakpoints order k)[r]'(by omega),
        tileCeiling order k ((tileBreakpoints order k)[r]'(by omega))) ∧
      tileCeiling order k ((tileBreakpoints order k)[r]'(by omega)) <
        tileCeiling order k ((tileBreakpoints order k)[r - 1]'(by omega)) := by
  classical
  set Xr := (tileBreakpoints order k)[r]'(by omega)
  set Xrm := (tileBreakpoints order k)[r - 1]'(by omega)
  have hsort := tileBreakpoints_sorted order k
  have hX0 := tileBreakpoints_head hord k hx
  have hXlast := tileBreakpoints_last hord k hx
  have hgt0 : order[k.1].1 < Xr := by
    rw [← hX0]
    exact (List.pairwise_iff_getElem.mp hsort) 0 r (by omega) (by omega) (by omega)
  have hltlast : Xr < rightRayEnd order k := by
    rw [← hXlast]
    exact (List.pairwise_iff_getElem.mp hsort) r ((tileBreakpoints order k).length - 1)
      (by omega) (by omega) (by omega)
  have hdrop : Xr ∈ tileDropXs order k := by
    have hmem := (mem_tileBreakpoints_iff order k Xr).mp (List.getElem_mem (by omega))
    rcases hmem with heq | heq | hd
    · linarith
    · linarith
    · exact hd
  simp only [tileDropXs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hdrop
  obtain ⟨j0, ⟨hj0_lt, _, _, hj0_y1, hj0_strict⟩, hj0_eqx⟩ := hdrop
  let atX : Finset (Fin order.length) := Finset.univ.filter fun j ↦
    j.1 < k.1 ∧ order[j.1].1 = Xr
  have hatX_ne : atX.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_lt, hj0_eqx⟩⟩
  obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image atX (fun j ↦ order[j.1].2) hatX_ne
  have hj_lt : j.1 < k.1 := (Finset.mem_filter.mp hj_mem).2.1
  have hj_eqx : order[j.1].1 = Xr := (Finset.mem_filter.mp hj_mem).2.2
  have hj_le_j0 : order[j.1].2 ≤ order[j0.1].2 :=
    hj_min j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_lt, hj0_eqx⟩)
  have hceil_eq : tileCeiling order k Xr = order[j.1].2 := by
    apply le_antisymm
    · exact (le_tileCeiling_iff order k Xr _).mp le_rfl |>.2 j hj_lt hj_eqx.le
    · rw [le_tileCeiling_iff]
      refine ⟨le_trans hj_le_j0 hj0_y1.le, fun j' hj'k hj'x ↦ ?_⟩
      rcases eq_or_lt_of_le hj'x with heq' | hlt'
      · exact hj_min j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'k, heq'⟩)
      · exact (lt_of_le_of_lt hj_le_j0 (hj0_strict j' hj'k (hj0_eqx.symm ▸ hlt'))).le
  have hXrm_lt : Xrm < Xr :=
    (List.pairwise_iff_getElem.mp hsort) (r - 1) r (by omega) (by omega) (by omega)
  have hceil_drop : order[j.1].2 < tileCeiling order k Xrm := by
    rw [lt_tileCeiling_iff]
    refine ⟨lt_of_le_of_lt hj_le_j0 hj0_y1, fun j' hj'k hj'x ↦ ?_⟩
    exact lt_of_le_of_lt hj_le_j0 (hj0_strict j' hj'k (hj0_eqx.symm ▸ lt_of_le_of_lt hj'x hXrm_lt))
  refine ⟨j, hj_lt, Prod.ext hj_eqx hceil_eq.symm, ?_⟩
  rwa [hceil_eq]

/-- Explicit `Staircase` decomposition of any tile `k` whose anchor has `x_k < 1` and `y_k < 1`. -/
noncomputable def tileStaircase {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length)
    (hx : order[k.1].1 < 1) (hy : order[k.1].2 < 1) : Staircase where
  x0 := order[k.1].1
  y0 := order[k.1].2
  m := (tileBreakpoints order k).length - 1
  hm := by
    have := tileBreakpoints_length_ge_two hord k hx
    omega
  xs i := (tileBreakpoints order k)[i.1]'(by
    have := tileBreakpoints_length_ge_two hord k hx
    omega)
  ys r := tileCeiling order k ((tileBreakpoints order k)[r.1]'(by
    have := tileBreakpoints_length_ge_two hord k hx
    omega))
  hx0 := tileBreakpoints_head hord k hx
  hxs i j hij := (List.pairwise_iff_getElem.mp (tileBreakpoints_sorted order k)) i.1 j.1
    (by have := tileBreakpoints_length_ge_two hord k hx; omega)
    (by have := tileBreakpoints_length_ge_two hord k hx; omega) hij
  hys i j hij := by
    have hlen := tileBreakpoints_length_ge_two hord k hx
    have hi : i.1 < (tileBreakpoints order k).length - 1 := i.2
    have hj : j.1 < (tileBreakpoints order k).length - 1 := j.2
    have hdrop : ∀ r : ℕ, (hr : r + 1 < (tileBreakpoints order k).length - 1) →
        tileCeiling order k ((tileBreakpoints order k)[r + 1]'(by omega)) <
          tileCeiling order k ((tileBreakpoints order k)[r]'(by omega)) := fun r hr ↦ by
      obtain ⟨_, _, _, hlt⟩ :=
        tileBreakpoints_interior_corner hord k hx (r := r + 1) (by omega) (by omega)
      simpa using hlt
    have hstep : ∀ d : ℕ, (hd : i.1 + d + 1 < (tileBreakpoints order k).length - 1) →
        tileCeiling order k ((tileBreakpoints order k)[i.1 + d + 1]'(by omega)) <
          tileCeiling order k ((tileBreakpoints order k)[i.1]'(by omega)) := by
      intro d
      induction d with
      | zero =>
        intro hd
        simpa using hdrop i.1 hd
      | succ d ih =>
        intro hd
        exact lt_trans (hdrop (i.1 + d + 1) hd) (ih (by omega))
    have hdiff : j.1 = i.1 + (j.1 - i.1 - 1) + 1 := by omega
    simpa only [← hdiff] using hstep (j.1 - i.1 - 1) (by omega)
  hy0 r := by
    have hlen := tileBreakpoints_length_ge_two hord k hx
    have hsort := tileBreakpoints_sorted order k
    have hlt_last : (tileBreakpoints order k)[r.1]'(by omega) < rightRayEnd order k := by
      rw [← tileBreakpoints_last hord k hx]
      exact (List.pairwise_iff_getElem.mp hsort) r.1 ((tileBreakpoints order k).length - 1)
        (by omega) (by omega) (by omega)
    exact anchor_lt_tileCeiling hy hlt_last

/-- The x-anchor of `tileStaircase` equals `order[k].1`. -/
theorem tileStaircase_x0 {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length)
    (hx : order[k.1].1 < 1) (hy : order[k.1].2 < 1) :
    (tileStaircase hord k hx hy).x0 = order[k.1].1 := by rfl

/-- The y-anchor of `tileStaircase` equals `order[k].2`. -/
theorem tileStaircase_y0 {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length)
    (hx : order[k.1].1 < 1) (hy : order[k.1].2 < 1) :
    (tileStaircase hord k hx hy).y0 = order[k.1].2 := by rfl

/-- The width of `tileStaircase` equals `rightRayEnd order k - order[k].1`. -/
theorem tileStaircase_width {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length)
    (hx : order[k.1].1 < 1) (hy : order[k.1].2 < 1) :
    (tileStaircase hord k hx hy).width = rightRayEnd order k - order[k.1].1 := by
  rw [Staircase.width_eq]
  unfold tileStaircase
  dsimp only [Fin.val_last]
  rw [tileBreakpoints_last hord k hx]

/-- The height of `tileStaircase` equals `upRayEnd order k - order[k].2`. -/
theorem tileStaircase_height {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length)
    (hx : order[k.1].1 < 1) (hy : order[k.1].2 < 1) :
    (tileStaircase hord k hx hy).height = upRayEnd order k - order[k.1].2 := by
  rw [Staircase.height_eq]
  unfold tileStaircase
  dsimp only
  rw [tileBreakpoints_head hord k hx, tileCeiling_at_anchor]

/-- Every concave corner `(xs r, ys r)` (`1 ≤ r < m`) of `tileStaircase` is an earlier point
`order[j] ∈ S` (`j < k`). -/
theorem tileStaircase_concave_corner_mem {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length)
    (hx : order[k.1].1 < 1) (hy : order[k.1].2 < 1)
    {r : Fin (tileStaircase hord k hx hy).m} (hr : 1 ≤ r.1) :
    ∃ j : Fin order.length, j.1 < k.1 ∧
      order[j.1] = ((tileStaircase hord k hx hy).xs r.castSucc,
        (tileStaircase hord k hx hy).ys r) := by
  have hr2 : r.1 + 1 < (tileBreakpoints order k).length := by
    have := r.2
    simp only [tileStaircase] at this
    have := tileBreakpoints_length_ge_two hord k hx
    omega
  obtain ⟨j, hjk, hpt, _⟩ := tileBreakpoints_interior_corner hord k hx hr hr2
  exact ⟨j, hjk, hpt⟩

/-- The staircase `tileStaircase` covers the exact set `tileSet order k`. -/
theorem tileStaircase_toSet {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length)
    (hx : order[k.1].1 < 1) (hy : order[k.1].2 < 1) :
    (tileStaircase hord k hx hy).toSet = tileSet order k := by
  set st := tileStaircase hord k hx hy
  have hlen := tileBreakpoints_length_ge_two hord k hx
  have hst_x0 : st.x0 = order[k.1].1 := rfl
  have hst_y0 : st.y0 = order[k.1].2 := rfl
  ext q
  rw [st.mem_toSet_iff, mem_tileSet_iff]
  constructor
  · rintro ⟨r, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hx_lo : order[k.1].1 ≤ st.xs r.castSucc := by
      rw [← hst_x0, ← st.hx0]
      exact st.hxs.monotone (Fin.zero_le _)
    have hx_hi : st.xs r.succ ≤ rightRayEnd order k := by
      have hlast : st.xs (Fin.last st.m) = rightRayEnd order k := tileBreakpoints_last hord k hx
      rw [← hlast]; exact st.hxs.monotone (Fin.le_last _)
    have hceil := tileCeiling_eq_on_step hord k hx (r := r.1) (by
      have := r.2; simp only [st, tileStaircase] at this; omega) hx1 hx2
    exact ⟨le_trans hx_lo hx1, lt_of_lt_of_le hx2 hx_hi, hst_y0 ▸ hy1, by rwa [hceil]⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    classical
    have hlast : st.xs (Fin.last st.m) = rightRayEnd order k := tileBreakpoints_last hord k hx
    have hm_pos : 0 < st.m := st.hm
    have hne : (Finset.univ.filter fun r : Fin st.m ↦ q.1 < st.xs r.succ).Nonempty := by
      refine ⟨⟨st.m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have heq : (⟨st.m - 1, by omega⟩ : Fin st.m).succ = Fin.last st.m :=
        Fin.ext (by simp; omega)
      rwa [heq, hlast]
    set r := (Finset.univ.filter fun r : Fin st.m ↦ q.1 < st.xs r.succ).min' hne
    have hr_hi : q.1 < st.xs r.succ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hr_lo : st.xs r.castSucc ≤ q.1 := by
      rcases Nat.eq_zero_or_pos r.1 with h0 | hpos
      · have : r.castSucc = 0 := Fin.ext h0
        rw [this, st.hx0, hst_x0]; exact hx1
      · let r' : Fin st.m := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
        have hr'_lt : r' < r := Fin.mk_lt_mk.mpr (Nat.sub_lt hpos zero_lt_one)
        have hnot : ¬(q.1 < st.xs r'.succ) := fun h ↦
          not_le.mpr hr'_lt (Finset.min'_le _ r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        push Not at hnot
        have heq : r'.succ = r.castSucc := Fin.ext (by
          change r.1 - 1 + 1 = r.1
          exact Nat.sub_add_cancel hpos)
        rwa [heq] at hnot
    have hceil := tileCeiling_eq_on_step hord k hx (r := r.1) (by
      have := r.2; simp only [st, tileStaircase] at this; omega) hr_lo hr_hi
    have hys : st.ys r = tileCeiling order k ((tileBreakpoints order k)[r.1]'(by
      have := r.2; simp only [st, tileStaircase] at this; omega)) := rfl
    refine ⟨r, ⟨hr_lo, hr_hi⟩, hst_y0.symm ▸ hy1, ?_⟩
    rw [hys, ← hceil]
    exact hy2

/-- The area of `tileStaircase` equals `tileArea order k`. -/
theorem tileStaircase_area {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length)
    (hx : order[k.1].1 < 1) (hy : order[k.1].2 < 1) :
    (tileStaircase hord k hx hy).area = tileArea order k := by
  unfold tileArea
  rw [← tileStaircase_toSet hord k hx hy, Staircase.volume_toSet]

/-- Boundary tiles with `¬(order[k].1 < 1 ∧ order[k].2 < 1)` are empty. -/
theorem tileSet_eq_empty_of_boundary (order : List (ℝ × ℝ)) (k : Fin order.length)
    (hb : ¬(order[k.1].1 < 1 ∧ order[k.1].2 < 1)) :
    tileSet order k = ∅ := by
  ext q
  simp only [mem_empty_iff_false, iff_false]
  intro hq
  have hq1 := hq.1
  simp only [quadrant, mem_prod, mem_Ico] at hq1
  exact hb ⟨lt_of_le_of_lt hq1.1.1 hq1.1.2, lt_of_le_of_lt hq1.2.1 hq1.2.2⟩

/-- Boundary tiles have `tileArea = 0`. -/
theorem tileArea_eq_zero_of_boundary (order : List (ℝ × ℝ)) (k : Fin order.length)
    (hb : ¬(order[k.1].1 < 1 ∧ order[k.1].2 < 1)) :
    tileArea order k = 0 := by
  simp [tileArea, tileSet_eq_empty_of_boundary order k hb]

/-! ### `TilePacking`, Lemma 2.1, Lemma 3.1, and Lemma 3.4 -/

/-- A rectangle `r` is a valid tile rectangle for `order[k]` if it is lower-left anchored at
`order[k]` and its open interior lies inside `tileSet order k`. -/
def IsTileRect (order : List (ℝ × ℝ)) (k : Fin order.length) (r : AnchoredRect) : Prop :=
  r.IsAnchoredAt order[k.1] ∧ r.openInterior ⊆ tileSet order k

/-- The maximum area of an anchored rectangle contained in tile `k`. -/
noncomputable def tileMaxRectArea {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) : ℝ := by
  classical
  exact if h : order[k.1].1 < 1 ∧ order[k.1].2 < 1 then
    (tileStaircase hord k h.1 h.2).maxRectArea
  else 0

/-- For a non-boundary tile, `tileMaxRectArea` equals `(tileStaircase ...).maxRectArea`. -/
theorem tileMaxRectArea_eq_staircase {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length)
    (hx : order[k.1].1 < 1) (hy : order[k.1].2 < 1) :
    tileMaxRectArea hord k = (tileStaircase hord k hx hy).maxRectArea := by
  classical
  simp [tileMaxRectArea, hx, hy]

/-- An LLARP `R` is produced by the `TilePacking` algorithm along `order`
(Section 2, `main.tex:228-237`) if for every point `order[k]`, `R` assigns a maximum-area
anchored rectangle contained in `tileSet order k`. -/
def IsTilePacking (S : PointSet) (order : List (ℝ × ℝ)) (hord : IsSumOrder S order)
    (R : LLARP S) : Prop :=
  ∀ k : Fin order.length,
    IsTileRect order k (R.rect ⟨order[k.1], hord.isPointOrder.getElem_mem k.2⟩) ∧
    ∀ r' : AnchoredRect, IsTileRect order k r' →
      r'.area ≤ (R.rect ⟨order[k.1], hord.isPointOrder.getElem_mem k.2⟩).area

/-- Every valid tile rectangle for tile `k` has area at most `tileMaxRectArea hord k`. -/
theorem isTileRect_area_le {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) {r : AnchoredRect}
    (hr : IsTileRect order k r) :
    r.area ≤ tileMaxRectArea hord k := by
  classical
  unfold tileMaxRectArea
  split_ifs with h
  · have hsub : r.openInterior ⊆ (tileStaircase hord k h.1 h.2).toSet := by
      rw [tileStaircase_toSet hord k h.1 h.2]
      exact hr.2
    exact (tileStaircase hord k h.1 h.2).rect_area_le_maxRectArea r.hx r.hy hsub
  · have hemp := tileSet_eq_empty_of_boundary order k h
    have hsub : r.openInterior = ∅ := subset_empty_iff.mp (hemp ▸ hr.2)
    have hdeg : r.x0 = r.x1 ∨ r.y0 = r.y1 := by
      by_contra h'
      push Not at h'
      obtain ⟨x, hx1, hx2⟩ := exists_between (lt_of_le_of_ne r.hx h'.1)
      obtain ⟨y, hy1, hy2⟩ := exists_between (lt_of_le_of_ne r.hy h'.2)
      have hmem : (x, y) ∈ r.openInterior := ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      rw [hsub] at hmem
      exact notMem_empty _ hmem
    rcases hdeg with h' | h' <;> simp [AnchoredRect.area_eq_mul, h']

/-- For every tile `k`, there exists a valid tile rectangle attaining `tileMaxRectArea hord k`. -/
theorem exists_max_tileRect {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) :
    ∃ r : AnchoredRect, IsTileRect order k r ∧ r.area = tileMaxRectArea hord k := by
  classical
  unfold tileMaxRectArea
  split_ifs with h
  · set st := tileStaircase hord k h.1 h.2
    obtain ⟨rIdx, hrIdx_eq⟩ := st.exists_step_eq_maxRectArea
    have hpU := mem_unitSquare_iff.mp (S.subset_unitSquare _ (hord.isPointOrder.getElem_mem k.2))
    have hx_le : order[k.1].1 ≤ st.xs rIdx.succ := by
      have : st.x0 = order[k.1].1 := rfl
      rw [← this, ← st.hx0]
      exact st.hxs.monotone (Fin.zero_le _)
    have hx1_le : st.xs rIdx.succ ≤ 1 := by
      have h1 : st.xs rIdx.succ ≤ st.xs (Fin.last st.m) := st.hxs.monotone (Fin.le_last _)
      have h2 : st.xs (Fin.last st.m) = rightRayEnd order k := tileBreakpoints_last hord k h.1
      exact le_trans h1 (h2 ▸ rightRayEnd_le_one order k)
    have hy_le : order[k.1].2 ≤ st.ys rIdx := (st.hy0 rIdx).le
    have hy1_le : st.ys rIdx ≤ 1 := tileCeiling_le_one order k _
    let rect : AnchoredRect :=
      { x0 := order[k.1].1, y0 := order[k.1].2
        x1 := st.xs rIdx.succ, y1 := st.ys rIdx
        hx0 := hpU.1.1, hy0 := hpU.2.1
        hx := hx_le, hy := hy_le
        hx1 := hx1_le, hy1 := hy1_le }
    refine ⟨rect, ⟨(AnchoredRect.isAnchoredAt_iff rect _).mpr ⟨rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [← tileStaircase_toSet hord k h.1 h.2]
      refine Subset.trans ?_ (st.stepRect_subset_toSet rIdx)
      intro q hq
      exact ⟨⟨hq.1.1.le, hq.1.2⟩, ⟨hq.2.1.le, hq.2.2⟩⟩
    · exact hrIdx_eq
  · refine ⟨AnchoredRect.pointRect order[k.1]
        (S.subset_unitSquare _ (hord.isPointOrder.getElem_mem k.2)),
      ⟨AnchoredRect.pointRect_isAnchoredAt _ _, ?_⟩, AnchoredRect.pointRect_area _ _⟩
    rw [AnchoredRect.pointRect_openInterior]
    exact empty_subset _

/-- Every sum-ordered point set admits a `TilePacking` LLARP. -/
theorem exists_tilePacking (S : PointSet) (order : List (ℝ × ℝ)) (hord : IsSumOrder S order) :
    ∃ R : LLARP S, IsTilePacking S order hord R := by
  classical
  have hfind : ∀ p : S.points, ∃ k : Fin order.length, order[k.1] = p.1 := fun p ↦ by
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((hord.isPointOrder.mem_iff p.1).mpr p.2)
    exact ⟨⟨k, hk⟩, hget⟩
  let idxOf (p : S.points) : Fin order.length := (hfind p).choose
  have hidxOf_spec (p : S.points) : order[(idxOf p).1] = p.1 := (hfind p).choose_spec
  have hidxOf_get (k : Fin order.length) :
      idxOf ⟨order[k.1], hord.isPointOrder.getElem_mem k.2⟩ = k := by
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hord.isPointOrder.nodup).mp (hidxOf_spec _)
  let bestRect (k : Fin order.length) : AnchoredRect := (exists_max_tileRect hord k).choose
  have hbest_spec (k : Fin order.length) :
      IsTileRect order k (bestRect k) ∧ (bestRect k).area = tileMaxRectArea hord k :=
    (exists_max_tileRect hord k).choose_spec
  let R : LLARP S :=
    { rect := fun p ↦ bestRect (idxOf p)
      anchored := fun p ↦ by
        have h := (hbest_spec (idxOf p)).1.1
        rwa [hidxOf_spec p] at h
      pairwise_interior_disjoint := fun p q hpq ↦ by
        have hne : idxOf p ≠ idxOf q := fun h ↦ by
          have heq : p.1 = q.1 := by
            rw [← hidxOf_spec p, ← hidxOf_spec q]
            exact congrArg (fun k : Fin order.length ↦ order[k.1]) h
          exact hpq (Subtype.ext heq)
        rw [AnchoredRect.interior_toSet, AnchoredRect.interior_toSet]
        exact (tileSet_pairwise_disjoint order hne).mono
          (hbest_spec (idxOf p)).1.2 (hbest_spec (idxOf q)).1.2
      point_not_mem_interior := fun p q hq ↦ by
        rw [AnchoredRect.interior_toSet] at hq
        have hq_tile := (hbest_spec (idxOf p)).1.2 hq
        have hidx_q := hidxOf_spec q
        have hsum_gt : sumCoord order[(idxOf p).1] < sumCoord order[(idxOf q).1] := by
          simp only [sumCoord_eq_add, hidx_q]
          have hanc := (hbest_spec (idxOf p)).1.1
          simp only [AnchoredRect.mem_openInterior_iff] at hq
          linarith [hanc.x0_eq, hanc.y0_eq, hq.1.1, hq.2.1]
        have hlt : (idxOf q).1 < (idxOf p).1 :=
          hord.lt_index_of_gt (idxOf q).2 (idxOf p).2 hsum_gt
        have hq_quad : q.1 ∈ quadrant order[(idxOf q).1] := by
          rw [hidx_q]
          have hq1 := hq_tile.1
          simp only [quadrant, mem_prod, mem_Ico] at hq1 ⊢
          exact ⟨⟨le_rfl, hq1.1.2⟩, ⟨le_rfl, hq1.2.2⟩⟩
        exact hq_tile.2 (mem_iUnion₂.mpr ⟨idxOf q, hlt, hq_quad⟩) }
  refine ⟨R, fun k ↦ ?_⟩
  have hr : R.rect ⟨order[k.1], hord.isPointOrder.getElem_mem k.2⟩ = bestRect k := by
    simp [R, hidxOf_get k]
  rw [hr]
  exact ⟨(hbest_spec k).1, fun r' hr' ↦ (hbest_spec k).2 ▸ isTileRect_area_le hord k hr'⟩

/-- Every `TilePacking` achieves area `tileMaxRectArea hord k` on tile `k`. -/
theorem IsTilePacking.rect_area_eq {S : PointSet} {order : List (ℝ × ℝ)}
    {hord : IsSumOrder S order} {R : LLARP S} (hT : IsTilePacking S order hord R)
    (k : Fin order.length) :
    (R.rect ⟨order[k.1], hord.isPointOrder.getElem_mem k.2⟩).area = tileMaxRectArea hord k := by
  obtain ⟨rBest, hrBest_valid, hrBest_area⟩ := exists_max_tileRect hord k
  exact le_antisymm (isTileRect_area_le hord k (hT k).1)
    (hrBest_area ▸ (hT k).2 rBest hrBest_valid)

/-- Every `TilePacking` has total area equal to `∑ k, tileMaxRectArea hord k`. -/
theorem IsTilePacking.totalArea_eq {S : PointSet} {order : List (ℝ × ℝ)}
    {hord : IsSumOrder S order} {R : LLARP S} (hT : IsTilePacking S order hord R) :
    R.totalArea = ∑ k : Fin order.length, tileMaxRectArea hord k := by
  rw [R.totalArea_eq_sum_fin hord.isPointOrder]
  exact Finset.sum_congr rfl fun k _ ↦ hT.rect_area_eq k

/-- **Lemma 2.1** (``, `main.tex:249-253`; citing Dumitrescu–Tóth 2015,
Lemma 2.1): for every point `p ∈ S`, the `GreedyPacking` algorithm adds a rectangle anchored at
`p` with area at least as large as the rectangle anchored at `p` that `TilePacking` adds. -/
theorem lemma_tilepacking {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {R_G R_T : LLARP S}
    (hG : IsGreedyPacking S order hord.isPointOrder R_G)
    (hT : IsTilePacking S order hord R_T) (p : S.points) :
    (R_T.rect p).area ≤ (R_G.rect p).area := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ((hord.isPointOrder.mem_iff p.1).mpr p.2)
  have hp_eq : p = ⟨order[k], hord.isPointOrder.getElem_mem hk⟩ := Subtype.ext hget.symm
  subst hp_eq
  set kFin : Fin order.length := ⟨k, hk⟩
  set rT := R_T.rect ⟨order[k], hord.isPointOrder.getElem_mem hk⟩
  have hT_k := (hT kFin).1
  have hfeas : IsFeasibleAt S (prevRects order hord.isPointOrder R_G k) order[k] rT := by
    rw [isFeasibleAt_iff]
    refine ⟨hT_k.1, ?_, ?_⟩
    · intro q hq
      exact R_T.point_not_mem_interior ⟨order[k], hord.isPointOrder.getElem_mem hk⟩ ⟨q, hq⟩
    · intro rPrev hrPrev
      rw [mem_prevRects_iff] at hrPrev
      rcases hrPrev with ⟨j, hjk, rfl⟩
      rw [AnchoredRect.interior_toSet, AnchoredRect.interior_toSet, Set.disjoint_left]
      intro z hzT hzG
      have hz_tile := hT_k.2 hzT
      have hancG := R_G.anchored ⟨order[j.1], hord.isPointOrder.getElem_mem j.2⟩
      have hz_quad : z ∈ quadrant order[j.1] := by
        simp only [AnchoredRect.mem_openInterior_iff] at hzG
        simp only [quadrant, mem_prod, mem_Ico]
        exact ⟨⟨hancG.x0_eq ▸ hzG.1.1.le, lt_of_lt_of_le hzG.1.2 (R_G.rect _).hx1⟩,
          ⟨hancG.y0_eq ▸ hzG.2.1.le, lt_of_lt_of_le hzG.2.2 (R_G.rect _).hy1⟩⟩
      exact hz_tile.2 (mem_iUnion₂.mpr ⟨j, hjk, hz_quad⟩)
  exact ((isGreedyStep_iff _ _ _ _).mp (hG.step kFin)).2 rT hfeas

/-- Immediate total-area corollary of Lemma 2.1: `GreedyPacking` covers at least as much total
area as `TilePacking`. -/
theorem greedyPacking_totalArea_ge_tilePacking {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {R_G R_T : LLARP S}
    (hG : IsGreedyPacking S order hord.isPointOrder R_G)
    (hT : IsTilePacking S order hord R_T) :
    R_T.totalArea ≤ R_G.totalArea := by
  rw [R_T.totalArea_eq_sum, R_G.totalArea_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦ lemma_tilepacking hord hG hT p

/-- Predicate stating that tile `k` is a `β`-tile (Section 3, `main.tex:325-327`): the largest
anchored rectangle contained in tile `k` has area strictly less than `(1 / β) * area(t_k)`. -/
def IsBetaTile {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (β : ℝ) : Prop :=
  tileMaxRectArea hord k < tileArea order k / β

/-- Unfolding lemma for `IsBetaTile`. -/
theorem isBetaTile_iff {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (β : ℝ) :
    IsBetaTile hord k β ↔ tileMaxRectArea hord k < tileArea order k / β := by
  rfl

/-- Every `β`-tile has non-boundary anchor `order[k].1 < 1 ∧ order[k].2 < 1`. -/
theorem IsBetaTile.anchor_lt_one {S : PointSet} {order : List (ℝ × ℝ)}
    {hord : IsSumOrder S order} {k : Fin order.length} {β : ℝ}
    (hb : IsBetaTile hord k β) :
    order[k.1].1 < 1 ∧ order[k.1].2 < 1 := by
  by_contra h
  have h0 : tileArea order k = 0 := tileArea_eq_zero_of_boundary order k h
  have hm0 : tileMaxRectArea hord k = 0 := by
    classical
    simp [tileMaxRectArea, h]
  unfold IsBetaTile at hb
  rw [h0, hm0, zero_div] at hb
  exact lt_irrefl _ hb

/-- **Lemma 3.1** (``, `main.tex:358-363`; Lemma 3.1 of Dumitrescu–Tóth 2015):
if tile `k` is a `β`-tile (`β ≥ 1`) with height `h = upRayEnd - y_k` and width
`w = rightRayEnd - x_k`, then `area(t_k) < (β / exp (β - 1)) * h * w`. -/
theorem lemma_DT3_1 {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) {β : ℝ} (hβ : 1 ≤ β)
    (hb : IsBetaTile hord k β) :
    tileArea order k <
      (β / Real.exp (β - 1)) * (upRayEnd order k - order[k.1].2) *
        (rightRayEnd order k - order[k.1].1) := by
  have hlt := hb.anchor_lt_one
  set st := tileStaircase hord k hlt.1 hlt.2
  have hst_area : st.area = tileArea order k := tileStaircase_area hord k hlt.1 hlt.2
  have hst_max : st.maxRectArea = tileMaxRectArea hord k := by
    classical
    simp [tileMaxRectArea, hlt.1, hlt.2, st]
  have hst_beta : st.maxRectArea < st.area / β := by
    rwa [hst_area, hst_max]
  have hres := st.area_lt_of_beta hβ hst_beta
  rwa [hst_area, tileStaircase_height, tileStaircase_width] at hres

/-- The closed isosceles right triangle `Δ_k` with top edge `a_k` and right angle at the
bottom-right corner `(rightRayEnd order k, order[k].2)` of tile `k` (`main.tex:343-345`). -/
def deltaTriangle (order : List (ℝ × ℝ)) (k : Fin order.length) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | q.2 ≤ order[k.1].2 ∧ q.1 ≤ rightRayEnd order k ∧
    order[k.1].1 + order[k.1].2 ≤ q.1 + q.2 }

/-- Membership characterization for `deltaTriangle`. -/
theorem mem_deltaTriangle_iff (order : List (ℝ × ℝ)) (k : Fin order.length) {q : ℝ × ℝ} :
    q ∈ deltaTriangle order k ↔
      q.2 ≤ order[k.1].2 ∧ q.1 ≤ rightRayEnd order k ∧
        order[k.1].1 + order[k.1].2 ≤ q.1 + q.2 := by
  rfl

/-- The closed isosceles right triangle `Γ_k` with right edge `b_k` and right angle at the
top-left corner `(order[k].1, upRayEnd order k)` of tile `k` (`main.tex:345-346`). -/
def gammaTriangle (order : List (ℝ × ℝ)) (k : Fin order.length) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | q.1 ≤ order[k.1].1 ∧ q.2 ≤ upRayEnd order k ∧
    order[k.1].1 + order[k.1].2 ≤ q.1 + q.2 }

/-- Every interior point of `Δ_k` satisfies strict versions of all three defining inequalities. -/
theorem mem_interior_deltaTriangle_iff (order : List (ℝ × ℝ)) (k : Fin order.length)
    {q : ℝ × ℝ} :
    q ∈ interior (deltaTriangle order k) ↔
      q.2 < order[k.1].2 ∧ q.1 < rightRayEnd order k ∧
        order[k.1].1 + order[k.1].2 < q.1 + q.2 := by
  let Sopen : Set (ℝ × ℝ) :=
    { p | p.2 < order[k.1].2 ∧ p.1 < rightRayEnd order k ∧
      order[k.1].1 + order[k.1].2 < p.1 + p.2 }
  have hopen : IsOpen Sopen := by
    have hS : Sopen = { p : ℝ × ℝ | p.2 < order[k.1].2 } ∩
        { p : ℝ × ℝ | p.1 < rightRayEnd order k } ∩
        { p : ℝ × ℝ | order[k.1].1 + order[k.1].2 < p.1 + p.2 } := by
      ext p; simp [Sopen, and_assoc]
    rw [hS]
    exact ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd))
  have hsub : Sopen ⊆ deltaTriangle order k := fun p hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  constructor
  · intro hq
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
    obtain ⟨ε, hε, hball⟩ := hq
    have h1 : (q.1, q.2 + ε / 2) ∈ deltaTriangle order k := hball (by
      simp only [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_div, abs_of_pos hε, Nat.abs_ofNat, max_lt_iff]
      exact ⟨hε, by linarith⟩)
    have h2 : (q.1 + ε / 2, q.2) ∈ deltaTriangle order k := hball (by
      simp only [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_div, abs_of_pos hε, Nat.abs_ofNat, max_lt_iff]
      exact ⟨by linarith, hε⟩)
    have h3 : (q.1 - ε / 2, q.2 - ε / 2) ∈ deltaTriangle order k := hball (by
      simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_div, abs_of_pos hε, Nat.abs_ofNat, max_self]
      linarith)
    exact ⟨by linarith [h1.1], by linarith [h2.2.1], by linarith [h3.2.2]⟩
  · intro hq
    exact interior_maximal hsub hopen hq

/-- Every interior point of `Γ_k` satisfies strict versions of all three defining inequalities. -/
theorem mem_interior_gammaTriangle_iff (order : List (ℝ × ℝ)) (k : Fin order.length)
    {q : ℝ × ℝ} :
    q ∈ interior (gammaTriangle order k) ↔
      q.1 < order[k.1].1 ∧ q.2 < upRayEnd order k ∧
        order[k.1].1 + order[k.1].2 < q.1 + q.2 := by
  let Sopen : Set (ℝ × ℝ) :=
    { p | p.1 < order[k.1].1 ∧ p.2 < upRayEnd order k ∧
      order[k.1].1 + order[k.1].2 < p.1 + p.2 }
  have hopen : IsOpen Sopen := by
    have hS : Sopen = { p : ℝ × ℝ | p.1 < order[k.1].1 } ∩
        { p : ℝ × ℝ | p.2 < upRayEnd order k } ∩
        { p : ℝ × ℝ | order[k.1].1 + order[k.1].2 < p.1 + p.2 } := by
      ext p; simp [Sopen, and_assoc]
    rw [hS]
    exact ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd))
  have hsub : Sopen ⊆ gammaTriangle order k := fun p hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  constructor
  · intro hq
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
    obtain ⟨ε, hε, hball⟩ := hq
    have h1 : (q.1 + ε / 2, q.2) ∈ gammaTriangle order k := hball (by
      simp only [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_div, abs_of_pos hε, Nat.abs_ofNat, max_lt_iff]
      exact ⟨by linarith, hε⟩)
    have h2 : (q.1, q.2 + ε / 2) ∈ gammaTriangle order k := hball (by
      simp only [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_div, abs_of_pos hε, Nat.abs_ofNat, max_lt_iff]
      exact ⟨hε, by linarith⟩)
    have h3 : (q.1 - ε / 2, q.2 - ε / 2) ∈ gammaTriangle order k := hball (by
      simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_div, abs_of_pos hε, Nat.abs_ofNat, max_self]
      linarith)
    exact ⟨by linarith [h1.1], by linarith [h2.2.1], by linarith [h3.2.2]⟩
  · intro hq
    exact interior_maximal hsub hopen hq

/-- **Lemma 3.4 (Δ part)** (``, `main.tex:503-506`; Lemma 3.3 of Dumitrescu–Tóth
2015): for every `k`, the interior of `Δ_k` is disjoint from `S`. -/
theorem lemma_DT3_3_delta {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) :
    ∀ q ∈ S.points, q ∉ interior (deltaTriangle order k) := by
  intro q hq hqin
  rw [mem_interior_deltaTriangle_iff] at hqin
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ((hord.isPointOrder.mem_iff q).mpr hq)
  have hjk : j < k.1 := hord.lt_index_of_gt hj k.2 (by simpa [sumCoord_eq_add, hget] using hqin.2.2)
  have hle : rightRayEnd order k ≤ order[j].1 :=
    (le_rightRayEnd_iff order k _).mp le_rfl |>.2 ⟨j, hj⟩ hjk (hget ▸ hqin.1.le)
  rw [hget] at hle
  linarith [hqin.2.1]

/-- **Lemma 3.4 (Γ part)** (``, `main.tex:503-506`; Lemma 3.3 of Dumitrescu–Tóth
2015): for every `k`, the interior of `Γ_k` is disjoint from `S`. -/
theorem lemma_DT3_3_gamma {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) :
    ∀ q ∈ S.points, q ∉ interior (gammaTriangle order k) := by
  intro q hq hqin
  rw [mem_interior_gammaTriangle_iff] at hqin
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ((hord.isPointOrder.mem_iff q).mpr hq)
  have hjk : j < k.1 := hord.lt_index_of_gt hj k.2 (by simpa [sumCoord_eq_add, hget] using hqin.2.2)
  have hle : upRayEnd order k ≤ order[j].2 :=
    (le_upRayEnd_iff order k _).mp le_rfl |>.2 ⟨j, hj⟩ hjk (hget ▸ hqin.1.le)
  rw [hget] at hle
  linarith [hqin.2.1]

end

end Papers.arxiv_2102_05747
