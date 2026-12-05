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

public import Papers.arxiv_2102_05747.SupportShapes

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging Argument and Lemma 3.5

This module formalizes the charging bound of Section 3 of `arXiv:2102.05747` (`main.tex:508-662`):

- Geometric edge analysis in the directed graph `G` (`main.tex:525-570`), including the triangle
  `C_j` above `A_j` and statement `(i)`: if `A_i` intersects `A_j` with `y_j < y_i`, then
  `A_i ⊆ C_j ∪ A_j`.
- Sibling strip disjointness and upward stacking in shear coordinates `(u, y) = (x + y, y)` to
  prove **Lemma 3.5** (`lemma_lb3`, ``, `main.tex:508-513`): for every level-1
  parallelogram `A_j`, the total area of all `A_i` (`i ≠ j`) with a directed path to `A_j` in `G`
  is at most `(1 / (2 (α - λ))) * area(A_j)`.
- Combined total area bound for all `A_i`-parallelograms of `β`-tiles (`sum_tileParallelogramA_le`).

## Main definitions

- `triangleC`, `paraAParentStep`, `paraAIterParent`, `ReachesInG`, `paraADepth`, `paraARoot`,
  `paraADescendants`.

## Main results

- `tileParallelogramA_subset_triangleC_union`: statement `(i)` (`main.tex:568-570`).
- `lemma_lb3`: Lemma 3.5 (``, `main.tex:508-513`).
- `sum_tileParallelogramA_le`: combined upper bound on `∑ area(A_i)` over all `β`-tiles.
-/

namespace Papers.arxiv_2102_05747

open MeasureTheory Set

public section

/-! ### Triangle `C_j` and Edge Geometry in `G` -/

/-- The closed triangle `C_j` above `A_j` (`main.tex:540-543`), bounded below by `a_j'`, on the
left by the slope `-1` line through `p`, and on the upper right by the slope `-λ / α` line through
`(p.1 + w', p.2)`. -/
def triangleC (p : ℝ × ℝ) (w' α lam : ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | p.2 ≤ q.2 ∧ p.1 + p.2 ≤ q.1 + q.2 ∧
    (α - lam) * (q.2 - p.2) ≤ lam * (p.1 + p.2 + w' - (q.1 + q.2)) }

/-- Membership characterization for `triangleC`. -/
theorem mem_triangleC_iff (p : ℝ × ℝ) (w' α lam : ℝ) (q : ℝ × ℝ) :
    q ∈ triangleC p w' α lam ↔
      p.2 ≤ q.2 ∧ p.1 + p.2 ≤ q.1 + q.2 ∧
        (α - lam) * (q.2 - p.2) ≤ lam * (p.1 + p.2 + w' - (q.1 + q.2)) := by rfl

/-- Key edge inequalities (`main.tex:529-566`): whenever `A_i` and `A_j` intersect with
`order[j].2 < order[i].2`, we have `x_j + y_j ≤ x_i + y_i`, `rightRayEnd i ≤ x_j + |a_j'|`,
`(α - λ) * |a_i'| < (x_j + y_j + |a_j'|) - (x_i + y_i + |a_i'|)`, and `y_i - y_j ≤ λ * |a_i'|`. -/
theorem paraA_edge_geometry {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β)
    {i j : Fin order.length} (hi : IsBetaTile hord i β) (hj : IsBetaTile hord j β)
    (hy : order[j.1].2 < order[i.1].2)
    (hint : (tileParallelogramA hord hα hβ lam i hi ∩
      tileParallelogramA hord hα hβ lam j hj).Nonempty) :
    let wi := tileMainWidth hord hα hβ i hi
    let wj := tileMainWidth hord hα hβ j hj
    order[j.1].1 + order[j.1].2 ≤ order[i.1].1 + order[i.1].2 ∧
    rightRayEnd order i ≤ order[j.1].1 + wj ∧
    (α - lam) * wi <
      (order[j.1].1 + order[j.1].2 + wj) - (order[i.1].1 + order[i.1].2 + wi) ∧
    order[i.1].2 - order[j.1].2 ≤ lam * wi := by
  set wi := tileMainWidth hord hα hβ i hi
  set wj := tileMainWidth hord hα hβ j hj
  have hwi : 0 < wi := tileMainWidth_pos hord hα hβ i hi
  have hwj : 0 < wj := tileMainWidth_pos hord hα hβ j hj
  have hratio_i : (1 + α) * wi < rightRayEnd order i - order[i.1].1 :=
    one_add_alpha_mul_tileMainWidth_lt hord hα hβ i hi
  obtain ⟨z, hzi, hzj⟩ := hint
  rw [mem_tileParallelogramA_iff, mem_parallelogramA_iff] at hzi hzj
  have hy_diff : order[i.1].2 - order[j.1].2 ≤ lam * wi := by linarith [hzi.1, hzj.2.1]
  have hu_le : order[j.1].1 + order[j.1].2 ≤ order[i.1].1 + order[i.1].2 := by
    by_contra hlt
    push Not at hlt
    have hxj_lt : order[j.1].1 < rightRayEnd order i := by
      have hu_j_le : order[j.1].1 + order[j.1].2 ≤ order[i.1].1 + order[i.1].2 + wi := by
        linarith [hzi.2.2.2, hzj.2.2.1]
      nlinarith
    have hmem : order[j.1] ∈ interior (deltaTriangle order i) :=
      (mem_interior_deltaTriangle_iff order i).mpr ⟨hy, hxj_lt, hlt⟩
    exact lemma_DT3_3_delta hord i order[j.1] (hord.isPointOrder.getElem_mem j.2) hmem
  have hray_le : rightRayEnd order i ≤ order[j.1].1 + wj := by
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hmj, hmx, hmy, xPrev, _, hxPrev_lt, hceil⟩ :=
      tileRightTip_corner_exists hord hα hβ j hj
    have hm_sum : order[i.1].1 + order[i.1].2 < order[m.1].1 + order[m.1].2 := by
      have hui_le : order[i.1].1 + order[i.1].2 ≤ order[j.1].1 + order[j.1].2 + wj := by
        linarith [hzi.2.2.1, hzj.2.2.2]
      linarith
    have hm_y : order[m.1].2 < order[i.1].2 := by
      by_contra hge
      push Not at hge
      have hij_ne : i.1 ≠ j.1 := fun heq ↦ by
        have : order[i.1].2 = order[j.1].2 := by simp [heq]
        linarith
      rcases lt_or_gt_of_ne hij_ne with hij | hji
      · have hxi_lt : order[i.1].1 < order[m.1].1 := by
          have hui_le : order[i.1].1 + order[i.1].2 ≤ order[j.1].1 + order[j.1].2 + wj := by
            linarith [hzi.2.2.1, hzj.2.2.2]
          linarith
        set xStar := max order[i.1].1 xPrev
        have hxStar_lt : xStar < order[m.1].1 := max_lt hxi_lt hxPrev_lt
        have hceil_gt : order[m.1].2 < tileCeiling order j xStar :=
          hceil xStar (le_max_right _ _) hxStar_lt
        have hceil_le : tileCeiling order j xStar ≤ order[i.1].2 :=
          (le_tileCeiling_iff order j xStar _).mp le_rfl |>.2 i hij (le_max_left _ _)
        linarith
      · have hle : rightRayEnd order i ≤ order[j.1].1 :=
          (le_rightRayEnd_iff order i _).mp le_rfl |>.2 j hji hy.le
        linarith
    have hmem : order[m.1] ∈ interior (deltaTriangle order i) :=
      (mem_interior_deltaTriangle_iff order i).mpr ⟨hm_y, by linarith, hm_sum⟩
    exact lemma_DT3_3_delta hord i order[m.1] (hord.isPointOrder.getElem_mem m.2) hmem
  refine ⟨hu_le, hray_le, ?_, hy_diff⟩
  nlinarith

/-- Statement `(i)` (`main.tex:568-570`): if `A_i` intersects `A_j` and `order[j].2 < order[i].2`,
then `A_i ⊆ C_j ∪ A_j`. -/
theorem tileParallelogramA_subset_triangleC_union {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β)
    {i j : Fin order.length} (hi : IsBetaTile hord i β) (hj : IsBetaTile hord j β)
    (hy : order[j.1].2 < order[i.1].2)
    (hint : (tileParallelogramA hord hα hβ lam i hi ∩
      tileParallelogramA hord hα hβ lam j hj).Nonempty) :
    tileParallelogramA hord hα hβ lam i hi ⊆
      triangleC order[j.1] (tileMainWidth hord hα hβ j hj) α lam ∪
        tileParallelogramA hord hα hβ lam j hj := by
  have ⟨hu_le, _, hgap, hy_diff⟩ := paraA_edge_geometry hord hα hlam hlamα hβ hi hj hy hint
  set wi := tileMainWidth hord hα hβ i hi
  set wj := tileMainWidth hord hα hβ j hj
  have hwi : 0 < wi := tileMainWidth_pos hord hα hβ i hi
  have hwi_lt_wj : wi < wj := by nlinarith
  intro q hq
  rw [mem_tileParallelogramA_iff, mem_parallelogramA_iff] at hq
  by_cases hqy : q.2 ≤ order[j.1].2
  · right
    rw [mem_tileParallelogramA_iff, mem_parallelogramA_iff]
    refine ⟨by nlinarith [hq.1], hqy, by linarith [hq.2.2.1], by nlinarith [hq.2.2.2]⟩
  · left
    push Not at hqy
    rw [mem_triangleC_iff]
    refine ⟨hqy.le, by linarith [hq.2.2.1], ?_⟩
    nlinarith [hq.2.1, hq.2.2.2]

/-- Sibling strip disjointness (`main.tex:590-605`): two distinct `β`-tiles with the same parent
in `G` have disjoint closed `u`-projections `[x_i + y_i, x_i + y_i + |a_i'|]`. -/
theorem sibling_uInterval_disjoint {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β)
    {i₁ i₂ p : Fin order.length} (hi₁ : IsBetaTile hord i₁ β) (hi₂ : IsBetaTile hord i₂ β)
    (hne : i₁ ≠ i₂)
    (hp₁ : paraAParent hord hα hβ lam i₁ hi₁ = some p)
    (hp₂ : paraAParent hord hα hβ lam i₂ hi₂ = some p) :
    Disjoint
      (Icc (order[i₁.1].1 + order[i₁.1].2)
        (order[i₁.1].1 + order[i₁.1].2 + tileMainWidth hord hα hβ i₁ hi₁))
      (Icc (order[i₂.1].1 + order[i₂.1].2)
        (order[i₂.1].1 + order[i₂.1].2 + tileMainWidth hord hα hβ i₂ hi₂)) := by
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨hp, hpy₁, hint₁, hmax₁⟩ := paraAParent_eq_some_spec hord hα hβ lam hi₁ hp₁
  obtain ⟨_, hpy₂, hint₂, hmax₂⟩ := paraAParent_eq_some_spec hord hα hβ lam hi₂ hp₂
  have hwi₁ : 0 < tileMainWidth hord hα hβ i₁ hi₁ := tileMainWidth_pos hord hα hβ i₁ hi₁
  have hwi₂ : 0 < tileMainWidth hord hα hβ i₂ hi₂ := tileMainWidth_pos hord hα hβ i₂ hi₂
  rcases lt_trichotomy order[i₁.1].2 order[i₂.1].2 with hlt | heq | hgt
  · obtain ⟨z, hz₂, hzp⟩ := hint₂
    rw [mem_tileParallelogramA_iff, mem_parallelogramA_iff] at hz₂ hzp
    have hq_in : (u - order[i₁.1].2, order[i₁.1].2) ∈
        tileParallelogramA hord hα hβ lam i₂ hi₂ ∩ tileParallelogramA hord hα hβ lam i₁ hi₁ := by
      refine ⟨?_, ?_⟩
      · rw [mem_tileParallelogramA_iff, mem_parallelogramA_iff]
        exact ⟨by linarith [hz₂.1, hzp.2.1], hlt.le, by linarith [hu₂.1], by linarith [hu₂.2]⟩
      · rw [mem_tileParallelogramA_iff, mem_parallelogramA_iff]
        exact ⟨by nlinarith, le_rfl, by linarith [hu₁.1], by linarith [hu₁.2]⟩
    have hle := hmax₂ i₁ hi₁ hlt ⟨_, hq_in⟩
    linarith
  · have hdisj := tileParallelogramA_disjoint_of_eq_y hord hα hlamα hβ hi₁ hi₂ hne heq
    have hq₁ : (u - order[i₁.1].2, order[i₁.1].2) ∈ tileParallelogramA hord hα hβ lam i₁ hi₁ := by
      rw [mem_tileParallelogramA_iff, mem_parallelogramA_iff]
      exact ⟨by nlinarith, le_rfl, by linarith [hu₁.1], by linarith [hu₁.2]⟩
    have hq₂ : (u - order[i₁.1].2, order[i₁.1].2) ∈ tileParallelogramA hord hα hβ lam i₂ hi₂ := by
      rw [mem_tileParallelogramA_iff, mem_parallelogramA_iff]
      exact ⟨by nlinarith [heq], heq.le, by linarith [hu₂.1], by linarith [hu₂.2]⟩
    exact Set.disjoint_left.mp hdisj hq₁ hq₂
  · obtain ⟨z, hz₁, hzp⟩ := hint₁
    rw [mem_tileParallelogramA_iff, mem_parallelogramA_iff] at hz₁ hzp
    have hq_in : (u - order[i₂.1].2, order[i₂.1].2) ∈
        tileParallelogramA hord hα hβ lam i₁ hi₁ ∩ tileParallelogramA hord hα hβ lam i₂ hi₂ := by
      refine ⟨?_, ?_⟩
      · rw [mem_tileParallelogramA_iff, mem_parallelogramA_iff]
        exact ⟨by linarith [hz₁.1, hzp.2.1], hgt.le, by linarith [hu₁.1], by linarith [hu₁.2]⟩
      · rw [mem_tileParallelogramA_iff, mem_parallelogramA_iff]
        exact ⟨by nlinarith, le_rfl, by linarith [hu₂.1], by linarith [hu₂.2]⟩
    have hle := hmax₁ i₂ hi₂ hgt ⟨_, hq_in⟩
    linarith

/-! ### Paths, Roots, Depths, and Vertical Stacking in `G` -/

/-- Total parent step in `G`: returns `paraAParent` on `β`-tiles and `none` otherwise. -/
noncomputable def paraAParentStep {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (i : Fin order.length) : Option (Fin order.length) := by
  classical
  exact if hi : IsBetaTile hord i β then paraAParent hord hα hβ lam i hi else none

/-- Iterated parent lookup along directed edges in `G`. -/
noncomputable def paraAIterParent {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ) :
    ℕ → Fin order.length → Option (Fin order.length)
  | 0, i => some i
  | d + 1, i =>
      match paraAParentStep hord hα hβ lam i with
      | none => none
      | some p => paraAIterParent hord hα hβ lam d p

/-- Reachability along a (possibly empty) directed path in `G`. -/
def ReachesInG {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (i j : Fin order.length) : Prop :=
  ∃ d : ℕ, paraAIterParent hord hα hβ lam d i = some j

/-- The `Finset` of `β`-tile indices `i ≠ j` with a directed path in `G` to `j`. -/
noncomputable def paraADescendants {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (j : Fin order.length) : Finset (Fin order.length) := by
  classical
  exact (betaTiles hord β).filter fun i ↦ i ≠ j ∧ ReachesInG hord hα hβ lam i j

/-- Membership characterization for `paraADescendants`. -/
theorem mem_paraADescendants_iff {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    {j i : Fin order.length} :
    i ∈ paraADescendants hord hα hβ lam j ↔
      IsBetaTile hord i β ∧ i ≠ j ∧ ReachesInG hord hα hβ lam i j := by
  classical
  simp [paraADescendants, mem_betaTiles_iff]

/-- Every descendant in `paraADescendants` is a `β`-tile. -/
theorem isBetaTile_of_mem_paraADescendants {S : PointSet} {order : List (ℝ × ℝ)}
    {hord : IsSumOrder S order} {α β : ℝ} {hα : 0 < α} {hβ : 3 + 2 * α ≤ β} {lam : ℝ}
    {j i : Fin order.length} (hi : i ∈ paraADescendants hord hα hβ lam j) :
    IsBetaTile hord i β :=
  ((mem_paraADescendants_iff hord hα hβ lam).mp hi).1

private theorem paraAParentStep_eq_some_iff {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    {i p : Fin order.length} :
    paraAParentStep hord hα hβ lam i = some p ↔
      ∃ hi : IsBetaTile hord i β, paraAParent hord hα hβ lam i hi = some p := by
  classical
  unfold paraAParentStep
  split_ifs with hi
  · exact ⟨fun h ↦ ⟨hi, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · exact ⟨fun h ↦ by simp at h, fun ⟨h, _⟩ ↦ (hi h).elim⟩

private theorem paraAParentStep_eq_none_of_beta {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    {i : Fin order.length} (hi : IsBetaTile hord i β) :
    paraAParentStep hord hα hβ lam i = none ↔ paraAParent hord hα hβ lam i hi = none := by
  classical
  unfold paraAParentStep
  simp [hi]

private theorem paraAIterParent_succ {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (d : ℕ) (i : Fin order.length) :
    paraAIterParent hord hα hβ lam (d + 1) i =
      match paraAParentStep hord hα hβ lam i with
      | none => none
      | some p => paraAIterParent hord hα hβ lam d p := rfl

private theorem paraAIterParent_beta {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ) :
    ∀ (d : ℕ) {i j : Fin order.length},
      IsBetaTile hord i β → paraAIterParent hord hα hβ lam d i = some j →
      IsBetaTile hord j β := by
  intro d
  induction d with
  | zero =>
      intro i j hi h
      exact Option.some.inj h ▸ hi
  | succ d ih =>
      intro i j hi h
      rw [paraAIterParent_succ] at h
      cases hstep : paraAParentStep hord hα hβ lam i with
      | none => simp [hstep] at h
      | some p =>
          simp only [hstep] at h
          obtain ⟨_, hpar⟩ := (paraAParentStep_eq_some_iff hord hα hβ lam).mp hstep
          obtain ⟨hp, _, _, _⟩ := paraAParent_eq_some_spec hord hα hβ lam hi hpar
          exact ih hp h

private theorem exists_path_to_levelOne {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (i : Fin order.length) :
    ∃ d : ℕ, ∃ j : Fin order.length,
      paraAIterParent hord hα hβ lam d i = some j ∧
      paraAParentStep hord hα hβ lam j = none := by
  classical
  let belowCnt (k : Fin order.length) : ℕ :=
    ((betaTiles hord β).filter fun q ↦ order[q.1].2 < order[k.1].2).card
  suffices ∀ n : ℕ, ∀ k : Fin order.length, belowCnt k ≤ n →
      ∃ d : ℕ, ∃ j : Fin order.length,
        paraAIterParent hord hα hβ lam d k = some j ∧
        paraAParentStep hord hα hβ lam j = none from
    this (belowCnt i) i le_rfl
  intro n
  induction n with
  | zero =>
      intro k hk
      cases hstep : paraAParentStep hord hα hβ lam k with
      | none => exact ⟨0, k, rfl, hstep⟩
      | some p =>
          obtain ⟨hk_b, hpar⟩ := (paraAParentStep_eq_some_iff hord hα hβ lam).mp hstep
          obtain ⟨hp_b, hpy, _, _⟩ := paraAParent_eq_some_spec hord hα hβ lam hk_b hpar
          have hmem : p ∈ (betaTiles hord β).filter fun q ↦ order[q.1].2 < order[k.1].2 :=
            Finset.mem_filter.mpr ⟨(mem_betaTiles_iff hord β p).mpr hp_b, hpy⟩
          have hpos : 0 < belowCnt k := Finset.card_pos.mpr ⟨p, hmem⟩
          omega
  | succ n ih =>
      intro k hk
      cases hstep : paraAParentStep hord hα hβ lam k with
      | none => exact ⟨0, k, rfl, hstep⟩
      | some p =>
          obtain ⟨hk_b, hpar⟩ := (paraAParentStep_eq_some_iff hord hα hβ lam).mp hstep
          obtain ⟨hp_b, hpy, _, _⟩ := paraAParent_eq_some_spec hord hα hβ lam hk_b hpar
          have hss : ((betaTiles hord β).filter fun q ↦ order[q.1].2 < order[p.1].2) ⊂
              ((betaTiles hord β).filter fun q ↦ order[q.1].2 < order[k.1].2) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩
            · have hm := Finset.mem_filter.mp hq
              exact Finset.mem_filter.mpr ⟨hm.1, lt_trans hm.2 hpy⟩
            · have hp_in : p ∈ (betaTiles hord β).filter fun q ↦ order[q.1].2 < order[k.1].2 :=
                Finset.mem_filter.mpr ⟨(mem_betaTiles_iff hord β p).mpr hp_b, hpy⟩
              rw [← heq] at hp_in
              exact lt_irrefl _ (Finset.mem_filter.mp hp_in).2
          have hlt : belowCnt p < belowCnt k := Finset.card_lt_card hss
          obtain ⟨d, j, hj, hnone⟩ := ih p (by omega)
          exact ⟨d + 1, j, by rw [paraAIterParent_succ, hstep]; exact hj, hnone⟩

/-- Depth of a node in `G` (number of edges to its unique level-1 root; `0` at level 1). -/
noncomputable def paraADepth {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (i : Fin order.length) : ℕ := by
  classical
  exact Nat.find (exists_path_to_levelOne hord hα hβ lam i)

/-- The unique level-1 root reached from `i` in `G`. -/
noncomputable def paraARoot {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (i : Fin order.length) : Fin order.length := by
  classical
  exact (Nat.find_spec (exists_path_to_levelOne hord hα hβ lam i)).choose

private theorem paraARoot_spec {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (i : Fin order.length) :
    paraAIterParent hord hα hβ lam (paraADepth hord hα hβ lam i) i =
      some (paraARoot hord hα hβ lam i) ∧
    paraAParentStep hord hα hβ lam (paraARoot hord hα hβ lam i) = none := by
  classical
  exact (Nat.find_spec (exists_path_to_levelOne hord hα hβ lam i)).choose_spec

private theorem paraAIterParent_none_of_gt {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ) :
    ∀ (d₁ d₂ : ℕ) (i j : Fin order.length),
      paraAIterParent hord hα hβ lam d₁ i = some j →
      paraAParentStep hord hα hβ lam j = none →
      d₁ < d₂ → paraAIterParent hord hα hβ lam d₂ i = none := by
  intro d₁
  induction d₁ with
  | zero =>
      intro d₂ i j h1 hnone hlt
      have hij : i = j := Option.some.inj h1
      subst hij
      cases d₂ with
      | zero => omega
      | succ d₂ => rw [paraAIterParent_succ, hnone]
  | succ d₁ ih =>
      intro d₂ i j h1 hnone hlt
      cases d₂ with
      | zero => omega
      | succ d₂ =>
          rw [paraAIterParent_succ] at h1 ⊢
          cases hstep : paraAParentStep hord hα hβ lam i with
          | none => simp [hstep] at h1
          | some p =>
              simp only [hstep] at h1 ⊢
              exact ih d₂ p j h1 hnone (by omega)

private theorem paraADepth_eq_zero_iff {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (i : Fin order.length) :
    paraADepth hord hα hβ lam i = 0 ↔ paraAParentStep hord hα hβ lam i = none := by
  constructor
  · intro h0
    have ⟨hiter, hnone⟩ := paraARoot_spec hord hα hβ lam i
    rw [h0] at hiter
    have heq : i = paraARoot hord hα hβ lam i := Option.some.inj hiter
    rwa [heq]
  · intro hnone
    classical
    exact Nat.eq_zero_of_le_zero (Nat.find_min' _ ⟨i, rfl, hnone⟩)

private theorem paraADepth_step {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    {i p : Fin order.length} (hstep : paraAParentStep hord hα hβ lam i = some p) :
    paraADepth hord hα hβ lam i = paraADepth hord hα hβ lam p + 1 ∧
    paraARoot hord hα hβ lam i = paraARoot hord hα hβ lam p := by
  have ⟨hiter_p, hnone_p⟩ := paraARoot_spec hord hα hβ lam p
  have ⟨hiter_i, hnone_i⟩ := paraARoot_spec hord hα hβ lam i
  have hiter_i' : paraAIterParent hord hα hβ lam (paraADepth hord hα hβ lam p + 1) i =
      some (paraARoot hord hα hβ lam p) := by
    rw [paraAIterParent_succ, hstep]; exact hiter_p
  have hdepth_eq : paraADepth hord hα hβ lam i = paraADepth hord hα hβ lam p + 1 := by
    rcases lt_trichotomy (paraADepth hord hα hβ lam i) (paraADepth hord hα hβ lam p + 1) with
        hlt | heq | hgt
    · have hnone := paraAIterParent_none_of_gt hord hα hβ lam _ _ i _ hiter_i hnone_i hlt
      rw [hnone] at hiter_i'; simp at hiter_i'
    · exact heq
    · have hnone := paraAIterParent_none_of_gt hord hα hβ lam _ _ i _ hiter_i' hnone_p hgt
      rw [hnone] at hiter_i; simp at hiter_i
  refine ⟨hdepth_eq, ?_⟩
  rw [hdepth_eq] at hiter_i
  exact Option.some.inj (hiter_i.symm.trans hiter_i')

private theorem paraARoot_mem_levelOne {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    {i : Fin order.length} (hi : IsBetaTile hord i β) :
    paraARoot hord hα hβ lam i ∈ levelOneBetaTiles hord hα hβ lam := by
  have ⟨hiter, hnone⟩ := paraARoot_spec hord hα hβ lam i
  have hrb := paraAIterParent_beta hord hα hβ lam _ hi hiter
  rw [mem_levelOneBetaTiles_iff]
  exact ⟨hrb, (paraAParentStep_eq_none_of_beta hord hα hβ lam hrb).mp hnone⟩

/-- A `β`-tile `i` has a directed path in `G` to a level-1 node `j` iff `paraARoot i = j`. -/
theorem reachesInG_levelOne_iff_root_eq {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    {i j : Fin order.length} (hj : j ∈ levelOneBetaTiles hord hα hβ lam) :
    ReachesInG hord hα hβ lam i j ↔ paraARoot hord hα hβ lam i = j := by
  have ⟨hjb, hj_par⟩ := (mem_levelOneBetaTiles_iff hord hα hβ lam j).mp hj
  have hj_none : paraAParentStep hord hα hβ lam j = none :=
    (paraAParentStep_eq_none_of_beta hord hα hβ lam hjb).mpr hj_par
  have ⟨hiter_i, hnone_i⟩ := paraARoot_spec hord hα hβ lam i
  constructor
  · rintro ⟨d, hd⟩
    rcases lt_trichotomy d (paraADepth hord hα hβ lam i) with hlt | heq | hgt
    · have hnone := paraAIterParent_none_of_gt hord hα hβ lam _ _ i _ hd hj_none hlt
      rw [hnone] at hiter_i; simp at hiter_i
    · rw [heq] at hd
      exact Option.some.inj (hiter_i.symm.trans hd)
    · have hnone := paraAIterParent_none_of_gt hord hα hβ lam _ _ i _ hiter_i hnone_i hgt
      rw [hnone] at hd; simp at hd
  · intro heq
    exact ⟨paraADepth hord hα hβ lam i, heq ▸ hiter_i⟩

private theorem paraAIterParent_depth_add {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ) :
    ∀ (d : ℕ) {i j : Fin order.length},
      paraAIterParent hord hα hβ lam d i = some j →
      paraADepth hord hα hβ lam j + d = paraADepth hord hα hβ lam i := by
  intro d
  induction d with
  | zero =>
      intro i j h
      have heq := Option.some.inj h; subst heq; omega
  | succ d ih =>
      intro i j h
      rw [paraAIterParent_succ] at h
      cases hstep : paraAParentStep hord hα hβ lam i with
      | none => simp [hstep] at h
      | some p =>
          simp only [hstep] at h
          have h1 := ih h
          have h2 := (paraADepth_step hord hα hβ lam hstep).1
          omega

/-- Auxiliary fuel-based vertical stacking height in `(u, y)`-coordinates. -/
private noncomputable def stackTopAux {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ) :
    ℕ → Fin order.length → ℝ
  | 0, i => order[i.1].2
  | d + 1, i => by
      classical
      exact match paraAParentStep hord hα hβ lam i with
        | none => order[i.1].2
        | some p =>
            stackTopAux hord hα hβ lam d p +
              if hi : IsBetaTile hord i β then lam * tileMainWidth hord hα hβ i hi else 0

/-- Vertical top coordinate of `A_i` after upward stacking in shear coordinates `(u, y)`. -/
private noncomputable def stackTop {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (i : Fin order.length) : ℝ :=
  stackTopAux hord hα hβ lam (paraADepth hord hα hβ lam i) i

private theorem stackTop_levelOne {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    {j : Fin order.length} (hnone : paraAParentStep hord hα hβ lam j = none) :
    stackTop hord hα hβ lam j = order[j.1].2 := by
  unfold stackTop
  rw [(paraADepth_eq_zero_iff hord hα hβ lam j).mpr hnone]
  rfl

private theorem stackTop_step {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    {i p : Fin order.length} (hi : IsBetaTile hord i β)
    (hstep : paraAParentStep hord hα hβ lam i = some p) :
    stackTop hord hα hβ lam i =
      stackTop hord hα hβ lam p + lam * tileMainWidth hord hα hβ i hi := by
  classical
  unfold stackTop
  rw [(paraADepth_step hord hα hβ lam hstep).1]
  simp [stackTopAux, hstep, hi]

private theorem stackTop_mono_of_iter {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hβ : 3 + 2 * α ≤ β) :
    ∀ (d : ℕ) {i j : Fin order.length},
      IsBetaTile hord i β → paraAIterParent hord hα hβ lam d i = some j →
      stackTop hord hα hβ lam j ≤ stackTop hord hα hβ lam i := by
  intro d
  induction d with
  | zero =>
      intro i j _ h
      have heq := Option.some.inj h; subst heq; exact le_rfl
  | succ d ih =>
      intro i j hi h
      rw [paraAIterParent_succ] at h
      cases hstep : paraAParentStep hord hα hβ lam i with
      | none => simp [hstep] at h
      | some p =>
          simp only [hstep] at h
          obtain ⟨_, hpar⟩ := (paraAParentStep_eq_some_iff hord hα hβ lam).mp hstep
          obtain ⟨hp, _, _, _⟩ := paraAParent_eq_some_spec hord hα hβ lam hi hpar
          have hle := ih hp h
          rw [stackTop_step hord hα hβ lam hi hstep]
          have hwi := tileMainWidth_pos hord hα hβ i hi
          nlinarith

/-- Induction invariant for stacked rectangles along any path in `G`:
every node `i` reaching level-1 root `j` stays inside the shear triangle `C_j^shear`. -/
private theorem stackTop_invariant {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β) :
    ∀ (d : ℕ) (i : Fin order.length) (hi : IsBetaTile hord i β),
      paraADepth hord hα hβ lam i = d →
      let j := paraARoot hord hα hβ lam i
      let hj : IsBetaTile hord j β :=
        isBetaTile_of_mem_levelOne (paraARoot_mem_levelOne hord hα hβ lam hi)
      let wi := tileMainWidth hord hα hβ i hi
      let wj := tileMainWidth hord hα hβ j hj
      order[j.1].1 + order[j.1].2 ≤ order[i.1].1 + order[i.1].2 ∧
      order[i.1].1 + order[i.1].2 + wi ≤ order[j.1].1 + order[j.1].2 + wj ∧
      order[j.1].2 ≤ stackTop hord hα hβ lam i ∧
      (α - lam) * (stackTop hord hα hβ lam i - order[j.1].2) ≤
        lam * ((order[j.1].1 + order[j.1].2 + wj) - (order[i.1].1 + order[i.1].2 + wi)) := by
  intro d
  induction d with
  | zero =>
      intro i hi hd
      have hnone := (paraADepth_eq_zero_iff hord hα hβ lam i).mp hd
      have ⟨hiter, _⟩ := paraARoot_spec hord hα hβ lam i
      rw [hd] at hiter
      have hroot : paraARoot hord hα hβ lam i = i := (Option.some.inj hiter).symm
      dsimp only
      simp only [hroot, stackTop_levelOne hord hα hβ lam hnone,
        sub_self, mul_zero, le_rfl, and_self]
  | succ d ih =>
      intro i hi hd
      cases hstep : paraAParentStep hord hα hβ lam i with
      | none =>
          have h0 := (paraADepth_eq_zero_iff hord hα hβ lam i).mpr hstep
          omega
      | some p =>
          have ⟨hdp, hroot⟩ := paraADepth_step hord hα hβ lam hstep
          obtain ⟨_, hpar⟩ := (paraAParentStep_eq_some_iff hord hα hβ lam).mp hstep
          obtain ⟨hp, hpy, hint, _⟩ := paraAParent_eq_some_spec hord hα hβ lam hi hpar
          have hinv_p := ih p hp (by omega)
          have hedge := paraA_edge_geometry hord hα hlam hlamα hβ hi hp hpy hint
          have hst_eq := stackTop_step hord hα hβ lam hi hstep
          have hwi := tileMainWidth_pos hord hα hβ i hi
          dsimp only at hinv_p ⊢
          simp only [hroot] at hinv_p ⊢
          refine ⟨by linarith [hinv_p.1, hedge.1], by nlinarith [hinv_p.2.1, hedge.2.2.1],
            by nlinarith [hinv_p.2.2.1, hst_eq], ?_⟩
          rw [hst_eq]
          nlinarith [hinv_p.2.2.2, hedge.2.2.1]

/-- Dichotomy for two `β`-tiles with the same root: either they are equal, one reaches the other
in `≥ 1` steps, or their closed `u`-intervals are disjoint. -/
private theorem ancestor_or_u_disjoint {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β) :
    ∀ (N : ℕ) {a b : Fin order.length} (ha : IsBetaTile hord a β) (hb : IsBetaTile hord b β),
      paraADepth hord hα hβ lam a + paraADepth hord hα hβ lam b ≤ N →
      paraARoot hord hα hβ lam a = paraARoot hord hα hβ lam b →
      a = b ∨
      (∃ d : ℕ, 0 < d ∧ paraAIterParent hord hα hβ lam d a = some b) ∨
      (∃ d : ℕ, 0 < d ∧ paraAIterParent hord hα hβ lam d b = some a) ∨
      Disjoint
        (Icc (order[a.1].1 + order[a.1].2)
          (order[a.1].1 + order[a.1].2 + tileMainWidth hord hα hβ a ha))
        (Icc (order[b.1].1 + order[b.1].2)
          (order[b.1].1 + order[b.1].2 + tileMainWidth hord hα hβ b hb)) := by
  intro N
  induction N with
  | zero =>
      intro a b _ _ hle hroot
      have hda : paraADepth hord hα hβ lam a = 0 := by omega
      have hdb : paraADepth hord hα hβ lam b = 0 := by omega
      have h1 := (paraARoot_spec hord hα hβ lam a).1
      have h2 := (paraARoot_spec hord hα hβ lam b).1
      rw [hda] at h1; rw [hdb] at h2
      left
      exact (Option.some.inj h1).trans (hroot.trans (Option.some.inj h2).symm)
  | succ N ih =>
      intro a b ha hb hle hroot
      by_cases hab : a = b
      · exact Or.inl hab
      · have hstep_case : ∀ {x y : Fin order.length} (hx : IsBetaTile hord x β)
            (hy : IsBetaTile hord y β),
            x ≠ y →
            paraADepth hord hα hβ lam x + paraADepth hord hα hβ lam y ≤ N + 1 →
            paraADepth hord hα hβ lam y ≤ paraADepth hord hα hβ lam x →
            paraARoot hord hα hβ lam x = paraARoot hord hα hβ lam y →
            (∃ d : ℕ, 0 < d ∧ paraAIterParent hord hα hβ lam d x = some y) ∨
            Disjoint
              (Icc (order[x.1].1 + order[x.1].2)
                (order[x.1].1 + order[x.1].2 + tileMainWidth hord hα hβ x hx))
              (Icc (order[y.1].1 + order[y.1].2)
                (order[y.1].1 + order[y.1].2 + tileMainWidth hord hα hβ y hy)) := by
          intro x y hx hy hne hsum hdyx hrt
          have hdx_pos : 0 < paraADepth hord hα hβ lam x := by
            by_contra h0
            have hdx0 : paraADepth hord hα hβ lam x = 0 := by omega
            have hdy0 : paraADepth hord hα hβ lam y = 0 := by omega
            have h1 := (paraARoot_spec hord hα hβ lam x).1
            have h2 := (paraARoot_spec hord hα hβ lam y).1
            rw [hdx0] at h1; rw [hdy0] at h2
            exact hne ((Option.some.inj h1).trans (hrt.trans (Option.some.inj h2).symm))
          cases hstx : paraAParentStep hord hα hβ lam x with
          | none =>
              have := (paraADepth_eq_zero_iff hord hα hβ lam x).mpr hstx
              omega
          | some px =>
              have ⟨hdp, hrt_p⟩ := paraADepth_step hord hα hβ lam hstx
              obtain ⟨_, hpar_x⟩ := (paraAParentStep_eq_some_iff hord hα hβ lam).mp hstx
              obtain ⟨hpx, hpy_x, hint_x, _⟩ := paraAParent_eq_some_spec hord hα hβ lam hx hpar_x
              have hrec := ih hpx hy (by omega) (hrt_p.symm.trans hrt)
              rcases hrec with rfl | ⟨d, _, hd⟩ | ⟨d, hdpos, hd⟩ | hdisj
              · left
                exact ⟨1, Nat.one_pos, by rw [paraAIterParent_succ, hstx]; rfl⟩
              · left
                exact ⟨d + 1, Nat.succ_pos d, by rw [paraAIterParent_succ, hstx]; exact hd⟩
              · have hadd := paraAIterParent_depth_add hord hα hβ lam d hd
                have hd1 : d = 1 := by omega
                subst hd1
                rw [paraAIterParent_succ] at hd
                cases hsty : paraAParentStep hord hα hβ lam y with
                | none => simp [hsty] at hd
                | some py =>
                    simp only [hsty] at hd
                    have hpy_eq : py = px := Option.some.inj hd
                    subst hpy_eq
                    obtain ⟨_, hpar_y⟩ := (paraAParentStep_eq_some_iff hord hα hβ lam).mp hsty
                    right
                    exact sibling_uInterval_disjoint hord hα hlam hlamα hβ hx hy hne hpar_x hpar_y
              · have hedge := paraA_edge_geometry hord hα hlam hlamα hβ hx hpx hpy_x hint_x
                have hwx := tileMainWidth_pos hord hα hβ x hx
                have hsub :
                    Icc (order[x.1].1 + order[x.1].2)
                      (order[x.1].1 + order[x.1].2 + tileMainWidth hord hα hβ x hx) ⊆
                    Icc (order[px.1].1 + order[px.1].2)
                      (order[px.1].1 + order[px.1].2 + tileMainWidth hord hα hβ px hpx) := by
                  intro u hu
                  exact ⟨le_trans hedge.1 hu.1, by nlinarith [hedge.2.2.1, hu.2]⟩
                right
                exact hdisj.mono_left hsub
        rcases le_total (paraADepth hord hα hβ lam b) (paraADepth hord hα hβ lam a) with hba | hab'
        · rcases hstep_case ha hb hab hle hba hroot with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inr h2))
        · rcases hstep_case hb ha (Ne.symm hab) (by omega) hab' hroot.symm with h1 | h2
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr h2.symm))

/-- The triangle `C_j` in shear coordinates `(u, y) = (x + y, y)`. -/
private def shearTriangleC (u0 y0 w' α lam : ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | u0 ≤ q.1 ∧ q.1 ≤ u0 + w' ∧ y0 ≤ q.2 ∧
    (α - lam) * (q.2 - y0) ≤ lam * (u0 + w' - q.1) }

private theorem measurableSet_shearTriangleC (u0 y0 w' α lam : ℝ) :
    MeasurableSet (shearTriangleC u0 y0 w' α lam) := by
  have h : shearTriangleC u0 y0 w' α lam =
      { q : ℝ × ℝ | u0 ≤ q.1 } ∩ { q | q.1 ≤ u0 + w' } ∩ { q | y0 ≤ q.2 } ∩
      { q | (α - lam) * (q.2 - y0) ≤ lam * (u0 + w' - q.1) } := by
    ext q; simp [shearTriangleC, and_assoc]
  rw [h]
  exact (((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)).inter
    (measurableSet_le measurable_const measurable_snd)).inter
    (measurableSet_le (measurable_const.mul (measurable_snd.sub measurable_const))
      (measurable_const.mul (measurable_const.sub measurable_fst)))

private theorem volume_shearTriangleC_eq_ofReal (u0 y0 : ℝ) {w' α lam : ℝ}
    (hw : 0 ≤ w') (hlam : 0 < lam) (hlamα : lam < α) :
    volume (shearTriangleC u0 y0 w' α lam) =
      ENNReal.ofReal ((1 / (2 * (α - lam))) * (lam * w' ^ 2)) := by
  have hdiff_pos : 0 < α - lam := by linarith
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_shearTriangleC u0 y0 w' α lam)]
  have hslice : ∀ u : ℝ,
      volume (Prod.mk u ⁻¹' shearTriangleC u0 y0 w' α lam) =
        (Icc u0 (u0 + w')).indicator
          (fun t ↦ ENNReal.ofReal ((lam / (α - lam)) * (u0 + w' - t))) u := by
    intro u
    by_cases hu : u ∈ Icc u0 (u0 + w')
    · rw [indicator_of_mem hu]
      have hset : Prod.mk u ⁻¹' shearTriangleC u0 y0 w' α lam =
          Icc y0 (y0 + (lam / (α - lam)) * (u0 + w' - u)) := by
        ext y
        simp only [mem_preimage, shearTriangleC, mem_ofPred_eq, mem_Icc]
        constructor
        · intro h
          refine ⟨h.2.2.1, ?_⟩
          have h1 : (y - y0) * (α - lam) ≤ lam * (u0 + w' - u) := by linarith [h.2.2.2]
          have h2 := (le_div_iff₀ hdiff_pos).mpr h1
          have h3 : lam * (u0 + w' - u) / (α - lam) = (lam / (α - lam)) * (u0 + w' - u) := by ring
          linarith
        · intro hy
          refine ⟨hu.1, hu.2, hy.1, ?_⟩
          have h1 : y - y0 ≤ (lam / (α - lam)) * (u0 + w' - u) := by linarith [hy.2]
          have h2 := mul_le_mul_of_nonneg_left h1 hdiff_pos.le
          have h3 : (α - lam) * ((lam / (α - lam)) * (u0 + w' - u)) =
              lam * (u0 + w' - u) := by field_simp
          linarith
      rw [hset, Real.volume_Icc]
      congr 1; ring
    · rw [indicator_of_notMem hu]
      have hset : Prod.mk u ⁻¹' shearTriangleC u0 y0 w' α lam = ∅ := by
        ext y
        simp only [mem_preimage, shearTriangleC, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hu ⟨h.1, h.2.1⟩
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have hnn : ∀ t ∈ Icc u0 (u0 + w'), 0 ≤ (lam / (α - lam)) * (u0 + w' - t) := fun t ht ↦
    mul_nonneg (div_nonneg hlam.le hdiff_pos.le) (by linarith [ht.2])
  have hint : IntegrableOn (fun t : ℝ ↦ (lam / (α - lam)) * (u0 + w' - t))
      (Icc u0 (u0 + w')) volume :=
    (continuous_const.mul (continuous_const.sub continuous_id)).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc hnn)]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : u0 ≤ u0 + w')]
  have hid_int : IntervalIntegrable (fun t : ℝ ↦ t) volume u0 (u0 + w') :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hid_int,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  field_simp
  ring

/-! ### Lemma 3.5 (``) and Total `A_i` Area Bound -/

/-- **Lemma 3.5** (``, `main.tex:508-513`): for every level-1 parallelogram `A_j`,
the total area of all `β`-tile parallelograms `A_i` (`i ≠ j`) with a directed path in `G` to `A_j`
is at most `(1 / (2 (α - λ))) * area(A_j)`. -/
theorem lemma_lb3 {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β)
    {j : Fin order.length} (hj_l1 : j ∈ levelOneBetaTiles hord hα hβ lam) :
    (∑ i ∈ (paraADescendants hord hα hβ lam j).attach,
      (volume (tileParallelogramA hord hα hβ lam i.1
        (isBetaTile_of_mem_paraADescendants i.2))).toReal) ≤
      (1 / (2 * (α - lam))) *
        (volume (tileParallelogramA hord hα hβ lam j
          (isBetaTile_of_mem_levelOne hj_l1))).toReal := by
  classical
  set hj := isBetaTile_of_mem_levelOne hj_l1
  set wj := tileMainWidth hord hα hβ j hj
  have hwj : 0 < wj := tileMainWidth_pos hord hα hβ j hj
  set desc := paraADescendants hord hα hβ lam j
  have hhi : ∀ i : { x // x ∈ desc }, IsBetaTile hord i.1 β := fun i ↦
    isBetaTile_of_mem_paraADescendants i.2
  have hroot_eq : ∀ i : { x // x ∈ desc }, paraARoot hord hα hβ lam i.1 = j := fun i ↦
    (reachesInG_levelOne_iff_root_eq hord hα hβ lam hj_l1).mp
      ((mem_paraADescendants_iff hord hα hβ lam).mp i.2).2.2
  have hstep_some : ∀ i : { x // x ∈ desc },
      ∃ p : Fin order.length, paraAParentStep hord hα hβ lam i.1 = some p := fun i ↦ by
    cases hst : paraAParentStep hord hα hβ lam i.1 with
    | some p => exact ⟨p, rfl⟩
    | none =>
        have h0 := (paraADepth_eq_zero_iff hord hα hβ lam i.1).mpr hst
        have hiter := (paraARoot_spec hord hα hβ lam i.1).1
        rw [h0] at hiter
        have heq : i.1 = j := (Option.some.inj hiter).trans (hroot_eq i)
        exact (((mem_paraADescendants_iff hord hα hβ lam).mp i.2).2.1 heq).elim
  let rect (i : { x // x ∈ desc }) : Set (ℝ × ℝ) :=
    let wi := tileMainWidth hord hα hβ i.1 (hhi i)
    let p := (hstep_some i).choose
    Ioo (order[i.1.1].1 + order[i.1.1].2) (order[i.1.1].1 + order[i.1.1].2 + wi) ×ˢ
      Ioo (stackTop hord hα hβ lam p) (stackTop hord hα hβ lam i.1)
  have hmeas : ∀ i : { x // x ∈ desc }, MeasurableSet (rect i) := fun _ ↦
    measurableSet_Ioo.prod measurableSet_Ioo
  have hvol_rect : ∀ i : { x // x ∈ desc },
      volume (rect i) = volume (tileParallelogramA hord hα hβ lam i.1 (hhi i)) := fun i ↦ by
    set wi := tileMainWidth hord hα hβ i.1 (hhi i)
    have hwi : 0 < wi := tileMainWidth_pos hord hα hβ i.1 (hhi i)
    have hst_eq := stackTop_step hord hα hβ lam (hhi i) (hstep_some i).choose_spec
    have h1 : order[i.1.1].1 + order[i.1.1].2 + wi - (order[i.1.1].1 + order[i.1.1].2) = wi := by
      ring
    have h2 : stackTop hord hα hβ lam (hstep_some i).choose + lam * wi -
        stackTop hord hα hβ lam (hstep_some i).choose = lam * wi := by ring
    dsimp only [rect]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, hst_eq]
    change ENNReal.ofReal (order[i.1.1].1 + order[i.1.1].2 + wi -
        (order[i.1.1].1 + order[i.1.1].2)) *
      ENNReal.ofReal (stackTop hord hα hβ lam (hstep_some i).choose + lam * wi -
        stackTop hord hα hβ lam (hstep_some i).choose) =
      volume (tileParallelogramA hord hα hβ lam i.1 (hhi i))
    rw [h1, h2, ← ENNReal.ofReal_mul hwi.le,
      Set.ext (mem_tileParallelogramA_iff hord hα hβ lam i.1 (hhi i)),
      volume_parallelogramA_eq_ofReal _ hwi.le]
    congr 1; ring
  have hsub : (⋃ i : { x // x ∈ desc }, rect i) ⊆
      shearTriangleC (order[j.1].1 + order[j.1].2) order[j.1].2 wj α lam := by
    refine iUnion_subset fun i q hq ↦ ?_
    set p := (hstep_some i).choose
    have hst_p := (hstep_some i).choose_spec
    obtain ⟨_, hpar⟩ := (paraAParentStep_eq_some_iff hord hα hβ lam).mp hst_p
    obtain ⟨hp, _, _, _⟩ := paraAParent_eq_some_spec hord hα hβ lam (hhi i) hpar
    have hinv_i := stackTop_invariant hord hα hlam hlamα hβ _ i.1 (hhi i) rfl
    have hinv_p := stackTop_invariant hord hα hlam hlamα hβ _ p hp rfl
    have hrt_i := hroot_eq i
    have hrt_p : paraARoot hord hα hβ lam p = j :=
      (paraADepth_step hord hα hβ lam hst_p).2.symm.trans hrt_i
    dsimp only at hinv_i hinv_p
    simp only [hrt_i] at hinv_i
    simp only [hrt_p] at hinv_p
    simp only [rect, mem_prod, mem_Ioo] at hq
    refine ⟨by linarith [hinv_i.1, hq.1.1], by linarith [hinv_i.2.1, hq.1.2],
      by linarith [hinv_p.2.2.1, hq.2.1], ?_⟩
    nlinarith [hinv_i.2.2.2, hq.1.2, hq.2.2]
  have hdisj : Pairwise (fun a b : { x // x ∈ desc } ↦ Disjoint (rect a) (rect b)) := by
    intro a b hab
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have hdich := ancestor_or_u_disjoint hord hα hlam hlamα hβ
      (paraADepth hord hα hβ lam a.1 + paraADepth hord hα hβ lam b.1) (hhi a) (hhi b) le_rfl
      ((hroot_eq a).trans (hroot_eq b).symm)
    rcases hdich with heq | ⟨d, hdpos, hd⟩ | ⟨d, hdpos, hd⟩ | hdisj_u
    · exact (hne heq).elim
    · rw [Set.disjoint_left]
      intro q hqa hqb
      set pa := (hstep_some a).choose
      have hst_a := (hstep_some a).choose_spec
      obtain ⟨_, hpar_a⟩ := (paraAParentStep_eq_some_iff hord hα hβ lam).mp hst_a
      obtain ⟨hpa, _, _, _⟩ := paraAParent_eq_some_spec hord hα hβ lam (hhi a) hpar_a
      cases d with
      | zero => omega
      | succ d' =>
          rw [paraAIterParent_succ, hst_a] at hd
          have hle_st := stackTop_mono_of_iter hord hα hlam hβ d' hpa hd
          simp only [rect, mem_prod, mem_Ioo] at hqa hqb
          linarith [hqa.2.1, hqb.2.2]
    · rw [Set.disjoint_left]
      intro q hqa hqb
      set pb := (hstep_some b).choose
      have hst_b := (hstep_some b).choose_spec
      obtain ⟨_, hpar_b⟩ := (paraAParentStep_eq_some_iff hord hα hβ lam).mp hst_b
      obtain ⟨hpb, _, _, _⟩ := paraAParent_eq_some_spec hord hα hβ lam (hhi b) hpar_b
      cases d with
      | zero => omega
      | succ d' =>
          rw [paraAIterParent_succ, hst_b] at hd
          have hle_st := stackTop_mono_of_iter hord hα hlam hβ d' hpb hd
          simp only [rect, mem_prod, mem_Ioo] at hqa hqb
          linarith [hqa.2.2, hqb.2.1]
    · rw [Set.disjoint_left]
      intro q hqa hqb
      simp only [rect, mem_prod, mem_Ioo] at hqa hqb
      exact Set.disjoint_left.mp hdisj_u ⟨hqa.1.1.le, hqa.1.2.le⟩ ⟨hqb.1.1.le, hqb.1.2.le⟩
  have hvol_union : volume (⋃ i : { x // x ∈ desc }, rect i) =
      ∑ i ∈ desc.attach, volume (tileParallelogramA hord hα hβ lam i.1 (hhi i)) := by
    rw [measure_iUnion hdisj hmeas, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ hvol_rect i
  have htri_fin :
      volume (shearTriangleC (order[j.1].1 + order[j.1].2) order[j.1].2 wj α lam) ≠ ⊤ := by
    rw [volume_shearTriangleC_eq_ofReal _ _ hwj.le hlam hlamα]
    exact ENNReal.ofReal_ne_top
  have hle_enn : ∑ i ∈ desc.attach, volume (tileParallelogramA hord hα hβ lam i.1 (hhi i)) ≤
      volume (shearTriangleC (order[j.1].1 + order[j.1].2) order[j.1].2 wj α lam) := by
    rw [← hvol_union]
    exact measure_mono hsub
  have hfin_each : ∀ i ∈ desc.attach,
      volume (tileParallelogramA hord hα hβ lam i.1 (hhi i)) ≠ ⊤ := fun i hi ↦
    ne_top_of_le_ne_top htri_fin
      (le_trans (Finset.single_le_sum (f := fun x : { x // x ∈ desc } ↦
        volume (tileParallelogramA hord hα hβ lam x.1 (hhi x))) (fun _ _ ↦ bot_le) hi) hle_enn)
  calc (∑ i ∈ desc.attach, (volume (tileParallelogramA hord hα hβ lam i.1 (hhi i))).toReal)
      = (∑ i ∈ desc.attach, volume (tileParallelogramA hord hα hβ lam i.1 (hhi i))).toReal :=
        (ENNReal.toReal_sum hfin_each).symm
    _ ≤ (volume (shearTriangleC (order[j.1].1 + order[j.1].2) order[j.1].2 wj α lam)).toReal :=
        ENNReal.toReal_mono htri_fin hle_enn
    _ = (1 / (2 * (α - lam))) * (lam * wj ^ 2) := by
        have hsub_pos : 0 < α - lam := by linarith
        rw [volume_shearTriangleC_eq_ofReal _ _ hwj.le hlam hlamα,
          ENNReal.toReal_ofReal (by positivity)]
    _ = (1 / (2 * (α - lam))) * (volume (tileParallelogramA hord hα hβ lam j hj)).toReal := by
        rw [volume_tileParallelogramA hord hα hlam hβ j hj]

/-- Combined upper bound on the total area of all `A_i`-parallelograms of `β`-tiles
(`main.tex:651-662`). -/
theorem sum_tileParallelogramA_le {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β) :
    (∑ i ∈ (betaTiles hord β).attach,
      (volume (tileParallelogramA hord hα hβ lam i.1
        ((mem_betaTiles_iff hord β i.1).mp i.2))).toReal) ≤
      (1 + 1 / (2 * (α - lam))) *
        ((2 * (1 + α) ^ 2 + lam * (2 + α)) / (2 * (1 + α) ^ 2)) := by
  classical
  set B := betaTiles hord β
  set L1 := levelOneBetaTiles hord hα hβ lam
  let fA (i : Fin order.length) : ℝ :=
    if hi : IsBetaTile hord i β then
      (volume (tileParallelogramA hord hα hβ lam i hi)).toReal
    else 0
  have hsum_eq : (∑ i ∈ B.attach,
      (volume (tileParallelogramA hord hα hβ lam i.1
        ((mem_betaTiles_iff hord β i.1).mp i.2))).toReal) = ∑ i ∈ B, fA i := by
    rw [← Finset.sum_attach B fA]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [fA, (mem_betaTiles_iff hord β i.1).mp i.2]
  rw [hsum_eq]
  have hmaps : ∀ i ∈ B, paraARoot hord hα hβ lam i ∈ L1 := fun i hi ↦
    paraARoot_mem_levelOne hord hα hβ lam ((mem_betaTiles_iff hord β i).mp hi)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps fA]
  have hfiber : ∀ j ∈ L1,
      (∑ i ∈ B.filter (fun i ↦ paraARoot hord hα hβ lam i = j), fA i) ≤
        (1 + 1 / (2 * (α - lam))) * fA j := fun j hj_l1 ↦ by
    have hj_b : j ∈ B := (mem_betaTiles_iff hord β j).mpr (isBetaTile_of_mem_levelOne hj_l1)
    have hroot_j : paraARoot hord hα hβ lam j = j :=
      (reachesInG_levelOne_iff_root_eq hord hα hβ lam hj_l1).mp ⟨0, rfl⟩
    have hj_in : j ∈ B.filter (fun i ↦ paraARoot hord hα hβ lam i = j) :=
      Finset.mem_filter.mpr ⟨hj_b, hroot_j⟩
    rw [← Finset.add_sum_erase _ _ hj_in]
    have herase : (B.filter (fun i ↦ paraARoot hord hα hβ lam i = j)).erase j =
        paraADescendants hord hα hβ lam j := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_filter, mem_paraADescendants_iff,
        mem_betaTiles_iff, B]
      constructor
      · rintro ⟨hne, hiB, hrt⟩
        exact ⟨hiB, hne, (reachesInG_levelOne_iff_root_eq hord hα hβ lam hj_l1).mpr hrt⟩
      · rintro ⟨hiB, hne, hreach⟩
        exact ⟨hne, hiB, (reachesInG_levelOne_iff_root_eq hord hα hβ lam hj_l1).mp hreach⟩
    rw [herase]
    have hlb3 := lemma_lb3 hord hα hlam hlamα hβ hj_l1
    have hdesc_eq : (∑ i ∈ paraADescendants hord hα hβ lam j, fA i) =
        ∑ i ∈ (paraADescendants hord hα hβ lam j).attach,
          (volume (tileParallelogramA hord hα hβ lam i.1
            (isBetaTile_of_mem_paraADescendants i.2))).toReal := by
      rw [← Finset.sum_attach _ fA]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [fA, isBetaTile_of_mem_paraADescendants i.2]
    have hfj : fA j = (volume (tileParallelogramA hord hα hβ lam j
        (isBetaTile_of_mem_levelOne hj_l1))).toReal := by
      simp [fA, isBetaTile_of_mem_levelOne hj_l1]
    rw [hdesc_eq, hfj]
    linarith
  calc ∑ j ∈ L1, ∑ i ∈ B.filter (fun i ↦ paraARoot hord hα hβ lam i = j), fA i
      ≤ ∑ j ∈ L1, (1 + 1 / (2 * (α - lam))) * fA j := Finset.sum_le_sum hfiber
    _ = (1 + 1 / (2 * (α - lam))) * ∑ j ∈ L1, fA j := (Finset.mul_sum _ _ _).symm
    _ = (1 + 1 / (2 * (α - lam))) *
          ∑ j ∈ L1.attach, (volume (tileParallelogramA hord hα hβ lam j.1
            (isBetaTile_of_mem_levelOne j.2))).toReal := by
        congr 1
        rw [← Finset.sum_attach L1 fA]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [fA, isBetaTile_of_mem_levelOne j.2]
    _ ≤ (1 + 1 / (2 * (α - lam))) *
          ((2 * (1 + α) ^ 2 + lam * (2 + α)) / (2 * (1 + α) ^ 2)) := by
        have hpos : 0 ≤ 1 + 1 / (2 * (α - lam)) := by
          have hsub_pos : 0 < α - lam := by linarith
          positivity
        exact mul_le_mul_of_nonneg_left (lemma_lb2 hord hα hlam hlamα hβ) hpos

end

end Papers.arxiv_2102_05747
