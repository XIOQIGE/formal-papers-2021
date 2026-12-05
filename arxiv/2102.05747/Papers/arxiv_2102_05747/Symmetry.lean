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

public import Papers.arxiv_2102_05747.Charging

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal Symmetry for `B_i`-Parallelograms and Equation (1)

This module proves the symmetric total area bound for the `B_i`-parallelograms via reflection
across the diagonal `y = x` (`swapPoint`, `swapPointSet`, `swapOrder`, `Staircase.transpose`) and
combines it with Lemmas 3.2, 3.3, and 3.5 to establish **Equation (1)** (`betaTileArea_le_F`,
``, `main.tex:651-670`).

## Main definitions

- `swapPoint`, `swapPointSet`, `swapOrder`, `Staircase.transpose`.
- `areaBoundF`: the upper-bound function `F(β, λ, α)` of Equation (1).

## Main results

- `sum_tileParallelogramB_le`: symmetric upper bound on `∑ area(B_i)` over all `β`-tiles.
- `betaTileArea_le_F`: Equation (1) (``, `main.tex:666-669`).
-/

namespace Papers.arxiv_2102_05747

open MeasureTheory Set

public section

/-- Reflection across the main diagonal `y = x`. -/
def swapPoint (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)

/-- Diagonal reflection of a `PointSet`. -/
noncomputable def swapPointSet (S : PointSet) : PointSet where
  points := by classical exact S.points.image swapPoint
  subset_unitSquare := by
    classical
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hpU := mem_unitSquare_iff.mp (S.subset_unitSquare p hp)
    exact mem_unitSquare_iff.mpr ⟨hpU.2, hpU.1⟩
  origin_mem := by
    classical
    exact Finset.mem_image.mpr ⟨(0, 0), S.origin_mem, rfl⟩

/-- Diagonal reflection of an ordering list. -/
def swapOrder (order : List (ℝ × ℝ)) : List (ℝ × ℝ) := order.map swapPoint

/-- Length preservation for `swapOrder`. -/
theorem swapOrder_length (order : List (ℝ × ℝ)) : (swapOrder order).length = order.length := by
  simp [swapOrder]

/-- Element lookup in `swapOrder`. -/
theorem swapOrder_getElem (order : List (ℝ × ℝ)) {k : ℕ} (hk : k < order.length) :
    (swapOrder order)[k]'(by rw [swapOrder_length]; exact hk) = (order[k].2, order[k].1) := by
  simp [swapOrder, swapPoint]

/-- Diagonal reflection preserves sum-orderedness. -/
theorem isSumOrder_swapOrder {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) :
    IsSumOrder (swapPointSet S) (swapOrder order) := by
  classical
  have hinj : Function.Injective swapPoint := fun p q h ↦
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  rw [isSumOrder_iff, isCompatibleOrder_iff, isPointOrder_iff]
  refine ⟨⟨hord.isPointOrder.nodup.map hinj, fun q ↦ ?_⟩, ?_⟩
  · simp only [swapOrder, swapPointSet, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, (hord.isPointOrder.mem_iff p).mp hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, (hord.isPointOrder.mem_iff p).mpr hp, rfl⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < order.length := by rwa [swapOrder_length] at hi
    have hj' : j < order.length := by rwa [swapOrder_length] at hj
    have h := hord.le_of_lt_index hi' hj' hij
    simp only [swapOrder, List.getElem_map, swapPoint, sumCoord_eq_add] at h ⊢
    linarith

private theorem mem_tileSet_iff_quadrant (order : List (ℝ × ℝ)) (k : Fin order.length) (q : ℝ × ℝ) :
    q ∈ tileSet order k ↔
      q ∈ quadrant order[k.1] ∧
        ∀ j : Fin order.length, j.1 < k.1 → q ∉ quadrant order[j.1] := by
  rw [mem_tileSet_iff, lt_rightRayEnd_iff, lt_tileCeiling_iff]
  simp only [mem_quadrant_iff]
  constructor
  · rintro ⟨hx0, ⟨hx1, hray⟩, hy0, ⟨hy1, hceil⟩⟩
    refine ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, fun j hjk hqj ↦ ?_⟩
    by_cases hyj : order[j.1].2 ≤ order[k.1].2
    · linarith [hray j hjk hyj, hqj.1.1]
    · linarith [hceil j hjk hqj.1.1, hqj.2.1]
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hnot⟩
    refine ⟨hx0, ⟨hx1, fun j hjk hyj ↦ ?_⟩, hy0, ⟨hy1, fun j hjk hxj ↦ ?_⟩⟩
    · by_contra hle; push Not at hle
      exact hnot j hjk ⟨⟨hle, hx1⟩, ⟨le_trans hyj hy0, hy1⟩⟩
    · by_contra hle; push Not at hle
      exact hnot j hjk ⟨⟨hxj, hx1⟩, ⟨hle, hy1⟩⟩

private theorem tileSet_swapOrder (order : List (ℝ × ℝ)) (k : Fin order.length) :
    tileSet (swapOrder order) ⟨k.1, by rw [swapOrder_length]; exact k.2⟩ =
      swapPoint ⁻¹' tileSet order k := by
  ext q
  simp only [mem_preimage, mem_tileSet_iff_quadrant, swapOrder, List.getElem_map,
    mem_quadrant_iff, swapPoint]
  constructor
  · rintro ⟨⟨h1, h2⟩, hall⟩
    refine ⟨⟨h2, h1⟩, fun j hjk ⟨hj1, hj2⟩ ↦ ?_⟩
    exact hall ⟨j.1, by simp⟩ hjk ⟨hj2, hj1⟩
  · rintro ⟨⟨h1, h2⟩, hall⟩
    refine ⟨⟨h2, h1⟩, fun j hjk ⟨hj1, hj2⟩ ↦ ?_⟩
    have hj_lt : j.1 < order.length := by simpa using j.2
    exact hall ⟨j.1, hj_lt⟩ hjk ⟨hj2, hj1⟩

private theorem volume_preimage_swapPoint {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    volume (swapPoint ⁻¹' E) = volume E := by
  have hmeas_swap : MeasurableSet (swapPoint ⁻¹' E) :=
    hE.preimage (measurable_snd.prodMk measurable_fst)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas_swap, Measure.prod_apply_symm hE]
  rfl

/-- Transpose of a staircase polygon across the diagonal `y = x`. -/
def Staircase.transpose (st : Staircase) : Staircase where
  x0 := st.y0
  y0 := st.x0
  m := st.m
  hm := st.hm
  xs := fun k ↦ if hk : k.1 = 0 then st.y0 else st.ys ⟨st.m - k.1, by have := k.2; omega⟩
  ys := fun j ↦ st.xs ⟨st.m - j.1, by have := j.2; omega⟩
  hx0 := by simp
  hxs := fun i j hij ↦ by
    have hij' : i.1 < j.1 := hij
    have hi2 := i.2
    have hj2 := j.2
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hjne : j.1 ≠ 0 := by omega
      simp only [hi0, ↓reduceDIte, hjne]
      exact st.hy0 _
    · have hine : i.1 ≠ 0 := hipos.ne'
      have hjne : j.1 ≠ 0 := by omega
      simp only [hine, hjne, ↓reduceDIte]
      exact st.hys (Fin.mk_lt_mk.mpr (by omega))
  hys := fun i j hij ↦ by
    have hij' : i.1 < j.1 := hij
    have hi2 := i.2
    have hj2 := j.2
    exact st.hxs (Fin.mk_lt_mk.mpr (by omega))
  hy0 := fun j ↦ by
    have hj2 := j.2
    rw [← st.hx0]
    exact st.hxs (Fin.mk_lt_mk.mpr (show 0 < st.m - j.1 by omega))

private theorem Staircase.transpose_m (st : Staircase) : st.transpose.m = st.m := rfl
private theorem Staircase.transpose_x0 (st : Staircase) : st.transpose.x0 = st.y0 := rfl
private theorem Staircase.transpose_y0 (st : Staircase) : st.transpose.y0 = st.x0 := rfl

private theorem Staircase.transpose_xs_of_pos (st : Staircase) {k : Fin (st.transpose.m + 1)}
    (hk : 0 < k.1) :
    st.transpose.xs k = st.ys ⟨st.m - k.1, by
      have hk2 : k.1 < st.m + 1 := lt_of_lt_of_eq k.2 (by rw [st.transpose_m]); omega⟩ := by
  change (if h : k.1 = 0 then st.y0 else st.ys ⟨st.m - k.1, _⟩) = _
  simp [hk.ne']

private theorem Staircase.transpose_ys (st : Staircase) (j : Fin st.transpose.m) :
    st.transpose.ys j = st.xs ⟨st.m - j.1, by
      have hj2 : j.1 < st.m := lt_of_lt_of_eq j.2 st.transpose_m; omega⟩ := rfl

private theorem Staircase.transpose_toSet (st : Staircase) :
    st.transpose.toSet = swapPoint ⁻¹' st.toSet := by
  ext ⟨a, b⟩
  simp only [mem_preimage, swapPoint, Staircase.mem_toSet_iff]
  constructor
  · rintro ⟨j, ⟨ha1, ha2⟩, hb1, hb2⟩
    have hj2 : j.1 < st.m := lt_of_lt_of_eq j.2 st.transpose_m
    rw [st.transpose_xs_of_pos (Nat.succ_pos j.1)] at ha2
    rw [st.transpose_ys j] at hb2
    set rMax : Fin st.m := ⟨st.m - 1 - j.1, by omega⟩
    have hrMax_succ : rMax.succ = ⟨st.m - j.1, by omega⟩ :=
      Fin.ext (by change st.m - 1 - j.1 + 1 = st.m - j.1; omega)
    have hne : (Finset.univ.filter fun r : Fin st.m ↦ b < st.xs r.succ).Nonempty :=
      ⟨rMax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrMax_succ.symm ▸ hb2⟩⟩
    set r := (Finset.univ.filter fun r : Fin st.m ↦ b < st.xs r.succ).min' hne
    have hr_hi : b < st.xs r.succ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hr_lo : st.xs r.castSucc ≤ b := by
      rcases Nat.eq_zero_or_pos r.1 with h0 | hpos
      · have : r.castSucc = 0 := Fin.ext h0; rwa [this, st.hx0]
      · let r' : Fin st.m := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
        have hlt : r' < r := Fin.mk_lt_mk.mpr (Nat.sub_lt hpos zero_lt_one)
        have hnot : ¬(b < st.xs r'.succ) := fun h ↦
          not_le.mpr hlt (Finset.min'_le _ r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        push Not at hnot
        have heq : r'.succ = r.castSucc := Fin.ext (by
          change r.1 - 1 + 1 = r.1; exact Nat.sub_add_cancel hpos)
        rwa [heq] at hnot
    have hr_le : r ≤ rMax :=
      Finset.min'_le _ rMax (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrMax_succ.symm ▸ hb2⟩)
    have ha_ge : st.y0 ≤ a := by
      have h1 : st.transpose.xs 0 ≤ st.transpose.xs j.castSucc :=
        st.transpose.hxs.monotone (Fin.zero_le _)
      rw [st.transpose.hx0] at h1
      exact le_trans h1 ha1
    have ha2' : a < st.ys rMax := by
      have hidx : (⟨st.m - j.succ.1, by change st.m - (j.1 + 1) < st.m; omega⟩ : Fin st.m) =
          rMax := Fin.ext (by change st.m - (j.1 + 1) = st.m - 1 - j.1; omega)
      rwa [hidx] at ha2
    have ha_lt : a < st.ys r := by
      rcases eq_or_lt_of_le hr_le with heq | hlt
      · rw [heq]; exact ha2'
      · exact lt_trans ha2' (st.hys hlt)
    exact ⟨r, ⟨hr_lo, hr_hi⟩, ha_ge, ha_lt⟩
  · rintro ⟨r, ⟨hb1, hb2⟩, ha1, ha2⟩
    have hr2 : r.1 < st.m := r.2
    have hne :
        (Finset.univ.filter fun j : Fin st.transpose.m ↦ a < st.transpose.xs j.succ).Nonempty := by
      let j0 : Fin st.transpose.m := ⟨st.m - 1 - r.1, by rw [st.transpose_m]; omega⟩
      refine ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [st.transpose_xs_of_pos (Nat.succ_pos j0.1)]
      convert ha2 using 2; apply Fin.ext; change st.m - (st.m - 1 - r.1 + 1) = r.1; omega
    set j := (Finset.univ.filter fun j : Fin st.transpose.m ↦ a < st.transpose.xs j.succ).min' hne
    have hj_hi : a < st.transpose.xs j.succ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hj_lo : st.transpose.xs j.castSucc ≤ a := by
      rcases Nat.eq_zero_or_pos j.1 with h0 | hpos
      · have h0' : j.castSucc = (0 : Fin (st.transpose.m + 1)) := Fin.ext h0
        rw [h0', st.transpose.hx0]
        exact ha1
      · let j' : Fin st.transpose.m := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
        have hlt : j' < j := Fin.mk_lt_mk.mpr (Nat.sub_lt hpos zero_lt_one)
        have hnot : ¬(a < st.transpose.xs j'.succ) := fun h ↦
          not_le.mpr hlt (Finset.min'_le _ j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        push Not at hnot
        have heq : j'.succ = j.castSucc := Fin.ext (by
          change j.1 - 1 + 1 = j.1; exact Nat.sub_add_cancel hpos)
        rwa [heq] at hnot
    have hj_le : j.1 ≤ st.m - 1 - r.1 := by
      let j0 : Fin st.transpose.m := ⟨st.m - 1 - r.1, by rw [st.transpose_m]; omega⟩
      have hle : j ≤ j0 :=
        Finset.min'_le _ j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [st.transpose_xs_of_pos (Nat.succ_pos j0.1)]
          convert ha2 using 2; apply Fin.ext; change st.m - (st.m - 1 - r.1 + 1) = r.1; omega⟩)
      exact hle
    have hb_ge : st.x0 ≤ b := le_trans (st.hx0 ▸ st.hxs.monotone (Fin.zero_le r.castSucc)) hb1
    have hb_lt : b < st.transpose.ys j := by
      rw [st.transpose_ys j]
      have hj2 : j.1 < st.m := j.2
      have hle_idx : r.succ ≤ ⟨st.m - j.1, by omega⟩ := by
        change r.1 + 1 ≤ st.m - j.1; omega
      exact lt_of_lt_of_le hb2 (st.hxs.monotone hle_idx)
    exact ⟨j, ⟨hj_lo, hj_hi⟩, hb_ge, hb_lt⟩

/-- Two staircases with the same planar region `toSet` are identical. -/
private theorem Staircase.eq_of_toSet_eq {st₁ st₂ : Staircase} (h : st₁.toSet = st₂.toSet) :
    st₁ = st₂ := by
  have hx0_le : ∀ (a b : Staircase), a.toSet = b.toSet → b.x0 ≤ a.x0 ∧ b.y0 ≤ a.y0 := by
    intro a b hab
    have hmem : (a.x0, a.y0) ∈ b.toSet := by
      rw [← hab, a.mem_toSet_iff]
      refine ⟨⟨0, a.hm⟩, ⟨?_, ?_⟩, le_rfl, a.hy0 ⟨0, a.hm⟩⟩
      · have h0 : (⟨0, a.hm⟩ : Fin a.m).castSucc = 0 := Fin.ext rfl
        rw [h0, a.hx0]
      · rw [← a.hx0]; exact a.hxs (Fin.mk_lt_mk.mpr Nat.one_pos)
    rw [b.mem_toSet_iff] at hmem
    rcases hmem with ⟨r, ⟨hr1, _⟩, hy1, _⟩
    exact ⟨le_trans (b.hx0 ▸ b.hxs.monotone (Fin.zero_le r.castSucc)) hr1, hy1⟩
  have hx0 : st₁.x0 = st₂.x0 := le_antisymm (hx0_le st₂ st₁ h.symm).1 (hx0_le st₁ st₂ h).1
  have hy0 : st₁.y0 = st₂.y0 := le_antisymm (hx0_le st₂ st₁ h.symm).2 (hx0_le st₁ st₂ h).2
  have hstep_ceil : ∀ (st : Staircase) (r : Fin st.m) (x y : ℝ),
      st.xs r.castSucc ≤ x → x < st.xs r.succ → (x, y) ∈ st.toSet → y < st.ys r := by
    intro st r x y hx1 hx2 hxy
    rw [st.mem_toSet_iff] at hxy
    rcases hxy with ⟨s, ⟨hs1, hs2⟩, _, hsy⟩
    have hrs : s = r := by
      rcases lt_trichotomy s.1 r.1 with hlt | heq | hgt
      · have : st.xs s.succ ≤ st.xs r.castSucc :=
          st.hxs.monotone (by change s.1 + 1 ≤ r.1; omega)
        linarith
      · exact Fin.ext heq
      · have : st.xs r.succ ≤ st.xs s.castSucc :=
          st.hxs.monotone (by change r.1 + 1 ≤ s.1; omega)
        linarith
    exact hrs ▸ hsy
  have hagree : ∀ k : ℕ,
      (hk1 : k ≤ st₁.m) → (hk2 : k ≤ st₂.m) →
      st₁.xs ⟨k, Nat.lt_succ_of_le hk1⟩ = st₂.xs ⟨k, Nat.lt_succ_of_le hk2⟩ := by
    intro k
    induction k with
    | zero =>
        intro _ _
        exact st₁.hx0.trans (hx0.trans st₂.hx0.symm)
    | succ k ih =>
        intro hk1 hk2
        have hxk := ih (Nat.le_of_succ_le hk1) (Nat.le_of_succ_le hk2)
        let r1 : Fin st₁.m := ⟨k, hk1⟩
        let r2 : Fin st₂.m := ⟨k, hk2⟩
        have hyk : st₁.ys r1 = st₂.ys r2 := by
          have hy_le : ∀ (a b : Staircase) (hab : a.toSet = b.toSet)
              (ra : Fin a.m) (rb : Fin b.m),
              a.y0 = b.y0 → a.xs ra.castSucc = b.xs rb.castSucc → a.ys ra ≤ b.ys rb := by
            intro a b hab ra rb hay hax
            by_contra hlt; push Not at hlt
            have hmem : (a.xs ra.castSucc, b.ys rb) ∈ a.toSet := by
              rw [a.mem_toSet_iff]
              exact ⟨ra, ⟨le_rfl, a.hxs Fin.castSucc_lt_succ⟩, hay ▸ (b.hy0 rb).le, hlt⟩
            rw [hab] at hmem
            exact lt_irrefl _ (hstep_ceil b rb (a.xs ra.castSucc) (b.ys rb)
              hax.ge (hax ▸ b.hxs Fin.castSucc_lt_succ) hmem)
          exact le_antisymm (hy_le st₁ st₂ h r1 r2 hy0 hxk)
            (hy_le st₂ st₁ h.symm r2 r1 hy0.symm hxk.symm)
        have hxs_le : ∀ (a b : Staircase) (hab : a.toSet = b.toSet)
            (ra : Fin a.m) (rb : Fin b.m),
            a.y0 = b.y0 → a.xs ra.castSucc = b.xs rb.castSucc → a.ys ra = b.ys rb →
            a.xs ra.succ ≤ b.xs rb.succ := by
          intro a b hab ra rb hay hax hays
          by_contra hlt; push Not at hlt
          have hmem : (b.xs rb.succ, b.y0) ∈ a.toSet := by
            rw [a.mem_toSet_iff]
            exact ⟨ra, ⟨le_trans hax.le (b.hxs Fin.castSucc_lt_succ).le, hlt⟩,
              hay.le, by rw [hays]; exact b.hy0 rb⟩
          by_cases hlast : rb.1 + 1 < b.m
          · let rb' : Fin b.m := ⟨rb.1 + 1, hlast⟩
            have hmem2 : (b.xs rb.succ, b.ys rb') ∈ a.toSet := by
              rw [a.mem_toSet_iff]
              have hylt : b.ys rb' < a.ys ra := hays ▸ b.hys (Fin.mk_lt_mk.mpr (by omega))
              exact ⟨ra, ⟨le_trans hax.le (b.hxs Fin.castSucc_lt_succ).le, hlt⟩,
                hay ▸ (b.hy0 rb').le, hylt⟩
            rw [hab] at hmem2
            have heq_cs : rb'.castSucc = rb.succ := Fin.ext rfl
            exact lt_irrefl _ (hstep_ceil b rb' (b.xs rb.succ) (b.ys rb')
              (heq_cs ▸ le_rfl) (heq_cs ▸ b.hxs Fin.castSucc_lt_succ) hmem2)
          · rw [hab, b.mem_toSet_iff] at hmem
            rcases hmem with ⟨s, ⟨_, hs2⟩, _, _⟩
            have hs_le : s.succ ≤ rb.succ := by
              change s.1 + 1 ≤ rb.1 + 1; have := s.2; omega
            have := b.hxs.monotone hs_le
            linarith
        exact le_antisymm (hxs_le st₁ st₂ h r1 r2 hy0 hxk hyk)
          (hxs_le st₂ st₁ h.symm r2 r1 hy0.symm hxk.symm hyk.symm)
  have hm : st₁.m = st₂.m := by
    have hm_le : ∀ (a b : Staircase), a.toSet = b.toSet → a.y0 = b.y0 →
        (∀ hk1 hk2, a.xs ⟨a.m, Nat.lt_succ_of_le hk1⟩ = b.xs ⟨a.m, Nat.lt_succ_of_le hk2⟩) →
        b.m ≤ a.m := by
      intro a b hab hay hxm
      by_contra hlt; push Not at hlt
      let rb : Fin b.m := ⟨a.m, hlt⟩
      have hmem : (b.xs rb.castSucc, b.y0) ∈ a.toSet := by
        rw [hab, b.mem_toSet_iff]
        exact ⟨rb, ⟨le_rfl, b.hxs Fin.castSucc_lt_succ⟩, le_rfl, b.hy0 rb⟩
      rw [a.mem_toSet_iff] at hmem
      rcases hmem with ⟨s, ⟨_, hs2⟩, _, _⟩
      have h1 : a.xs s.succ ≤ a.xs ⟨a.m, Nat.lt_succ_self _⟩ :=
        a.hxs.monotone (by change s.1 + 1 ≤ a.m; exact s.2)
      have h2 := hxm le_rfl (Nat.le_of_lt hlt)
      have h3 : b.xs rb.castSucc = b.xs ⟨a.m, Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩ := rfl
      linarith
    rcases le_total st₁.m st₂.m with h12 | h21
    · exact le_antisymm h12 (hm_le st₁ st₂ h hy0 (fun hk1 hk2 ↦ hagree st₁.m hk1 hk2))
    · exact le_antisymm (hm_le st₂ st₁ h.symm hy0.symm
        (fun hk1 hk2 ↦ (hagree st₂.m hk2 hk1).symm)) h21
  cases st₁ with
  | mk x1 y1 m1 hm1 xs1 ys1 hx01 hxs1 hys1 hy01 =>
    cases st₂ with
    | mk x2 y2 m2 hm2 xs2 ys2 hx02 hxs2 hys2 hy02 =>
      dsimp only at hx0 hy0 hm hagree
      subst hx0; subst hy0; subst hm
      have hxs_eq : xs1 = xs2 := funext fun k ↦
        hagree k.1 (Nat.le_of_lt_succ k.2) (Nat.le_of_lt_succ k.2)
      subst hxs_eq
      set s1 : Staircase := ⟨x1, y1, m1, hm1, xs1, ys1, hx01, hxs1, hys1, hy01⟩
      set s2 : Staircase := ⟨x1, y1, m1, hm2, xs1, ys2, hx02, hxs2, hys2, hy02⟩
      have hys_eq : ys1 = ys2 := funext fun r ↦ by
        have h1 : ¬(ys1 r < ys2 r) := fun hlt ↦ by
          have hmem : (xs1 r.castSucc, ys1 r) ∈ s2.toSet := by
            rw [s2.mem_toSet_iff]
            exact ⟨r, ⟨le_rfl, hxs1 Fin.castSucc_lt_succ⟩, (hy01 r).le, hlt⟩
          rw [← h] at hmem
          exact lt_irrefl _ (hstep_ceil s1 r _ _ le_rfl (hxs1 Fin.castSucc_lt_succ) hmem)
        have h2 : ¬(ys2 r < ys1 r) := fun hlt ↦ by
          have hmem : (xs1 r.castSucc, ys2 r) ∈ s1.toSet := by
            rw [s1.mem_toSet_iff]
            exact ⟨r, ⟨le_rfl, hxs1 Fin.castSucc_lt_succ⟩, (hy02 r).le, hlt⟩
          rw [h] at hmem
          exact lt_irrefl _ (hstep_ceil s2 r _ _ le_rfl (hxs1 Fin.castSucc_lt_succ) hmem)
        linarith
      subst hys_eq
      rfl

private theorem Staircase.transpose_area (st : Staircase) : st.transpose.area = st.area := by
  rw [← st.transpose.volume_toSet, ← st.volume_toSet, st.transpose_toSet,
    volume_preimage_swapPoint st.measurableSet_toSet]

private theorem Staircase.transpose_maxRectArea (st : Staircase) :
    st.transpose.maxRectArea = st.maxRectArea := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := st.transpose.exists_step_eq_maxRectArea
    rw [← hj]
    have hj2 : j.1 < st.m := j.2
    let r : Fin st.m := ⟨st.m - 1 - j.1, by omega⟩
    have heq : (st.transpose.xs j.succ - st.transpose.x0) * (st.transpose.ys j - st.transpose.y0) =
        (st.xs r.succ - st.x0) * (st.ys r - st.y0) := by
      rw [st.transpose_xs_of_pos (Nat.succ_pos j.1), st.transpose_ys j,
        st.transpose_x0, st.transpose_y0]
      have h1 : (⟨st.m - j.succ.1, by change st.m - (j.1 + 1) < st.m; omega⟩ : Fin st.m) = r :=
        Fin.ext (by change st.m - (j.1 + 1) = st.m - 1 - j.1; omega)
      have h2 : (⟨st.m - j.1, by omega⟩ : Fin (st.m + 1)) = r.succ := Fin.ext (by dsimp [r]; omega)
      rw [h1, h2]; ring
    rw [heq]
    exact st.stepRect_le_maxRectArea r
  · obtain ⟨r, hr⟩ := st.exists_step_eq_maxRectArea
    rw [← hr]
    have hr2 : r.1 < st.m := r.2
    let j : Fin st.transpose.m := ⟨st.m - 1 - r.1, by rw [st.transpose_m]; omega⟩
    have heq : (st.xs r.succ - st.x0) * (st.ys r - st.y0) =
        (st.transpose.xs j.succ - st.transpose.x0) * (st.transpose.ys j - st.transpose.y0) := by
      rw [st.transpose_xs_of_pos (Nat.succ_pos j.1), st.transpose_ys j,
        st.transpose_x0, st.transpose_y0]
      have h1 : (⟨st.m - j.succ.1, by change st.m - (j.1 + 1) < st.m; dsimp [j]; omega⟩ : Fin st.m)
          = r := Fin.ext (by change st.m - (j.1 + 1) = r.1; dsimp [j]; omega)
      have h2 : (⟨st.m - j.1, by omega⟩ : Fin (st.m + 1)) = r.succ := Fin.ext (by dsimp [j]; omega)
      rw [h1, h2]; ring
    rw [heq]
    exact st.transpose.stepRect_le_maxRectArea j

private theorem Staircase.transpose_rightTipArea (st : Staircase)
    {r' : Fin st.transpose.m} (hr1 : 1 ≤ r'.1) :
    st.transpose.rightTipArea r' =
      st.upperTipArea ⟨st.m - r'.1, by
        have hr2 : r'.1 < st.m := lt_of_lt_of_eq r'.2 st.transpose_m; omega⟩ := by
  have hr2 : r'.1 < st.m := lt_of_lt_of_eq r'.2 st.transpose_m
  set s : Fin st.m := ⟨st.m - r'.1, by omega⟩
  rw [Staircase.rightTipArea_eq, Staircase.upperTipArea_eq]
  have hgen : ∀ (k : ℕ) (hk : k < st.m),
      (∑ j : Fin st.transpose.m,
        if st.m - k ≤ j.1 then
          (st.transpose.xs j.succ - st.transpose.xs j.castSucc) *
            (st.transpose.ys j - st.transpose.y0) else 0) =
      ∑ t : Fin st.m,
        if t.1 < k then (st.xs t.succ - st.xs t.castSucc) * (st.ys t - st.ys ⟨k, hk⟩) else 0 := by
    intro k
    induction k with
    | zero =>
        intro hk
        have h1 : ∀ j : Fin st.transpose.m, ¬(st.m ≤ j.1) := fun j ↦ by
          have hj2 : j.1 < st.m := lt_of_lt_of_eq j.2 st.transpose_m; omega
        simp [h1]
    | succ k ih =>
        intro hk
        have hk' : k < st.m := Nat.lt_of_succ_le (Nat.le_of_lt hk)
        have hih := ih hk'
        let j0 : Fin st.transpose.m := ⟨st.m - (k + 1), by rw [st.transpose_m]; omega⟩
        have hlhs : (∑ j : Fin st.transpose.m,
            if st.m - (k + 1) ≤ j.1 then
              (st.transpose.xs j.succ - st.transpose.xs j.castSucc) *
                (st.transpose.ys j - st.transpose.y0) else 0) =
          (∑ j : Fin st.transpose.m,
            if st.m - k ≤ j.1 then
              (st.transpose.xs j.succ - st.transpose.xs j.castSucc) *
                (st.transpose.ys j - st.transpose.y0) else 0) +
          (st.transpose.xs j0.succ - st.transpose.xs j0.castSucc) *
            (st.transpose.ys j0 - st.transpose.y0) := by
          have hsplit : ∀ j : Fin st.transpose.m,
              (if st.m - (k + 1) ≤ j.1 then
                (st.transpose.xs j.succ - st.transpose.xs j.castSucc) *
                  (st.transpose.ys j - st.transpose.y0) else 0) =
              (if st.m - k ≤ j.1 then
                (st.transpose.xs j.succ - st.transpose.xs j.castSucc) *
                  (st.transpose.ys j - st.transpose.y0) else 0) +
              (if j = j0 then
                (st.transpose.xs j.succ - st.transpose.xs j.castSucc) *
                  (st.transpose.ys j - st.transpose.y0) else 0) := fun j ↦ by
            by_cases hj : j = j0
            · subst hj
              have hnot : ¬(st.m - k ≤ j0.1) := by dsimp [j0]; omega
              have hle : st.m - (k + 1) ≤ j0.1 := le_rfl
              simp [hnot, hle]
            · by_cases h1 : st.m - k ≤ j.1
              · have h2 : st.m - (k + 1) ≤ j.1 := by omega
                simp [hj, h1, h2]
              · have h2 : ¬(st.m - (k + 1) ≤ j.1) := by
                  intro hle; apply hj; apply Fin.ext; dsimp [j0]; omega
                simp [hj, h1, h2]
          rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        have hj0_term :
            (st.transpose.xs j0.succ - st.transpose.xs j0.castSucc) *
              (st.transpose.ys j0 - st.transpose.y0) =
            (st.xs ⟨k + 1, Nat.lt_succ_of_le hk.le⟩ - st.x0) *
              (st.ys ⟨k, hk'⟩ - st.ys ⟨k + 1, hk⟩) := by
          have hj0_pos : 0 < j0.castSucc.1 := by change 0 < st.m - (k + 1); omega
          rw [st.transpose_xs_of_pos (Nat.succ_pos j0.1), st.transpose_xs_of_pos hj0_pos,
            st.transpose_ys j0, st.transpose_y0]
          have h1 : (⟨st.m - j0.succ.1,
              by change st.m - (j0.1 + 1) < st.m; dsimp [j0]; omega⟩ : Fin st.m) = ⟨k, hk'⟩ :=
            Fin.ext (by change st.m - (j0.1 + 1) = k; dsimp [j0]; omega)
          have h2 : (⟨st.m - j0.castSucc.1, by dsimp [j0]; omega⟩ : Fin st.m) = ⟨k + 1, hk⟩ :=
            Fin.ext (by change st.m - (st.m - (k + 1)) = k + 1; omega)
          have h3 : (⟨st.m - j0.1, by dsimp [j0]; omega⟩ : Fin (st.m + 1)) =
              ⟨k + 1, Nat.lt_succ_of_le hk.le⟩ := Fin.ext (by dsimp [j0]; omega)
          rw [h1, h2, h3]; ring
        have htel : (∑ t : Fin st.m,
              if t.1 < k + 1 then st.xs t.succ - st.xs t.castSucc else 0) =
            st.xs ⟨k + 1, Nat.lt_succ_of_le hk.le⟩ - st.x0 := by
          clear hlhs hj0_term hih
          have haux : ∀ n : ℕ, (hn : n ≤ st.m) →
              (∑ t : Fin st.m, if t.1 < n then st.xs t.succ - st.xs t.castSucc else 0) =
                st.xs ⟨n, Nat.lt_succ_of_le hn⟩ - st.x0 := by
            intro n
            induction n with
            | zero => intro _; simp [st.hx0]
            | succ n ihn =>
                intro hn
                have hsplit : ∀ t : Fin st.m,
                    (if t.1 < n + 1 then st.xs t.succ - st.xs t.castSucc else 0) =
                    (if t.1 < n then st.xs t.succ - st.xs t.castSucc else 0) +
                    (if t = ⟨n, hn⟩ then st.xs t.succ - st.xs t.castSucc else 0) := fun t ↦ by
                  by_cases h1 : t.1 < n
                  · have h2 : t.1 < n + 1 := Nat.lt_succ_of_lt h1
                    have h3 : t ≠ ⟨n, hn⟩ := fun h ↦ by
                      have := congrArg Fin.val h; dsimp at this; omega
                    simp [h1, h2, h3]
                  · by_cases h2 : t = ⟨n, hn⟩
                    · subst h2; simp
                    · have h3 : ¬(t.1 < n + 1) := fun h ↦ h2 (Fin.ext (by dsimp; omega))
                      simp [h1, h2, h3]
                rw [Finset.sum_congr rfl fun t _ ↦ hsplit t, Finset.sum_add_distrib,
                  Finset.sum_ite_eq', ihn (Nat.le_of_succ_le hn)]
                simp only [Finset.mem_univ, ↓reduceIte]
                have hcs : (⟨n, hn⟩ : Fin st.m).castSucc =
                    ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ := rfl
                have hsc : (⟨n, hn⟩ : Fin st.m).succ = ⟨n + 1, Nat.lt_succ_of_le hn⟩ := rfl
                rw [hcs, hsc]; ring
          exact haux (k + 1) hk.le
        rw [hlhs, hih, hj0_term, ← htel, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases h1 : t.1 < k
        · have h2 : t.1 < k + 1 := Nat.lt_succ_of_lt h1
          simp only [h1, h2, ↓reduceIte]; ring
        · by_cases h2 : t.1 < k + 1
          · have htk : t = ⟨k, hk'⟩ := Fin.ext (by dsimp; omega)
            simp only [h1, h2, ↓reduceIte]
            rw [htk]
            ring
          · simp [h1, h2]
  have h1 := hgen s.1 s.2
  have hsub : st.m - s.1 = r'.1 := by dsimp [s]; omega
  rwa [hsub] at h1

private theorem Staircase.transpose_mainBody_width (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (hb : st.maxRectArea < st.area / β)
    (hb' : st.transpose.maxRectArea < st.transpose.area / β) :
    (st.transpose.mainBody hα hβ hb').width = (st.mainBody hα hβ hb).height := by
  rw [Staircase.mainBody_width, Staircase.mainBody_height]
  set r' := st.transpose.rightTipIdx hα hβ hb'
  set s := st.upperTipIdx hα hβ hb
  have hr'_spec := st.transpose.rightTipIdx_spec hα hβ hb'
  have hs_spec := st.upperTipIdx_spec hα hβ hb
  have harea : st.transpose.area = st.area := st.transpose_area
  have hr'_lt : r'.1 < st.m := lt_of_lt_of_eq r'.2 st.transpose_m
  have hs_lt : s.1 < st.m := s.2
  have hr'_eq : r'.1 = st.m - s.1 := by
    have hle1 : st.m - s.1 ≤ r'.1 := by
      let r0 : Fin st.transpose.m := ⟨st.m - s.1, by rw [st.transpose_m]; have := hs_spec.1; omega⟩
      have hr0_1 : 1 ≤ r0.1 := by dsimp [r0]; omega
      have hr0_lt : r0.1 < st.m := lt_of_lt_of_eq r0.2 st.transpose_m
      have hr0_area : (α / β) * st.transpose.area ≤ st.transpose.rightTipArea r0 := by
        rw [harea, st.transpose_rightTipArea hr0_1]
        have hs_eq : (⟨st.m - r0.1, by omega⟩ : Fin st.m) = s := Fin.ext (by dsimp [r0]; omega)
        rw [hs_eq]; exact hs_spec.2.1
      exact st.transpose.le_rightTipIdx_of_le hα hβ hb' hr0_1 hr0_area
    have hle2 : r'.1 ≤ st.m - s.1 := by
      let s0 : Fin st.m := ⟨st.m - r'.1, by have := hr'_spec.1; omega⟩
      have hs0_1 : 1 ≤ s0.1 := by dsimp [s0]; omega
      have hs0_area : (α / β) * st.area ≤ st.upperTipArea s0 := by
        rw [← harea, ← st.transpose_rightTipArea hr'_spec.1]
        exact hr'_spec.2.1
      have hle : s.1 ≤ s0.1 := st.upperTipIdx_le_of_le hα hβ hb hs0_1 hs0_area
      dsimp [s0] at hle; omega
    omega
  have hr'_pos : 0 < r'.castSucc.1 := by change 0 < r'.1; have := hr'_spec.1; omega
  rw [st.transpose_xs_of_pos hr'_pos, st.transpose_x0]
  have hs_eq : (⟨st.m - r'.castSucc.1, by change st.m - r'.1 < st.m; omega⟩ : Fin st.m) = s :=
    Fin.ext (by change st.m - r'.1 = s.1; omega)
  rw [hs_eq]

private theorem tileStaircase_swapOrder {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length)
    (hx : order[k.1].1 < 1) (hy : order[k.1].2 < 1) :
    have hk' : k.1 < (swapOrder order).length := by rw [swapOrder_length]; exact k.2
    have hx' : (swapOrder order)[k.1].1 < 1 := by rw [swapOrder_getElem order k.2]; exact hy
    have hy' : (swapOrder order)[k.1].2 < 1 := by rw [swapOrder_getElem order k.2]; exact hx
    tileStaircase (isSumOrder_swapOrder hord) ⟨k.1, hk'⟩ hx' hy' =
      (tileStaircase hord k hx hy).transpose := by
  intro hk' hx' hy'
  apply Staircase.eq_of_toSet_eq
  rw [tileStaircase_toSet, Staircase.transpose_toSet, tileStaircase_toSet, tileSet_swapOrder]

private theorem tileArea_swapOrder {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) :
    tileArea (swapOrder order) ⟨k.1, by rw [swapOrder_length]; exact k.2⟩ = tileArea order k := by
  have hk' : k.1 < (swapOrder order).length := by rw [swapOrder_length]; exact k.2
  by_cases h : order[k.1].1 < 1 ∧ order[k.1].2 < 1
  · have hx' : (swapOrder order)[k.1].1 < 1 := by rw [swapOrder_getElem order k.2]; exact h.2
    have hy' : (swapOrder order)[k.1].2 < 1 := by rw [swapOrder_getElem order k.2]; exact h.1
    rw [← tileStaircase_area (isSumOrder_swapOrder hord) ⟨k.1, hk'⟩ hx' hy',
      ← tileStaircase_area hord k h.1 h.2,
      tileStaircase_swapOrder hord k h.1 h.2, Staircase.transpose_area]
  · have h' : ¬((swapOrder order)[k.1].1 < 1 ∧ (swapOrder order)[k.1].2 < 1) := by
      rw [swapOrder_getElem order k.2]; exact fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    rw [tileArea_eq_zero_of_boundary (swapOrder order) ⟨k.1, hk'⟩ h',
      tileArea_eq_zero_of_boundary order k h]

private theorem isBetaTile_swapOrder_iff {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (k : Fin order.length) (β : ℝ) :
    IsBetaTile (isSumOrder_swapOrder hord) ⟨k.1, by rw [swapOrder_length]; exact k.2⟩ β ↔
      IsBetaTile hord k β := by
  have hk' : k.1 < (swapOrder order).length := by rw [swapOrder_length]; exact k.2
  by_cases h : order[k.1].1 < 1 ∧ order[k.1].2 < 1
  · have hx' : (swapOrder order)[k.1].1 < 1 := by rw [swapOrder_getElem order k.2]; exact h.2
    have hy' : (swapOrder order)[k.1].2 < 1 := by rw [swapOrder_getElem order k.2]; exact h.1
    rw [isBetaTile_iff, isBetaTile_iff,
      tileMaxRectArea_eq_staircase (isSumOrder_swapOrder hord) ⟨k.1, hk'⟩ hx' hy',
      tileMaxRectArea_eq_staircase hord k h.1 h.2,
      tileArea_swapOrder hord k,
      tileStaircase_swapOrder hord k h.1 h.2, Staircase.transpose_maxRectArea]
  · have h' : ¬((swapOrder order)[k.1].1 < 1 ∧ (swapOrder order)[k.1].2 < 1) := by
      rw [swapOrder_getElem order k.2]; exact fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    constructor
    · intro hb'
      exact (h' hb'.anchor_lt_one).elim
    · intro hb
      exact (h hb.anchor_lt_one).elim

private theorem Staircase.mainBody_width_congr {st₁ st₂ : Staircase} (hst : st₁ = st₂)
    {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (hb₁ : st₁.maxRectArea < st₁.area / β) (hb₂ : st₂.maxRectArea < st₂.area / β) :
    (st₁.mainBody hα hβ hb₁).width = (st₂.mainBody hα hβ hb₂).width := by
  subst hst; rfl

private theorem tileMainWidth_swapOrder {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β)
    (hb' : IsBetaTile (isSumOrder_swapOrder hord) ⟨k.1, by rw [swapOrder_length]; exact k.2⟩ β) :
    tileMainWidth (isSumOrder_swapOrder hord) hα hβ ⟨k.1, by rw [swapOrder_length]; exact k.2⟩ hb' =
      tileMainHeight hord hα hβ k hb := by
  have hk' : k.1 < (swapOrder order).length := by rw [swapOrder_length]; exact k.2
  have hlt := hb.anchor_lt_one
  have hx' : (swapOrder order)[k.1].1 < 1 := by rw [swapOrder_getElem order k.2]; exact hlt.2
  have hy' : (swapOrder order)[k.1].2 < 1 := by rw [swapOrder_getElem order k.2]; exact hlt.1
  have hst : (tileStaircase hord k hlt.1 hlt.2).maxRectArea <
      (tileStaircase hord k hlt.1 hlt.2).area / β := by
    rw [← tileMaxRectArea_eq_staircase hord k hlt.1 hlt.2, tileStaircase_area hord k hlt.1 hlt.2]
    exact (isBetaTile_iff hord k β).mp hb
  have hst' : (tileStaircase (isSumOrder_swapOrder hord) ⟨k.1, hk'⟩ hx' hy').maxRectArea <
      (tileStaircase (isSumOrder_swapOrder hord) ⟨k.1, hk'⟩ hx' hy').area / β := by
    rw [← tileMaxRectArea_eq_staircase (isSumOrder_swapOrder hord) ⟨k.1, hk'⟩ hx' hy',
      tileStaircase_area (isSumOrder_swapOrder hord) ⟨k.1, hk'⟩ hx' hy']
    exact (isBetaTile_iff (isSumOrder_swapOrder hord) ⟨k.1, hk'⟩ β).mp hb'
  rw [tileMainWidth_eq_mainBody_width (isSumOrder_swapOrder hord) hα hβ ⟨k.1, hk'⟩ hb' ⟨hx', hy'⟩
      hst',
    tileMainHeight_eq_mainBody_height hord hα hβ k hb hlt hst]
  have heq := tileStaircase_swapOrder hord k hlt.1 hlt.2
  have hst_tr : (tileStaircase hord k hlt.1 hlt.2).transpose.maxRectArea <
      (tileStaircase hord k hlt.1 hlt.2).transpose.area / β := by
    rwa [Staircase.transpose_maxRectArea, Staircase.transpose_area]
  rw [Staircase.mainBody_width_congr heq hα hβ hst' hst_tr]
  exact (tileStaircase hord k hlt.1 hlt.2).transpose_mainBody_width hα hβ hst hst_tr

/-- Symmetric upper bound on the total area of all `B_i`-parallelograms of `β`-tiles
(`main.tex:652-662`), obtained by diagonal reflection `(x, y) ↦ (y, x)`. -/
theorem sum_tileParallelogramB_le {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β) :
    (∑ i ∈ (betaTiles hord β).attach,
      (volume (tileParallelogramB hord hα hβ lam i.1
        ((mem_betaTiles_iff hord β i.1).mp i.2))).toReal) ≤
      (1 + 1 / (2 * (α - lam))) *
        ((2 * (1 + α) ^ 2 + lam * (2 + α)) / (2 * (1 + α) ^ 2)) := by
  classical
  have hA := sum_tileParallelogramA_le (isSumOrder_swapOrder hord) hα hlam hlamα hβ
  have heq : (∑ i ∈ (betaTiles hord β).attach,
      (volume (tileParallelogramB hord hα hβ lam i.1
        ((mem_betaTiles_iff hord β i.1).mp i.2))).toReal) =
      ∑ i ∈ (betaTiles (isSumOrder_swapOrder hord) β).attach,
        (volume (tileParallelogramA (isSumOrder_swapOrder hord) hα hβ lam i.1
          ((mem_betaTiles_iff (isSumOrder_swapOrder hord) β i.1).mp i.2))).toReal := by
    refine Finset.sum_bij
      (fun i _ ↦ ⟨⟨i.1.1, by rw [swapOrder_length]; exact i.1.2⟩,
        (mem_betaTiles_iff (isSumOrder_swapOrder hord) β _).mpr
          ((isBetaTile_swapOrder_iff hord i.1 β).mpr ((mem_betaTiles_iff hord β i.1).mp i.2))⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun a _ b _ h ↦ Subtype.ext (Fin.ext (by
        have := congrArg (fun x : { x // x ∈ betaTiles (isSumOrder_swapOrder hord) β } ↦ x.1.1) h
        exact this)))
      (fun j _ ↦ by
        have hj_lt : j.1.1 < order.length := lt_of_lt_of_eq j.1.2 (swapOrder_length order)
        let k : Fin order.length := ⟨j.1.1, hj_lt⟩
        have hk : k ∈ betaTiles hord β :=
          (mem_betaTiles_iff hord β k).mpr
            ((isBetaTile_swapOrder_iff hord k β).mp
              ((mem_betaTiles_iff (isSumOrder_swapOrder hord) β j.1).mp j.2))
        exact ⟨⟨k, hk⟩, Finset.mem_attach _ _, Subtype.ext (Fin.ext rfl)⟩)
      (fun i _ ↦ by
        rw [volume_tileParallelogramB hord hα hlam hβ i.1,
          volume_tileParallelogramA (isSumOrder_swapOrder hord) hα hlam hβ,
          tileMainWidth_swapOrder hord hα hβ i.1])
  linarith

/-! ### Equation (1): Upper Bound `F(β, λ, α)` on Total `β`-Tile Area -/

/-- The upper-bound function `F(β, λ, α)` from Equation (1) (``,
`main.tex:666-669`). -/
noncomputable def areaBoundF (β lam α : ℝ) : ℝ :=
  ((1 + 2 * α - 2 * lam) * (2 * (1 + α) ^ 2 + lam * (2 + α)) * Real.exp (3 + 2 * α)) /
    (4 * lam * (α - lam) * (1 + α) ^ 2) * (β / Real.exp β)

/-- Unfolding formula for `areaBoundF`. -/
theorem areaBoundF_eq (β lam α : ℝ) :
    areaBoundF β lam α =
      ((1 + 2 * α - 2 * lam) * (2 * (1 + α) ^ 2 + lam * (2 + α)) * Real.exp (3 + 2 * α)) /
        (4 * lam * (α - lam) * (1 + α) ^ 2) * (β / Real.exp β) := by rfl

/-- **Equation (1)** (``, `main.tex:656-669`): for any `0 < λ < α` and
`β ≥ 3 + 2α`, the total area of all `β`-tiles is at most `F(β, λ, α)`. -/
theorem betaTileArea_le_F {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β) :
    (∑ k ∈ betaTiles hord β, tileArea order k) ≤ areaBoundF β lam α := by
  classical
  set B := betaTiles hord β
  have hβ_pos : 0 < β := by linarith
  have hexp_pos : 0 < Real.exp (β - 3 - 2 * α) := Real.exp_pos _
  have hcoeff_nn : 0 ≤ β / (2 * lam * Real.exp (β - 3 - 2 * α)) := by positivity
  have h1 : (∑ k ∈ B, tileArea order k) ≤
      (β / (2 * lam * Real.exp (β - 3 - 2 * α))) *
        ((∑ i ∈ B.attach,
          (volume (tileParallelogramA hord hα hβ lam i.1
            ((mem_betaTiles_iff hord β i.1).mp i.2))).toReal) +
        (∑ i ∈ B.attach,
          (volume (tileParallelogramB hord hα hβ lam i.1
            ((mem_betaTiles_iff hord β i.1).mp i.2))).toReal)) := by
    rw [← Finset.sum_attach B (fun k ↦ tileArea order k), ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      lemma_lb1 hord hα hlam hβ i.1 ((mem_betaTiles_iff hord β i.1).mp i.2)
  have hA := sum_tileParallelogramA_le hord hα hlam hlamα hβ
  have hB := sum_tileParallelogramB_le hord hα hlam hlamα hβ
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hA hB) hcoeff_nn
  have halg : (β / (2 * lam * Real.exp (β - 3 - 2 * α))) *
      ((1 + 1 / (2 * (α - lam))) *
          ((2 * (1 + α) ^ 2 + lam * (2 + α)) / (2 * (1 + α) ^ 2)) +
        (1 + 1 / (2 * (α - lam))) *
          ((2 * (1 + α) ^ 2 + lam * (2 + α)) / (2 * (1 + α) ^ 2))) =
      areaBoundF β lam α := by
    rw [areaBoundF_eq]
    have hexp_sub : Real.exp (β - 3 - 2 * α) = Real.exp β / Real.exp (3 + 2 * α) := by
      have hsub : β - 3 - 2 * α = β - (3 + 2 * α) := by ring
      rw [hsub, Real.exp_sub]
    rw [hexp_sub]
    have hdiff : α - lam ≠ 0 := by linarith
    have h1α : 1 + α ≠ 0 := by linarith
    have hlam0 : lam ≠ 0 := hlam.ne'
    have he1 : Real.exp β ≠ 0 := (Real.exp_pos β).ne'
    have he2 : Real.exp (3 + 2 * α) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    ring
  linarith

end

end Papers.arxiv_2102_05747
