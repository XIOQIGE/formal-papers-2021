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

public import Papers.arxiv_2102_05747.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal Staircase Polygons and Dumitrescu–Tóth Lemma 3.1

This module defines finite downward-leftward closed orthogonal staircase polygons (`Staircase`),
proves their exact 2D Lebesgue area and maximum-inscribed-rectangle formulas, and proves the
staircase form of Lemma 3.1 of Dumitrescu and Tóth (2015) (``,
`main.tex:358-363`) unconditionally under standard Lean axioms.

## Main definitions

- `Staircase`: finite orthogonal staircase polygon with strictly increasing x-breakpoints and
  strictly decreasing ceiling heights.
- `Staircase.width`, `Staircase.height`, `Staircase.toSet`, `Staircase.area`,
  `Staircase.maxRectArea`.

## Main results

- `Staircase.volume_toSet`: 2D Lebesgue measure of `st.toSet` equals `st.area`.
- `Staircase.rect_area_le_maxRectArea`: every rectangle inside a staircase has area at most the
  maximum anchored rectangle area (confirming `main.tex:235-237`).
- `Staircase.area_lt_of_beta`: Lemma 3.1 of Dumitrescu–Tóth (2015) for every `β ≥ 1`.
-/

namespace Papers.arxiv_2102_05747

open MeasureTheory Set

public section

private theorem fin_sum_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ r : Fin n, (f r.succ - f r.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih (fun i ↦ f i.castSucc)]
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
    have hzero : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [hlast, hzero]
    ring

/-- A finite downward-leftward closed orthogonal staircase polygon anchored at `(x0, y0)`,
consisting of `m ≥ 1` vertical strips `[xs r, xs (r+1)) × [y0, ys r)` with strictly increasing
x-breakpoints `xs 0 = x0 < xs 1 < ... < xs m` and strictly decreasing heights
`ys 0 > ys 1 > ... > ys (m-1) > y0`. -/
@[ext] structure Staircase where
  /-- Left anchor x-coordinate. -/
  x0 : ℝ
  /-- Bottom anchor y-coordinate. -/
  y0 : ℝ
  /-- Number of steps (vertical strips). -/
  m : ℕ
  /-- Every staircase has at least one step. -/
  hm : 0 < m
  /-- Strictly increasing x-breakpoints `X_0 < X_1 < ... < X_m`. -/
  xs : Fin (m + 1) → ℝ
  /-- Strictly decreasing ceiling heights `Y_0 > Y_1 > ... > Y_{m-1}`. -/
  ys : Fin m → ℝ
  /-- Leftmost x-breakpoint equals `x0`. -/
  hx0 : xs 0 = x0
  /-- X-breakpoints are strictly increasing. -/
  hxs : StrictMono xs
  /-- Ceiling heights are strictly decreasing. -/
  hys : StrictAnti ys
  /-- Every ceiling height lies strictly above `y0`. -/
  hy0 : ∀ r : Fin m, y0 < ys r

/-- Total width `X_m - x0` of a staircase. -/
def Staircase.width (st : Staircase) : ℝ := st.xs (Fin.last st.m) - st.x0

/-- Total height `Y_0 - y0` of a staircase. -/
def Staircase.height (st : Staircase) : ℝ := st.ys ⟨0, st.hm⟩ - st.y0

/-- The planar half-open region covered by a staircase. -/
def Staircase.toSet (st : Staircase) : Set (ℝ × ℝ) :=
  ⋃ r : Fin st.m, Ico (st.xs r.castSucc) (st.xs r.succ) ×ˢ Ico st.y0 (st.ys r)

/-- Exact area of a staircase as the sum of its strip areas. -/
def Staircase.area (st : Staircase) : ℝ :=
  ∑ r : Fin st.m, (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.y0)

/-- Maximum area of a lower-left anchored rectangle contained in the staircase. -/
def Staircase.maxRectArea (st : Staircase) : ℝ :=
  Finset.univ.sup' ⟨⟨0, st.hm⟩, Finset.mem_univ _⟩
    fun r : Fin st.m ↦ (st.xs r.succ - st.x0) * (st.ys r - st.y0)

/-- Explicit formula for `Staircase.width`. -/
theorem Staircase.width_eq (st : Staircase) :
    st.width = st.xs (Fin.last st.m) - st.x0 := by rfl

/-- Explicit formula for `Staircase.height`. -/
theorem Staircase.height_eq (st : Staircase) :
    st.height = st.ys ⟨0, st.hm⟩ - st.y0 := by rfl

/-- Explicit sum formula for `Staircase.area`. -/
theorem Staircase.area_eq (st : Staircase) :
    st.area = ∑ r : Fin st.m, (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.y0) := by rfl

/-- Membership characterization for `Staircase.toSet`. -/
theorem Staircase.mem_toSet_iff (st : Staircase) {q : ℝ × ℝ} :
    q ∈ st.toSet ↔ ∃ r : Fin st.m,
      (st.xs r.castSucc ≤ q.1 ∧ q.1 < st.xs r.succ) ∧ (st.y0 ≤ q.2 ∧ q.2 < st.ys r) := by
  simp [Staircase.toSet, mem_iUnion, mem_prod, mem_Ico]

/-- Every staircase has strictly positive width. -/
theorem Staircase.width_pos (st : Staircase) : 0 < st.width := by
  unfold Staircase.width
  rw [← st.hx0]
  exact sub_pos.mpr (st.hxs (Fin.mk_lt_mk.mpr st.hm))

/-- Every staircase has strictly positive height. -/
theorem Staircase.height_pos (st : Staircase) : 0 < st.height :=
  sub_pos.mpr (st.hy0 ⟨0, st.hm⟩)

/-- Every step of a staircase has strictly positive width. -/
theorem Staircase.step_width_pos (st : Staircase) (r : Fin st.m) :
    0 < st.xs r.succ - st.xs r.castSucc :=
  sub_pos.mpr (st.hxs Fin.castSucc_lt_succ)

/-- Every step of a staircase has strictly positive height. -/
theorem Staircase.step_height_pos (st : Staircase) (r : Fin st.m) :
    0 < st.ys r - st.y0 :=
  sub_pos.mpr (st.hy0 r)

/-- Every staircase has strictly positive area. -/
theorem Staircase.area_pos (st : Staircase) : 0 < st.area := by
  unfold Staircase.area
  exact Finset.sum_pos (fun r _ ↦ mul_pos (st.step_width_pos r) (st.step_height_pos r))
    ⟨⟨0, st.hm⟩, Finset.mem_univ _⟩

/-- Every staircase has area at most `height * width`. -/
theorem Staircase.area_le_height_mul_width (st : Staircase) :
    st.area ≤ st.height * st.width := by
  unfold Staircase.area Staircase.height Staircase.width
  have h1 : ∑ r : Fin st.m, (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.y0) ≤
      ∑ r : Fin st.m, (st.xs r.succ - st.xs r.castSucc) * (st.ys ⟨0, st.hm⟩ - st.y0) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (st.step_width_pos r).le
    have hle : st.ys r ≤ st.ys ⟨0, st.hm⟩ := by
      rcases Nat.eq_zero_or_pos r.1 with h0 | hpos
      · have hr : r = ⟨0, st.hm⟩ := Fin.ext h0
        rw [hr]
      · exact (st.hys (Fin.mk_lt_mk.mpr hpos)).le
    linarith
  have htel : ∑ r : Fin st.m, (st.xs r.succ - st.xs r.castSucc) =
      st.xs (Fin.last st.m) - st.x0 := by
    rw [← st.hx0]
    exact fin_sum_sub st.xs
  calc st.area ≤ ∑ r : Fin st.m, (st.xs r.succ - st.xs r.castSucc) *
          (st.ys ⟨0, st.hm⟩ - st.y0) := h1
    _ = (∑ r : Fin st.m, (st.xs r.succ - st.xs r.castSucc)) *
          (st.ys ⟨0, st.hm⟩ - st.y0) := (Finset.sum_mul _ _ _).symm
    _ = (st.ys ⟨0, st.hm⟩ - st.y0) * (st.xs (Fin.last st.m) - st.x0) := by
        rw [htel, mul_comm]

/-- Every step anchored rectangle has area at most `st.maxRectArea`. -/
theorem Staircase.stepRect_le_maxRectArea (st : Staircase) (r : Fin st.m) :
    (st.xs r.succ - st.x0) * (st.ys r - st.y0) ≤ st.maxRectArea :=
  Finset.le_sup' (f := fun r : Fin st.m ↦ (st.xs r.succ - st.x0) * (st.ys r - st.y0))
    (Finset.mem_univ r)

/-- `st.maxRectArea` is attained at some step `r : Fin st.m`. -/
theorem Staircase.exists_step_eq_maxRectArea (st : Staircase) :
    ∃ r : Fin st.m, (st.xs r.succ - st.x0) * (st.ys r - st.y0) = st.maxRectArea := by
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin st.m))) ⟨⟨0, st.hm⟩, Finset.mem_univ _⟩
    (fun r : Fin st.m ↦ (st.xs r.succ - st.x0) * (st.ys r - st.y0))
  exact ⟨r, hr.symm⟩

/-- `st.maxRectArea` is strictly positive. -/
theorem Staircase.maxRectArea_pos (st : Staircase) : 0 < st.maxRectArea := by
  have h0 := st.stepRect_le_maxRectArea ⟨0, st.hm⟩
  have hpos : 0 < (st.xs (⟨0, st.hm⟩ : Fin st.m).succ - st.x0) *
      (st.ys ⟨0, st.hm⟩ - st.y0) := by
    refine mul_pos ?_ (st.step_height_pos ⟨0, st.hm⟩)
    rw [← st.hx0]
    exact sub_pos.mpr (st.hxs (Fin.mk_lt_mk.mpr Nat.zero_lt_one))
  exact lt_of_lt_of_le hpos h0

/-- Every step rectangle lies inside `st.toSet`. -/
theorem Staircase.stepRect_subset_toSet (st : Staircase) (r : Fin st.m) :
    Ico st.x0 (st.xs r.succ) ×ˢ Ico st.y0 (st.ys r) ⊆ st.toSet := by
  intro q hq
  simp only [mem_prod, mem_Ico] at hq
  have hex : ∃ s : Fin st.m, st.xs s.castSucc ≤ q.1 ∧ q.1 < st.xs s.succ ∧ s.1 ≤ r.1 := by
    let P : Fin st.m → Prop := fun s ↦ q.1 < st.xs s.succ
    classical
    have hne : (Finset.univ.filter P).Nonempty :=
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1.2⟩⟩
    set s := (Finset.univ.filter P).min' hne
    have hs_mem := Finset.min'_mem _ hne
    have hs_lt : q.1 < st.xs s.succ := (Finset.mem_filter.mp hs_mem).2
    have hs_le_r : s ≤ r := Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1.2⟩)
    refine ⟨s, ?_, hs_lt, hs_le_r⟩
    rcases Nat.eq_zero_or_pos s.1 with h0 | hpos
    · have hs0 : s.castSucc = 0 := Fin.ext h0
      rw [hs0, st.hx0]
      exact hq.1.1
    · let s' : Fin st.m := ⟨s.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.2⟩
      have hs'_lt : s' < s := Fin.mk_lt_mk.mpr (Nat.sub_lt hpos zero_lt_one)
      have hnot : ¬(q.1 < st.xs s'.succ) := fun h ↦
        not_le.mpr hs'_lt (Finset.min'_le _ s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      push Not at hnot
      have heq : s'.succ = s.castSucc := Fin.ext (by
        change s.1 - 1 + 1 = s.1
        exact Nat.sub_add_cancel hpos)
      rwa [heq] at hnot
  obtain ⟨s, hxs1, hxs2, hsr⟩ := hex
  refine mem_iUnion.mpr ⟨s, ⟨hxs1, hxs2⟩, hq.2.1, ?_⟩
  have hyle : st.ys r ≤ st.ys s := by
    rcases eq_or_lt_of_le hsr with heq | hlt
    · have : s = r := Fin.ext heq
      rw [this]
    · exact (st.hys (Fin.mk_lt_mk.mpr hlt)).le
  exact lt_of_lt_of_le hq.2.2 hyle

/-- Any rectangle whose open interior lies inside `st.toSet` has area at most `st.maxRectArea`.
This also formalizes the observation in Section 2 (`main.tex:235-237`) that a maximum-area
rectangle inside a tile can always be chosen anchored at the tile's lower-left corner. -/
theorem Staircase.rect_area_le_maxRectArea (st : Staircase) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hsub : Ioo a b ×ˢ Ioo c d ⊆ st.toSet) :
    (b - a) * (d - c) ≤ st.maxRectArea := by
  by_cases hdeg : a = b ∨ c = d
  · rcases hdeg with h | h <;> simp [h, st.maxRectArea_pos.le]
  · push Not at hdeg
    have hab' : a < b := lt_of_le_of_ne hab hdeg.1
    have hcd' : c < d := lt_of_le_of_ne hcd hdeg.2
    have hxa : st.x0 ≤ a := by
      by_contra h
      push Not at h
      obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min hab' h)
      obtain ⟨y, hy1, hy2⟩ := exists_between hcd'
      have hmem := hsub (a := (x, y)) ⟨⟨hx1, lt_of_lt_of_le hx2 (min_le_left _ _)⟩, ⟨hy1, hy2⟩⟩
      rcases mem_iUnion.mp hmem with ⟨r, hr⟩
      have hx0_le : st.x0 ≤ st.xs r.castSucc := by
        rw [← st.hx0]
        exact st.hxs.monotone (Fin.zero_le _)
      linarith [hr.1.1, lt_of_lt_of_le hx2 (min_le_right _ _)]
    have hyc : st.y0 ≤ c := by
      by_contra h
      push Not at h
      obtain ⟨x, hx1, hx2⟩ := exists_between hab'
      obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hcd' h)
      have hmem := hsub (a := (x, y)) ⟨⟨hx1, hx2⟩, ⟨hy1, lt_of_lt_of_le hy2 (min_le_left _ _)⟩⟩
      rcases mem_iUnion.mp hmem with ⟨r, hr⟩
      linarith [hr.2.1, lt_of_lt_of_le hy2 (min_le_right _ _)]
    have hxb : b ≤ st.xs (Fin.last st.m) := by
      by_contra h
      push Not at h
      obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hab' h)
      obtain ⟨y, hy1, hy2⟩ := exists_between hcd'
      have hmem := hsub (a := (x, y)) ⟨⟨lt_of_le_of_lt (le_max_left _ _) hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      rcases mem_iUnion.mp hmem with ⟨r, hr⟩
      have hle : st.xs r.succ ≤ st.xs (Fin.last st.m) := st.hxs.monotone (Fin.le_last _)
      linarith [hr.1.2, lt_of_le_of_lt (le_max_right _ _) hx1]
    classical
    have hm_pos : 0 < st.m := st.hm
    let P : Fin st.m → Prop := fun r ↦ b ≤ st.xs r.succ
    have hne : (Finset.univ.filter P).Nonempty := by
      refine ⟨⟨st.m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hlast : (⟨st.m - 1, by omega⟩ : Fin st.m).succ = Fin.last st.m :=
        Fin.ext (by simp; omega)
      dsimp only [P]
      rwa [hlast]
    set r := (Finset.univ.filter P).min' hne
    have hr_le : b ≤ st.xs r.succ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hr_gt : st.xs r.castSucc < b := by
      rcases Nat.eq_zero_or_pos r.1 with h0 | hpos
      · have : r.castSucc = 0 := Fin.ext h0
        rw [this, st.hx0]
        exact lt_of_le_of_lt hxa hab'
      · let r' : Fin st.m := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
        have hr'_lt : r' < r := Fin.mk_lt_mk.mpr (Nat.sub_lt hpos zero_lt_one)
        have hnot : ¬(b ≤ st.xs r'.succ) := fun h ↦
          not_le.mpr hr'_lt (Finset.min'_le _ r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        push Not at hnot
        have heq : r'.succ = r.castSucc := Fin.ext (by
          change r.1 - 1 + 1 = r.1
          exact Nat.sub_add_cancel hpos)
        rwa [heq] at hnot
    have hd_le : d ≤ st.ys r := by
      by_contra h
      push Not at h
      obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hab' hr_gt)
      obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hcd' h)
      have hmem := hsub (a := (x, y)) ⟨⟨lt_of_le_of_lt (le_max_left _ _) hx1, hx2⟩,
        ⟨lt_of_le_of_lt (le_max_left _ _) hy1, hy2⟩⟩
      rcases mem_iUnion.mp hmem with ⟨s, hs⟩
      have hrs : r.1 ≤ s.1 := by
        by_contra hlt
        push Not at hlt
        have hle : st.xs s.succ ≤ st.xs r.castSucc :=
          st.hxs.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith [hs.1.2, lt_of_le_of_lt (le_max_right _ _) hx1]
      have hys_le : st.ys s ≤ st.ys r := by
        rcases eq_or_lt_of_le hrs with heq | hlt
        · rw [Fin.ext heq]
        · exact (st.hys (Fin.mk_lt_mk.mpr hlt)).le
      linarith [hs.2.2, lt_of_le_of_lt (le_max_right _ _) hy1]
    have h1 : b - a ≤ st.xs r.succ - st.x0 := by linarith
    have h2 : d - c ≤ st.ys r - st.y0 := by linarith
    calc (b - a) * (d - c)
        ≤ (st.xs r.succ - st.x0) * (st.ys r - st.y0) :=
          mul_le_mul h1 h2 (sub_nonneg.mpr hcd) (by linarith)
      _ ≤ st.maxRectArea := st.stepRect_le_maxRectArea r

/-- Measurability of `st.toSet`. -/
@[measurability] theorem Staircase.measurableSet_toSet (st : Staircase) :
    MeasurableSet st.toSet :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Ico.prod measurableSet_Ico

/-- The 2D Lebesgue measure of `st.toSet` equals `ENNReal.ofReal st.area`. -/
theorem Staircase.volume_toSet_eq_ofReal (st : Staircase) :
    volume st.toSet = ENNReal.ofReal st.area := by
  unfold Staircase.toSet Staircase.area
  rw [measure_iUnion]
  · rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg
      (fun r _ ↦ mul_nonneg (st.step_width_pos r).le (st.step_height_pos r).le)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_mul (st.step_width_pos r).le]
  · intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro q hqi hqj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have hle : st.xs i.succ ≤ st.xs j.castSucc :=
        st.hxs.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [hqi.1.2, hqj.1.1]
    · have hle : st.xs j.succ ≤ st.xs i.castSucc :=
        st.hxs.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [hqj.1.2, hqi.1.1]
  · intro _
    exact measurableSet_Ico.prod measurableSet_Ico

/-- The real 2D Lebesgue area of `st.toSet` equals `st.area`. -/
theorem Staircase.volume_toSet (st : Staircase) :
    (volume st.toSet).toReal = st.area := by
  rw [st.volume_toSet_eq_ofReal, ENNReal.toReal_ofReal st.area_pos.le]

/-- Core analytic inequality for Lemma 3.1 of Dumitrescu–Tóth (`main.tex:358-363`):
for every staircase with `maxRectArea < height * width`,
`area ≤ maxRectArea * (1 + log (height * width / maxRectArea))`. -/
theorem Staircase.area_le_maxRectArea_mul_one_add_log (st : Staircase)
    (hM : st.maxRectArea < st.height * st.width) :
    st.area ≤ st.maxRectArea * (1 + Real.log (st.height * st.width / st.maxRectArea)) := by
  classical
  set M := st.maxRectArea
  set h := st.height
  set w := st.width
  have hm_pos : 0 < st.m := st.hm
  have hM_pos : 0 < M := st.maxRectArea_pos
  have hh_pos : 0 < h := st.height_pos
  have hw_pos : 0 < w := st.width_pos
  let u : Fin (st.m + 1) → ℝ := fun i ↦ st.xs i - st.x0
  have hu0 : u 0 = 0 := by simp [u, st.hx0]
  have hu_last : u (Fin.last st.m) = w := rfl
  have hu_mono : StrictMono u := fun a b hab ↦ sub_lt_sub_right (st.hxs hab) st.x0
  have hu_pos : ∀ r : Fin st.m, 0 < u r.succ := fun r ↦ by
    rw [← hu0]; exact hu_mono (Fin.mk_lt_mk.mpr (Nat.succ_pos _))
  set c := M / h
  have hc_pos : 0 < c := div_pos hM_pos hh_pos
  have hc_lt_w : c < w := (div_lt_iff₀ hh_pos).mpr (by linarith)
  have hne : (Finset.univ.filter fun r : Fin st.m ↦ c < u r.succ).Nonempty := by
    refine ⟨⟨st.m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hlast : (⟨st.m - 1, by omega⟩ : Fin st.m).succ = Fin.last st.m :=
      Fin.ext (by simp; omega)
    rwa [hlast, hu_last]
  set k := (Finset.univ.filter fun r : Fin st.m ↦ c < u r.succ).min' hne
  have hk_lt : c < u k.succ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hk_le : u k.castSucc ≤ c := by
    rcases Nat.eq_zero_or_pos k.1 with h0 | hpos
    · have : k.castSucc = 0 := Fin.ext h0
      rw [this, hu0]
      exact hc_pos.le
    · let k' : Fin st.m := ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
      have hk'_lt : k' < k := Fin.mk_lt_mk.mpr (Nat.sub_lt hpos zero_lt_one)
      have hnot : ¬(c < u k'.succ) := fun h' ↦
        not_le.mpr hk'_lt (Finset.min'_le _ k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩))
      push Not at hnot
      have heq : k'.succ = k.castSucc := Fin.ext (by
        change k.1 - 1 + 1 = k.1
        exact Nat.sub_add_cancel hpos)
      rwa [heq] at hnot
  have hlog_step : ∀ {a b : ℝ}, 0 < a → a ≤ b → (b - a) / b ≤ Real.log b - Real.log a := by
    intro a b ha hab
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have h2 : (b - a) / b = 1 - a / b := by field_simp
    linarith
  let g : Fin st.m → ℝ := fun r ↦
    if r.1 < k.1 then (u r.succ - u r.castSucc) * h
    else if r = k then (c - u k.castSucc) * h + M * (Real.log (u k.succ) - Real.log c)
    else M * (Real.log (u r.succ) - Real.log (u r.castSucc))
  have hstep : ∀ r : Fin st.m, (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.y0) ≤ g r := by
    intro r
    have hdiff : st.xs r.succ - st.xs r.castSucc = u r.succ - u r.castSucc := by simp [u]
    rw [hdiff]
    have hy_le_h : st.ys r - st.y0 ≤ h := by
      change st.ys r - st.y0 ≤ st.ys ⟨0, st.hm⟩ - st.y0
      rcases Nat.eq_zero_or_pos r.1 with h0 | hpos
      · have hr0 : r = ⟨0, st.hm⟩ := Fin.ext h0
        rw [hr0]
      · have hlt0 : (⟨0, st.hm⟩ : Fin st.m) < r := Fin.mk_lt_mk.mpr hpos
        linarith [st.hys hlt0]
    have hrect_le : u r.succ * (st.ys r - st.y0) ≤ M := st.stepRect_le_maxRectArea r
    by_cases hlt : r.1 < k.1
    · simp only [g, hlt, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left hy_le_h (sub_nonneg.mpr (hu_mono Fin.castSucc_lt_succ).le)
    · by_cases heq : r = k
      · simp only [g, heq, lt_irrefl, ↓reduceIte]
        rw [heq] at hy_le_h hrect_le
        have hsplit : (u k.succ - u k.castSucc) * (st.ys k - st.y0) =
            (c - u k.castSucc) * (st.ys k - st.y0) + (u k.succ - c) * (st.ys k - st.y0) := by
          ring
        rw [hsplit]
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left hy_le_h (sub_nonneg.mpr hk_le)
        · have hu_k : 0 < u k.succ := hu_pos k
          have h1 : (u k.succ - c) * (st.ys k - st.y0) =
              ((u k.succ - c) / u k.succ) * (u k.succ * (st.ys k - st.y0)) := by
            field_simp
          rw [h1]
          calc ((u k.succ - c) / u k.succ) * (u k.succ * (st.ys k - st.y0))
              ≤ ((u k.succ - c) / u k.succ) * M :=
                mul_le_mul_of_nonneg_left hrect_le (div_nonneg (sub_nonneg.mpr hk_lt.le) hu_k.le)
            _ = M * ((u k.succ - c) / u k.succ) := mul_comm _ _
            _ ≤ M * (Real.log (u k.succ) - Real.log c) :=
                mul_le_mul_of_nonneg_left (hlog_step hc_pos hk_lt.le) hM_pos.le
      · simp only [g, hlt, heq, ↓reduceIte]
        have hk_lt_r : k.1 < r.1 :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h' ↦ heq (Fin.ext h'.symm))
        have hu_cs_pos : 0 < u r.castSucc := by
          have hle : u k.succ ≤ u r.castSucc :=
            hu_mono.monotone (Fin.mk_le_mk.mpr hk_lt_r)
          exact lt_of_lt_of_le (hu_pos k) hle
        have hu_r : 0 < u r.succ := hu_pos r
        have h1 : (u r.succ - u r.castSucc) * (st.ys r - st.y0) =
            ((u r.succ - u r.castSucc) / u r.succ) * (u r.succ * (st.ys r - st.y0)) := by
          field_simp
        rw [h1]
        calc ((u r.succ - u r.castSucc) / u r.succ) * (u r.succ * (st.ys r - st.y0))
            ≤ ((u r.succ - u r.castSucc) / u r.succ) * M :=
              mul_le_mul_of_nonneg_left hrect_le
                (div_nonneg (sub_nonneg.mpr (hu_mono Fin.castSucc_lt_succ).le) hu_r.le)
          _ = M * ((u r.succ - u r.castSucc) / u r.succ) := mul_comm _ _
          _ ≤ M * (Real.log (u r.succ) - Real.log (u r.castSucc)) :=
              mul_le_mul_of_nonneg_left
                (hlog_step hu_cs_pos (hu_mono Fin.castSucc_lt_succ).le) hM_pos.le
  let Φ : Fin (st.m + 1) → ℝ := fun i ↦
    if i.1 ≤ k.1 then u i * h
    else M + M * (Real.log (u i) - Real.log c)
  have htel_step : ∀ r : Fin st.m, g r = Φ r.succ - Φ r.castSucc := by
    intro r
    by_cases hlt : r.1 < k.1
    · have h1 : r.succ.1 ≤ k.1 := hlt
      have h2 : r.castSucc.1 ≤ k.1 := le_of_lt hlt
      simp only [g, Φ, hlt, h1, h2, ↓reduceIte]
      ring
    · by_cases heq : r = k
      · have h1 : ¬(k.succ.1 ≤ k.1) := by simp
        have h2 : k.castSucc.1 ≤ k.1 := by simp
        have hch : c * h = M := div_mul_cancel₀ M hh_pos.ne'
        simp only [g, Φ, heq, lt_irrefl, h1, h2, ↓reduceIte]
        linarith
      · have hk_lt_r : k.1 < r.1 :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h' ↦ heq (Fin.ext h'.symm))
        have h1 : ¬(r.succ.1 ≤ k.1) := Nat.not_le.mpr (Nat.lt_trans hk_lt_r (Nat.lt_succ_self _))
        have h2 : ¬(r.castSucc.1 ≤ k.1) := Nat.not_le.mpr hk_lt_r
        simp only [g, Φ, hlt, heq, h1, h2, ↓reduceIte]
        ring
  have hsum : ∑ r : Fin st.m, g r = Φ (Fin.last st.m) - Φ 0 := by
    calc ∑ r : Fin st.m, g r = ∑ r : Fin st.m, (Φ r.succ - Φ r.castSucc) :=
          Finset.sum_congr rfl fun r _ ↦ htel_step r
      _ = Φ (Fin.last st.m) - Φ 0 := fin_sum_sub Φ
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hu0]
  have hΦlast : Φ (Fin.last st.m) = M * (1 + Real.log (h * w / M)) := by
    have hnot : ¬((Fin.last st.m).1 ≤ k.1) := Nat.not_le.mpr k.2
    simp only [Φ, hnot, ↓reduceIte, hu_last]
    have hdiv : Real.log w - Real.log c = Real.log (h * w / M) := by
      rw [← Real.log_div hw_pos.ne' hc_pos.ne']
      congr 1
      simp only [c]
      field_simp
    rw [hdiv]
    ring
  calc st.area ≤ ∑ r : Fin st.m, g r := Finset.sum_le_sum fun r _ ↦ hstep r
    _ = Φ (Fin.last st.m) - Φ 0 := hsum
    _ = M * (1 + Real.log (h * w / M)) := by rw [hΦ0, hΦlast, sub_zero]

/-- **Lemma 3.1 of Dumitrescu–Tóth (2015)** (``, `main.tex:358-363`), stated at
full staircase generality (for any `β ≥ 1`, so it applies both to `β`-tiles and to the main body
`t_i'` with parameter `β - 2 - 2α ≥ 1`): if `st.maxRectArea < st.area / β`, then
`st.area < (β / Real.exp (β - 1)) * st.height * st.width`. -/
theorem Staircase.area_lt_of_beta (st : Staircase) {β : ℝ} (hβ : 1 ≤ β)
    (hbeta : st.maxRectArea < st.area / β) :
    st.area < (β / Real.exp (β - 1)) * st.height * st.width := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hA_pos : 0 < st.area := st.area_pos
  have hM_pos : 0 < st.maxRectArea := st.maxRectArea_pos
  have hhw_pos : 0 < st.height * st.width := mul_pos st.height_pos st.width_pos
  set D := st.area / β
  have hD_pos : 0 < D := div_pos hA_pos hβ_pos
  have hD_le_hw : D ≤ st.height * st.width := by
    calc D = st.area / β := rfl
      _ ≤ st.area / 1 := div_le_div_of_nonneg_left hA_pos.le zero_lt_one hβ
      _ = st.area := div_one _
      _ ≤ st.height * st.width := st.area_le_height_mul_width
  have hM_lt_hw : st.maxRectArea < st.height * st.width := lt_of_lt_of_le hbeta hD_le_hw
  have hbound := st.area_le_maxRectArea_mul_one_add_log hM_lt_hw
  have hDM_gt_one : 1 < D / st.maxRectArea := (one_lt_div hM_pos).mpr hbeta
  have hlog_lt : Real.log (D / st.maxRectArea) < D / st.maxRectArea - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hD_pos hM_pos) (ne_of_gt hDM_gt_one)
  have hMlog_lt : st.maxRectArea * Real.log (D / st.maxRectArea) < D - st.maxRectArea := by
    have := mul_lt_mul_of_pos_left hlog_lt hM_pos
    have hsimp : st.maxRectArea * (D / st.maxRectArea - 1) = D - st.maxRectArea := by
      field_simp
    linarith
  have hlog_hwD_nonneg : 0 ≤ Real.log (st.height * st.width / D) :=
    Real.log_nonneg ((one_le_div hD_pos).mpr hD_le_hw)
  have hlog_split : Real.log (st.height * st.width / st.maxRectArea) =
      Real.log (st.height * st.width / D) + Real.log (D / st.maxRectArea) := by
    rw [← Real.log_mul (div_pos hhw_pos hD_pos).ne' (div_pos hD_pos hM_pos).ne']
    congr 1
    field_simp
  have hstrict : st.area < D * (1 + Real.log (st.height * st.width / D)) := by
    calc st.area ≤ st.maxRectArea * (1 + Real.log (st.height * st.width / st.maxRectArea)) := hbound
      _ = st.maxRectArea + st.maxRectArea * Real.log (st.height * st.width / D) +
            st.maxRectArea * Real.log (D / st.maxRectArea) := by rw [hlog_split]; ring
      _ < st.maxRectArea + st.maxRectArea * Real.log (st.height * st.width / D) +
            (D - st.maxRectArea) := by linarith
      _ = D + st.maxRectArea * Real.log (st.height * st.width / D) := by ring
      _ ≤ D + D * Real.log (st.height * st.width / D) := by
            linarith [mul_le_mul_of_nonneg_right hbeta.le hlog_hwD_nonneg]
      _ = D * (1 + Real.log (st.height * st.width / D)) := by ring
  have hβ_lt : β < 1 + Real.log (β * st.height * st.width / st.area) := by
    have hD_eq : st.height * st.width / D = β * st.height * st.width / st.area := by
      simp only [D]
      field_simp
    have hA_eq : D * β = st.area := div_mul_cancel₀ st.area hβ_pos.ne'
    have h1 : D * β < D * (1 + Real.log (β * st.height * st.width / st.area)) := by
      rw [hA_eq, ← hD_eq]
      exact hstrict
    exact lt_of_mul_lt_mul_left h1 hD_pos.le
  have hexp_lt : Real.exp (β - 1) < β * st.height * st.width / st.area := by
    have hnum_pos : 0 < β * st.height * st.width :=
      mul_pos (mul_pos hβ_pos st.height_pos) st.width_pos
    calc Real.exp (β - 1) < Real.exp (Real.log (β * st.height * st.width / st.area)) :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = β * st.height * st.width / st.area := Real.exp_log (div_pos hnum_pos hA_pos)
  have hexp_pos : 0 < Real.exp (β - 1) := Real.exp_pos _
  have hmul : st.area * Real.exp (β - 1) < β * st.height * st.width := by
    rw [mul_comm]
    exact (lt_div_iff₀ hA_pos).mp hexp_lt
  calc st.area = (st.area * Real.exp (β - 1)) / Real.exp (β - 1) := by field_simp
    _ < (β * st.height * st.width) / Real.exp (β - 1) :=
        div_lt_div_of_pos_right hmul hexp_pos
    _ = (β / Real.exp (β - 1)) * st.height * st.width := by ring

end

end Papers.arxiv_2102_05747
