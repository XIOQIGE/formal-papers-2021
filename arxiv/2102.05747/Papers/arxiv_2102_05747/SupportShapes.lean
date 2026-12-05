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

public import Papers.arxiv_2102_05747.TilePacking

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tips, Main Bodies, Support Parallelograms, Bounding Hexagon, and Lemmas 3.2–3.3

This module formalizes the geometric support structures of Section 3 of `arXiv:2102.05747`
(`main.tex:323-490`):

- Right tip, upper tip, and main body `t_i'` of every `β`-tile (`β ≥ 3 + 2α`, `α > 0`).
- Support parallelograms `A_i` and `B_i` (`0 < λ < α`) and their exact 2D Lebesgue areas.
- **Lemma 3.2** (`lemma_lb1`, ``, `main.tex:375-378`):
  `area(t_i) ≤ (β / (2 λ exp(β - 3 - 2α))) * (area(A_i) + area(B_i))` (in fact strictly `<`).
- The bounding hexagon `H(α, λ)` (`main.tex:442-454`) and its exact 2D Lebesgue area.
- The directed intersection graph `G` on the `A_i`-parallelograms and its level-1 nodes.
- **Lemma 3.3** (`lemma_lb2`, ``, `main.tex:437-440`):
  the total area of all level-1 `A_i`-parallelograms is at most
  `(2 (1 + α)^2 + λ (2 + α)) / (2 (1 + α)^2)`.

## Main definitions

- `Staircase.rightTipArea`, `Staircase.upperTipArea`, `Staircase.rightTipIdx`,
  `Staircase.upperTipIdx`, `Staircase.mainBody`.
- `parallelogramA`, `parallelogramB`, `boundingHexagon`.
- `tileParallelogramA`, `tileParallelogramB`, `betaTiles`, `paraAParent`, `levelOneBetaTiles`.
-/

namespace Papers.arxiv_2102_05747

open MeasureTheory Set

public section

/-! ### Tips and Main Body of a `β`-Staircase -/

/-- Area of the portion of `st` to the right of the vertical line `x = st.xs r`. -/
def Staircase.rightTipArea (st : Staircase) (r : Fin st.m) : ℝ :=
  ∑ s : Fin st.m, if r.1 ≤ s.1 then (st.xs s.succ - st.xs s.castSucc) * (st.ys s - st.y0) else 0

/-- Formula for `Staircase.rightTipArea`. -/
theorem Staircase.rightTipArea_eq (st : Staircase) (r : Fin st.m) :
    st.rightTipArea r =
      ∑ s : Fin st.m,
        if r.1 ≤ s.1 then (st.xs s.succ - st.xs s.castSucc) * (st.ys s - st.y0) else 0 := by rfl

/-- Area of the portion of `st` above the horizontal line `y = st.ys s`. -/
def Staircase.upperTipArea (st : Staircase) (s : Fin st.m) : ℝ :=
  ∑ r : Fin st.m, if r.1 < s.1 then (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.ys s) else 0

/-- Formula for `Staircase.upperTipArea`. -/
theorem Staircase.upperTipArea_eq (st : Staircase) (s : Fin st.m) :
    st.upperTipArea s =
      ∑ r : Fin st.m,
        if r.1 < s.1 then (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.ys s) else 0 := by rfl

private theorem fin_sum_ite_mul_const {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (f : Fin m → ℝ) (c : ℝ) :
    (∑ i : Fin m, if P i then f i * c else 0) = (∑ i : Fin m, if P i then f i else 0) * c := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring

private theorem fin_sum_sub_prefix {m : ℕ} (f : Fin (m + 1) → ℝ) (k : ℕ) (hk : k ≤ m) :
    (∑ r : Fin m, if r.1 < k then f r.succ - f r.castSucc else 0) =
      f ⟨k, Nat.lt_succ_of_le hk⟩ - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hsplit : (∑ r : Fin m, if r.1 < k + 1 then f r.succ - f r.castSucc else 0) =
        (∑ r : Fin m, if r.1 < k then f r.succ - f r.castSucc else 0) +
          (f ⟨k + 1, Nat.lt_succ_of_le hk⟩ - f ⟨k, Nat.lt_succ_of_le hk'⟩) := by
      have hterm : ∀ r : Fin m,
          (if r.1 < k + 1 then f r.succ - f r.castSucc else 0) =
          (if r.1 < k then f r.succ - f r.castSucc else 0) +
          (if r = ⟨k, hk⟩ then f r.succ - f r.castSucc else 0) := fun r ↦ by
        by_cases h1 : r.1 < k
        · have h2 : r.1 < k + 1 := Nat.lt_succ_of_lt h1
          have h3 : r ≠ ⟨k, hk⟩ := fun heq ↦ by
            have := congrArg Fin.val heq; dsimp at this; omega
          simp [h1, h2, h3]
        · by_cases h2 : r = ⟨k, hk⟩
          · subst h2
            simp
          · have h3 : ¬(r.1 < k + 1) := by
              intro hlt
              apply h2
              apply Fin.ext
              dsimp
              omega
            simp [h1, h2, h3]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    rw [hsplit, ih hk']
    ring

private theorem fin_sum_sub_suffix {m : ℕ} (f : Fin (m + 1) → ℝ) (k : ℕ) (hk : k ≤ m) :
    (∑ r : Fin m, if k ≤ r.1 then f r.succ - f r.castSucc else 0) =
      f (Fin.last m) - f ⟨k, Nat.lt_succ_of_le hk⟩ := by
  have hall : (∑ r : Fin m, (f r.succ - f r.castSucc)) = f (Fin.last m) - f 0 := by
    have h := fin_sum_sub_prefix f m le_rfl
    have heq : (∑ r : Fin m, if r.1 < m then f r.succ - f r.castSucc else 0) =
        ∑ r : Fin m, (f r.succ - f r.castSucc) :=
      Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
    rw [heq] at h
    simpa [Fin.last] using h
  have hpart : (∑ r : Fin m, (f r.succ - f r.castSucc)) =
      (∑ r : Fin m, if r.1 < k then f r.succ - f r.castSucc else 0) +
      (∑ r : Fin m, if k ≤ r.1 then f r.succ - f r.castSucc else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hlt : r.1 < k
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, le_of_not_gt hlt]
  rw [hall, fin_sum_sub_prefix f k hk] at hpart
  linarith

/-- Any staircase with `maxRectArea < area / β` for `1 < β` has at least `2` steps. -/
theorem Staircase.two_le_m_of_beta (st : Staircase) {β : ℝ} (hβ : 1 < β)
    (hb : st.maxRectArea < st.area / β) : 2 ≤ st.m := by
  by_contra h
  have hm1 : st.m = 1 := by have := st.hm; omega
  have harea : st.area = (st.xs (⟨0, st.hm⟩ : Fin st.m).succ - st.x0) *
      (st.ys ⟨0, st.hm⟩ - st.y0) := by
    rw [st.area_eq]
    have huniv : (Finset.univ : Finset (Fin st.m)) = {⟨0, st.hm⟩} := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext
      have := r.2
      omega
    rw [huniv, Finset.sum_singleton]
    have h0 : (⟨0, st.hm⟩ : Fin st.m).castSucc = 0 := Fin.ext rfl
    rw [h0, st.hx0]
  have hle : st.area ≤ st.maxRectArea := harea ▸ st.stepRect_le_maxRectArea ⟨0, st.hm⟩
  have hlt : st.area / β < st.area := div_lt_self st.area_pos hβ
  linarith

/-- The area to the right of `xs 1` exceeds `(1 - 1 / β) * area`. -/
private theorem Staircase.rightTipArea_one_gt (st : Staircase) {β : ℝ} (hβ : 1 < β)
    (hb : st.maxRectArea < st.area / β) :
    st.area - st.area / β < st.rightTipArea ⟨1, st.two_le_m_of_beta hβ hb⟩ := by
  have hm2 := st.two_le_m_of_beta hβ hb
  have hpart : st.area =
      (st.xs (⟨0, st.hm⟩ : Fin st.m).succ - st.x0) * (st.ys ⟨0, st.hm⟩ - st.y0) +
      st.rightTipArea ⟨1, hm2⟩ := by
    rw [st.area_eq, Staircase.rightTipArea]
    have hsplit : ∀ s : Fin st.m,
        (st.xs s.succ - st.xs s.castSucc) * (st.ys s - st.y0) =
        (if s = ⟨0, st.hm⟩ then (st.xs s.succ - st.xs s.castSucc) * (st.ys s - st.y0) else 0) +
        (if 1 ≤ s.1 then (st.xs s.succ - st.xs s.castSucc) * (st.ys s - st.y0) else 0) := fun s ↦ by
      rcases Nat.eq_zero_or_pos s.1 with h0 | hpos
      · have hs : s = ⟨0, st.hm⟩ := Fin.ext h0
        simp [hs]
      · have hne : s ≠ ⟨0, st.hm⟩ := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp at this; omega
        have h1 : 1 ≤ s.1 := hpos
        simp [hne, h1]
    rw [Finset.sum_congr rfl fun s _ ↦ hsplit s, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have h0 : (⟨0, st.hm⟩ : Fin st.m).castSucc = 0 := Fin.ext rfl
    rw [h0, st.hx0]
  have h0_le : (st.xs (⟨0, st.hm⟩ : Fin st.m).succ - st.x0) * (st.ys ⟨0, st.hm⟩ - st.y0) ≤
      st.maxRectArea := st.stepRect_le_maxRectArea ⟨0, st.hm⟩
  linarith

/-- The area above `ys (m - 1)` exceeds `(1 - 1 / β) * area`. -/
private theorem Staircase.upperTipArea_last_gt (st : Staircase) {β : ℝ}
    (hb : st.maxRectArea < st.area / β) :
    st.area - st.area / β < st.upperTipArea ⟨st.m - 1, Nat.sub_lt st.hm zero_lt_one⟩ := by
  have hm_pos := st.hm
  set sLast : Fin st.m := ⟨st.m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
  have hpart : st.area =
      st.upperTipArea sLast + (st.xs sLast.succ - st.x0) * (st.ys sLast - st.y0) := by
    rw [st.area_eq, Staircase.upperTipArea]
    have htel : (st.xs sLast.succ - st.x0) * (st.ys sLast - st.y0) =
        ∑ r : Fin st.m, (st.xs r.succ - st.xs r.castSucc) * (st.ys sLast - st.y0) := by
      rw [← Finset.sum_mul]
      have hsum : ∑ r : Fin st.m, (st.xs r.succ - st.xs r.castSucc) = st.xs sLast.succ - st.x0 := by
        have h := fin_sum_sub_prefix st.xs st.m le_rfl
        have heq : (∑ r : Fin st.m, if r.1 < st.m then st.xs r.succ - st.xs r.castSucc else 0) =
            ∑ r : Fin st.m, (st.xs r.succ - st.xs r.castSucc) :=
          Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
        rw [heq, st.hx0] at h
        have hsucc : sLast.succ = ⟨st.m, Nat.lt_succ_self _⟩ := Fin.ext (by
          change st.m - 1 + 1 = st.m; omega)
        rwa [hsucc]
      rw [hsum]
    rw [htel, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hlt : r.1 < sLast.1
    · simp only [hlt, ↓reduceIte]
      ring
    · have heq : r = sLast := Fin.ext (by
        have := r.2
        change r.1 = st.m - 1
        dsimp [sLast] at hlt
        omega)
      simp [heq]
  have hlast_le := st.stepRect_le_maxRectArea sLast
  linarith

/-- The right-tip cut index `r* ∈ {1, ..., m - 1}`: the largest concave corner whose right tip has
area at least `(α / β) * area` (`main.tex:328-331`). -/
noncomputable def Staircase.rightTipIdx (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β) : Fin st.m := by
  classical
  have hβ1 : 1 < β := by linarith
  have hm2 := st.two_le_m_of_beta hβ1 hb
  have hne : (Finset.univ.filter fun r : Fin st.m ↦
      1 ≤ r.1 ∧ (α / β) * st.area ≤ st.rightTipArea r).Nonempty := by
    refine ⟨⟨1, hm2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩
    have hgt := st.rightTipArea_one_gt hβ1 hb
    have hβ_pos : 0 < β := by linarith
    have hfrac : (α / β) * st.area ≤ st.area - st.area / β := by
      have h1 : α + 1 ≤ β := by linarith
      have h2 : (α + 1) / β ≤ 1 := (div_le_one hβ_pos).mpr h1
      have h3 : ((α + 1) / β) * st.area ≤ 1 * st.area :=
        mul_le_mul_of_nonneg_right h2 st.area_pos.le
      have h4 : ((α + 1) / β) * st.area = (α / β) * st.area + st.area / β := by ring
      linarith
    exact le_trans hfrac hgt.le
  exact (Finset.univ.filter fun r : Fin st.m ↦
    1 ≤ r.1 ∧ (α / β) * st.area ≤ st.rightTipArea r).max' hne

/-- The upper-tip cut index `s* ∈ {1, ..., m - 1}`: the smallest concave corner whose upper tip
has area at least `(α / β) * area` (`main.tex:331-334`). -/
noncomputable def Staircase.upperTipIdx (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β) : Fin st.m := by
  classical
  have hβ1 : 1 < β := by linarith
  have hm2 := st.two_le_m_of_beta hβ1 hb
  have hne : (Finset.univ.filter fun s : Fin st.m ↦
      1 ≤ s.1 ∧ (α / β) * st.area ≤ st.upperTipArea s).Nonempty := by
    refine ⟨⟨st.m - 1, Nat.sub_lt st.hm zero_lt_one⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩⟩
    have hgt := st.upperTipArea_last_gt hb
    have hβ_pos : 0 < β := by linarith
    have hfrac : (α / β) * st.area ≤ st.area - st.area / β := by
      have h1 : α + 1 ≤ β := by linarith
      have h2 : (α + 1) / β ≤ 1 := (div_le_one hβ_pos).mpr h1
      have h3 : ((α + 1) / β) * st.area ≤ 1 * st.area :=
        mul_le_mul_of_nonneg_right h2 st.area_pos.le
      have h4 : ((α + 1) / β) * st.area = (α / β) * st.area + st.area / β := by ring
      linarith
    exact le_trans hfrac hgt.le
  exact (Finset.univ.filter fun s : Fin st.m ↦
    1 ≤ s.1 ∧ (α / β) * st.area ≤ st.upperTipArea s).min' hne

/-- Specification of `rightTipIdx`: `1 ≤ r*.1` and
`(α / β) * area ≤ rightTipArea r* < ((1 + α) / β) * area`. -/
theorem Staircase.rightTipIdx_spec (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β) :
    let r := st.rightTipIdx hα hβ hb
    1 ≤ r.1 ∧ (α / β) * st.area ≤ st.rightTipArea r ∧
      st.rightTipArea r < ((1 + α) / β) * st.area := by
  classical
  set r := st.rightTipIdx hα hβ hb
  have hmem : r ∈ Finset.univ.filter (fun s : Fin st.m ↦
      1 ≤ s.1 ∧ (α / β) * st.area ≤ st.rightTipArea s) := by
    unfold r Staircase.rightTipIdx
    exact Finset.max'_mem _ _
  have h1 : 1 ≤ r.1 := (Finset.mem_filter.mp hmem).2.1
  have hlow : (α / β) * st.area ≤ st.rightTipArea r := (Finset.mem_filter.mp hmem).2.2
  have hβ_pos : 0 < β := by linarith
  refine ⟨h1, hlow, ?_⟩
  by_cases hlast : r.1 + 1 < st.m
  · let rNext : Fin st.m := ⟨r.1 + 1, hlast⟩
    have hrNext_lt : st.rightTipArea rNext < (α / β) * st.area := by
      by_contra hge
      push Not at hge
      have hmemNext : rNext ∈ Finset.univ.filter (fun s : Fin st.m ↦
          1 ≤ s.1 ∧ (α / β) * st.area ≤ st.rightTipArea s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [rNext]; omega, hge⟩
      have hle : rNext ≤ r := Finset.le_max' _ rNext hmemNext
      have : r.1 + 1 ≤ r.1 := hle
      omega
    have hdiff : st.rightTipArea r - st.rightTipArea rNext =
        (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.y0) := by
      unfold Staircase.rightTipArea
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ s : Fin st.m,
          (if r.1 ≤ s.1 then (st.xs s.succ - st.xs s.castSucc) * (st.ys s - st.y0) else 0) -
          (if rNext.1 ≤ s.1 then (st.xs s.succ - st.xs s.castSucc) * (st.ys s - st.y0) else 0) =
          if s = r then (st.xs s.succ - st.xs s.castSucc) * (st.ys s - st.y0) else 0 := fun s ↦ by
        by_cases hsr : s = r
        · subst hsr
          have hnot : ¬(rNext.1 ≤ r.1) := by dsimp [rNext]; omega
          simp [hnot]
        · by_cases hle : r.1 ≤ s.1
          · have hle2 : rNext.1 ≤ s.1 := by
              have hne : s.1 ≠ r.1 := fun heq ↦ hsr (Fin.ext heq)
              dsimp [rNext]; omega
            simp [hsr, hle, hle2]
          · have hnot2 : ¬(rNext.1 ≤ s.1) := by dsimp [rNext]; omega
            simp [hsr, hle, hnot2]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    have hstep_le : (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.y0) ≤ st.maxRectArea := by
      have hx0_le : st.x0 ≤ st.xs r.castSucc := by
        rw [← st.hx0]; exact st.hxs.monotone (Fin.zero_le _)
      calc (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.y0)
          ≤ (st.xs r.succ - st.x0) * (st.ys r - st.y0) :=
            mul_le_mul_of_nonneg_right (by linarith) (st.step_height_pos r).le
        _ ≤ st.maxRectArea := st.stepRect_le_maxRectArea r
    have hsum : st.area / β + (α / β) * st.area = ((1 + α) / β) * st.area := by ring
    linarith
  · -- `r` is the last step `m - 1`: `rightTipArea r` is a single strip ≤ `maxRectArea < area / β`.
    have hlast_eq : ∀ s : Fin st.m, r.1 ≤ s.1 ↔ s = r := fun s ↦ by
      have := s.2
      constructor
      · intro hle; exact Fin.ext (by omega)
      · rintro rfl; exact le_rfl
    have hsingle : st.rightTipArea r = (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.y0) := by
      unfold Staircase.rightTipArea
      simp_rw [hlast_eq, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    have hx0_le : st.x0 ≤ st.xs r.castSucc := by
      rw [← st.hx0]; exact st.hxs.monotone (Fin.zero_le _)
    have hstep_le : st.rightTipArea r ≤ st.maxRectArea := by
      rw [hsingle]
      calc (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.y0)
          ≤ (st.xs r.succ - st.x0) * (st.ys r - st.y0) :=
            mul_le_mul_of_nonneg_right (by linarith) (st.step_height_pos r).le
        _ ≤ st.maxRectArea := st.stepRect_le_maxRectArea r
    have hpos : 0 < (α / β) * st.area := mul_pos (div_pos hα hβ_pos) st.area_pos
    have hsum : st.area / β + (α / β) * st.area = ((1 + α) / β) * st.area := by ring
    linarith

/-- Specification of `upperTipIdx`: `1 ≤ s*.1` and
`(α / β) * area ≤ upperTipArea s* < ((1 + α) / β) * area`. -/
theorem Staircase.upperTipIdx_spec (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β) :
    let s := st.upperTipIdx hα hβ hb
    1 ≤ s.1 ∧ (α / β) * st.area ≤ st.upperTipArea s ∧
      st.upperTipArea s < ((1 + α) / β) * st.area := by
  classical
  set s := st.upperTipIdx hα hβ hb
  have hmem : s ∈ Finset.univ.filter (fun t : Fin st.m ↦
      1 ≤ t.1 ∧ (α / β) * st.area ≤ st.upperTipArea t) := by
    unfold s Staircase.upperTipIdx
    exact Finset.min'_mem _ _
  have h1 : 1 ≤ s.1 := (Finset.mem_filter.mp hmem).2.1
  have hlow : (α / β) * st.area ≤ st.upperTipArea s := (Finset.mem_filter.mp hmem).2.2
  have hβ_pos : 0 < β := by linarith
  refine ⟨h1, hlow, ?_⟩
  let sPrev : Fin st.m := ⟨s.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.2⟩
  have hsPrev_succ : sPrev.succ = s.castSucc := Fin.ext (by
    change s.1 - 1 + 1 = s.1; exact Nat.sub_add_cancel h1)
  have hdiff : st.upperTipArea s - st.upperTipArea sPrev =
      (st.xs sPrev.succ - st.x0) * (st.ys sPrev - st.ys s) := by
    unfold Staircase.upperTipArea
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ r : Fin st.m,
        (if r.1 < s.1 then (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.ys s) else 0) -
        (if r.1 < sPrev.1 then (st.xs r.succ - st.xs r.castSucc) * (st.ys r - st.ys sPrev) else 0) =
        if r.1 < s.1 then (st.xs r.succ - st.xs r.castSucc) * (st.ys sPrev - st.ys s) else 0 := by
      intro r
      by_cases hlt1 : r.1 < sPrev.1
      · have hlt2 : r.1 < s.1 := Nat.lt_of_lt_of_le hlt1 (Nat.sub_le _ _)
        simp only [hlt1, hlt2, ↓reduceIte]; ring
      · by_cases hlt2 : r.1 < s.1
        · have heq : r = sPrev := Fin.ext (by
            change r.1 = s.1 - 1; dsimp [sPrev] at hlt1; omega)
          simp [heq, sPrev, show s.1 - 1 < s.1 by omega]
        · simp [hlt1, hlt2]
    simp_rw [hterm]
    rw [fin_sum_ite_mul_const (fun r : Fin st.m ↦ r.1 < s.1), fin_sum_sub_prefix st.xs s.1 s.2.le,
      st.hx0]
    have hxs_eq : st.xs ⟨s.1, Nat.lt_succ_of_le s.2.le⟩ = st.xs sPrev.succ := by
      congr 1; exact hsPrev_succ.symm
    rw [hxs_eq]
  have hstep_lt : (st.xs sPrev.succ - st.x0) * (st.ys sPrev - st.ys s) ≤ st.maxRectArea := by
    have hxpos : 0 ≤ st.xs sPrev.succ - st.x0 := by
      rw [← st.hx0]; exact sub_nonneg.mpr (st.hxs.monotone (Fin.zero_le _))
    calc (st.xs sPrev.succ - st.x0) * (st.ys sPrev - st.ys s)
        ≤ (st.xs sPrev.succ - st.x0) * (st.ys sPrev - st.y0) :=
          mul_le_mul_of_nonneg_left (by linarith [st.hy0 s]) hxpos
      _ ≤ st.maxRectArea := st.stepRect_le_maxRectArea sPrev
  by_cases hs1 : s.1 = 1
  · have hzero : st.upperTipArea sPrev = 0 := by
      unfold Staircase.upperTipArea
      have hsPrev0 : sPrev.1 = 0 := by dsimp [sPrev]; omega
      simp [hsPrev0]
    have hpos : 0 < (α / β) * st.area := mul_pos (div_pos hα hβ_pos) st.area_pos
    have hsum : st.area / β + (α / β) * st.area = ((1 + α) / β) * st.area := by ring
    linarith
  · have hsPrev_ge1 : 1 ≤ sPrev.1 := by dsimp [sPrev]; omega
    have hsPrev_lt : st.upperTipArea sPrev < (α / β) * st.area := by
      by_contra hge
      push Not at hge
      have hmemPrev : sPrev ∈ Finset.univ.filter (fun t : Fin st.m ↦
          1 ≤ t.1 ∧ (α / β) * st.area ≤ st.upperTipArea t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsPrev_ge1, hge⟩
      have hle : s ≤ sPrev := Finset.min'_le _ sPrev hmemPrev
      have : s.1 ≤ s.1 - 1 := hle
      omega
    have hsum : st.area / β + (α / β) * st.area = ((1 + α) / β) * st.area := by ring
    linarith

/-- Maximality of `rightTipIdx`. -/
theorem Staircase.le_rightTipIdx_of_le (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β)
    {r : Fin st.m} (hr1 : 1 ≤ r.1) (hrA : (α / β) * st.area ≤ st.rightTipArea r) :
    r ≤ st.rightTipIdx hα hβ hb := by
  classical
  exact Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1, hrA⟩)

/-- Minimality of `upperTipIdx`. -/
theorem Staircase.upperTipIdx_le_of_le (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β)
    {s : Fin st.m} (hs1 : 1 ≤ s.1) (hsA : (α / β) * st.area ≤ st.upperTipArea s) :
    st.upperTipIdx hα hβ hb ≤ s := by
  classical
  exact Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, hsA⟩)

/-- The upper tip and right tip of a `β`-staircase (`β ≥ 3 + 2α`) are strictly separated:
`upperTipIdx < rightTipIdx` (`main.tex:391-394`). -/
theorem Staircase.upperTipIdx_lt_rightTipIdx (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β) :
    (st.upperTipIdx hα hβ hb).1 < (st.rightTipIdx hα hβ hb).1 := by
  set r := st.rightTipIdx hα hβ hb
  set s := st.upperTipIdx hα hβ hb
  have hr_spec := st.rightTipIdx_spec hα hβ hb
  have hs_spec := st.upperTipIdx_spec hα hβ hb
  by_contra h
  push Not at h
  -- When `r.1 ≤ s.1`, the staircase lies in right tip, upper tip, and `[x0, xs r] × [y0, ys s]`.
  have hcov : st.area ≤ st.rightTipArea r + st.upperTipArea s +
      (st.xs r.castSucc - st.x0) * (st.ys s - st.y0) := by
    rw [st.area_eq, Staircase.rightTipArea, Staircase.upperTipArea]
    have hbox : (st.xs r.castSucc - st.x0) * (st.ys s - st.y0) =
        ∑ i : Fin st.m, if i.1 < r.1 then
          (st.xs i.succ - st.xs i.castSucc) * (st.ys s - st.y0) else 0 := by
      rw [fin_sum_ite_mul_const (fun i : Fin st.m ↦ i.1 < r.1), fin_sum_sub_prefix st.xs r.1 r.2.le,
        st.hx0]
      rfl
    rw [hbox, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hlt : i.1 < r.1
    · have hnot : ¬(r.1 ≤ i.1) := not_le.mpr hlt
      have hlts : i.1 < s.1 := lt_of_lt_of_le hlt h
      simp only [hnot, hlt, hlts, ↓reduceIte]
      linarith
    · have hge : r.1 ≤ i.1 := le_of_not_gt hlt
      simp only [hge, hlt, ↓reduceIte]
      have hnonneg : 0 ≤ if i.1 < s.1 then
          (st.xs i.succ - st.xs i.castSucc) * (st.ys i - st.ys s) else 0 := by
        split_ifs with his
        · exact mul_nonneg (st.step_width_pos i).le
            (sub_nonneg.mpr (st.hys (Fin.mk_lt_mk.mpr his)).le)
        · exact le_rfl
      linarith
  let rPrev : Fin st.m := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
  have hrPrev_succ : rPrev.succ = r.castSucc := Fin.ext (by
    change r.1 - 1 + 1 = r.1; exact Nat.sub_add_cancel hr_spec.1)
  have hys_le : st.ys s ≤ st.ys rPrev := by
    have hlt : rPrev < s := Fin.mk_lt_mk.mpr (by
      change r.1 - 1 < s.1; have := hr_spec.1; omega)
    exact (st.hys hlt).le
  have hbox_le : (st.xs r.castSucc - st.x0) * (st.ys s - st.y0) ≤ st.maxRectArea := by
    have hx_nn : 0 ≤ st.xs r.castSucc - st.x0 := by
      rw [← st.hx0]; exact sub_nonneg.mpr (st.hxs.monotone (Fin.zero_le _))
    rw [← hrPrev_succ] at hx_nn ⊢
    calc (st.xs rPrev.succ - st.x0) * (st.ys s - st.y0)
        ≤ (st.xs rPrev.succ - st.x0) * (st.ys rPrev - st.y0) :=
          mul_le_mul_of_nonneg_left (by linarith) hx_nn
      _ ≤ st.maxRectArea := st.stepRect_le_maxRectArea rPrev
  have hβ_pos : 0 < β := by linarith
  have hsum_frac : ((1 + α) / β) * st.area + ((1 + α) / β) * st.area + st.area / β =
      ((3 + 2 * α) / β) * st.area := by ring
  have hle_one : ((3 + 2 * α) / β) * st.area ≤ st.area := by
    have hdiv : (3 + 2 * α) / β ≤ 1 := (div_le_one hβ_pos).mpr hβ
    simpa using mul_le_mul_of_nonneg_right hdiv st.area_pos.le
  linarith [hr_spec.2.2, hs_spec.2.2]

/-- The main body `t_i'` obtained by removing the right tip (`x ≥ xs r*`) and upper tip
(`y ≥ ys s*`) from a `β`-staircase (`main.tex:335-339`). -/
noncomputable def Staircase.mainBody (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β) : Staircase :=
  let r := st.rightTipIdx hα hβ hb
  let s := st.upperTipIdx hα hβ hb
  have hsr : s.1 < r.1 := st.upperTipIdx_lt_rightTipIdx hα hβ hb
  { x0 := st.x0
    y0 := st.y0
    m := r.1 - s.1
    hm := Nat.sub_pos_of_lt hsr
    xs := fun i ↦ if i.1 = 0 then st.x0
      else st.xs ⟨s.1 + i.1, by have := i.2; have := r.2; omega⟩
    ys := fun j ↦ st.ys ⟨s.1 + j.1, by have := j.2; have := r.2; omega⟩
    hx0 := by simp
    hxs := fun i j hij ↦ by
      have hij' : i.1 < j.1 := hij
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have hjpos : 0 < j.1 := by omega
        have hjne : j.1 ≠ 0 := hjpos.ne'
        simp only [hi0, ↓reduceIte, hjne, ← st.hx0]
        exact st.hxs (Fin.mk_lt_mk.mpr (show 0 < s.1 + j.1 by omega))
      · have hine : i.1 ≠ 0 := hipos.ne'
        have hjne : j.1 ≠ 0 := (lt_trans hipos hij').ne'
        simp only [hine, hjne, ↓reduceIte]
        exact st.hxs (Fin.mk_lt_mk.mpr (by omega))
    hys := fun i j hij ↦ st.hys (Fin.mk_lt_mk.mpr (by omega))
    hy0 := fun j ↦ st.hy0 _ }

/-- Width `|a_i'|` of the main body `t_i'`. -/
theorem Staircase.mainBody_width (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β) :
    (st.mainBody hα hβ hb).width =
      st.xs (st.rightTipIdx hα hβ hb).castSucc - st.x0 := by
  rw [Staircase.width_eq]
  unfold Staircase.mainBody
  have hsr := st.upperTipIdx_lt_rightTipIdx hα hβ hb
  have hne : (st.rightTipIdx hα hβ hb).1 - (st.upperTipIdx hα hβ hb).1 ≠ 0 := by omega
  simp only [Fin.val_last, hne, ↓reduceIte]
  congr 2
  apply Fin.ext
  change (st.upperTipIdx hα hβ hb).1 +
    ((st.rightTipIdx hα hβ hb).1 - (st.upperTipIdx hα hβ hb).1) = (st.rightTipIdx hα hβ hb).1
  omega

/-- Height `|b_i'|` of the main body `t_i'`. -/
theorem Staircase.mainBody_height (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β) :
    (st.mainBody hα hβ hb).height =
      st.ys (st.upperTipIdx hα hβ hb) - st.y0 := by
  rw [Staircase.height_eq]
  unfold Staircase.mainBody
  simp

/-- Exact area identity: `area(t_i') = area(t_i) - area(right tip) - area(upper tip)`. -/
theorem Staircase.mainBody_area (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β) :
    (st.mainBody hα hβ hb).area =
      st.area - st.rightTipArea (st.rightTipIdx hα hβ hb) -
        st.upperTipArea (st.upperTipIdx hα hβ hb) := by
  set r := st.rightTipIdx hα hβ hb
  set s := st.upperTipIdx hα hβ hb
  have hsr : s.1 < r.1 := st.upperTipIdx_lt_rightTipIdx hα hβ hb
  have hpart : st.area - st.rightTipArea r - st.upperTipArea s =
      (st.xs s.castSucc - st.x0) * (st.ys s - st.y0) +
      ∑ i : Fin st.m, if s.1 ≤ i.1 ∧ i.1 < r.1 then
        (st.xs i.succ - st.xs i.castSucc) * (st.ys i - st.y0) else 0 := by
    have hbox : (st.xs s.castSucc - st.x0) * (st.ys s - st.y0) =
        ∑ i : Fin st.m, if i.1 < s.1 then
          (st.xs i.succ - st.xs i.castSucc) * (st.ys s - st.y0) else 0 := by
      rw [fin_sum_ite_mul_const (fun i : Fin st.m ↦ i.1 < s.1), fin_sum_sub_prefix st.xs s.1 s.2.le,
        st.hx0]
      rfl
    have hsum : st.area = st.rightTipArea r + st.upperTipArea s +
        (st.xs s.castSucc - st.x0) * (st.ys s - st.y0) +
        ∑ i : Fin st.m, if s.1 ≤ i.1 ∧ i.1 < r.1 then
          (st.xs i.succ - st.xs i.castSucc) * (st.ys i - st.y0) else 0 := by
      rw [st.area_eq, Staircase.rightTipArea, Staircase.upperTipArea, hbox,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : i.1 < s.1
      · have hnotr : ¬(r.1 ≤ i.1) := by omega
        have hnots : ¬(s.1 ≤ i.1 ∧ i.1 < r.1) := by omega
        simp only [hnotr, h1, hnots, ↓reduceIte]; ring
      · by_cases h2 : i.1 < r.1
        · have hnotr : ¬(r.1 ≤ i.1) := by omega
          have hs_le : s.1 ≤ i.1 := by omega
          simp only [hnotr, h1, hs_le, h2, and_self, ↓reduceIte]; ring
        · have hr_le : r.1 ≤ i.1 := by omega
          have hnots : ¬(s.1 ≤ i.1 ∧ i.1 < r.1) := by omega
          simp only [hr_le, h1, hnots, ↓reduceIte]; ring
    linarith
  rw [hpart, Staircase.area_eq]
  -- Rewrite the `Fin (r.1 - s.1)` sum by splitting off `j = 0`.
  set mb := st.mainBody hα hβ hb
  have hmb_m : mb.m = r.1 - s.1 := rfl
  let f : Fin (r.1 - s.1) → ℝ := fun j ↦
    (st.xs ⟨s.1 + j.1 + 1, by have := j.2; have := r.2; omega⟩ -
      st.xs ⟨s.1 + j.1, by have := j.2; have := r.2; omega⟩) *
      (st.ys ⟨s.1 + j.1, by have := j.2; have := r.2; omega⟩ - st.y0)
  have hsum_mb : (∑ j : Fin mb.m, (mb.xs j.succ - mb.xs j.castSucc) * (mb.ys j - mb.y0)) =
      (st.xs s.castSucc - st.x0) * (st.ys s - st.y0) + ∑ j : Fin (r.1 - s.1), f j := by
    have hterm : ∀ j : Fin (r.1 - s.1),
        (mb.xs j.succ - mb.xs j.castSucc) * (mb.ys j - mb.y0) =
        (if j.1 = 0 then (st.xs s.castSucc - st.x0) * (st.ys s - st.y0) else 0) + f j := fun j ↦ by
      have hxs_succ : mb.xs j.succ =
          st.xs ⟨s.1 + j.1 + 1, by have := j.2; have := r.2; omega⟩ := by
        change (if j.1 + 1 = 0 then st.x0 else st.xs ⟨s.1 + (j.1 + 1), _⟩) = _
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rfl
      have hys_j : mb.ys j = st.ys ⟨s.1 + j.1, by have := j.2; have := r.2; omega⟩ := rfl
      have hy0_eq : mb.y0 = st.y0 := rfl
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have hxs_cs : mb.xs j.castSucc = st.x0 := by
          change (if j.1 = 0 then st.x0 else _) = st.x0
          simp [hj0]
        rw [hxs_succ, hxs_cs, hys_j, hy0_eq]
        simp only [hj0, ↓reduceIte, f]
        have hxs_s : st.xs ⟨s.1 + 0, by have := r.2; omega⟩ = st.xs s.castSucc := rfl
        have hys_s : st.ys ⟨s.1 + 0, by have := r.2; omega⟩ = st.ys s := rfl
        rw [hxs_s, hys_s]
        ring
      · have hxs_cs : mb.xs j.castSucc =
            st.xs ⟨s.1 + j.1, by have := j.2; have := r.2; omega⟩ := by
          change (if j.1 = 0 then st.x0 else st.xs ⟨s.1 + j.1, _⟩) = _
          simp [hjpos.ne']
        rw [hxs_succ, hxs_cs, hys_j, hy0_eq]
        simp only [hjpos.ne', ↓reduceIte, f, zero_add]
    change (∑ j : Fin (r.1 - s.1), (mb.xs j.succ - mb.xs j.castSucc) * (mb.ys j - mb.y0)) = _
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    have h0 : (⟨0, Nat.sub_pos_of_lt hsr⟩ : Fin (r.1 - s.1)) ∈ Finset.univ := Finset.mem_univ _
    have hite : ∀ j : Fin (r.1 - s.1),
        (if j.1 = 0 then (st.xs s.castSucc - st.x0) * (st.ys s - st.y0) else 0) =
        (if j = ⟨0, Nat.sub_pos_of_lt hsr⟩ then
          (st.xs s.castSucc - st.x0) * (st.ys s - st.y0) else 0) :=
      fun j ↦ by congr 1; exact propext ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    simp_rw [hite, Finset.sum_ite_eq', h0]
    simp
  rw [hsum_mb]
  congr 1
  -- Reindex `∑ j : Fin (r.1 - s.1), f j` to `∑ i : Fin st.m, if s.1 ≤ i.1 ∧ i.1 < r.1 then ...`.
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ ⟨s.1 + j.1, by have := j.2; have := r.2; omega⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.2; dsimp; omega⟩)
    (fun j1 _ j2 _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun i hi ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.1 - s.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun j _ ↦ rfl)

/-- Every anchored rectangle inside the main body `t_i'` has area at most `st.maxRectArea`. -/
theorem Staircase.mainBody_maxRectArea_le (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β) :
    (st.mainBody hα hβ hb).maxRectArea ≤ st.maxRectArea := by
  set mb := st.mainBody hα hβ hb
  obtain ⟨j, hj⟩ := mb.exists_step_eq_maxRectArea
  rw [← hj]
  have hr := (st.rightTipIdx hα hβ hb).2
  let idx : Fin st.m := ⟨(st.upperTipIdx hα hβ hb).1 + j.1, by
    have := j.2; change _ < _; simp only [mb, Staircase.mainBody] at this; omega⟩
  have heq : (mb.xs j.succ - mb.x0) * (mb.ys j - mb.y0) =
      (st.xs idx.succ - st.x0) * (st.ys idx - st.y0) := by
    have hxs : mb.xs j.succ = st.xs idx.succ := by
      change (if j.1 + 1 = 0 then st.x0 else st.xs ⟨(st.upperTipIdx hα hβ hb).1 + (j.1 + 1), _⟩) = _
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rfl
    rw [hxs]
    rfl
  rw [heq]
  exact st.stepRect_le_maxRectArea idx

/-- Key width ratio (`main.tex:462`): `(1 + α) * |a_i'| < |a_i|`. -/
theorem Staircase.one_add_alpha_mul_mainBody_width_lt (st : Staircase) {α β : ℝ}
    (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (hb : st.maxRectArea < st.area / β) :
    (1 + α) * (st.mainBody hα hβ hb).width < st.width := by
  set r := st.rightTipIdx hα hβ hb
  have hr_spec := st.rightTipIdx_spec hα hβ hb
  rw [st.mainBody_width hα hβ hb]
  have hyr_pos : 0 < st.ys r - st.y0 := st.step_height_pos r
  have htip_le : st.rightTipArea r ≤
      (st.width - (st.xs r.castSucc - st.x0)) * (st.ys r - st.y0) := by
    unfold Staircase.rightTipArea
    have h1 : (∑ i : Fin st.m, if r.1 ≤ i.1 then
          (st.xs i.succ - st.xs i.castSucc) * (st.ys i - st.y0) else 0) ≤
        ∑ i : Fin st.m, if r.1 ≤ i.1 then
          (st.xs i.succ - st.xs i.castSucc) * (st.ys r - st.y0) else 0 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hri
      · refine mul_le_mul_of_nonneg_left ?_ (st.step_width_pos i).le
        rcases eq_or_lt_of_le hri with heq | hlt
        · rw [Fin.ext heq]
        · have hlt' : r < i := Fin.mk_lt_mk.mpr hlt
          linarith [st.hys hlt']
      · exact le_rfl
    have h2 : (∑ i : Fin st.m, if r.1 ≤ i.1 then
          (st.xs i.succ - st.xs i.castSucc) * (st.ys r - st.y0) else 0) =
        (st.width - (st.xs r.castSucc - st.x0)) * (st.ys r - st.y0) := by
      rw [fin_sum_ite_mul_const (fun i : Fin st.m ↦ r.1 ≤ i.1),
        fin_sum_sub_suffix st.xs r.1 r.2.le, st.width_eq]
      have hcast : (⟨r.1, Nat.lt_succ_of_le r.2.le⟩ : Fin (st.m + 1)) = r.castSucc := rfl
      rw [hcast]
      ring
    linarith
  -- Strict bound `(xs r - x0) * (ys r - y0) < area / β` via step `r - 1`.
  let rPrev : Fin st.m := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
  have hrPrev_succ : rPrev.succ = r.castSucc := Fin.ext (by
    change r.1 - 1 + 1 = r.1; exact Nat.sub_add_cancel hr_spec.1)
  have hrect_lt : (st.xs r.castSucc - st.x0) * (st.ys r - st.y0) < st.area / β := by
    have hlt_y : st.ys r < st.ys rPrev := st.hys (Fin.mk_lt_mk.mpr (by
      change r.1 - 1 < r.1; have := hr_spec.1; omega))
    have hpos_x : 0 < st.xs r.castSucc - st.x0 := by
      rw [← st.hx0]
      have h0r : (0 : Fin (st.m + 1)) < r.castSucc :=
        Fin.mk_lt_mk.mpr (show 0 < r.1 by have := hr_spec.1; omega)
      exact sub_pos.mpr (st.hxs h0r)
    calc (st.xs r.castSucc - st.x0) * (st.ys r - st.y0)
        < (st.xs rPrev.succ - st.x0) * (st.ys rPrev - st.y0) := by
          rw [hrPrev_succ]; exact mul_lt_mul_of_pos_left (by linarith) hpos_x
      _ ≤ st.maxRectArea := st.stepRect_le_maxRectArea rPrev
      _ < st.area / β := hb
  have hmul_lt : α * ((st.xs r.castSucc - st.x0) * (st.ys r - st.y0)) <
      (st.width - (st.xs r.castSucc - st.x0)) * (st.ys r - st.y0) := by
    have h1 := mul_lt_mul_of_pos_left hrect_lt hα
    have h2 : α * (st.area / β) = (α / β) * st.area := by ring
    linarith [hr_spec.2.1]
  have hcancel : α * (st.xs r.castSucc - st.x0) < st.width - (st.xs r.castSucc - st.x0) :=
    lt_of_mul_lt_mul_right (by linarith : (α * (st.xs r.castSucc - st.x0)) * (st.ys r - st.y0) <
      (st.width - (st.xs r.castSucc - st.x0)) * (st.ys r - st.y0)) hyr_pos.le
  linarith

/-- Core staircase inequality for Lemma 3.2 (``, `main.tex:375-413`):
for `α > 0`, `λ > 0`, `β ≥ 3 + 2α`, any `β`-staircase satisfies
`area < (β / (2 λ exp(β - 3 - 2α))) * (λ |a_i'|^2 + λ |b_i'|^2)`. -/
theorem Staircase.area_lt_lb1 (st : Staircase) {α lam β : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hβ : 3 + 2 * α ≤ β)
    (hb : st.maxRectArea < st.area / β) :
    st.area <
      (β / (2 * lam * Real.exp (β - 3 - 2 * α))) *
        (lam * (st.mainBody hα hβ hb).width ^ 2 + lam * (st.mainBody hα hβ hb).height ^ 2) := by
  set mb := st.mainBody hα hβ hb
  have hr_spec := st.rightTipIdx_spec hα hβ hb
  have hs_spec := st.upperTipIdx_spec hα hβ hb
  have hβ_pos : 0 < β := by linarith
  have hβ'_ge1 : 1 ≤ β - 2 - 2 * α := by linarith
  have hβ'_pos : 0 < β - 2 - 2 * α := by linarith
  have hmb_area_gt : ((β - 2 - 2 * α) / β) * st.area < mb.area := by
    rw [st.mainBody_area hα hβ hb]
    have hEq : st.area - ((1 + α) / β) * st.area - ((1 + α) / β) * st.area =
        ((β - 2 - 2 * α) / β) * st.area := by field_simp; ring
    linarith [hr_spec.2.2, hs_spec.2.2]
  have hmb_beta : mb.maxRectArea < mb.area / (β - 2 - 2 * α) := by
    have h1 : st.area / β < mb.area / (β - 2 - 2 * α) := by
      rw [div_lt_div_iff₀ hβ_pos hβ'_pos]
      have h2 := mul_lt_mul_of_pos_right hmb_area_gt hβ_pos
      have h3 : ((β - 2 - 2 * α) / β) * st.area * β = st.area * (β - 2 - 2 * α) := by
        field_simp
      linarith
    exact lt_of_le_of_lt (st.mainBody_maxRectArea_le hα hβ hb) (lt_trans hb h1)
  have hDT := mb.area_lt_of_beta hβ'_ge1 hmb_beta
  have hexp_eq : β - 2 - 2 * α - 1 = β - 3 - 2 * α := by ring
  rw [hexp_eq] at hDT
  have hexp_pos : 0 < Real.exp (β - 3 - 2 * α) := Real.exp_pos _
  have hA_lt_mb : st.area < (β / (β - 2 - 2 * α)) * mb.area := by
    have h1 := mul_lt_mul_of_pos_left hmb_area_gt (div_pos hβ_pos hβ'_pos)
    have h2 : (β / (β - 2 - 2 * α)) * (((β - 2 - 2 * α) / β) * st.area) = st.area := by
      field_simp
    linarith
  have hamgm : mb.height * mb.width ≤ (1 / 2) * (mb.width ^ 2 + mb.height ^ 2) := by
    nlinarith [sq_nonneg (mb.width - mb.height)]
  calc st.area < (β / (β - 2 - 2 * α)) * mb.area := hA_lt_mb
    _ < (β / (β - 2 - 2 * α)) *
          (((β - 2 - 2 * α) / Real.exp (β - 3 - 2 * α)) * mb.height * mb.width) :=
        mul_lt_mul_of_pos_left hDT (div_pos hβ_pos hβ'_pos)
    _ = (β / Real.exp (β - 3 - 2 * α)) * (mb.height * mb.width) := by field_simp
    _ ≤ (β / Real.exp (β - 3 - 2 * α)) * ((1 / 2) * (mb.width ^ 2 + mb.height ^ 2)) :=
        mul_le_mul_of_nonneg_left hamgm (div_nonneg hβ_pos.le hexp_pos.le)
    _ = (β / (2 * lam * Real.exp (β - 3 - 2 * α))) *
          (lam * mb.width ^ 2 + lam * mb.height ^ 2) := by field_simp

/-! ### Support Parallelograms `A_i`, `B_i`, and Bounding Hexagon `H(α, λ)` -/

/-- The closed support parallelogram `A_i` with top base `a_i'` of length `w'` starting at `p`,
height `lam * w'`, and left/right sides of slope `-1` (`main.tex:347-349`). -/
def parallelogramA (p : ℝ × ℝ) (w' lam : ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | p.2 - lam * w' ≤ q.2 ∧ q.2 ≤ p.2 ∧
    p.1 + p.2 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ p.1 + p.2 + w' }

/-- Membership characterization of `parallelogramA`. -/
theorem mem_parallelogramA_iff (p : ℝ × ℝ) (w' lam : ℝ) (q : ℝ × ℝ) :
    q ∈ parallelogramA p w' lam ↔
      p.2 - lam * w' ≤ q.2 ∧ q.2 ≤ p.2 ∧
        p.1 + p.2 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ p.1 + p.2 + w' := by rfl

/-- The closed support parallelogram `B_i` with right base `b_i'` of length `h'` starting at `p`,
width `lam * h'`, and top/bottom sides of slope `-1` (`main.tex:349-351`). -/
def parallelogramB (p : ℝ × ℝ) (h' lam : ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | p.1 - lam * h' ≤ q.1 ∧ q.1 ≤ p.1 ∧
    p.1 + p.2 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ p.1 + p.2 + h' }

/-- Measurability of `parallelogramA`. -/
@[measurability] theorem measurableSet_parallelogramA (p : ℝ × ℝ) (w' lam : ℝ) :
    MeasurableSet (parallelogramA p w' lam) := by
  have h : parallelogramA p w' lam =
      { q : ℝ × ℝ | p.2 - lam * w' ≤ q.2 } ∩ { q | q.2 ≤ p.2 } ∩
      { q | p.1 + p.2 ≤ q.1 + q.2 } ∩ { q | q.1 + q.2 ≤ p.1 + p.2 + w' } := by
    ext q; simp [parallelogramA, and_assoc]
  rw [h]
  exact (((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)).inter
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd))).inter
    (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)

/-- Measurability of `parallelogramB`. -/
@[measurability] theorem measurableSet_parallelogramB (p : ℝ × ℝ) (h' lam : ℝ) :
    MeasurableSet (parallelogramB p h' lam) := by
  have h : parallelogramB p h' lam =
      { q : ℝ × ℝ | p.1 - lam * h' ≤ q.1 } ∩ { q | q.1 ≤ p.1 } ∩
      { q | p.1 + p.2 ≤ q.1 + q.2 } ∩ { q | q.1 + q.2 ≤ p.1 + p.2 + h' } := by
    ext q; simp [parallelogramB, and_assoc]
  rw [h]
  exact (((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)).inter
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd))).inter
    (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)

/-- Exact 2D Lebesgue measure of `parallelogramA`: `volume(A) = ENNReal.ofReal (lam * w' ^ 2)`. -/
theorem volume_parallelogramA_eq_ofReal (p : ℝ × ℝ) {w' lam : ℝ} (hw : 0 ≤ w') :
    volume (parallelogramA p w' lam) = ENNReal.ofReal (lam * w' ^ 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_parallelogramA p w' lam)]
  have hslice : ∀ y : ℝ,
      volume ((fun x ↦ (x, y)) ⁻¹' parallelogramA p w' lam) =
        (Icc (p.2 - lam * w') p.2).indicator (fun _ ↦ ENNReal.ofReal w') y := by
    intro y
    by_cases hy : y ∈ Icc (p.2 - lam * w') p.2
    · rw [indicator_of_mem hy]
      have hset : (fun x ↦ (x, y)) ⁻¹' parallelogramA p w' lam =
          Icc (p.1 + p.2 - y) (p.1 + p.2 + w' - y) := by
        ext x
        simp only [mem_preimage, parallelogramA, mem_ofPred_eq, mem_Icc]
        exact ⟨fun h ↦ ⟨by linarith [h.2.2.1], by linarith [h.2.2.2]⟩,
          fun h ↦ ⟨hy.1, hy.2, by linarith [h.1], by linarith [h.2]⟩⟩
      rw [hset, Real.volume_Icc]
      congr 1; ring
    · rw [indicator_of_notMem hy]
      have hset : (fun x ↦ (x, y)) ⁻¹' parallelogramA p w' lam = ∅ := by
        ext x
        simp only [mem_preimage, parallelogramA, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        exact hy ⟨h.1, h.2.1⟩
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul hw]
  congr 1; ring

/-- Exact 2D Lebesgue area of `parallelogramA`: `lam * w' ^ 2`. -/
theorem volume_parallelogramA (p : ℝ × ℝ) {w' lam : ℝ} (hw : 0 ≤ w') (hlam : 0 ≤ lam) :
    (volume (parallelogramA p w' lam)).toReal = lam * w' ^ 2 := by
  rw [volume_parallelogramA_eq_ofReal p hw, ENNReal.toReal_ofReal (by positivity)]

/-- Exact 2D Lebesgue measure of `parallelogramB`: `volume(B) = ENNReal.ofReal (lam * h' ^ 2)`. -/
theorem volume_parallelogramB_eq_ofReal (p : ℝ × ℝ) {h' lam : ℝ} (hh : 0 ≤ h') :
    volume (parallelogramB p h' lam) = ENNReal.ofReal (lam * h' ^ 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_parallelogramB p h' lam)]
  have hslice : ∀ x : ℝ,
      volume (Prod.mk x ⁻¹' parallelogramB p h' lam) =
        (Icc (p.1 - lam * h') p.1).indicator (fun _ ↦ ENNReal.ofReal h') x := by
    intro x
    by_cases hx : x ∈ Icc (p.1 - lam * h') p.1
    · rw [indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' parallelogramB p h' lam =
          Icc (p.1 + p.2 - x) (p.1 + p.2 + h' - x) := by
        ext y
        simp only [mem_preimage, parallelogramB, mem_ofPred_eq, mem_Icc]
        exact ⟨fun h ↦ ⟨by linarith [h.2.2.1], by linarith [h.2.2.2]⟩,
          fun h ↦ ⟨hx.1, hx.2, by linarith [h.1], by linarith [h.2]⟩⟩
      rw [hset, Real.volume_Icc]
      congr 1; ring
    · rw [indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' parallelogramB p h' lam = ∅ := by
        ext y
        simp only [mem_preimage, parallelogramB, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        exact hx ⟨h.1, h.2.1⟩
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul hh]
  congr 1; ring

/-- Exact 2D Lebesgue area of `parallelogramB`: `lam * h' ^ 2`. -/
theorem volume_parallelogramB (p : ℝ × ℝ) {h' lam : ℝ} (hh : 0 ≤ h') (hlam : 0 ≤ lam) :
    (volume (parallelogramB p h' lam)).toReal = lam * h' ^ 2 := by
  rw [volume_parallelogramB_eq_ofReal p hh, ENNReal.toReal_ofReal (by positivity)]

/-- The bounding hexagon `H(α, λ)` from Lemma 3.3 (`main.tex:442-454`) with vertices
`(0, 0), (0, 1), (1, 1), (1, 0), ((λ + 1)/(1 + α), -λ/(1 + α)), (λ/(1 + α), -λ/(1 + α))`. -/
def boundingHexagon (α lam : ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ -(lam / (1 + α)) ≤ q.2 ∧ q.2 ≤ 1 ∧
    0 ≤ q.1 + q.2 ∧ lam * (q.1 - 1) ≤ (α - lam) * q.2 }

/-- Measurability of `boundingHexagon`. -/
@[measurability] theorem measurableSet_boundingHexagon (α lam : ℝ) :
    MeasurableSet (boundingHexagon α lam) := by
  have h : boundingHexagon α lam =
      { q : ℝ × ℝ | 0 ≤ q.1 } ∩ { q | q.1 ≤ 1 } ∩ { q | -(lam / (1 + α)) ≤ q.2 } ∩
      { q | q.2 ≤ 1 } ∩ { q | 0 ≤ q.1 + q.2 } ∩ { q | lam * (q.1 - 1) ≤ (α - lam) * q.2 } := by
    ext q; simp [boundingHexagon, and_assoc]
  rw [h]
  exact (((((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)).inter
    (measurableSet_le measurable_const measurable_snd)).inter
    (measurableSet_le measurable_snd measurable_const)).inter
    (measurableSet_le measurable_const (measurable_fst.add measurable_snd))).inter
    (measurableSet_le (measurable_const.mul (measurable_fst.sub measurable_const))
      (measurable_const.mul measurable_snd))

/-- Exact 2D Lebesgue measure of `boundingHexagon α lam` (`main.tex:451-454`):
`(2 (1 + α)^2 + λ (2 + α)) / (2 (1 + α)^2)`. -/
theorem volume_boundingHexagon_eq_ofReal {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) :
    volume (boundingHexagon α lam) =
      ENNReal.ofReal ((2 * (1 + α) ^ 2 + lam * (2 + α)) / (2 * (1 + α) ^ 2)) := by
  have h1α : 0 < 1 + α := by linarith
  have ha : -(lam / (1 + α)) ≤ 0 := by
    have : 0 ≤ lam / (1 + α) := div_nonneg hlam.le h1α.le
    linarith
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_boundingHexagon α lam)]
  -- Split horizontal slices into `y ∈ Icc 0 1` (length 1) and `y ∈ Ico (-(lam/(1+α))) 0`.
  have hslice : ∀ y : ℝ,
      volume ((fun x ↦ (x, y)) ⁻¹' boundingHexagon α lam) =
        (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) y +
        (Ico (-(lam / (1 + α))) 0).indicator (fun t ↦ ENNReal.ofReal (1 + (α / lam) * t)) y := by
    intro y
    by_cases hy1 : y ∈ Icc (0 : ℝ) 1
    · have hnot : y ∉ Ico (-(lam / (1 + α))) 0 := fun h ↦ not_le.mpr h.2 hy1.1
      rw [indicator_of_mem hy1, indicator_of_notMem hnot, add_zero]
      have hset : (fun x ↦ (x, y)) ⁻¹' boundingHexagon α lam = Icc 0 1 := by
        ext x
        simp only [mem_preimage, boundingHexagon, mem_ofPred_eq, mem_Icc]
        constructor
        · intro h; exact ⟨h.1, h.2.1⟩
        · intro hx
          refine ⟨hx.1, hx.2, le_trans ha hy1.1, hy1.2, by linarith [hx.1, hy1.1], ?_⟩
          have h1 : lam * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith [hx.2])
          have h2 : 0 ≤ (α - lam) * y := mul_nonneg (by linarith) hy1.1
          linarith
      rw [hset, Real.volume_Icc]
      norm_num
    · by_cases hy2 : y ∈ Ico (-(lam / (1 + α))) 0
      · rw [indicator_of_notMem hy1, indicator_of_mem hy2, zero_add]
        have hset : (fun x ↦ (x, y)) ⁻¹' boundingHexagon α lam =
            Icc (-y) (1 + ((α - lam) / lam) * y) := by
          ext x
          simp only [mem_preimage, boundingHexagon, mem_ofPred_eq, mem_Icc]
          constructor
          · intro h
            refine ⟨by linarith [h.2.2.2.2.1], ?_⟩
            have hle : lam * (x - 1) ≤ (α - lam) * y := h.2.2.2.2.2
            have hdiv := (le_div_iff₀ hlam).mpr (by linarith : (x - 1) * lam ≤ (α - lam) * y)
            have hEq : (α - lam) * y / lam = ((α - lam) / lam) * y := by ring
            linarith
          · intro hx
            have hx_ge0 : 0 ≤ x := by linarith [hx.1, hy2.2]
            have hx_le1 : x ≤ 1 := by
              have hneg : ((α - lam) / lam) * y ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hlam.le) hy2.2.le
              linarith [hx.2]
            refine ⟨hx_ge0, hx_le1, hy2.1, by linarith [hy2.2], by linarith [hx.1], ?_⟩
            have h1 : x - 1 ≤ ((α - lam) / lam) * y := by linarith [hx.2]
            have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
            have h3 : lam * (((α - lam) / lam) * y) = (α - lam) * y := by field_simp
            linarith
        rw [hset, Real.volume_Icc]
        congr 1; field_simp; ring
      · rw [indicator_of_notMem hy1, indicator_of_notMem hy2, add_zero]
        have hset : (fun x ↦ (x, y)) ⁻¹' boundingHexagon α lam = ∅ := by
          ext x
          simp only [mem_preimage, boundingHexagon, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro h
          by_cases hy0 : 0 ≤ y
          · exact hy1 ⟨hy0, h.2.2.2.1⟩
          · exact hy2 ⟨h.2.2.1, lt_of_not_ge hy0⟩
        rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc)]
  have hpart1 : ∫⁻ y, (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ENNReal)) y = 1 := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    norm_num
  have hpart2 : ∫⁻ y, (Ico (-(lam / (1 + α))) 0).indicator
        (fun t ↦ ENNReal.ofReal (1 + (α / lam) * t)) y =
      ENNReal.ofReal (lam * (2 + α) / (2 * (1 + α) ^ 2)) := by
    rw [lintegral_indicator measurableSet_Ico]
    have hnn : ∀ t ∈ Ico (-(lam / (1 + α))) 0, 0 ≤ 1 + (α / lam) * t := fun t ht ↦ by
      have h1 : -(α / (1 + α)) ≤ (α / lam) * t := by
        have hm := mul_le_mul_of_nonneg_left ht.1 (div_nonneg hα.le hlam.le)
        have hEq : (α / lam) * -(lam / (1 + α)) = -(α / (1 + α)) := by field_simp
        linarith
      have h2 : α / (1 + α) ≤ 1 := (div_le_one h1α).mpr (by linarith)
      linarith
    have hint : IntegrableOn (fun t : ℝ ↦ 1 + (α / lam) * t) (Ico (-(lam / (1 + α))) 0) volume :=
      (continuous_const.add (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set
        Ico_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ico hnn)]
    congr 1
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
    have hcalc : ∫ t in -(lam / (1 + α))..(0 : ℝ), (1 + (α / lam) * t) =
        lam * (2 + α) / (2 * (1 + α) ^ 2) := by
      have hmul_int : IntervalIntegrable (fun t : ℝ ↦ (α / lam) * t) volume
          (-(lam / (1 + α))) 0 :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      rw [intervalIntegral.integral_add intervalIntegrable_const hmul_int,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, integral_id]
      simp only [smul_eq_mul, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_sub]
      field_simp
      ring
    exact hcalc
  rw [hpart1, hpart2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  congr 1
  field_simp

/-- Exact real area of `boundingHexagon α lam`. -/
theorem volume_boundingHexagon {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hlamα : lam < α) :
    (volume (boundingHexagon α lam)).toReal =
      (2 * (1 + α) ^ 2 + lam * (2 + α)) / (2 * (1 + α) ^ 2) := by
  rw [volume_boundingHexagon_eq_ofReal hα hlam hlamα, ENNReal.toReal_ofReal (by positivity)]

/-! ### Tile-Level Support Shapes, Lemma 3.2, Graph `G`, and Lemma 3.3 -/

/-- The `Finset` of indices `k : Fin order.length` that are `β`-tiles. -/
noncomputable def betaTiles {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (β : ℝ) : Finset (Fin order.length) := by
  classical
  exact Finset.univ.filter fun k ↦ IsBetaTile hord k β

/-- Membership characterization for `betaTiles`. -/
theorem mem_betaTiles_iff {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) (β : ℝ) (k : Fin order.length) :
    k ∈ betaTiles hord β ↔ IsBetaTile hord k β := by
  classical
  simp [betaTiles]

/-- Main-body staircase `t_k'` of a `β`-tile `k`. -/
noncomputable def tileMainBody {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β) : Staircase :=
  let hlt := hb.anchor_lt_one
  have hst_beta : (tileStaircase hord k hlt.1 hlt.2).maxRectArea <
      (tileStaircase hord k hlt.1 hlt.2).area / β := by
    rw [← tileMaxRectArea_eq_staircase hord k hlt.1 hlt.2, tileStaircase_area hord k hlt.1 hlt.2]
    exact (isBetaTile_iff hord k β).mp hb
  (tileStaircase hord k hlt.1 hlt.2).mainBody hα hβ hst_beta

/-- Bottom edge length `|a_k'|` of the main body of a `β`-tile `k`. -/
noncomputable def tileMainWidth {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β) : ℝ :=
  (tileMainBody hord hα hβ k hb).width

/-- Left edge length `|b_k'|` of the main body of a `β`-tile `k`. -/
noncomputable def tileMainHeight {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β) : ℝ :=
  (tileMainBody hord hα hβ k hb).height

/-- The support parallelogram `A_k` of a `β`-tile `k` (`main.tex:347-349`). -/
noncomputable def tileParallelogramA {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (k : Fin order.length) (hb : IsBetaTile hord k β) : Set (ℝ × ℝ) :=
  parallelogramA order[k.1] (tileMainWidth hord hα hβ k hb) lam

/-- The support parallelogram `B_k` of a `β`-tile `k` (`main.tex:349-351`). -/
noncomputable def tileParallelogramB {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (k : Fin order.length) (hb : IsBetaTile hord k β) : Set (ℝ × ℝ) :=
  parallelogramB order[k.1] (tileMainHeight hord hα hβ k hb) lam

/-- Equality unfolding `tileMainWidth` to the staircase main-body width. -/
theorem tileMainWidth_eq_mainBody_width {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β)
    (hlt : order[k.1].1 < 1 ∧ order[k.1].2 < 1)
    (hst : (tileStaircase hord k hlt.1 hlt.2).maxRectArea <
      (tileStaircase hord k hlt.1 hlt.2).area / β) :
    tileMainWidth hord hα hβ k hb =
      ((tileStaircase hord k hlt.1 hlt.2).mainBody hα hβ hst).width := by rfl

/-- Equality unfolding `tileMainHeight` to the staircase main-body height. -/
theorem tileMainHeight_eq_mainBody_height {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β)
    (hlt : order[k.1].1 < 1 ∧ order[k.1].2 < 1)
    (hst : (tileStaircase hord k hlt.1 hlt.2).maxRectArea <
      (tileStaircase hord k hlt.1 hlt.2).area / β) :
    tileMainHeight hord hα hβ k hb =
      ((tileStaircase hord k hlt.1 hlt.2).mainBody hα hβ hst).height := by rfl

/-- Membership characterization of `tileParallelogramA`. -/
theorem mem_tileParallelogramA_iff {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (k : Fin order.length) (hb : IsBetaTile hord k β) (q : ℝ × ℝ) :
    q ∈ tileParallelogramA hord hα hβ lam k hb ↔
      q ∈ parallelogramA order[k.1] (tileMainWidth hord hα hβ k hb) lam := by rfl

/-- `tileMainWidth` is strictly positive. -/
theorem tileMainWidth_pos {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β) :
    0 < tileMainWidth hord hα hβ k hb :=
  (tileMainBody hord hα hβ k hb).width_pos

/-- `tileMainHeight` is strictly positive. -/
theorem tileMainHeight_pos {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β) :
    0 < tileMainHeight hord hα hβ k hb :=
  (tileMainBody hord hα hβ k hb).height_pos

/-- Width ratio for a `β`-tile (`main.tex:462`):
`(1 + α) * |a_k'| < rightRayEnd order k - order[k].1`. -/
theorem one_add_alpha_mul_tileMainWidth_lt {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β) :
    (1 + α) * tileMainWidth hord hα hβ k hb < rightRayEnd order k - order[k.1].1 := by
  have hlt := hb.anchor_lt_one
  rw [← tileStaircase_width hord k hlt.1 hlt.2]
  exact (tileStaircase hord k hlt.1 hlt.2).one_add_alpha_mul_mainBody_width_lt hα hβ _

/-- Exact 2D Lebesgue area of `tileParallelogramA`. -/
theorem volume_tileParallelogramA {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hβ : 3 + 2 * α ≤ β) (k : Fin order.length) (hb : IsBetaTile hord k β) :
    (volume (tileParallelogramA hord hα hβ lam k hb)).toReal =
      lam * (tileMainWidth hord hα hβ k hb) ^ 2 :=
  volume_parallelogramA order[k.1] (tileMainWidth_pos hord hα hβ k hb).le hlam.le

/-- Exact 2D Lebesgue area of `tileParallelogramB`. -/
theorem volume_tileParallelogramB {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hβ : 3 + 2 * α ≤ β) (k : Fin order.length) (hb : IsBetaTile hord k β) :
    (volume (tileParallelogramB hord hα hβ lam k hb)).toReal =
      lam * (tileMainHeight hord hα hβ k hb) ^ 2 :=
  volume_parallelogramB order[k.1] (tileMainHeight_pos hord hα hβ k hb).le hlam.le

/-- **Lemma 3.2 (strict form)** (``, `main.tex:375-378` & `656`):
the area of any `β`-tile `t_k` is strictly less than
`(β / (2 λ exp(β - 3 - 2α))) * (area(A_k) + area(B_k))`. -/
theorem lemma_lb1_lt {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hβ : 3 + 2 * α ≤ β) (k : Fin order.length) (hb : IsBetaTile hord k β) :
    tileArea order k <
      (β / (2 * lam * Real.exp (β - 3 - 2 * α))) *
        ((volume (tileParallelogramA hord hα hβ lam k hb)).toReal +
          (volume (tileParallelogramB hord hα hβ lam k hb)).toReal) := by
  have hlt := hb.anchor_lt_one
  rw [volume_tileParallelogramA hord hα hlam hβ k hb,
    volume_tileParallelogramB hord hα hlam hβ k hb,
    ← tileStaircase_area hord k hlt.1 hlt.2]
  exact (tileStaircase hord k hlt.1 hlt.2).area_lt_lb1 hα hlam hβ _

/-- **Lemma 3.2** (``, `main.tex:375-378`):
the area of any `β`-tile `t_k` is at most
`(β / (2 λ exp(β - 3 - 2α))) * (area(A_k) + area(B_k))`. -/
theorem lemma_lb1 {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hβ : 3 + 2 * α ≤ β) (k : Fin order.length) (hb : IsBetaTile hord k β) :
    tileArea order k ≤
      (β / (2 * lam * Real.exp (β - 3 - 2 * α))) *
        ((volume (tileParallelogramA hord hα hβ lam k hb)).toReal +
          (volume (tileParallelogramB hord hα hβ lam k hb)).toReal) :=
  (lemma_lb1_lt hord hα hlam hβ k hb).le

/-- Every `β`-tile `k` has a concave corner `c_k ∈ S` at x-coordinate `order[k].1 + |a_k'|` and
y-coordinate strictly above `order[k].2` (top-left corner of the right tip, `main.tex:533-535`).
Moreover, for some `x' < order[k].1 + |a_k'|`, the tile ceiling on `[x', order[k].1 + |a_k'|)`
lies strictly above `c_k.2`. -/
theorem tileRightTip_corner_exists {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β) :
    ∃ (j : Fin order.length), j.1 < k.1 ∧
      order[j.1].1 = order[k.1].1 + tileMainWidth hord hα hβ k hb ∧
      order[k.1].2 < order[j.1].2 ∧
      ∃ xPrev : ℝ, order[k.1].1 ≤ xPrev ∧ xPrev < order[j.1].1 ∧
        ∀ x : ℝ, xPrev ≤ x → x < order[j.1].1 → order[j.1].2 < tileCeiling order k x := by
  have hlt := hb.anchor_lt_one
  set st := tileStaircase hord k hlt.1 hlt.2
  have hst_x0 : st.x0 = order[k.1].1 := tileStaircase_x0 hord k hlt.1 hlt.2
  have hst_y0 : st.y0 = order[k.1].2 := tileStaircase_y0 hord k hlt.1 hlt.2
  have hst_beta : st.maxRectArea < st.area / β := by
    rw [← tileMaxRectArea_eq_staircase hord k hlt.1 hlt.2, tileStaircase_area hord k hlt.1 hlt.2]
    exact (isBetaTile_iff hord k β).mp hb
  set r := st.rightTipIdx hα hβ hst_beta
  have hr_spec := st.rightTipIdx_spec hα hβ hst_beta
  obtain ⟨j, hjk, hjpt⟩ := tileStaircase_concave_corner_mem hord k hlt.1 hlt.2 hr_spec.1
  have h1 : order[j.1].1 = st.xs r.castSucc := congrArg Prod.fst hjpt
  have h2 : order[j.1].2 = st.ys r := congrArg Prod.snd hjpt
  have hw_eq : tileMainWidth hord hα hβ k hb = st.xs r.castSucc - order[k.1].1 := by
    unfold tileMainWidth tileMainBody
    rw [Staircase.mainBody_width, hst_x0]
  have hjx : order[j.1].1 = order[k.1].1 + tileMainWidth hord hα hβ k hb := by
    rw [hw_eq, h1]; ring
  have hjy : order[k.1].2 < order[j.1].2 := by
    rw [← hst_y0, h2]; exact st.hy0 r
  let rPrev : Fin st.m := ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
  have hrPrev_succ : rPrev.succ = r.castSucc := Fin.ext (by
    change r.1 - 1 + 1 = r.1; exact Nat.sub_add_cancel hr_spec.1)
  refine ⟨j, hjk, hjx, hjy, st.xs rPrev.castSucc, ?_, ?_, ?_⟩
  · rw [← hst_x0, ← st.hx0]
    exact st.hxs.monotone (Fin.zero_le _)
  · rw [h1, ← hrPrev_succ]
    exact st.hxs Fin.castSucc_lt_succ
  · intro x hx1 hx2
    have hx2' : x < st.xs rPrev.succ := by rw [hrPrev_succ, ← h1]; exact hx2
    have hq_in : (x, order[j.1].2) ∈ st.toSet := by
      rw [st.mem_toSet_iff]
      refine ⟨rPrev, ⟨hx1, hx2'⟩, hst_y0.symm ▸ hjy.le, ?_⟩
      rw [h2]
      exact st.hys (Fin.mk_lt_mk.mpr (by change r.1 - 1 < r.1; have := hr_spec.1; omega))
    rw [tileStaircase_toSet hord k hlt.1 hlt.2, mem_tileSet_iff] at hq_in
    exact hq_in.2.2.2

/-- Every parallelogram `A_k` lies completely inside `Δ_k` (`main.tex:470-471`). -/
theorem tileParallelogramA_subset_deltaTriangle {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β) :
    tileParallelogramA hord hα hβ lam k hb ⊆ deltaTriangle order k := by
  intro q hq
  rw [mem_deltaTriangle_iff]
  have hw := tileMainWidth_pos hord hα hβ k hb
  have hratio := one_add_alpha_mul_tileMainWidth_lt hord hα hβ k hb
  refine ⟨hq.2.1, ?_, hq.2.2.1⟩
  nlinarith [hq.1, hq.2.2.2]

/-- Every parallelogram `A_k` lies completely inside `boundingHexagon α lam`
(`main.tex:442-486`). -/
theorem tileParallelogramA_subset_boundingHexagon {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β)
    (k : Fin order.length) (hb : IsBetaTile hord k β) :
    tileParallelogramA hord hα hβ lam k hb ⊆ boundingHexagon α lam := by
  intro q hq
  set w' := tileMainWidth hord hα hβ k hb
  have hw' : 0 < w' := tileMainWidth_pos hord hα hβ k hb
  have hratio : (1 + α) * w' < rightRayEnd order k - order[k.1].1 :=
    one_add_alpha_mul_tileMainWidth_lt hord hα hβ k hb
  have hpU := mem_unitSquare_iff.mp (S.subset_unitSquare _ (hord.isPointOrder.getElem_mem k.2))
  have hrle1 : rightRayEnd order k ≤ 1 := rightRayEnd_le_one order k
  have h1α : 0 < 1 + α := by linarith
  have hw'_lt : w' < 1 / (1 + α) := by
    rw [lt_div_iff₀ h1α]
    linarith [hpU.1.1, hrle1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [hpU.1.1, hq.2.1, hq.2.2.1]
  · nlinarith [hrle1, hq.1, hq.2.2.2]
  · have h1 : lam * w' < lam / (1 + α) := by
      have := mul_lt_mul_of_pos_left hw'_lt hlam
      rwa [mul_one_div] at this
    linarith [hpU.2.1, hq.1]
  · linarith [hpU.2.2, hq.2.1]
  · linarith [hpU.1.1, hpU.2.1, hq.2.2.1]
  · -- Key algebraic identity: `(α - lam) * q.2 - lam * (q.1 - 1) > 0`.
    have hx_sub : q.1 - 1 ≤ (order[k.1].1 + w' - 1) + (order[k.1].2 - q.2) := by
      linarith [hq.2.2.2]
    have hord_x : order[k.1].1 + w' - 1 < -(α * w') := by linarith [hrle1]
    have hmul : lam * (q.1 - 1) ≤ lam * (-(α * w') + (order[k.1].2 - q.2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam.le
    have hge : 0 ≤ α * (q.2 - order[k.1].2 + lam * w') + (α - lam) * order[k.1].2 := by
      nlinarith [hq.1, hpU.2.1]
    linarith

/-- Two distinct `β`-tiles with the SAME y-coordinate have strictly disjoint `A`-parallelograms. -/
theorem tileParallelogramA_disjoint_of_eq_y {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β)
    {i j : Fin order.length} (hi : IsBetaTile hord i β) (hj : IsBetaTile hord j β)
    (hij : i ≠ j) (hy : order[i.1].2 = order[j.1].2) :
    Disjoint (tileParallelogramA hord hα hβ lam i hi)
      (tileParallelogramA hord hα hβ lam j hj) := by
  have hne : order[i.1] ≠ order[j.1] := hord.isPointOrder.getElem_ne i.2 j.2 (Fin.val_ne_of_ne hij)
  have hnex : order[i.1].1 ≠ order[j.1].1 := fun hx ↦ hne (Prod.ext hx hy)
  have haux : ∀ (a b : Fin order.length) (ha : IsBetaTile hord a β) (hb : IsBetaTile hord b β),
      order[a.1].2 = order[b.1].2 → order[a.1].1 < order[b.1].1 →
      Disjoint (tileParallelogramA hord hα hβ lam a ha)
        (tileParallelogramA hord hα hβ lam b hb) := by
    intro a b ha hb hyab hxab
    have hba : b.1 < a.1 := hord.lt_index_of_gt b.2 a.2 (by simp [sumCoord_eq_add, hyab, hxab])
    have hray : rightRayEnd order a ≤ order[b.1].1 :=
      (le_rightRayEnd_iff order a _).mp le_rfl |>.2 b hba (by linarith)
    rw [Set.disjoint_left]
    intro q hqa hqb
    have hwa := tileMainWidth_pos hord hα hβ a ha
    have hratio := one_add_alpha_mul_tileMainWidth_lt hord hα hβ a ha
    have hqa_x : q.1 < rightRayEnd order a := by nlinarith [hqa.1, hqa.2.2.2]
    have hqb_x : order[b.1].1 ≤ q.1 := by linarith [hqb.2.1, hqb.2.2.1]
    linarith
  rcases lt_or_gt_of_ne hnex with hlt | hgt
  · exact haux i j hi hj hy hlt
  · exact (haux j i hj hi hy.symm hgt).symm

/-! ### Directed Intersection Graph `G` and Lemma 3.3 (``) -/

/-- Outgoing edge of `i ∈ betaTiles hord β` in the directed graph `G` (`main.tex:417-430`):
maps `i` to an intersecting `β`-tile `j` with `order[j].2 < order[i].2` maximizing `order[j].2`,
or `none` if no such `j` exists (level 1). -/
noncomputable def paraAParent {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (i : Fin order.length) (hi : IsBetaTile hord i β) : Option (Fin order.length) := by
  classical
  let below : Finset (Fin order.length) := (betaTiles hord β).filter fun j ↦
    order[j.1].2 < order[i.1].2 ∧
      ∃ hj : IsBetaTile hord j β,
        (tileParallelogramA hord hα hβ lam i hi ∩
          tileParallelogramA hord hα hβ lam j hj).Nonempty
  exact if hne : below.Nonempty then
    some (Finset.exists_max_image below (fun j ↦ order[j.1].2) hne).choose
  else none

/-- Properties of `paraAParent` when it returns `some j`. -/
theorem paraAParent_eq_some_spec {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    {i j : Fin order.length} (hi : IsBetaTile hord i β)
    (hpar : paraAParent hord hα hβ lam i hi = some j) :
    ∃ hj : IsBetaTile hord j β,
      order[j.1].2 < order[i.1].2 ∧
      (tileParallelogramA hord hα hβ lam i hi ∩
        tileParallelogramA hord hα hβ lam j hj).Nonempty ∧
      ∀ (q : Fin order.length) (hq : IsBetaTile hord q β),
        order[q.1].2 < order[i.1].2 →
        (tileParallelogramA hord hα hβ lam i hi ∩
          tileParallelogramA hord hα hβ lam q hq).Nonempty →
        order[q.1].2 ≤ order[j.1].2 := by
  classical
  unfold paraAParent at hpar
  dsimp only at hpar
  split_ifs at hpar with hne
  · have heq := Option.some.inj hpar
    subst heq
    have hspec := (Finset.exists_max_image _
      (fun j : Fin order.length ↦ order[j.1].2) hne).choose_spec
    have hmem := Finset.mem_filter.mp hspec.1
    have hj : IsBetaTile hord _ β := (mem_betaTiles_iff hord β _).mp hmem.1
    refine ⟨hj, hmem.2.1, ?_, fun q hq hqy hqint ↦ ?_⟩
    · rcases hmem.2.2 with ⟨_, hint⟩
      exact hint
    · exact hspec.2 q (Finset.mem_filter.mpr
        ⟨(mem_betaTiles_iff hord β q).mpr hq, hqy, hq, hqint⟩)

/-- Characterization of level-1 nodes (`paraAParent = none`). -/
theorem paraAParent_eq_none_iff {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    {i : Fin order.length} (hi : IsBetaTile hord i β) :
    paraAParent hord hα hβ lam i hi = none ↔
      ∀ (j : Fin order.length) (hj : IsBetaTile hord j β),
        order[j.1].2 < order[i.1].2 →
        Disjoint (tileParallelogramA hord hα hβ lam i hi)
          (tileParallelogramA hord hα hβ lam j hj) := by
  classical
  unfold paraAParent
  dsimp only
  split_ifs with hne
  · simp only [false_iff, not_forall]
    obtain ⟨j, hj_mem⟩ := hne
    have hm := Finset.mem_filter.mp hj_mem
    rcases hm.2.2 with ⟨hj, hint⟩
    exact ⟨j, hj, hm.2.1, Set.not_disjoint_iff_nonempty_inter.mpr hint⟩
  · simp only [true_iff]
    intro j hj hjy
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hint
    exact hne ⟨j, Finset.mem_filter.mpr
      ⟨(mem_betaTiles_iff hord β j).mpr hj, hjy, hj, hint⟩⟩

/-- The `Finset` of level-1 `β`-tile indices (`main.tex:428`). -/
noncomputable def levelOneBetaTiles {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ) :
    Finset (Fin order.length) := by
  classical
  exact (betaTiles hord β).filter fun i ↦
    ∃ hi : IsBetaTile hord i β, paraAParent hord hα hβ lam i hi = none

/-- Membership characterization for `levelOneBetaTiles`. -/
theorem mem_levelOneBetaTiles_iff {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α β : ℝ} (hα : 0 < α) (hβ : 3 + 2 * α ≤ β) (lam : ℝ)
    (i : Fin order.length) :
    i ∈ levelOneBetaTiles hord hα hβ lam ↔
      ∃ hi : IsBetaTile hord i β, paraAParent hord hα hβ lam i hi = none := by
  classical
  unfold levelOneBetaTiles
  simp [mem_betaTiles_iff]

/-- Every member of `levelOneBetaTiles` is a `β`-tile. -/
theorem isBetaTile_of_mem_levelOne {S : PointSet} {order : List (ℝ × ℝ)}
    {hord : IsSumOrder S order} {α β : ℝ} {hα : 0 < α} {hβ : 3 + 2 * α ≤ β} {lam : ℝ}
    {i : Fin order.length} (hi : i ∈ levelOneBetaTiles hord hα hβ lam) :
    IsBetaTile hord i β :=
  ((mem_levelOneBetaTiles_iff hord hα hβ lam i).mp hi).1

/-- Distinct level-1 `A`-parallelograms are pairwise disjoint (`main.tex:487`). -/
theorem levelOne_pairwise_disjoint {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β)
    {i j : Fin order.length}
    (hi_l1 : i ∈ levelOneBetaTiles hord hα hβ lam)
    (hj_l1 : j ∈ levelOneBetaTiles hord hα hβ lam)
    (hij : i ≠ j)
    (hi : IsBetaTile hord i β) (hj : IsBetaTile hord j β) :
    Disjoint (tileParallelogramA hord hα hβ lam i hi)
      (tileParallelogramA hord hα hβ lam j hj) := by
  have hi_none : paraAParent hord hα hβ lam i hi = none := by
    rcases (mem_levelOneBetaTiles_iff hord hα hβ lam i).mp hi_l1 with ⟨_, h⟩; exact h
  have hj_none : paraAParent hord hα hβ lam j hj = none := by
    rcases (mem_levelOneBetaTiles_iff hord hα hβ lam j).mp hj_l1 with ⟨_, h⟩; exact h
  rcases lt_trichotomy order[i.1].2 order[j.1].2 with hlt | heq | hgt
  · exact ((paraAParent_eq_none_iff hord hα hβ lam hj).mp hj_none i hi hlt).symm
  · exact tileParallelogramA_disjoint_of_eq_y hord hα hlamα hβ hi hj hij heq
  · exact (paraAParent_eq_none_iff hord hα hβ lam hi).mp hi_none j hj hgt

/-- **Lemma 3.3** (``, `main.tex:437-440`):
the total area of all level-1 `A_i`-parallelograms is at most
`(2 (1 + α)^2 + λ (2 + α)) / (2 (1 + α)^2)`. -/
theorem lemma_lb2 {S : PointSet} {order : List (ℝ × ℝ)}
    (hord : IsSumOrder S order) {α lam β : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hlamα : lam < α) (hβ : 3 + 2 * α ≤ β) :
    (∑ i ∈ (levelOneBetaTiles hord hα hβ lam).attach,
      (volume (tileParallelogramA hord hα hβ lam i.1
        (isBetaTile_of_mem_levelOne i.2))).toReal) ≤
      (2 * (1 + α) ^ 2 + lam * (2 + α)) / (2 * (1 + α) ^ 2) := by
  classical
  set L1 := levelOneBetaTiles hord hα hβ lam
  let Aset (i : { x // x ∈ L1 }) : Set (ℝ × ℝ) :=
    tileParallelogramA hord hα hβ lam i.1 (isBetaTile_of_mem_levelOne i.2)
  have hsub : (⋃ i : { x // x ∈ L1 }, Aset i) ⊆ boundingHexagon α lam :=
    iUnion_subset fun i ↦
      tileParallelogramA_subset_boundingHexagon hord hα hlam hlamα hβ i.1 _
  have hdisj : Pairwise (fun i j : { x // x ∈ L1 } ↦ Disjoint (Aset i) (Aset j)) :=
    fun i j hij ↦ levelOne_pairwise_disjoint hord hα hlamα hβ i.2 j.2
      (fun h ↦ hij (Subtype.ext h)) _ _
  have hmeas : ∀ i : { x // x ∈ L1 }, MeasurableSet (Aset i) :=
    fun i ↦ measurableSet_parallelogramA _ _ _
  have hvol_union : volume (⋃ i : { x // x ∈ L1 }, Aset i) = ∑ i ∈ L1.attach, volume (Aset i) := by
    rw [measure_iUnion hdisj hmeas, tsum_fintype]
    rfl
  have hhex_fin : volume (boundingHexagon α lam) ≠ ⊤ := by
    rw [volume_boundingHexagon_eq_ofReal hα hlam hlamα]
    exact ENNReal.ofReal_ne_top
  have hle_enn : ∑ i ∈ L1.attach, volume (Aset i) ≤ volume (boundingHexagon α lam) := by
    rw [← hvol_union]
    exact measure_mono hsub
  have hfin_each : ∀ i ∈ L1.attach, volume (Aset i) ≠ ⊤ := fun i hi ↦
    ne_top_of_le_ne_top hhex_fin
      (le_trans (Finset.single_le_sum (f := fun j ↦ volume (Aset j)) (fun _ _ ↦ bot_le) hi) hle_enn)
  calc (∑ i ∈ L1.attach, (volume (Aset i)).toReal)
      = (∑ i ∈ L1.attach, volume (Aset i)).toReal := (ENNReal.toReal_sum hfin_each).symm
    _ ≤ (volume (boundingHexagon α lam)).toReal := ENNReal.toReal_mono hhex_fin hle_enn
    _ = (2 * (1 + α) ^ 2 + lam * (2 + α)) / (2 * (1 + α) ^ 2) :=
        volume_boundingHexagon hα hlam hlamα

end

end Papers.arxiv_2102_05747
