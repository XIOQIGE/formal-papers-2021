module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Cheng, Sidharth Jaggi, Qiaoqiao Zhou,
   "Generalized Group Testing", arXiv:2102.10256, https://arxiv.org/abs/2102.10256, DOI:
   https://doi.org/10.1109/tit.2022.3218174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_10256.SaddlePoint

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Generalized Group Testing: Interior Saddle-Point Existence and Amortization

Preliminary interior saddle-point existence bound via local monomial integrals and the Mean Value
Theorem, together with subinterval amortization eliminating endpoint distortion factors.

## Main declarations

- **Preliminary interior existence**: `exists_reqTestsUpper_le_pre`.
- **Subinterval amortization and interior existence**: `subintervalCount`, `subintervalPoint`,
  `subintervalAlpha`, `subintervalAlpha_ge`, `subintervalEndpointRatio_le`,
  `exists_subintervalSlope_ge`, `exists_reqTestsUpper_le`.

## Source correspondence

In `arXiv:2102.10256`:
- `\label{lem:existence_pre}`, `\eqref{eq:existence_pre}` (`lem_existence.tex`,
  `lem_existence_pre.tex`): `exists_reqTestsUpper_le_pre`.
- `\label{lem:exi:alp}`, `\eqref{eq:existence_interval_d}` (`lem_existence.tex`,
  `lem_existence_final.tex`): `subintervalAlpha_ge`, `subintervalEndpointRatio_le`,
  `exists_subintervalSlope_ge`, `exists_reqTestsUpper_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2102_10256

/-! ### Preliminary interior existence bound -/

private lemma choose_pred_mul_eq {d j : ℕ} (hd : 1 ≤ d) (hj : j ≤ d) :
    ((d - 1).choose j : ℝ) * d = (d.choose j : ℝ) * ((d - j : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hj with hjd_eq | hlt
  · subst hjd_eq; simp [Nat.choose_eq_zero_of_lt (by omega : j - 1 < j)]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    simp only [Nat.add_sub_cancel]
    have hnat : m.choose j * (m + 1) = (m + 1).choose j * (m + 1 - j) := by
      have h1 : m.choose (j + 1) * (j + 1) = m.choose j * (m - j) :=
        Nat.choose_succ_right_eq m j
      have h2 : (m + 1).choose (j + 1) * (j + 1) = (m + 1).choose j * (m + 1 - j) :=
        Nat.choose_succ_right_eq (m + 1) j
      have h3 : (m + 1).choose (j + 1) = m.choose j + m.choose (j + 1) :=
        Nat.choose_succ_succ m j
      calc m.choose j * (m + 1) = m.choose j * (m - j) + m.choose j * (j + 1) := by
              have : m + 1 = (m - j) + (j + 1) := by omega
              rw [this, Nat.mul_add]
        _ = m.choose (j + 1) * (j + 1) + m.choose j * (j + 1) := by rw [h1]
        _ = (m.choose j + m.choose (j + 1)) * (j + 1) := by ring
        _ = (m + 1).choose (j + 1) * (j + 1) := by rw [h3]
        _ = (m + 1).choose j * (m + 1 - j) := h2
    exact_mod_cast hnat

private lemma continuous_finset_sum_fun {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert k s' hk ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert k s', g i x) = fun x ↦ g k x + ∑ i ∈ s', g i x := by
      ext x; exact Finset.sum_insert hk
    rw [hrew]
    exact (hg k (Finset.mem_insert_self k s')).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_cont {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) (a b : ℝ) :
    (∫ x in a..b, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s' hk ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert k s', g i x) = fun x ↦ g k x + ∑ i ∈ s', g i x := by
      ext x; exact Finset.sum_insert hk
    have hcont_rest := continuous_finset_sum_fun s' g
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [hrew, intervalIntegral.integral_add
      ((hg k (Finset.mem_insert_self k s')).intervalIntegrable a b)
      (hcont_rest.intervalIntegrable a b),
      Finset.sum_insert hk, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma numerical_const_1253_39 :
    (3606 / 100 : ℝ) * 2 * (Real.exp 1) ^ 4 / Real.pi ≤ 125339 / 100 := by
  have hexp : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hexp4 : (Real.exp 1) ^ 4 ≤ (27182818286 / 10000000000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_nonneg 1) hexp.le 4
  have hnum : (3606 / 100 : ℝ) * 2 * (Real.exp 1) ^ 4 ≤
      (3606 / 100 : ℝ) * 2 * (27182818286 / 10000000000 : ℝ) ^ 4 := by linarith
  calc (3606 / 100 : ℝ) * 2 * (Real.exp 1) ^ 4 / Real.pi
      ≤ ((3606 / 100 : ℝ) * 2 * (27182818286 / 10000000000 : ℝ) ^ 4) / (3141592 / 1000000) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hpi.le
    _ ≤ 125339 / 100 := by norm_num

/-- Preliminary interior existence bound on `[L'/d, U'/d]` via saddle-point integration and MVT. -/
theorem exists_reqTestsUpper_le_pre {f : ℕ → ℝ} {n d L' U' : ℕ} {ε : ℝ}
    (hd : 3 ≤ d) (hn : 1 ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hL : 1 ≤ L') (hLU : L' < U') (hUd : U' ≤ d - 1) (hfLU : f L' < f U') :
    let α := (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
    ∃ qStar ∈ Set.Ioo ((L' : ℝ) / d) ((U' : ℝ) / d),
      reqTestsUpper f n d ε qStar ≤
        125339 / 100 * (((d : ℝ) - L') * U') / (α ^ 2 * ((d : ℝ) - U') * L') *
          (((U' : ℝ) - L') / (f U' - f L')) ^ 2 * d * Real.logb 2 (2 * (n : ℝ) / ε) := by
  intro α
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < L' := Nat.cast_pos.mpr (by omega)
  have hU_pos : (0 : ℝ) < U' := Nat.cast_pos.mpr (by omega)
  have hU_sub_pos : (0 : ℝ) < (d : ℝ) - U' := by
    have h1 : ((U' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h1; linarith
  have hL_sub_pos : (0 : ℝ) < (d : ℝ) - L' := by
    linarith [show (L' : ℝ) < U' from Nat.cast_lt.mpr hLU]
  have hLU_sub_pos : (0 : ℝ) < (U' : ℝ) - L' := sub_pos.mpr (Nat.cast_lt.mpr hLU)
  have hf_sub_pos : 0 < f U' - f L' := sub_pos.mpr hfLU
  have hf_lt : f 0 < f d :=
    lt_of_le_of_lt (hf_mono (Nat.zero_le L')) (lt_of_lt_of_le hfLU (hf_mono (by omega)))
  have hα_pos : 0 < α := by
    dsimp [α]; exact mul_pos (by norm_num) (lt_min hLU_sub_pos
      (lt_min (Real.sqrt_pos.mpr hL_pos) (Real.sqrt_pos.mpr hU_sub_pos)))
  have hLU_div_le : (L' : ℝ) / d ≤ (U' : ℝ) / d :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hLU.le) hd_pos.le
  let c₀ : ℝ :=
    Real.sqrt (Real.pi * α ^ 2 * ((d : ℝ) - U') / (2 * (Real.exp 1) ^ 4 * U' * d ^ 3))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hint_ge : c₀ * (f U' - f L') ≤
      ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), itemInclSensitivity f d q := by
    have hpt : ∀ q ∈ Set.Icc ((L' : ℝ) / d) ((U' : ℝ) / d),
        ∑ j ∈ Finset.Ico L' U',
          ((d - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (d - j) * (f (j + 1) - f j) ≤
          itemInclSensitivity f d q := by
      intro q hq
      have hq0 : 0 ≤ q := (div_nonneg (Nat.cast_nonneg _) hd_pos.le).trans hq.1
      have hq1 : q ≤ 1 := hq.2.trans ((div_le_one hd_pos).mpr (Nat.cast_le.mpr (by omega)))
      rw [itemInclSensitivity_eq_sum f (by omega : 1 ≤ d) q]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ ?_)
      · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
          (pow_nonneg (sub_nonneg.mpr hq1) _)) (sub_nonneg.mpr (hf_mono (Nat.le_succ j)))
    have hint1 : ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d),
        ∑ j ∈ Finset.Ico L' U',
          ((d - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (d - j) * (f (j + 1) - f j) ≤
        ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), itemInclSensitivity f d q :=
      intervalIntegral.integral_mono_on hLU_div_le
        (Continuous.intervalIntegrable (by fun_prop) ((L' : ℝ) / d) ((U' : ℝ) / d))
        ((continuous_itemInclSensitivity f d).intervalIntegrable _ _) hpt
    have hint_sum : ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d),
        ∑ j ∈ Finset.Ico L' U',
          ((d - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (d - j) * (f (j + 1) - f j) =
        ∑ j ∈ Finset.Ico L' U',
          ((d - 1).choose j : ℝ) * (f (j + 1) - f j) *
            ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), q ^ j * (1 - q) ^ (d - j) := by
      rw [integral_finset_sum_cont (Finset.Ico L' U') _ (fun _ _ ↦ by fun_prop)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrew :
          (fun q : ℝ ↦ ((d - 1).choose j : ℝ) * q ^ j * (1 - q) ^ (d - j) * (f (j + 1) - f j)) =
          fun q : ℝ ↦
            (((d - 1).choose j : ℝ) * (f (j + 1) - f j)) * (q ^ j * (1 - q) ^ (d - j)) := by
        ext q; ring
      rw [hrew, intervalIntegral.integral_const_mul]
    have hterm_ge : ∀ j ∈ Finset.Ico L' U',
        c₀ * (f (j + 1) - f j) ≤
          ((d - 1).choose j : ℝ) * (f (j + 1) - f j) *
            ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), q ^ j * (1 - q) ^ (d - j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hjIcc : j ∈ Finset.Icc L' U' := Finset.mem_Icc.mpr ⟨hj.1, hj.2.le⟩
      have hj0 : 1 ≤ j := by omega
      have hjd : j ≤ d - 1 := by omega
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hk_eq : ((d - j : ℕ) : ℝ) = (d : ℝ) - j := Nat.cast_sub (by omega)
      have hk_pos : (0 : ℝ) < ((d - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hch : ((d - 1).choose j : ℝ) = (((d - j : ℕ) : ℝ) / d) * (d.choose j : ℝ) := by
        have hc := choose_pred_mul_eq (by omega : 1 ≤ d) (by omega : j ≤ d)
        rw [div_mul_eq_mul_div, eq_div_iff hd_pos.ne']; linarith [hc]
      have hfactor : c₀ ≤ ((d - 1).choose j : ℝ) *
          (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) * (α / (2 * d))) := by
        have hst := (binomial_saddle_bounds hj0 hjd).1
        have hfac_eq : (((d - j : ℕ) : ℝ) / d) *
            (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 *
              Real.sqrt ((d : ℝ) / ((j : ℝ) * ((d - j : ℕ) : ℝ)))) * (α / (2 * d)) =
            Real.sqrt
              (Real.pi * α ^ 2 * ((d - j : ℕ) : ℝ) / (2 * (Real.exp 1) ^ 4 * j * d ^ 3)) := by
          have hlhs_nonneg : 0 ≤ (((d - j : ℕ) : ℝ) / d) *
              (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 *
                Real.sqrt ((d : ℝ) / ((j : ℝ) * ((d - j : ℕ) : ℝ)))) * (α / (2 * d)) := by
            positivity
          rw [← Real.sqrt_sq hlhs_nonneg]
          congr 1
          rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, div_pow,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have hne : (d : ℝ) * (j : ℝ) * ((d - j : ℕ) : ℝ) * (Real.exp 1) ≠ 0 := by positivity
          field_simp [hne]
        have hmono_j : Real.pi * α ^ 2 * ((d : ℝ) - U') / (2 * (Real.exp 1) ^ 4 * U' * d ^ 3) ≤
            Real.pi * α ^ 2 * ((d - j : ℕ) : ℝ) / (2 * (Real.exp 1) ^ 4 * j * d ^ 3) := by
          rw [hk_eq]
          have hd_sub_j_nonneg : 0 ≤ (d : ℝ) - j := by
            linarith [show (j : ℝ) ≤ U' from Nat.cast_le.mpr hj.2.le]
          have hnum_le : Real.pi * α ^ 2 * ((d : ℝ) - U') ≤
              Real.pi * α ^ 2 * ((d : ℝ) - j) :=
            mul_le_mul_of_nonneg_left (by linarith [show (j : ℝ) ≤ U' from Nat.cast_le.mpr hj.2.le])
              (by positivity)
          have hden_le : 2 * (Real.exp 1) ^ 4 * j * d ^ 3 ≤
              2 * (Real.exp 1) ^ 4 * U' * d ^ 3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj.2.le) (by positivity)) (by positivity)
          exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
        calc c₀ ≤ Real.sqrt (Real.pi * α ^ 2 * ((d - j : ℕ) : ℝ) /
              (2 * (Real.exp 1) ^ 4 * j * d ^ 3)) := Real.sqrt_le_sqrt hmono_j
          _ = (((d - j : ℕ) : ℝ) / d) *
                (Real.sqrt (2 * Real.pi) / (Real.exp 1) ^ 2 *
                  Real.sqrt ((d : ℝ) / ((j : ℝ) * ((d - j : ℕ) : ℝ)))) * (α / (2 * d)) :=
              hfac_eq.symm
          _ ≤ (((d - j : ℕ) : ℝ) / d) *
                ((d.choose j : ℝ) * ((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j)) *
                (α / (2 * d)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hst (by positivity)) (by positivity)
          _ = ((d - 1).choose j : ℝ) *
                (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) * (α / (2 * d))) := by
              rw [hch]; ring
      calc c₀ * (f (j + 1) - f j)
          ≤ ((d - 1).choose j : ℝ) *
              (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) * (α / (2 * d))) *
              (f (j + 1) - f j) :=
            mul_le_mul_of_nonneg_right hfactor (sub_nonneg.mpr (hf_mono (Nat.le_succ j)))
        _ = ((d - 1).choose j : ℝ) * (f (j + 1) - f j) *
              (((j : ℝ) / d) ^ j * (((d - j : ℕ) : ℝ) / d) ^ (d - j) * (α / (2 * d))) := by ring
        _ ≤ ((d - 1).choose j : ℝ) * (f (j + 1) - f j) *
              ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), q ^ j * (1 - q) ^ (d - j) :=
            mul_le_mul_of_nonneg_left (integral_monomial_Icc_ge hd hL hLU hUd hjIcc)
              (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hf_mono (Nat.le_succ j))))
    calc c₀ * (f U' - f L') = ∑ j ∈ Finset.Ico L' U', c₀ * (f (j + 1) - f j) := by
          rw [← Finset.mul_sum, Finset.sum_Ico_sub f hLU.le]
      _ ≤ ∑ j ∈ Finset.Ico L' U', ((d - 1).choose j : ℝ) * (f (j + 1) - f j) *
            ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), q ^ j * (1 - q) ^ (d - j) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∫ q in ((L' : ℝ) / d)..((U' : ℝ) / d), itemInclSensitivity f d q := by
          rw [← hint_sum]; exact hint1
  let F : ℝ → ℝ := fun q ↦ ∫ t in ((L' : ℝ) / d)..q, itemInclSensitivity f d t
  have hF_deriv : ∀ q, HasDerivAt F (itemInclSensitivity f d q) q := fun q ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_itemInclSensitivity f d).intervalIntegrable _ _)
      ((continuous_itemInclSensitivity f d).stronglyMeasurableAtFilter _ _)
      (continuous_itemInclSensitivity f d).continuousAt
  obtain ⟨qStar, hqStar_mem, hqStar_eq⟩ := exists_hasDerivAt_eq_slope (f := F)
    (f' := itemInclSensitivity f d) (div_lt_div_of_pos_right (Nat.cast_lt.mpr hLU) hd_pos)
    (fun q _ ↦ (hF_deriv q).continuousAt.continuousWithinAt) (fun q _ ↦ hF_deriv q)
  have hqStar_Ioo : qStar ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hd_pos.le) hqStar_mem.1,
      lt_of_lt_of_le hqStar_mem.2 ((div_le_one hd_pos).mpr (Nat.cast_le.mpr (by omega)))⟩
  have hΔ_ge : c₀ * (f U' - f L') / (((U' : ℝ) - L') / d) ≤ itemInclSensitivity f d qStar := by
    rw [hqStar_eq]
    have hFL : F ((L' : ℝ) / d) = 0 := intervalIntegral.integral_same
    rw [hFL, sub_zero, show (U' : ℝ) / d - (L' : ℝ) / d = ((U' : ℝ) - L') / d by ring]
    exact div_le_div_of_nonneg_right hint_ge (by positivity)
  have hΔ_pos : 0 < itemInclSensitivity f d qStar :=
    lt_of_lt_of_le (by positivity) hΔ_ge
  have hΔ_sq : c₀ ^ 2 * ((f U' - f L') / (((U' : ℝ) - L') / d)) ^ 2 ≤
      (itemInclSensitivity f d qStar) ^ 2 := by
    have hrew : c₀ * (f U' - f L') / (((U' : ℝ) - L') / d) =
        c₀ * ((f U' - f L') / (((U' : ℝ) - L') / d)) := by ring
    rw [hrew] at hΔ_ge
    calc c₀ ^ 2 * ((f U' - f L') / (((U' : ℝ) - L') / d)) ^ 2 =
          (c₀ * ((f U' - f L') / (((U' : ℝ) - L') / d))) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ (itemInclSensitivity f d qStar) ^ 2 := pow_le_pow_left₀ (by positivity) hΔ_ge 2
  have hq_ratio : (1 - qStar) / qStar ≤ ((d : ℝ) - L') / L' := by
    have hq_gt : (L' : ℝ) / d < qStar := hqStar_mem.1
    have hq_pos : 0 < qStar := hqStar_Ioo.1
    have h1q : 1 - qStar ≤ ((d : ℝ) - L') / d := by
      have : 1 - (L' : ℝ) / d = ((d : ℝ) - L') / d := by field_simp [hd_pos.ne']
      linarith
    calc (1 - qStar) / qStar ≤ (((d : ℝ) - L') / d) / ((L' : ℝ) / d) :=
          div_le_div₀ (by positivity) h1q (by positivity) hq_gt.le
      _ = ((d : ℝ) - L') / L' := by field_simp [hd_pos.ne', hL_pos.ne']
  have hlog_pos : 0 < Real.logb 2 (2 * (n : ℝ) / ε) := by
    refine Real.logb_pos (by norm_num) ?_
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [one_lt_div hε.1]; linarith [hε.2]
  refine ⟨qStar, hqStar_mem, ?_⟩
  refine (reqTestsUpper_le_3606 (by omega) hn hf_mono hf_mem hf_lt hε hqStar_Ioo).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
  have halg : (3606 / 100 : ℝ) * (((d : ℝ) - L') / L') /
      (c₀ ^ 2 * ((f U' - f L') / (((U' : ℝ) - L') / d)) ^ 2) =
      ((3606 / 100 : ℝ) * 2 * (Real.exp 1) ^ 4 / Real.pi) *
        (((d : ℝ) - L') * U') / (α ^ 2 * ((d : ℝ) - U') * L') *
        (((U' : ℝ) - L') / (f U' - f L')) ^ 2 * d := by
    dsimp [c₀]
    rw [Real.sq_sqrt (by positivity), div_pow, div_pow]
    have hne : Real.pi * α ^ 2 * ((d : ℝ) - U') * (Real.exp 1) * U' * (d : ℝ) * L' *
        (f U' - f L') * ((U' : ℝ) - L') ≠ 0 := by positivity
    field_simp [hne]
  calc (3606 / 100 : ℝ) * (1 - qStar) / (qStar * (itemInclSensitivity f d qStar) ^ 2)
      = ((3606 / 100 : ℝ) * ((1 - qStar) / qStar)) / (itemInclSensitivity f d qStar) ^ 2 := by
        ring
    _ ≤ ((3606 / 100 : ℝ) * (((d : ℝ) - L') / L')) /
          (c₀ ^ 2 * ((f U' - f L') / (((U' : ℝ) - L') / d)) ^ 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hq_ratio (by norm_num)) (by positivity) hΔ_sq
    _ = ((3606 / 100 : ℝ) * 2 * (Real.exp 1) ^ 4 / Real.pi) *
          (((d : ℝ) - L') * U') / (α ^ 2 * ((d : ℝ) - U') * L') *
          (((U' : ℝ) - L') / (f U' - f L')) ^ 2 * d := halg
    _ ≤ 125339 / 100 * (((d : ℝ) - L') * U') / (α ^ 2 * ((d : ℝ) - U') * L') *
          (((U' : ℝ) - L') / (f U' - f L')) ^ 2 * d := by
        have hpos_rest : 0 ≤ (((d : ℝ) - L') * U') / (α ^ 2 * ((d : ℝ) - U') * L') *
            (((U' : ℝ) - L') / (f U' - f L')) ^ 2 * d := by positivity
        calc ((3606 / 100 : ℝ) * 2 * (Real.exp 1) ^ 4 / Real.pi) *
              (((d : ℝ) - L') * U') / (α ^ 2 * ((d : ℝ) - U') * L') *
              (((U' : ℝ) - L') / (f U' - f L')) ^ 2 * d
            = ((3606 / 100 : ℝ) * 2 * (Real.exp 1) ^ 4 / Real.pi) *
                ((((d : ℝ) - L') * U') / (α ^ 2 * ((d : ℝ) - U') * L') *
                  (((U' : ℝ) - L') / (f U' - f L')) ^ 2 * d) := by ring
          _ ≤ (125339 / 100 : ℝ) *
                ((((d : ℝ) - L') * U') / (α ^ 2 * ((d : ℝ) - U') * L') *
                  (((U' : ℝ) - L') / (f U' - f L')) ^ 2 * d) :=
              mul_le_mul_of_nonneg_right numerical_const_1253_39 hpos_rest
          _ = 125339 / 100 * (((d : ℝ) - L') * U') / (α ^ 2 * ((d : ℝ) - U') * L') *
                (((U' : ℝ) - L') / (f U' - f L')) ^ 2 * d := by ring

/-! ### Subinterval amortization and interior existence -/

/-- Number of amortized subintervals `τ := ⌊(U' - L') / ⌈2α⌉⌋` in Proposition `prop:existence`. -/
@[expose] def subintervalCount (d L' U' : ℕ) : ℕ :=
  let α := (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
  Nat.floor (((U' : ℝ) - L') / (Nat.ceil (2 * α) : ℝ))

lemma subintervalCount_def (d L' U' : ℕ) : subintervalCount d L' U' =
    let α := (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
    Nat.floor (((U' : ℝ) - L') / (Nat.ceil (2 * α) : ℝ)) := rfl

/-- Endpoint `σ_i` of the `i`-th amortized subinterval in `[L', U']`. -/
@[expose] def subintervalPoint (d L' U' i : ℕ) : ℕ :=
  let α := (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
  if i < subintervalCount d L' U' then L' + i * Nat.ceil (2 * α) else U'

lemma subintervalPoint_def (d L' U' i : ℕ) : subintervalPoint d L' U' i =
    let α := (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
    if i < subintervalCount d L' U' then L' + i * Nat.ceil (2 * α) else U' := rfl

/-- Local saddle-point width `α_i` on `[σ_i, σ_{i+1}]`. -/
@[expose] def subintervalAlpha (d L' U' i : ℕ) : ℝ :=
  let s0 := subintervalPoint d L' U' i
  let s1 := subintervalPoint d L' U' (i + 1)
  (1 / 2 : ℝ) * min ((s1 : ℝ) - s0) (min (Real.sqrt s0) (Real.sqrt ((d : ℝ) - s1)))

lemma subintervalAlpha_def (d L' U' i : ℕ) : subintervalAlpha d L' U' i =
    let s0 := subintervalPoint d L' U' i
    let s1 := subintervalPoint d L' U' (i + 1)
    (1 / 2 : ℝ) * min ((s1 : ℝ) - s0) (min (Real.sqrt s0) (Real.sqrt ((d : ℝ) - s1))) := rfl

private lemma min_eq_right_of_lt {a b : ℝ} (h : min a b < a) : min a b = b :=
  min_eq_right (le_of_not_ge fun hba ↦ lt_irrefl a (h.trans_le' (min_eq_left hba).ge))

private lemma subinterval_min_lt {d L' U' : ℕ}
    (hcase : (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) <
      ((U' : ℝ) - L') / 2) :
    min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) < (U' : ℝ) - L' := by
  linarith only [hcase]

private lemma subinterval_step_bounds {d L' U' : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L') (hUd : U' ≤ d - 1)
    (hcase : (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) <
      ((U' : ℝ) - L') / 2) :
    let α := (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
    let s := Nat.ceil (2 * α)
    1 ≤ 2 * α ∧ 1 ≤ s ∧ (s : ℝ) < 2 * α + 1 ∧ s ≤ U' - L' ∧
      1 ≤ subintervalCount d L' U' ∧ subintervalCount d L' U' * s ≤ U' - L' ∧
      U' - L' < (subintervalCount d L' U' + 1) * s := by
  intro α s
  have hL1 : (1 : ℝ) ≤ L' := Nat.one_le_cast.mpr hL
  have hU1 : (1 : ℝ) ≤ (d : ℝ) - U' := by
    have h1 : ((U' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h1; linarith only [h1]
  have hmin_lt := subinterval_min_lt hcase
  have hmin_eq : min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) =
      min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) := min_eq_right_of_lt hmin_lt
  have h2α_ge1 : 1 ≤ 2 * α := by
    have h1 : 1 ≤ Real.sqrt L' := by
      rw [Real.le_sqrt (by norm_num) (by linarith only [hL1])]; linarith only [hL1]
    have h2 : 1 ≤ Real.sqrt ((d : ℝ) - U') := by
      rw [Real.le_sqrt (by norm_num) (by linarith only [hU1])]; linarith only [hU1]
    dsimp [α]; rw [hmin_eq]; linarith [le_min h1 h2]
  have hs_ge1 : 1 ≤ s :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith only [h2α_ge1])).ne'
  have hs_lt : (s : ℝ) < 2 * α + 1 := Nat.ceil_lt_add_one (by linarith only [h2α_ge1])
  have hmin_right_lt : min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) < (U' : ℝ) - L' :=
    hmin_eq ▸ hmin_lt
  have h2α_eq : 2 * α = min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) := by
    dsimp [α]; rw [hmin_eq]; ring
  have hUL_pos : (0 : ℝ) < (U' : ℝ) - L' := by linarith only [h2α_ge1, h2α_eq, hmin_right_lt]
  have hLU_real : (L' : ℝ) ≤ (U' : ℝ) := by linarith only [hUL_pos]
  have hLU : L' ≤ U' := Nat.cast_le.mp hLU_real
  have hs_le_UL : s ≤ U' - L' := by
    have h2α_le : 2 * α ≤ ((U' - L' : ℕ) : ℝ) := by
      rw [Nat.cast_sub hLU]; linarith only [h2α_eq, hmin_right_lt]
    exact Nat.ceil_le.mpr h2α_le
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_ge1
  have hτ_ge1 : 1 ≤ subintervalCount d L' U' := by
    rw [subintervalCount_def]; dsimp only
    rw [Nat.one_le_floor_iff, le_div_iff₀ hs_pos, one_mul]
    have hcast : ((s : ℕ) : ℝ) ≤ ((U' - L' : ℕ) : ℝ) := Nat.cast_le.mpr hs_le_UL
    rwa [Nat.cast_sub hLU] at hcast
  have hτ_mul_le : subintervalCount d L' U' * s ≤ U' - L' := by
    have hfl : (subintervalCount d L' U' : ℝ) ≤ ((U' : ℝ) - L') / (s : ℝ) := by
      rw [subintervalCount_def]; exact Nat.floor_le (by positivity)
    have hmul : ((subintervalCount d L' U' * s : ℕ) : ℝ) ≤ ((U' - L' : ℕ) : ℝ) := by
      push_cast; rw [Nat.cast_sub hLU]; exact (le_div_iff₀ hs_pos).mp hfl
    exact Nat.cast_le.mp hmul
  have hτ_mul_gt : U' - L' < (subintervalCount d L' U' + 1) * s := by
    have hfl : ((U' : ℝ) - L') / (s : ℝ) < (subintervalCount d L' U' : ℝ) + 1 := by
      rw [subintervalCount_def]; exact Nat.lt_floor_add_one _
    have hmul : ((U' - L' : ℕ) : ℝ) < (((subintervalCount d L' U' + 1) * s : ℕ) : ℝ) := by
      push_cast; rw [Nat.cast_sub hLU]; exact (div_lt_iff₀ hs_pos).mp hfl
    exact Nat.cast_lt.mp hmul
  exact ⟨h2α_ge1, hs_ge1, hs_lt, hs_le_UL, hτ_ge1, hτ_mul_le, hτ_mul_gt⟩

private lemma subintervalPoint_order {d L' U' i : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L') (hUd : U' ≤ d - 1)
    (hcase : (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) <
      ((U' : ℝ) - L') / 2)
    (hi : i < subintervalCount d L' U') :
    L' ≤ subintervalPoint d L' U' i ∧
      subintervalPoint d L' U' i < subintervalPoint d L' U' (i + 1) ∧
      subintervalPoint d L' U' (i + 1) ≤ U' := by
  obtain ⟨_, hs_ge1, _, _, _, hτ_mul_le, _⟩ := subinterval_step_bounds hd hL hUd hcase
  dsimp only [subintervalPoint]
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
  split_ifs with hi1
  · have hmul := (Nat.mul_le_mul_right _ (by omega : i + 1 ≤ subintervalCount d L' U')).trans
      hτ_mul_le
    rw [Nat.add_mul, one_mul] at hmul ⊢
    exact ⟨by omega, by omega, by omega⟩
  · have hi_eq : i + 1 = subintervalCount d L' U' := by omega
    have hmul := hτ_mul_le
    rw [← hi_eq, Nat.add_mul, one_mul] at hmul
    exact ⟨by omega, by omega, le_rfl⟩

/-- Local amortized width lower bound `α_i ≥ α` for every `i < τ`. -/
theorem subintervalAlpha_ge {d L' U' i : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L') (hUd : U' ≤ d - 1)
    (hcase : (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) <
      ((U' : ℝ) - L') / 2)
    (hi : i < subintervalCount d L' U') :
    (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) ≤
      subintervalAlpha d L' U' i := by
  obtain ⟨hL_le, hs_lt, hs_le_U⟩ := subintervalPoint_order hd hL hUd hcase hi
  obtain ⟨_, _, _, _, _, hτ_mul_le, _⟩ := subinterval_step_bounds hd hL hUd hcase
  have hstep : Nat.ceil (2 * ((1 / 2 : ℝ) * min ((U' : ℝ) - L')
      (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))))) ≤
      subintervalPoint d L' U' (i + 1) - subintervalPoint d L' U' i := by
    dsimp only [subintervalPoint]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
    split_ifs with hi1
    · rw [Nat.add_mul, one_mul]; omega
    · have hi_eq : i + 1 = subintervalCount d L' U' := by omega
      have hmul := hτ_mul_le
      rw [← hi_eq, Nat.add_mul, one_mul] at hmul; omega
  set α := (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
  have hdiff :
      (2 * α : ℝ) ≤ (subintervalPoint d L' U' (i + 1) : ℝ) - subintervalPoint d L' U' i := by
    have h1 : (Nat.ceil (2 * α) : ℝ) ≤
        ((subintervalPoint d L' U' (i + 1) - subintervalPoint d L' U' i : ℕ) : ℝ) :=
      Nat.cast_le.mpr hstep
    rw [Nat.cast_sub hs_lt.le] at h1
    exact (Nat.le_ceil (2 * α)).trans h1
  have hsq1 : Real.sqrt L' ≤ Real.sqrt (subintervalPoint d L' U' i) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hL_le)
  have hs1_real : (subintervalPoint d L' U' (i + 1) : ℝ) ≤ U' := Nat.cast_le.mpr hs_le_U
  have hsq2 : Real.sqrt ((d : ℝ) - U') ≤ Real.sqrt ((d : ℝ) - subintervalPoint d L' U' (i + 1)) :=
    Real.sqrt_le_sqrt (by linarith only [hs1_real])
  have hmin1 : min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) ≤
      min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) := min_le_right _ _
  rw [subintervalAlpha_def]
  have hmin2 : min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) ≤
      min (Real.sqrt (subintervalPoint d L' U' i))
        (Real.sqrt ((d : ℝ) - subintervalPoint d L' U' (i + 1))) :=
    le_min ((min_le_left _ _).trans hsq1) ((min_le_right _ _).trans hsq2)
  have hmin3 : 2 * α ≤ min ((subintervalPoint d L' U' (i + 1) : ℝ) - subintervalPoint d L' U' i)
      (min (Real.sqrt (subintervalPoint d L' U' i))
        (Real.sqrt ((d : ℝ) - subintervalPoint d L' U' (i + 1)))) :=
    le_min hdiff (by dsimp [α]; linarith only [hmin1, hmin2])
  linarith only [hmin3]

/-- Amortized endpoint ratio bound `(d - σ_i) * σ_{i+1} / ((d - σ_{i+1}) * σ_i) ≤ 25`. -/
theorem subintervalEndpointRatio_le {d L' U' i : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L') (hUd : U' ≤ d - 1)
    (hcase : (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) <
      ((U' : ℝ) - L') / 2)
    (hi : i < subintervalCount d L' U') :
    let s0 := subintervalPoint d L' U' i
    let s1 := subintervalPoint d L' U' (i + 1)
    (((d : ℝ) - s0) * s1) / (((d : ℝ) - s1) * s0) ≤ 25 := by
  intro s0 s1
  obtain ⟨hL_le, hs_lt, hs_le_U⟩ := subintervalPoint_order hd hL hUd hcase hi
  obtain ⟨h2α_ge1, _, hs_lt_add, _, _, _, hτ_mul_gt⟩ := subinterval_step_bounds hd hL hUd hcase
  have hstep_le : s1 - s0 ≤ 2 * Nat.ceil (2 * ((1 / 2 : ℝ) * min ((U' : ℝ) - L')
      (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))))) := by
    dsimp only [s0, s1, subintervalPoint]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
    split_ifs with hi1
    · rw [Nat.add_mul, one_mul]; omega
    · have hi_eq : i + 1 = subintervalCount d L' U' := by omega
      have hgt := hτ_mul_gt
      have hsub1 : subintervalCount d L' U' + 1 = i + 2 := by omega
      rw [hsub1, Nat.add_mul] at hgt; omega
  set α := (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
  have hdiff_le : (s1 : ℝ) - s0 ≤ 4 * Real.sqrt s0 ∧
      (s1 : ℝ) - s0 ≤ 4 * Real.sqrt ((d : ℝ) - s1) := by
    have hcast : ((s1 - s0 : ℕ) : ℝ) ≤ ((2 * Nat.ceil (2 * α) : ℕ) : ℝ) := Nat.cast_le.mpr hstep_le
    rw [Nat.cast_sub hs_lt.le, Nat.cast_mul, Nat.cast_ofNat] at hcast
    have h8α : (s1 : ℝ) - s0 ≤ 8 * α := by linarith only [hcast, hs_lt_add, h2α_ge1]
    have hmin_lt := subinterval_min_lt hcase
    have hmin_eq : min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) =
        min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) := min_eq_right_of_lt hmin_lt
    have hsq0 : Real.sqrt L' ≤ Real.sqrt s0 := Real.sqrt_le_sqrt (Nat.cast_le.mpr hL_le)
    have hs1_real : (s1 : ℝ) ≤ U' := Nat.cast_le.mpr hs_le_U
    have hsq1 : Real.sqrt ((d : ℝ) - U') ≤ Real.sqrt ((d : ℝ) - s1) :=
      Real.sqrt_le_sqrt (by linarith only [hs1_real])
    have hα_le1 : 2 * α ≤ Real.sqrt s0 := by
      have h1 : 2 * α = min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) := by
        dsimp [α]; rw [hmin_eq]; ring
      rw [h1]; exact (min_le_left _ _).trans hsq0
    have hα_le2 : 2 * α ≤ Real.sqrt ((d : ℝ) - s1) := by
      have h1 : 2 * α = min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) := by
        dsimp [α]; rw [hmin_eq]; ring
      rw [h1]; exact (min_le_right _ _).trans hsq1
    exact ⟨by linarith only [h8α, hα_le1], by linarith only [h8α, hα_le2]⟩
  have hs0_ge1 : (1 : ℝ) ≤ s0 := Nat.one_le_cast.mpr (by omega)
  have hd_s1_ge1 : (1 : ℝ) ≤ (d : ℝ) - s1 := by
    have h1 : ((s1 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h1; linarith only [h1]
  have hs1_le : (s1 : ℝ) ≤ 5 * s0 := by
    have hsq : Real.sqrt s0 ≤ (s0 : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hs0_ge1], by nlinarith only [hs0_ge1]⟩
    linarith only [hdiff_le.1, hsq]
  have hds0_le : (d : ℝ) - s0 ≤ 5 * ((d : ℝ) - s1) := by
    have hsq : Real.sqrt ((d : ℝ) - s1) ≤ (d : ℝ) - s1 := by
      rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hd_s1_ge1], by nlinarith only [hd_s1_ge1]⟩
    linarith only [hdiff_le.2, hsq]
  have hden_pos : 0 < ((d : ℝ) - s1) * s0 :=
    mul_pos (by linarith only [hd_s1_ge1]) (by linarith only [hs0_ge1])
  rw [div_le_iff₀ hden_pos]
  have hmul : ((d : ℝ) - s0) * s1 ≤ (5 * ((d : ℝ) - s1)) * (5 * s0) :=
    mul_le_mul hds0_le hs1_le (by linarith only [hs0_ge1]) (by linarith only [hd_s1_ge1])
  linarith only [hmul]

/-- Pigeonhole subinterval slope lemma (`lem:exi:slp`). -/
theorem exists_subintervalSlope_ge {f : ℕ → ℝ} {d L' U' : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L')
    (hUd : U' ≤ d - 1)
    (hcase : (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) <
      ((U' : ℝ) - L') / 2) :
    ∃ i < subintervalCount d L' U',
      (f U' - f L') / ((U' : ℝ) - L') ≤
        (f (subintervalPoint d L' U' (i + 1)) - f (subintervalPoint d L' U' i)) /
          ((subintervalPoint d L' U' (i + 1) : ℝ) - subintervalPoint d L' U' i) := by
  obtain ⟨h2α_ge1, _, _, _, hτ_ge1, _, _⟩ := subinterval_step_bounds hd hL hUd hcase
  set α := (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
  have hmin_lt := subinterval_min_lt hcase
  have hmin_eq : min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))) =
      min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) := min_eq_right_of_lt hmin_lt
  have hmin_right_lt : min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) < (U' : ℝ) - L' :=
    hmin_eq ▸ hmin_lt
  have h2α_eq : 2 * α = min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) := by
    dsimp [α]; rw [hmin_eq]; ring
  have hUL_pos : (0 : ℝ) < (U' : ℝ) - L' := by linarith only [h2α_ge1, h2α_eq, hmin_right_lt]
  by_contra! hcontra
  have hterm : ∀ i ∈ Finset.range (subintervalCount d L' U'),
      f (subintervalPoint d L' U' (i + 1)) - f (subintervalPoint d L' U' i) <
        ((f U' - f L') / ((U' : ℝ) - L')) *
          ((subintervalPoint d L' U' (i + 1) : ℝ) - subintervalPoint d L' U' i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨_, hs_lt, _⟩ := subintervalPoint_order hd hL hUd hcase hi
    have hdiff_pos :
        (0 : ℝ) < (subintervalPoint d L' U' (i + 1) : ℝ) - subintervalPoint d L' U' i :=
      sub_pos.mpr (Nat.cast_lt.mpr hs_lt)
    exact (div_lt_iff₀ hdiff_pos).mp (hcontra i hi)
  have hsum_lt : ∑ i ∈ Finset.range (subintervalCount d L' U'),
        (f (subintervalPoint d L' U' (i + 1)) - f (subintervalPoint d L' U' i)) <
      ∑ i ∈ Finset.range (subintervalCount d L' U'),
        ((f U' - f L') / ((U' : ℝ) - L')) *
          ((subintervalPoint d L' U' (i + 1) : ℝ) - subintervalPoint d L' U' i) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
  rw [Finset.sum_range_sub (fun i ↦ f (subintervalPoint d L' U' i)),
    ← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ (subintervalPoint d L' U' i : ℝ))] at hsum_lt
  have hs0 : subintervalPoint d L' U' 0 = L' := by
    dsimp only [subintervalPoint]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (Nat.succ_le_iff.mp hτ_ge1)).elim)]
    simp
  have hsτ : subintervalPoint d L' U' (subintervalCount d L' U') = U' := by
    dsimp only [subintervalPoint]
    exact ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl _ h).elim)
  rw [hs0, hsτ, div_mul_cancel₀ _ hUL_pos.ne'] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- Interior existence bound eliminating `(d - L') U' / ((d - U') L')` (`prop:existence`). -/
theorem exists_reqTestsUpper_le {f : ℕ → ℝ} {n d L' U' : ℕ} {ε : ℝ}
    (hd : 3 ≤ d) (hn : 1 ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hL : 1 ≤ L') (hLU : L' < U') (hUd : U' ≤ d - 1) (hfLU : f L' < f U') :
    let α := (1 / 2 : ℝ) * min ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
    ∃ qStar ∈ Set.Ioo ((L' : ℝ) / d) ((U' : ℝ) / d),
      reqTestsUpper f n d ε qStar ≤
        3133475 / 100 / α ^ 2 * (((U' : ℝ) - L') / (f U' - f L')) ^ 2 *
          d * Real.logb 2 (2 * (n : ℝ) / ε) := by
  intro α
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < L' := Nat.cast_pos.mpr (by omega)
  have hU_sub_pos : (0 : ℝ) < (d : ℝ) - U' := by
    have h1 : ((U' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h1; linarith
  have hLU_sub_pos : (0 : ℝ) < (U' : ℝ) - L' := sub_pos.mpr (Nat.cast_lt.mpr hLU)
  have hα_pos : 0 < α := by
    dsimp [α]; exact mul_pos (by norm_num) (lt_min hLU_sub_pos
      (lt_min (Real.sqrt_pos.mpr hL_pos) (Real.sqrt_pos.mpr hU_sub_pos)))
  have hlog_pos : 0 < Real.logb 2 (2 * (n : ℝ) / ε) := by
    refine Real.logb_pos (by norm_num) ?_
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    rw [one_lt_div hε.1]; linarith [hε.2]
  by_cases hcase1 : α = ((U' : ℝ) - L') / 2
  · obtain ⟨qStar, hqMem, hqPre⟩ :=
      exists_reqTestsUpper_le_pre hd hn hf_mono hf_mem hε hL hLU hUd hfLU
    refine ⟨qStar, hqMem, hqPre.trans ?_⟩
    have hUL_le_sq : (U' : ℝ) - L' ≤ Real.sqrt L' ∧ (U' : ℝ) - L' ≤ Real.sqrt ((d : ℝ) - U') := by
      have hmin : ((U' : ℝ) - L') / 2 ≤
          (1 / 2 : ℝ) * min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) := by
        have h1 : α ≤ (1 / 2 : ℝ) * min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')) := by
          dsimp [α]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        linarith only [hcase1, h1]
      exact ⟨by linarith [min_le_left (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))],
        by linarith [min_le_right (Real.sqrt L') (Real.sqrt ((d : ℝ) - U'))]⟩
    have hL1 : (1 : ℝ) ≤ L' := Nat.one_le_cast.mpr hL
    have hU1 : (1 : ℝ) ≤ (d : ℝ) - U' := by
      have h1 : ((U' + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at h1; linarith only [h1]
    have hsqL : Real.sqrt L' ≤ L' := by
      rw [Real.sqrt_le_iff]; exact ⟨hL_pos.le, by nlinarith only [hL1]⟩
    have hsqU : Real.sqrt ((d : ℝ) - U') ≤ (d : ℝ) - U' := by
      rw [Real.sqrt_le_iff]; exact ⟨hU_sub_pos.le, by nlinarith only [hU1]⟩
    have hratio : (((d : ℝ) - L') * U') / (((d : ℝ) - U') * L') ≤ 25 := by
      rw [div_le_iff₀ (mul_pos hU_sub_pos hL_pos)]
      have h1 : (d : ℝ) - L' ≤ 2 * ((d : ℝ) - U') := by linarith only [hUL_le_sq.2, hsqU]
      have h2 : (U' : ℝ) ≤ 2 * L' := by linarith only [hUL_le_sq.1, hsqL]
      have h3 : ((d : ℝ) - L') * U' ≤ (2 * ((d : ℝ) - U')) * (2 * L') :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      nlinarith only [h3, hU_sub_pos, hL_pos]
    refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
    refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have halg : 125339 / 100 * (((d : ℝ) - L') * U') / (α ^ 2 * ((d : ℝ) - U') * L') =
        (125339 / 100 / α ^ 2) * ((((d : ℝ) - L') * U') / (((d : ℝ) - U') * L')) := by
      field_simp [hα_pos.ne', hU_sub_pos.ne', hL_pos.ne']
    rw [halg, show (3133475 / 100 : ℝ) / α ^ 2 = (125339 / 100 / α ^ 2) * 25 by ring]
    exact mul_le_mul_of_nonneg_left hratio (div_nonneg (by norm_num) (sq_nonneg α))
  · have hα_le : α ≤ ((U' : ℝ) - L') / 2 := by
      have hmin := min_le_left ((U' : ℝ) - L') (min (Real.sqrt L') (Real.sqrt ((d : ℝ) - U')))
      dsimp [α]; linarith only [hmin]
    have hcase2 : α < ((U' : ℝ) - L') / 2 := lt_of_le_of_ne hα_le hcase1
    obtain ⟨i, hi, hslp⟩ := exists_subintervalSlope_ge (f := f) (by omega) hL hUd hcase2
    obtain ⟨hs0_ge, hs_lt, hs1_le⟩ := subintervalPoint_order (by omega) hL hUd hcase2 hi
    set s0 := subintervalPoint d L' U' i
    set s1 := subintervalPoint d L' U' (i + 1)
    have hfs_pos : 0 < f s1 - f s0 := by
      have hslp_pos : 0 < (f U' - f L') / ((U' : ℝ) - L') :=
        div_pos (sub_pos.mpr hfLU) hLU_sub_pos
      have hs_diff_pos : (0 : ℝ) < (s1 : ℝ) - s0 := sub_pos.mpr (Nat.cast_lt.mpr hs_lt)
      exact (div_pos_iff_of_pos_right hs_diff_pos).mp (lt_of_lt_of_le hslp_pos hslp)
    obtain ⟨qStar, hqMem, hqPre⟩ := exists_reqTestsUpper_le_pre hd hn hf_mono hf_mem hε
      (by omega : 1 ≤ s0) hs_lt (by omega : s1 ≤ d - 1) (sub_pos.mp hfs_pos)
    refine ⟨qStar, ⟨lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs0_ge) hd_pos.le)
        hqMem.1,
      lt_of_lt_of_le hqMem.2 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs1_le) hd_pos.le)⟩, ?_⟩
    refine hqPre.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
    refine mul_le_mul_of_nonneg_right ?_ hd_pos.le
    set αi := subintervalAlpha d L' U' i
    have hαi_ge : α ≤ αi := subintervalAlpha_ge (by omega) hL hUd hcase2 hi
    have hratio : (((d : ℝ) - s0) * s1) / (((d : ℝ) - s1) * s0) ≤ 25 :=
      subintervalEndpointRatio_le (by omega) hL hUd hcase2 hi
    have hslp_inv : ((s1 : ℝ) - s0) / (f s1 - f s0) ≤ ((U' : ℝ) - L') / (f U' - f L') := by
      have hpos2 : (0 : ℝ) < (s1 : ℝ) - s0 := sub_pos.mpr (Nat.cast_lt.mpr hs_lt)
      rw [div_le_div_iff₀ hLU_sub_pos hpos2] at hslp
      rw [div_le_div_iff₀ hfs_pos (sub_pos.mpr hfLU)]
      linarith only [hslp]
    have hslp_sq : (((s1 : ℝ) - s0) / (f s1 - f s0)) ^ 2 ≤
        (((U' : ℝ) - L') / (f U' - f L')) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hs_lt.le)) hfs_pos.le)
        hslp_inv 2
    have hα_inv : 1 / αi ^ 2 ≤ 1 / α ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hα_pos) (pow_le_pow_left₀ hα_pos.le hαi_ge 2)
    have hαi_pos : 0 < αi := lt_of_lt_of_le hα_pos hαi_ge
    have hs0_pos : (0 : ℝ) < s0 := Nat.cast_pos.mpr (by omega)
    have hs1_pos : (0 : ℝ) < s1 := Nat.cast_pos.mpr (by omega)
    have hds1_pos : (0 : ℝ) < (d : ℝ) - s1 := by
      have h1 : ((s1 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at h1; linarith only [h1]
    have hs_lt_real : (s0 : ℝ) < s1 := Nat.cast_lt.mpr hs_lt
    have hds0_pos : (0 : ℝ) < (d : ℝ) - s0 := by linarith only [hds1_pos, hs_lt_real]
    have h1 : 125339 / 100 * (((d : ℝ) - s0) * s1) / (αi ^ 2 * ((d : ℝ) - s1) * s0) ≤
        3133475 / 100 / α ^ 2 := by
      have halg : 125339 / 100 * (((d : ℝ) - s0) * s1) / (αi ^ 2 * ((d : ℝ) - s1) * s0) =
          (125339 / 100) * (1 / αi ^ 2) * ((((d : ℝ) - s0) * s1) / (((d : ℝ) - s1) * s0)) := by
        field_simp [hαi_pos.ne', hds1_pos.ne', hs0_pos.ne']
      rw [halg, show (3133475 / 100 : ℝ) / α ^ 2 = (125339 / 100) * (1 / α ^ 2) * 25 by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hα_inv (by norm_num)) hratio
        (div_nonneg (mul_nonneg hds0_pos.le hs1_pos.le) (mul_nonneg hds1_pos.le hs0_pos.le))
        (mul_nonneg (by norm_num) (div_nonneg zero_le_one (sq_nonneg α)))
    exact mul_le_mul h1 hslp_sq (sq_nonneg _) (div_nonneg (by norm_num) (sq_nonneg α))

end Papers.arxiv_2102_10256
