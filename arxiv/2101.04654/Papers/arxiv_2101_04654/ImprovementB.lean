module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "On the
   growth and zeros of polynomials attached to arithmetic functions", arXiv:2101.04654,
   https://arxiv.org/abs/2101.04654. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04654.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Shifted Polynomial Growth Bounds (Improvement B)

Shifted recursive norm estimates, two-sided growth bounds, non-vanishing theorems, real
alternating-sign results, and sharp lower bounds on the threshold constant $\kappa_\varepsilon$
for the attached polynomials $P_n^{g,h}(x)$ studied by Heim and Neuhauser (`arXiv:2101.04654`,
Section 2.2 and Section 5).

## Main declarations

* `eval_attachedPoly_sub_shift_lt`: shifted difference bound for $P_n^{g,h}(x)$ in terms of
  $G_2(T) \le \varepsilon$ and $\kappa_\varepsilon$.
* `norm_eval_attachedPoly_bounds_B`: two-sided multiplicative norm bounds for $P_n^{g,h}(x)$ when
  $|x| > \kappa_\varepsilon h(n - 1)$.
* `eval_attachedPoly_ne_zero_B`: non-vanishing of $P_n^{g,h}(x)$ for
  $|x| > \kappa_\varepsilon h(n - 1)$.
* `eval_attachedPoly_real_sign_B`: strict alternating sign $(-1)^n P_n^{g,h}(x) > 0$ for real
  $x < -\kappa_\varepsilon h(n - 1)$.
* `kappaB_ge_sqrt_div`, `kappaB_ge_sqrt_div_of_lt_radius`, `kappaB_ge_three_halves_sqrt`,
  `kappaB_ge_three_halves_sqrt_of_lt_radius`: $\varepsilon$-dependent and $\varepsilon$-independent
  lower bounds on $\kappa_\varepsilon$.
* `idSeq_table3_nonvacuity`: non-vacuity check on $g(n) = h(n) = n$ with $\varepsilon = 1/4$ and
  $T = 1/3$ ($\kappa_\varepsilon = 20/3$).

## Source correspondence

* `main.tex` (`arXiv:2101.04654`):
  * Section 2.2, Theorem `main` (Eq. `B1`) and Section 5: `eval_attachedPoly_sub_shift_lt`.
  * Section 2.2, Theorem `variantB` (Eq. `B2`) and Section 5: `norm_eval_attachedPoly_bounds_B`.
  * Section 2.2, Corollary `hauptkorollar` (Eq. `B3`) and real sign application:
    `eval_attachedPoly_ne_zero_B`, `eval_attachedPoly_real_sign_B`.
  * Section 2.2, Proposition `untereschranke`: `kappaB_ge_sqrt_div`,
    `kappaB_ge_sqrt_div_of_lt_radius`, `kappaB_ge_three_halves_sqrt`,
    `kappaB_ge_three_halves_sqrt_of_lt_radius`.
  * Section 3.3, Table 3 ($g(n) = n$): `idSeq_table3_nonvacuity`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04654

open Polynomial
open scoped ENNReal

private lemma seq_nonneg {h : ℕ → ℝ} (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (k : ℕ) : 0 ≤ h k := by
  cases k with
  | zero => simp [hh₀]
  | succ m => exact (hh_pos (m + 1) (Nat.succ_pos m)).le

private lemma seq_mono {h : ℕ → ℝ} (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1)) {a b : ℕ} (hab : a ≤ b) :
    h a ≤ h b := by
  induction b with
  | zero =>
    obtain rfl := Nat.le_zero.mp hab
    exact le_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine (ih (Nat.lt_succ_iff.mp hlt)).trans ?_
      cases m with
      | zero =>
        rw [hh₀]
        exact (hh_pos 1 le_rfl).le
      | succ k =>
        exact hh_mono (k + 1) (Nat.succ_pos k)

private lemma kappaB_pos {g : ℕ → ℂ} {ε T : ℝ} (hε : ε < 1) (hT : 0 < T) :
    0 < kappaB g ε T := by
  rw [kappaB_def]
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  have hinvT : 0 < 1 / T := one_div_pos.mpr hT
  have hpos : 0 < 1 / T + ‖g 2‖ := add_pos_of_pos_of_nonneg hinvT (norm_nonneg _)
  positivity

private lemma telescope_lt_pow {f : ℕ → ℝ} {t : ℝ} {m : ℕ} (ht : 0 < t)
    (hstep : ∀ j, 1 ≤ j → j ≤ m → f (j - 1) < t * f j) :
    ∀ k, 1 ≤ k → k ≤ m → f (m - k) < t ^ k * f m
  | 0, hk, _ => by omega
  | 1, _, hm => by simpa using hstep m hm le_rfl
  | k + 2, _, hkm => by
    have hih := telescope_lt_pow ht hstep (k + 1) (by omega) (by omega)
    have hj := hstep (m - (k + 1)) (by omega) (by omega)
    have hsub : m - (k + 1) - 1 = m - (k + 2) := by omega
    rw [hsub] at hj
    calc
      f (m - (k + 2)) < t * f (m - (k + 1)) := hj
      _ < t * (t ^ (k + 1) * f m) := mul_lt_mul_of_pos_left hih ht
      _ = t ^ (k + 2) * f m := by rw [← mul_assoc, ← pow_succ']

private lemma shift_step_lt_of_diff_lt {g : ℕ → ℂ} {h : ℕ → ℝ} {ε : ℝ} {m : ℕ} {x : ℂ}
    (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k) (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hm : 1 ≤ m) (hD : 0 < (1 - ε) * ‖x‖ - ‖g 2‖ * h m)
    (hdiff : ∀ j, 1 ≤ j → j ≤ m →
      ‖(attachedPoly g (fun k ↦ (h k : ℂ)) j).eval x -
          ((x + g 2 * (h (j - 1) : ℂ)) / (h j : ℂ)) *
            (attachedPoly g (fun k ↦ (h k : ℂ)) (j - 1)).eval x‖ <
        ε * (‖x‖ / h j) * ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (j - 1)).eval x‖) :
    ∀ j, 1 ≤ j → j ≤ m →
      ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (j - 1)).eval x‖ <
        (h m / ((1 - ε) * ‖x‖ - ‖g 2‖ * h m)) *
          ‖(attachedPoly g (fun k ↦ (h k : ℂ)) j).eval x‖ := by
  intro j hj1 hjm
  set hc : ℕ → ℂ := fun k ↦ (h k : ℂ)
  set D : ℝ := (1 - ε) * ‖x‖ - ‖g 2‖ * h m
  have hhj_pos : 0 < h j := hh_pos j hj1
  have hhj1_nonneg : 0 ≤ h (j - 1) := seq_nonneg hh₀ hh_pos (j - 1)
  have hhj_le_m : h j ≤ h m := seq_mono hh₀ hh_pos hh_mono hjm
  have hhj1_le_m : h (j - 1) ≤ h m := seq_mono hh₀ hh_pos hh_mono (by omega)
  have hrev :
      ‖((x + g 2 * hc (j - 1)) / hc j) * (attachedPoly g hc (j - 1)).eval x‖ -
          ‖(attachedPoly g hc j).eval x -
            ((x + g 2 * hc (j - 1)) / hc j) * (attachedPoly g hc (j - 1)).eval x‖ ≤
        ‖(attachedPoly g hc j).eval x‖ := by
    have htri := norm_add_le
      ((attachedPoly g hc j).eval x)
      (((x + g 2 * hc (j - 1)) / hc j) * (attachedPoly g hc (j - 1)).eval x -
        (attachedPoly g hc j).eval x)
    rw [add_sub_cancel, norm_sub_rev] at htri
    exact sub_le_iff_le_add.mpr (by simpa [add_comm] using htri)
  have hlt := hdiff j hj1 hjm
  have hnorm_shift :
      ‖((x + g 2 * hc (j - 1)) / hc j) * (attachedPoly g hc (j - 1)).eval x‖ =
        (‖x + g 2 * hc (j - 1)‖ / h j) * ‖(attachedPoly g hc (j - 1)).eval x‖ := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hhj_pos.le]
  have hlower_num : ‖x‖ - ‖g 2‖ * h (j - 1) ≤ ‖x + g 2 * hc (j - 1)‖ := by
    have htri := norm_sub_le (x + g 2 * hc (j - 1)) (g 2 * hc (j - 1))
    rw [add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hhj1_nonneg] at htri
    linarith
  have hD_le_num : D ≤ ‖x + g 2 * hc (j - 1)‖ - ε * ‖x‖ := by
    have hle_g : ‖g 2‖ * h (j - 1) ≤ ‖g 2‖ * h m :=
      mul_le_mul_of_nonneg_left hhj1_le_m (norm_nonneg _)
    dsimp [D]
    linarith
  have hdiv_le : D / h m ≤ (‖x + g 2 * hc (j - 1)‖ - ε * ‖x‖) / h j := by
    calc
      D / h m ≤ D / h j := div_le_div_of_nonneg_left hD.le hhj_pos hhj_le_m
      _ ≤ (‖x + g 2 * hc (j - 1)‖ - ε * ‖x‖) / h j :=
        div_le_div_of_nonneg_right hD_le_num hhj_pos.le
  have hP_prev_nonneg : 0 ≤ ‖(attachedPoly g hc (j - 1)).eval x‖ := norm_nonneg _
  have hstrict :
      (D / h m) * ‖(attachedPoly g hc (j - 1)).eval x‖ <
        ‖(attachedPoly g hc j).eval x‖ := by
    calc
      (D / h m) * ‖(attachedPoly g hc (j - 1)).eval x‖
          ≤ ((‖x + g 2 * hc (j - 1)‖ - ε * ‖x‖) / h j) *
              ‖(attachedPoly g hc (j - 1)).eval x‖ :=
            mul_le_mul_of_nonneg_right hdiv_le hP_prev_nonneg
      _ = (‖x + g 2 * hc (j - 1)‖ / h j) * ‖(attachedPoly g hc (j - 1)).eval x‖ -
            ε * (‖x‖ / h j) * ‖(attachedPoly g hc (j - 1)).eval x‖ := by ring
      _ = ‖((x + g 2 * hc (j - 1)) / hc j) * (attachedPoly g hc (j - 1)).eval x‖ -
            ε * (‖x‖ / h j) * ‖(attachedPoly g hc (j - 1)).eval x‖ := by rw [hnorm_shift]
      _ < ‖((x + g 2 * hc (j - 1)) / hc j) * (attachedPoly g hc (j - 1)).eval x‖ -
            ‖(attachedPoly g hc j).eval x -
              ((x + g 2 * hc (j - 1)) / hc j) * (attachedPoly g hc (j - 1)).eval x‖ :=
            sub_lt_sub_left hlt _
      _ ≤ ‖(attachedPoly g hc j).eval x‖ := hrev
  have hhm_pos : 0 < h m := hh_pos m hm
  have hmul := mul_lt_mul_of_pos_left hstrict (div_pos hhm_pos hD)
  have hcancel : (h m / D) * (D / h m) = 1 := by field_simp [hD.ne', hhm_pos.ne']
  rwa [← mul_assoc, hcancel, one_mul] at hmul

private lemma sub_mul_norm_pos_of_kappaB_lt {g : ℕ → ℂ} {ε T r : ℝ} {x : ℂ}
    (hε : ε < 1) (hT : 0 < T) (hr : 0 ≤ r) (hx : kappaB g ε T * r < ‖x‖) :
    0 < ‖x + g 2 * (r : ℂ)‖ - ε * ‖x‖ := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  have hkappa : (1 - ε) * kappaB g ε T = 1 / T + ‖g 2‖ := by
    rw [kappaB_def]
    field_simp [h1ε.ne']
  have hlin : (1 / T + ‖g 2‖) * r < (1 - ε) * ‖x‖ := by
    rw [← hkappa, mul_assoc]
    exact mul_lt_mul_of_pos_left hx h1ε
  rw [add_mul] at hlin
  rw [sub_mul, one_mul] at hlin
  have hnorm_add : ‖x‖ - ‖g 2‖ * r ≤ ‖x + g 2 * (r : ℂ)‖ := by
    have htri := norm_sub_le (x + g 2 * (r : ℂ)) (g 2 * (r : ℂ))
    rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr] at htri
    linarith
  have hrt : 0 ≤ (1 / T) * r := by positivity
  linarith

/-- Shifted recursive difference bound for `(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x` in
terms of the second growth series `gTwoSeries g T ≤ ε` and `kappaB g ε T * h (n - 1) < ‖x‖`. -/
theorem eval_attachedPoly_sub_shift_lt {g : ℕ → ℂ} {h : ℕ → ℝ} {ε T : ℝ} {n : ℕ} {x : ℂ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1)) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hR : ENNReal.ofReal T < gTwoRadius g) (hG : gTwoSeries g T ≤ ε) (hn : 1 ≤ n)
    (hx : kappaB g ε T * h (n - 1) < ‖x‖) :
    ‖(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x -
        ((x + g 2 * (h (n - 1) : ℂ)) / (h n : ℂ)) *
          (attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ <
      ε * (‖x‖ / h n) * ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ := by
  set hc : ℕ → ℂ := fun k ↦ (h k : ℂ)
  have hmain : ∀ m, 1 ≤ m → ∀ y : ℂ, kappaB g ε T * h (m - 1) < ‖y‖ →
      ‖(attachedPoly g hc m).eval y -
          ((y + g 2 * hc (m - 1)) / hc m) * (attachedPoly g hc (m - 1)).eval y‖ <
        ε * (‖y‖ / h m) * ‖(attachedPoly g hc (m - 1)).eval y‖ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 y hy
      cases m with
      | zero => omega
      | succ p =>
        cases p with
        | zero =>
          have hh1 : 0 < h 1 := hh_pos 1 le_rfl
          have hy_pos : 0 < ‖y‖ := by
            simpa [hh₀] using hy
          have hlhs :
              (attachedPoly g hc 1).eval y -
                  ((y + g 2 * hc 0) / hc 1) * (attachedPoly g hc 0).eval y = 0 := by
            rw [attachedPoly_one_of_one hg, attachedPoly_zero]
            simp only [hc, hh₀, Complex.ofReal_zero, mul_zero, add_zero, eval_mul, eval_C, eval_X,
              eval_one, mul_one]
            rw [inv_mul_eq_div, sub_self]
          rw [hlhs, norm_zero, Nat.sub_self, attachedPoly_zero, eval_one, norm_one, mul_one]
          positivity
        | succ q =>
          set r : ℕ := q + 1
          have hr1 : 1 ≤ r := Nat.succ_pos q
          have hhr_pos : 0 < h r := hh_pos r hr1
          have hhr1_pos : 0 < h (r + 1) := hh_pos (r + 1) (by omega)
          have hhc_ne : hc r ≠ 0 := Complex.ofReal_ne_zero.mpr hhr_pos.ne'
          have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
          have hkappa_pos : 0 < kappaB g ε T := kappaB_pos hε₁ hT₀
          have hkappa : (1 - ε) * kappaB g ε T = 1 / T + ‖g 2‖ := by
            rw [kappaB_def]
            field_simp [h1ε.ne']
          set D : ℝ := (1 - ε) * ‖y‖ - ‖g 2‖ * h r
          have hyD : h r / T < D := by
            have hmul : (1 - ε) * (kappaB g ε T * h r) < (1 - ε) * ‖y‖ :=
              mul_lt_mul_of_pos_left (by simpa [r] using hy) h1ε
            rw [← mul_assoc, hkappa, add_mul, one_div_mul_eq_div] at hmul
            dsimp [D]
            linarith
          have hD_pos : 0 < D := lt_trans (div_pos hhr_pos hT₀) hyD
          set t : ℝ := h r / D
          have ht_pos : 0 < t := div_pos hhr_pos hD_pos
          have ht_lt_T : t < T := (div_lt_iff₀ hD_pos).mpr (by
            have hT_mul := mul_lt_mul_of_pos_right hyD hT₀
            rwa [div_mul_cancel₀ _ hT₀.ne', mul_comm D T] at hT_mul)
          have hdiff_sub : ∀ j, 1 ≤ j → j ≤ r →
              ‖(attachedPoly g hc j).eval y -
                  ((y + g 2 * hc (j - 1)) / hc j) * (attachedPoly g hc (j - 1)).eval y‖ <
                ε * (‖y‖ / h j) * ‖(attachedPoly g hc (j - 1)).eval y‖ := by
            intro j hj1 hjr
            have hj_hy : kappaB g ε T * h (j - 1) < ‖y‖ := by
              have hmono : h (j - 1) ≤ h r := seq_mono hh₀ hh_pos hh_mono (by omega)
              calc
                kappaB g ε T * h (j - 1) ≤ kappaB g ε T * h r :=
                  mul_le_mul_of_nonneg_left hmono hkappa_pos.le
                _ < ‖y‖ := by simpa [r] using hy
            exact ih j (by omega) hj1 y hj_hy
          have hstep := shift_step_lt_of_diff_lt hh₀ hh_pos hh_mono hr1 hD_pos hdiff_sub
          have hPr_pos : 0 < ‖(attachedPoly g hc r).eval y‖ := by
            have hr_step := hstep r hr1 le_rfl
            have hnonneg : 0 ≤ ‖(attachedPoly g hc (r - 1)).eval y‖ := norm_nonneg _
            nlinarith
          have hid := eval_attachedPoly_sub_shift (h := hc) hr1 hg hhc_ne y
          have hnorm_id :
              ‖(attachedPoly g hc (r + 1)).eval y -
                  ((y + g 2 * hc r) / hc (r + 1)) * (attachedPoly g hc r).eval y‖ =
                (‖y‖ / h (r + 1)) *
                  ‖∑ k ∈ Finset.Icc 2 r,
                      (g (k + 1) - g 2 * g k) * (attachedPoly g hc (r - k)).eval y‖ := by
            rw [hid, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hhr1_pos.le]
          have hy_pos : 0 < ‖y‖ := by
            have h0 : 0 < kappaB g ε T * h r := mul_pos hkappa_pos hhr_pos
            exact h0.trans (by simpa [r] using hy)
          by_cases hzero : ∀ k ∈ Finset.Icc 2 r, g (k + 1) - g 2 * g k = 0
          · have hsum0 :
                ∑ k ∈ Finset.Icc 2 r,
                    (g (k + 1) - g 2 * g k) * (attachedPoly g hc (r - k)).eval y = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, zero_mul]
            rw [Nat.add_sub_cancel, hnorm_id, hsum0, norm_zero, mul_zero]
            exact mul_pos (mul_pos hε₀ (div_pos hy_pos hhr1_pos)) hPr_pos
          · push Not at hzero
            obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hzero
            have hsum_le :
                ‖∑ k ∈ Finset.Icc 2 r,
                    (g (k + 1) - g 2 * g k) * (attachedPoly g hc (r - k)).eval y‖ ≤
                  ∑ k ∈ Finset.Icc 2 r,
                    ‖g (k + 1) - g 2 * g k‖ * ‖(attachedPoly g hc (r - k)).eval y‖ := by
              refine (norm_sum_le _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
            have hstep_t : ∀ j, 1 ≤ j → j ≤ r →
                ‖(attachedPoly g hc (j - 1)).eval y‖ < t * ‖(attachedPoly g hc j).eval y‖ := by
              intro j hj1 hjr
              have hs := hstep j hj1 hjr
              have ht_eq : h r / ((1 - ε) * ‖y‖ - ‖g 2‖ * h r) = t := rfl
              rw [ht_eq] at hs
              exact hs
            have htele := telescope_lt_pow
              (f := fun j ↦ ‖(attachedPoly g hc j).eval y‖) ht_pos hstep_t
            have hterm_le : ∀ k ∈ Finset.Icc 2 r,
                ‖g (k + 1) - g 2 * g k‖ * ‖(attachedPoly g hc (r - k)).eval y‖ ≤
                  ‖g (k + 1) - g 2 * g k‖ * (t ^ k * ‖(attachedPoly g hc r).eval y‖) := by
              intro k hk
              have hk_mem := Finset.mem_Icc.mp hk
              exact mul_le_mul_of_nonneg_left (htele k (by omega) hk_mem.2).le (norm_nonneg _)
            have hterm_lt :
                ‖g (k₀ + 1) - g 2 * g k₀‖ * ‖(attachedPoly g hc (r - k₀)).eval y‖ <
                  ‖g (k₀ + 1) - g 2 * g k₀‖ * (t ^ k₀ * ‖(attachedPoly g hc r).eval y‖) := by
              have hk₀ := Finset.mem_Icc.mp hk₀_mem
              exact mul_lt_mul_of_pos_left (htele k₀ (by omega) hk₀.2) (norm_pos_iff.mpr hk₀_ne)
            have hsum_lt :
                ∑ k ∈ Finset.Icc 2 r,
                    ‖g (k + 1) - g 2 * g k‖ * ‖(attachedPoly g hc (r - k)).eval y‖ <
                  (∑ k ∈ Finset.Icc 2 r, ‖g (k + 1) - g 2 * g k‖ * t ^ k) *
                    ‖(attachedPoly g hc r).eval y‖ := by
              calc
                ∑ k ∈ Finset.Icc 2 r,
                    ‖g (k + 1) - g 2 * g k‖ * ‖(attachedPoly g hc (r - k)).eval y‖
                  < ∑ k ∈ Finset.Icc 2 r,
                      ‖g (k + 1) - g 2 * g k‖ * (t ^ k * ‖(attachedPoly g hc r).eval y‖) :=
                    Finset.sum_lt_sum hterm_le ⟨k₀, hk₀_mem, hterm_lt⟩
                _ = (∑ k ∈ Finset.Icc 2 r, ‖g (k + 1) - g 2 * g k‖ * t ^ k) *
                      ‖(attachedPoly g hc r).eval y‖ := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun k _ ↦ by ring
            have hRt : ENNReal.ofReal t < gTwoRadius g :=
              lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht_lt_T.le) hR
            have hst : Summable (gTwoTerm g t) := summable_gTwoTerm_of_lt_radius ht_pos.le hRt
            have hsT : Summable (gTwoTerm g T) := summable_gTwoTerm_of_lt_radius hT₀.le hR
            have hG_le : ∑ k ∈ Finset.Icc 2 r, ‖g (k + 1) - g 2 * g k‖ * t ^ k ≤ ε :=
              (sum_Icc_norm_sub_mul_pow_le_gTwoSeries ht_pos.le hst r).trans
                ((gTwoSeries_mono ht_pos.le ht_lt_T.le hsT).trans hG)
            have hsum_lt_ε :
                ‖∑ k ∈ Finset.Icc 2 r,
                    (g (k + 1) - g 2 * g k) * (attachedPoly g hc (r - k)).eval y‖ <
                  ε * ‖(attachedPoly g hc r).eval y‖ :=
              lt_of_le_of_lt hsum_le (lt_of_lt_of_le hsum_lt
                (mul_le_mul_of_nonneg_right hG_le hPr_pos.le))
            have hdiv_pos : 0 < ‖y‖ / h (r + 1) := div_pos hy_pos hhr1_pos
            have hfinal := mul_lt_mul_of_pos_left hsum_lt_ε hdiv_pos
            rw [← hnorm_id] at hfinal
            simpa [r, mul_assoc, mul_left_comm, mul_comm] using hfinal
  exact hmain n hn x hx

/-- Two-sided multiplicative growth bounds for `(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x`
when `1 ≤ n` and `kappaB g ε T * h (n - 1) < ‖x‖`. -/
theorem norm_eval_attachedPoly_bounds_B {g : ℕ → ℂ} {h : ℕ → ℝ} {ε T : ℝ} {n : ℕ} {x : ℂ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1)) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hR : ENNReal.ofReal T < gTwoRadius g) (hG : gTwoSeries g T ≤ ε) (hn : 1 ≤ n)
    (hx : kappaB g ε T * h (n - 1) < ‖x‖) :
    ((‖x + g 2 * (h (n - 1) : ℂ)‖ - ε * ‖x‖) / h n) *
          ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ <
        ‖(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x‖ ∧
      ‖(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x‖ <
        ((‖x + g 2 * (h (n - 1) : ℂ)‖ + ε * ‖x‖) / h n) *
          ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ := by
  set hc : ℕ → ℂ := fun k ↦ (h k : ℂ)
  set S : ℂ := ((x + g 2 * hc (n - 1)) / hc n) * (attachedPoly g hc (n - 1)).eval x
  set P : ℂ := (attachedPoly g hc n).eval x
  have hhn_pos : 0 < h n := hh_pos n hn
  have hshift := eval_attachedPoly_sub_shift_lt hg hh₀ hh_pos hh_mono hε₀ hε₁ hT₀ hR hG hn hx
  have hnorm_S :
      ‖S‖ = (‖x + g 2 * hc (n - 1)‖ / h n) * ‖(attachedPoly g hc (n - 1)).eval x‖ := by
    dsimp [S]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hhn_pos.le]
  have hlow_tri : ‖S‖ - ‖P - S‖ ≤ ‖P‖ := by
    have htri := norm_add_le P (S - P)
    rw [add_sub_cancel, norm_sub_rev] at htri
    exact sub_le_iff_le_add.mpr (by simpa [add_comm] using htri)
  have hhigh_tri : ‖P‖ ≤ ‖S‖ + ‖P - S‖ := by
    have htri := norm_add_le S (P - S)
    simpa [add_sub_cancel] using htri
  constructor
  · calc
      ((‖x + g 2 * hc (n - 1)‖ - ε * ‖x‖) / h n) * ‖(attachedPoly g hc (n - 1)).eval x‖
          = ‖S‖ - ε * (‖x‖ / h n) * ‖(attachedPoly g hc (n - 1)).eval x‖ := by
            rw [hnorm_S]
            ring
      _ < ‖S‖ - ‖P - S‖ := sub_lt_sub_left hshift ‖S‖
      _ ≤ ‖P‖ := hlow_tri
  · calc
      ‖P‖ ≤ ‖S‖ + ‖P - S‖ := hhigh_tri
      _ < ‖S‖ + ε * (‖x‖ / h n) * ‖(attachedPoly g hc (n - 1)).eval x‖ :=
          add_lt_add_right hshift ‖S‖
      _ = ((‖x + g 2 * hc (n - 1)‖ + ε * ‖x‖) / h n) *
            ‖(attachedPoly g hc (n - 1)).eval x‖ := by
          rw [hnorm_S]
          ring

/-- Non-vanishing of `(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x` whenever
`kappaB g ε T * h (n - 1) < ‖x‖`. -/
theorem eval_attachedPoly_ne_zero_B {g : ℕ → ℂ} {h : ℕ → ℝ} {ε T : ℝ} {n : ℕ} {x : ℂ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1)) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hR : ENNReal.ofReal T < gTwoRadius g) (hG : gTwoSeries g T ≤ ε)
    (hx : kappaB g ε T * h (n - 1) < ‖x‖) :
    (attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hlow := (norm_eval_attachedPoly_bounds_B hg hh₀ hh_pos hh_mono hε₀ hε₁ hT₀ hR hG
      (Nat.succ_pos m) hx).1
    have hmul_pos := sub_mul_norm_pos_of_kappaB_lt hε₁ hT₀ (seq_nonneg hh₀ hh_pos m)
      (by simpa using hx)
    have hhm_pos : 0 < h (m + 1) := hh_pos (m + 1) (Nat.succ_pos m)
    have hprev_nonneg : 0 ≤ ‖(attachedPoly g (fun k ↦ (h k : ℂ)) m).eval x‖ := norm_nonneg _
    have hcoef_pos : 0 ≤ (‖x + g 2 * (h m : ℂ)‖ - ε * ‖x‖) / h (m + 1) :=
      (div_pos hmul_pos hhm_pos).le
    have hnorm_pos : 0 < ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (m + 1)).eval x‖ :=
      lt_of_le_of_lt (mul_nonneg hcoef_pos hprev_nonneg) (by simpa using hlow)
    exact norm_pos_iff.mp hnorm_pos

/-- For real sequences `g, h : ℕ → ℝ` and any real
`x < -(kappaB (fun k ↦ (g k : ℂ)) ε T) * h (n - 1)`, the polynomial evaluation
`(attachedPoly g h n).eval x` satisfies `0 < (-1 : ℝ) ^ n * (attachedPoly g h n).eval x`. -/
theorem eval_attachedPoly_real_sign_B {g h : ℕ → ℝ} {ε T : ℝ} {n : ℕ} {x : ℝ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1)) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hR : ENNReal.ofReal T < gTwoRadius (fun k ↦ (g k : ℂ)))
    (hG : gTwoSeries (fun k ↦ (g k : ℂ)) T ≤ ε)
    (hx : x < -(kappaB (fun k ↦ (g k : ℂ)) ε T) * h (n - 1)) :
    0 < (-1 : ℝ) ^ n * (attachedPoly g h n).eval x := by
  set gc : ℕ → ℂ := fun k ↦ (g k : ℂ)
  have hgc1 : gc 1 = 1 := by simp [gc, hg]
  have hkappa_pos : 0 < kappaB gc ε T := kappaB_pos hε₁ hT₀
  have hstep : ∀ m, m ≤ n → 0 < (-1 : ℝ) ^ m * (attachedPoly g h m).eval x := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk_le
      have hk_pos : 0 < (-1 : ℝ) ^ k * (attachedPoly g h k).eval x := ih (by omega)
      have hhk_le : h k ≤ h (n - 1) := seq_mono hh₀ hh_pos hh_mono (by omega)
      have hxk : x < -(kappaB gc ε T) * h k := by
        have hmul : kappaB gc ε T * h k ≤ kappaB gc ε T * h (n - 1) :=
          mul_le_mul_of_nonneg_left hhk_le hkappa_pos.le
        linarith
      have hhk_nonneg : 0 ≤ h k := seq_nonneg hh₀ hh_pos k
      have hx_neg : x < 0 := by
        have hmul_nonneg : 0 ≤ kappaB gc ε T * h k := mul_nonneg hkappa_pos.le hhk_nonneg
        linarith
      have hx_norm : kappaB gc ε T * h k < ‖(x : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonpos hx_neg.le]
        linarith
      have hshift_c := eval_attachedPoly_sub_shift_lt hgc1 hh₀ hh_pos hh_mono hε₀ hε₁ hT₀ hR hG
        (Nat.succ_pos k) (x := (x : ℂ)) (by simpa using hx_norm)
      have hmap : ∀ j,
          (attachedPoly gc (fun i ↦ (h i : ℂ)) j).eval (x : ℂ) =
            Complex.ofReal ((attachedPoly g h j).eval x) := by
        intro j
        have hm := map_attachedPoly (K := ℝ) (L := ℂ) Complex.ofRealHom g h j
        have hcomp1 : (⇑Complex.ofRealHom ∘ g) = gc := rfl
        have hcomp2 : (⇑Complex.ofRealHom ∘ h) = fun i ↦ (h i : ℂ) := rfl
        rw [hcomp1, hcomp2] at hm
        have hx_hom : (x : ℂ) = Complex.ofRealHom x := rfl
        rw [← hm, hx_hom, Polynomial.eval_map_apply]
        rfl
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hshift_c
      rw [hmap (k + 1), hmap k] at hshift_c
      set pm : ℝ := (attachedPoly g h k).eval x
      set pn : ℝ := (attachedPoly g h (k + 1)).eval x
      set s : ℝ := (x + g 2 * h k) / h (k + 1)
      have hshift_r : |pn - s * pm| < ε * (-x / h (k + 1)) * |pm| := by
        have hc_lhs :
            (((pn : ℂ) - (((x : ℂ) + gc 2 * (h k : ℂ)) / (h (k + 1) : ℂ)) * (pm : ℂ))) =
              ((pn - s * pm : ℝ) : ℂ) := by
          simp only [gc, s]
          push_cast
          ring
        rw [hc_lhs, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
          Real.norm_of_nonpos hx_neg.le, Complex.norm_real, Real.norm_eq_abs] at hshift_c
        exact hshift_c
      have hq_abs : |pm| = (-1 : ℝ) ^ k * pm := by
        rw [← abs_of_pos hk_pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hdiff_abs : |(-1 : ℝ) ^ (k + 1) * pn - (-s) * ((-1 : ℝ) ^ k * pm)| = |pn - s * pm| := by
        have heq : (-1 : ℝ) ^ (k + 1) * pn - (-s) * ((-1 : ℝ) ^ k * pm) =
            (-1 : ℝ) ^ (k + 1) * (pn - s * pm) := by
          rw [pow_succ]
          ring
        rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [← hdiff_abs, hq_abs] at hshift_r
      have hlow := (abs_sub_lt_iff.mp hshift_r).2
      have hnum_pos : 0 < -(x + g 2 * h k) - ε * (-x) := by
        have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
        have hkappa : (1 - ε) * kappaB gc ε T = 1 / T + |g 2| := by
          rw [kappaB_def]
          simp only [gc, Complex.norm_real, Real.norm_eq_abs]
          field_simp [h1ε.ne']
        have hlin : (1 / T + |g 2|) * h k < (1 - ε) * (-x) := by
          rw [← hkappa, mul_assoc]
          exact mul_lt_mul_of_pos_left (by linarith) h1ε
        have hg_le : g 2 * h k ≤ |g 2| * h k :=
          mul_le_mul_of_nonneg_right (le_abs_self (g 2)) hhk_nonneg
        have hkt_nonneg : 0 ≤ (1 / T) * h k := by positivity
        linarith
      have hhk1_pos : 0 < h (k + 1) := hh_pos (k + 1) (Nat.succ_pos k)
      have hcoef_pos : 0 < (-(x + g 2 * h k) - ε * (-x)) / h (k + 1) :=
        div_pos hnum_pos hhk1_pos
      have hprod_pos : 0 < ((-(x + g 2 * h k) - ε * (-x)) / h (k + 1)) * ((-1 : ℝ) ^ k * pm) :=
        mul_pos hcoef_pos hk_pos
      have hrhs : (-s) * ((-1 : ℝ) ^ k * pm) - ε * (-x / h (k + 1)) * ((-1 : ℝ) ^ k * pm) =
          ((-(x + g 2 * h k) - ε * (-x)) / h (k + 1)) * ((-1 : ℝ) ^ k * pm) := by
        dsimp [s]
        ring
      linarith
  exact hstep n le_rfl

/-- Lower bound on `kappaB g ε T` depending on `ε` from the `k = 2` term of `gTwoSeries`. -/
theorem kappaB_ge_sqrt_div {g : ℕ → ℂ} {ε T : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hs : Summable (gTwoTerm g T)) (hG : gTwoSeries g T ≤ ε) :
    1 / (1 - ε) * (Real.sqrt (‖g 2 ^ 2 - g 3‖ / ε) + ‖g 2‖) ≤ kappaB g ε T := by
  have hterm := (norm_sub_sq_mul_le_gTwoSeries hT₀.le hs).trans hG
  rw [norm_sub_rev] at hterm
  have hdiv : ‖g 2 ^ 2 - g 3‖ / ε ≤ (1 / T) ^ 2 := by
    rw [div_le_iff₀ hε₀]
    have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT₀
    rw [one_div, inv_pow]
    calc
      ‖g 2 ^ 2 - g 3‖ ≤ ε * (T ^ 2)⁻¹ := (le_mul_inv_iff₀ hT2).mpr hterm
      _ = (T ^ 2)⁻¹ * ε := mul_comm ε (T ^ 2)⁻¹
  have hsqrt : Real.sqrt (‖g 2 ^ 2 - g 3‖ / ε) ≤ 1 / T := by
    calc
      Real.sqrt (‖g 2 ^ 2 - g 3‖ / ε) ≤ Real.sqrt ((1 / T) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = 1 / T := Real.sqrt_sq (one_div_pos.mpr hT₀).le
  rw [kappaB_def]
  have h1ε : 0 ≤ 1 / (1 - ε) := one_div_nonneg.mpr (sub_pos.mpr hε₁).le
  exact mul_le_mul_of_nonneg_left (add_le_add_left hsqrt ‖g 2‖) h1ε

/-- Lower bound on `kappaB g ε T` independent of `ε` and `T`. -/
theorem kappaB_ge_three_halves_sqrt {g : ℕ → ℂ} {ε T : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hT₀ : 0 < T) (hs : Summable (gTwoTerm g T)) (hG : gTwoSeries g T ≤ ε) :
    (3 / 2 : ℝ) * Real.sqrt (3 * ‖g 2 ^ 2 - g 3‖) + ‖g 2‖ ≤ kappaB g ε T := by
  have hdep := kappaB_ge_sqrt_div hε₀ hε₁ hT₀ hs hG
  set c : ℝ := ‖g 2 ^ 2 - g 3‖
  have hc : 0 ≤ c := norm_nonneg _
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε₁
  have h1ε_ge_one : 1 ≤ 1 / (1 - ε) := one_le_one_div h1ε_pos (by linarith)
  have hnorm_le : ‖g 2‖ ≤ 1 / (1 - ε) * ‖g 2‖ := by
    simpa using mul_le_mul_of_nonneg_right h1ε_ge_one (norm_nonneg (g 2))
  have hsq :
      ((3 / 2 : ℝ) * Real.sqrt (3 * c)) ^ 2 ≤ (1 / (1 - ε) * Real.sqrt (c / ε)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hpoly : 0 ≤ (1 - 3 * ε) ^ 2 * (4 - 3 * ε) * c := by
      have h43 : 0 ≤ 4 - 3 * ε := by linarith
      positivity
    have hdiff : (1 - 3 * ε) ^ 2 * (4 - 3 * ε) = 4 - 27 * (1 - ε) ^ 2 * ε := by ring
    rw [hdiff] at hpoly
    have hdenom : 0 < (1 - ε) ^ 2 * ε := by positivity
    have hmul : (3 / 2 : ℝ) ^ 2 * (3 * c) * ((1 - ε) ^ 2 * ε) ≤ c := by nlinarith
    have hle_div : (3 / 2 : ℝ) ^ 2 * (3 * c) ≤ c / ((1 - ε) ^ 2 * ε) :=
      (le_div_iff₀ hdenom).mpr hmul
    have heq_rhs : c / ((1 - ε) ^ 2 * ε) = (1 / (1 - ε)) ^ 2 * (c / ε) := by
      field_simp [h1ε_pos.ne', hε₀.ne']
    rwa [heq_rhs] at hle_div
  have hsqrt_le : (3 / 2 : ℝ) * Real.sqrt (3 * c) ≤ 1 / (1 - ε) * Real.sqrt (c / ε) := by
    have hL : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (3 * c) := by positivity
    have hR : 0 ≤ 1 / (1 - ε) * Real.sqrt (c / ε) := by positivity
    exact (sq_le_sq₀ hL hR).mp hsq
  have hmul_add :
      1 / (1 - ε) * Real.sqrt (c / ε) + 1 / (1 - ε) * ‖g 2‖ =
        1 / (1 - ε) * (Real.sqrt (c / ε) + ‖g 2‖) := by ring
  linarith

/-- Radius-of-convergence specialization of `kappaB_ge_sqrt_div`. -/
theorem kappaB_ge_sqrt_div_of_lt_radius {g : ℕ → ℂ} {ε T : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hT₀ : 0 < T) (hR : ENNReal.ofReal T < gTwoRadius g) (hG : gTwoSeries g T ≤ ε) :
    1 / (1 - ε) * (Real.sqrt (‖g 2 ^ 2 - g 3‖ / ε) + ‖g 2‖) ≤ kappaB g ε T :=
  kappaB_ge_sqrt_div hε₀ hε₁ hT₀ (summable_gTwoTerm_of_lt_radius hT₀.le hR) hG

/-- Radius-of-convergence specialization of `kappaB_ge_three_halves_sqrt`. -/
theorem kappaB_ge_three_halves_sqrt_of_lt_radius {g : ℕ → ℂ} {ε T : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hT₀ : 0 < T) (hR : ENNReal.ofReal T < gTwoRadius g)
    (hG : gTwoSeries g T ≤ ε) :
    (3 / 2 : ℝ) * Real.sqrt (3 * ‖g 2 ^ 2 - g 3‖) + ‖g 2‖ ≤ kappaB g ε T :=
  kappaB_ge_three_halves_sqrt hε₀ hε₁ hT₀ (summable_gTwoTerm_of_lt_radius hT₀.le hR) hG

private lemma idSeq_gTwoTerm_hasSum {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1) :
    HasSum (fun m : ℕ ↦ gTwoTerm (idSeq ℂ) T (m + 2)) (T ^ 2 * (1 / (1 - T) ^ 2)) := by
  have hnorm : ‖T‖ < 1 := by
    rw [Real.norm_of_nonneg hT₀]
    exact hT₁
  have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hnorm).mul_left (T ^ 2)
  have hfun : (fun m : ℕ ↦ T ^ 2 * (↑((m + 1).choose 1) * T ^ m)) =
      fun m : ℕ ↦ gTwoTerm (idSeq ℂ) T (m + 2) := by
    ext m
    rw [gTwoTerm_of_two_le (idSeq ℂ) T (by omega), Nat.choose_one_right]
    have hnorm_c : ‖idSeq ℂ (m + 3) - idSeq ℂ 2 * idSeq ℂ (m + 2)‖ = (m : ℝ) + 1 := by
      simp only [idSeq_apply]
      have heq : ((m + 3 : ℕ) : ℂ) - ((2 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) =
          -(((m + 1 : ℕ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq, norm_neg, Complex.norm_real, Real.norm_natCast]
      push_cast
      ring
    rw [hnorm_c]
    push_cast
    ring
  rw [hfun] at hgeom
  simpa using hgeom

/-- Non-vacuity check on `g = idSeq ℂ`, `h = idSeq ℝ`, `ε = 1 / 4`, and `T = 1 / 3`:
all joint hypotheses hold with `g 2 ^ 2 - g 3 ≠ 0` and `kappaB g (1 / 4) (1 / 3) = 20 / 3`,
yielding non-vanishing for all `n : ℕ` and `x : ℂ` with `(20 / 3 : ℝ) * h (n - 1) < ‖x‖`. -/
theorem idSeq_table3_nonvacuity :
    idSeq ℂ 1 = 1 ∧ idSeq ℂ 2 ^ 2 - idSeq ℂ 3 ≠ 0 ∧
    idSeq ℝ 0 = 0 ∧ (∀ k, 1 ≤ k → 0 < idSeq ℝ k) ∧
    (∀ k, 1 ≤ k → idSeq ℝ k ≤ idSeq ℝ (k + 1)) ∧
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 3 ∧
    ENNReal.ofReal (1 / 3) < gTwoRadius (idSeq ℂ) ∧
    gTwoSeries (idSeq ℂ) (1 / 3) ≤ 1 / 4 ∧
    kappaB (idSeq ℂ) (1 / 4) (1 / 3) = 20 / 3 ∧
    (∀ (n : ℕ) (x : ℂ), (20 / 3 : ℝ) * idSeq ℝ (n - 1) < ‖x‖ →
      (attachedPoly (idSeq ℂ) (fun k ↦ (idSeq ℝ k : ℂ)) n).eval x ≠ 0) := by
  have hg1 : idSeq ℂ 1 = 1 := by simp [idSeq_apply]
  have hneq : idSeq ℂ 2 ^ 2 - idSeq ℂ 3 ≠ 0 := by
    simp only [idSeq_apply]
    norm_num
  have hh0 : idSeq ℝ 0 = 0 := by simp [idSeq_apply]
  have hh_pos : ∀ k, 1 ≤ k → 0 < idSeq ℝ k := by
    intro k hk
    simp only [idSeq_apply]
    exact Nat.cast_pos.mpr hk
  have hh_mono : ∀ k, 1 ≤ k → idSeq ℝ k ≤ idSeq ℝ (k + 1) := by
    intro k _
    simp only [idSeq_apply]
    exact Nat.cast_le.mpr (Nat.le_succ k)
  have hs_half : Summable (gTwoTerm (idSeq ℂ) (1 / 2)) :=
    (summable_nat_add_iff 2).mp (idSeq_gTwoTerm_hasSum (by norm_num) (by norm_num)).summable
  have hR : ENNReal.ofReal (1 / 3) < gTwoRadius (idSeq ℂ) := by
    have hle : ENNReal.ofReal (1 / 2) ≤ gTwoRadius (idSeq ℂ) :=
      le_gTwoRadius_of_summable (by norm_num) hs_half
    have hlt : ENNReal.ofReal (1 / 3) < ENNReal.ofReal (1 / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact lt_of_lt_of_le hlt hle
  have hG : gTwoSeries (idSeq ℂ) (1 / 3) ≤ 1 / 4 := by
    have hsum := idSeq_gTwoTerm_hasSum (T := 1 / 3) (by norm_num) (by norm_num)
    have htsum : gTwoSeries (idSeq ℂ) (1 / 3) = (1 / 3 : ℝ) ^ 2 * (1 / (1 - 1 / 3 : ℝ) ^ 2) := by
      rw [gTwoSeries_eq_tsum_add_two]
      have hcongr : (fun m : ℕ ↦ ‖idSeq ℂ (m + 3) - idSeq ℂ 2 * idSeq ℂ (m + 2)‖ *
          (1 / 3 : ℝ) ^ (m + 2)) = fun m : ℕ ↦ gTwoTerm (idSeq ℂ) (1 / 3) (m + 2) := by
        ext m
        rw [gTwoTerm_of_two_le (idSeq ℂ) (1 / 3) (by omega)]
      rw [hcongr]
      exact hsum.tsum_eq
    rw [htsum]
    norm_num
  have hkappa : kappaB (idSeq ℂ) (1 / 4) (1 / 3) = 20 / 3 := by
    rw [kappaB_def]
    simp only [idSeq_apply, Complex.norm_natCast]
    norm_num
  refine ⟨hg1, hneq, hh0, hh_pos, hh_mono, by norm_num, by norm_num, by norm_num,
    hR, hG, hkappa, fun n x hx ↦ ?_⟩
  rw [← hkappa] at hx
  exact eval_attachedPoly_ne_zero_B hg1 hh0 hh_pos hh_mono (by norm_num) (by norm_num)
    (by norm_num) hR hG hx

end Papers.arxiv_2101_04654
