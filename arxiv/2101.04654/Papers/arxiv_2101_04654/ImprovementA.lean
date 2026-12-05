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

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Growth and Non-Vanishing Estimates: Improvement A

Formalization of the Improvement A growth estimates, non-vanishing criteria, alternating-sign
bounds on the negative real ray, specialization to $\varepsilon = 1/2$, lower bounds on
$\kappa_\varepsilon$, and a concrete non-vacuity check on `idSeq`, following Heim and Neuhauser
(`arXiv:2101.04654`).

## Main declarations

* `eval_attachedPoly_sub_div_lt`: remainder estimate comparing $P_n^{g,h}(x)$ with
  $\frac{x}{h(n)} P_{n-1}^{g,h}(x)$ for $\lvert x \rvert > \kappa_\varepsilon h(n-1)$.
* `norm_eval_attachedPoly_bounds_A`: two-sided multiplicative growth bounds on
  $\lvert P_n^{g,h}(x) \rvert$ in terms of $\lvert P_{n-1}^{g,h}(x) \rvert$.
* `eval_attachedPoly_ne_zero_A`: non-vanishing of $P_n^{g,h}(x)$ for
  $\lvert x \rvert > \kappa_\varepsilon h(n-1)$.
* `eval_attachedPoly_real_sign_A`: positivity of $(-1)^n P_n^{g,h}(x)$ for real
  sequences and $x < -\kappa_\varepsilon h(n-1)$.
* `norm_eval_attachedPoly_old_bounds`, `eval_attachedPoly_old_ne_zero`,
  `eval_attachedPoly_old_real_sign`: specializations at $\varepsilon = 1/2$ and $T = 2/\kappa$.
* `kappaA_ge_div`, `kappaA_ge_div_of_lt_radius`, `kappaA_ge_four_mul_norm`,
  `kappaA_ge_four_mul_norm_of_lt_radius`: $\varepsilon$-dependent and $\varepsilon$-independent
  lower bounds on $\kappa_\varepsilon$.
* `improvementA_idSeq_nonvacuous`: joint non-vacuity check on `idSeq ℂ` and `idSeq ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2101.04654`):
  * Eq (`old`), Section 2: `norm_eval_attachedPoly_old_bounds`, `eval_attachedPoly_old_ne_zero`,
    `eval_attachedPoly_old_real_sign`.
  * Theorem (`schwaecher`) / Eq (`Th1:formel`), Sections 2.1 & 4: `eval_attachedPoly_sub_div_lt`.
  * Theorem (`versionA2`), Sections 2.1 & 4: `norm_eval_attachedPoly_bounds_A`.
  * Corollary (`schwaechererkorollar`), Section 2.1: `eval_attachedPoly_ne_zero_A`, together with
    the real alternating-sign consequence `eval_attachedPoly_real_sign_A`.
  * Proposition on lower bound of $\kappa_\varepsilon$ / Eq (`eq:kappaschwaecher`), Section 2.1:
    `kappaA_ge_div`, `kappaA_ge_div_of_lt_radius`, `kappaA_ge_four_mul_norm`,
    `kappaA_ge_four_mul_norm_of_lt_radius`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04654

open Polynomial
open scoped ENNReal

private lemma h_nonneg {h : ℕ → ℝ} (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k) (k : ℕ) :
    0 ≤ h k := by
  cases k with
  | zero => simp [hh₀]
  | succ m => exact (hh_pos (m + 1) (by omega)).le

private lemma h_mono {h : ℕ → ℝ} (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1)) :
    Monotone h := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  cases k with
  | zero =>
    rw [hh₀]
    exact (hh_pos 1 le_rfl).le
  | succ m => exact hh_mono (m + 1) (by omega)

private lemma kappaA_pos {ε T : ℝ} (hε₁ : ε < 1) (hT₀ : 0 < T) : 0 < kappaA ε T := by
  rw [kappaA_def]
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  positivity

private lemma norm_x_pos_of_kappaA_lt {h : ℕ → ℝ} {ε T : ℝ} {n : ℕ} {x : ℂ}
    (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hx : kappaA ε T * h (n - 1) < ‖x‖) :
    0 < ‖x‖ := by
  have hκ : 0 < kappaA ε T := kappaA_pos hε₁ hT₀
  have hh : 0 ≤ h (n - 1) := h_nonneg hh₀ hh_pos (n - 1)
  exact (mul_nonneg hκ.le hh).trans_lt hx

private lemma norm_bounds_of_norm_sub_lt {ε : ℝ} {a b : ℂ} (hsub : ‖b - a‖ < ε * ‖a‖) :
    (1 - ε) * ‖a‖ < ‖b‖ ∧ ‖b‖ < (1 + ε) * ‖a‖ := by
  have h1 : ‖a‖ - ‖b‖ ≤ ‖b - a‖ := (norm_sub_norm_le a b).trans_eq (norm_sub_rev a b)
  have h2 : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by
    simpa [sub_add_cancel] using norm_add_le (b - a) a
  constructor <;> linarith

private lemma eval_attachedPoly_sub_div_lt_and_pos
    {g : ℕ → ℂ} {h : ℕ → ℝ} {ε T : ℝ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hR : ENNReal.ofReal T < gOneRadius g) (hG : gOneSeries g T ≤ ε) :
    ∀ n : ℕ, ∀ x : ℂ, kappaA ε T * h (n - 1) < ‖x‖ →
      0 < ‖(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x‖ ∧
        (1 ≤ n →
          ‖(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x -
              (x / (h n : ℂ)) *
                (attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ <
            ε * (‖x‖ / h n) *
              ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    cases n with
    | zero =>
      simp only [attachedPoly_zero, eval_one, norm_one, zero_lt_one, true_and]
      intro hn
      omega
    | succ m =>
      let hℂ : ℕ → ℂ := fun k ↦ (h k : ℂ)
      let P : ℕ → ℂ := fun k ↦ (attachedPoly g hℂ k).eval x
      change 0 < ‖P (m + 1)‖ ∧
        (1 ≤ m + 1 → ‖P (m + 1) - (x / (h (m + 1) : ℂ)) * P m‖ < ε * (‖x‖ / h (m + 1)) * ‖P m‖)
      have hx_step : kappaA ε T * h m < ‖x‖ := by simpa using hx
      have hxpos : 0 < ‖x‖ := norm_x_pos_of_kappaA_lt hh₀ hh_pos hε₁ hT₀ hx
      have hκpos : 0 < kappaA ε T := kappaA_pos hε₁ hT₀
      have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
      have hm1_pos : 0 < h (m + 1) := hh_pos (m + 1) (by omega)
      have hmono : Monotone h := h_mono hh₀ hh_pos hh_mono
      have ih_all : ∀ j ≤ m, 0 < ‖P j‖ ∧
          (1 ≤ j → ‖P j - (x / (h j : ℂ)) * P (j - 1)‖ < ε * (‖x‖ / h j) * ‖P (j - 1)‖) := by
        intro j hj
        have hxj : kappaA ε T * h (j - 1) < ‖x‖ := by
          have hjle : h (j - 1) ≤ h m := hmono (by omega)
          exact (mul_le_mul_of_nonneg_left hjle hκpos.le).trans_lt hx_step
        exact ih j (by omega) x hxj
      have hPm_pos : 0 < ‖P m‖ := (ih_all m le_rfl).1
      have hdiff_eq :
          P (m + 1) - (x / (h (m + 1) : ℂ)) * P m =
            (x / (h (m + 1) : ℂ)) * ∑ k ∈ Finset.Icc 1 m, g (k + 1) * P (m - k) :=
        eval_attachedPoly_sub_div hg m x
      have hnorm_div : ‖x / (h (m + 1) : ℂ)‖ = ‖x‖ / h (m + 1) := by
        rw [norm_div, Complex.norm_of_nonneg hm1_pos.le]
      have hdiff_le :
          ‖P (m + 1) - (x / (h (m + 1) : ℂ)) * P m‖ ≤
            (‖x‖ / h (m + 1)) * ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * ‖P (m - k)‖ := by
        rw [hdiff_eq, norm_mul, hnorm_div]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul]
      have hdiff_lt :
          ‖P (m + 1) - (x / (h (m + 1) : ℂ)) * P m‖ < ε * (‖x‖ / h (m + 1)) * ‖P m‖ := by
        by_cases hzero : ∀ k ∈ Finset.Icc 1 m, g (k + 1) = 0
        · have hsum0 : ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * ‖P (m - k)‖ = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by simp [hzero k hk]
          rw [hsum0, mul_zero] at hdiff_le
          exact hdiff_le.trans_lt (by positivity)
        · push Not at hzero
          obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hzero
          have hk₀_icc := Finset.mem_Icc.mp hk₀_mem
          have hm1 : 1 ≤ m := by omega
          have hm_pos : 0 < h m := hh_pos m hm1
          let r : ℝ := h m / ((1 - ε) * ‖x‖)
          have hr_pos : 0 < r := by positivity
          have hj_step : ∀ j, 1 ≤ j → j ≤ m → ‖P (j - 1)‖ < r * ‖P j‖ := by
            intro j hj1 hjm
            have hj_pos : 0 < h j := hh_pos j hj1
            have hj_sub := (ih_all j hjm).2 hj1
            have hnorm_j : ‖(x / (h j : ℂ)) * P (j - 1)‖ = (‖x‖ / h j) * ‖P (j - 1)‖ := by
              rw [norm_mul, norm_div, Complex.norm_of_nonneg hj_pos.le]
            rw [mul_assoc] at hj_sub
            rw [← hnorm_j] at hj_sub
            have hlow := (norm_bounds_of_norm_sub_lt hj_sub).1
            rw [hnorm_j, ← mul_assoc] at hlow
            have hlt1 : ‖P (j - 1)‖ < (h j / ((1 - ε) * ‖x‖)) * ‖P j‖ := by
              calc
                ‖P (j - 1)‖
                    = (h j / ((1 - ε) * ‖x‖)) * ((1 - ε) * (‖x‖ / h j) * ‖P (j - 1)‖) := by
                  field_simp
                _ < (h j / ((1 - ε) * ‖x‖)) * ‖P j‖ :=
                  mul_lt_mul_of_pos_left hlow (by positivity)
            have hle_r : h j / ((1 - ε) * ‖x‖) ≤ r := by
              dsimp [r]
              gcongr
              exact hmono hjm
            exact hlt1.trans_le (mul_le_mul_of_nonneg_right hle_r (norm_nonneg _))
          have hk_bound : ∀ k, 1 ≤ k → k ≤ m → ‖P (m - k)‖ < ‖P m‖ * r ^ k := by
            intro k hk1 hkm
            induction k with
            | zero => omega
            | succ k' ihk =>
              by_cases hk'0 : k' = 0
              · subst hk'0
                simpa [pow_one, mul_comm] using hj_step m hm1 le_rfl
              · have hk'1 : 1 ≤ k' := by omega
                have hstep := hj_step (m - k') (by omega) (by omega)
                have heq : m - k' - 1 = m - (k' + 1) := by omega
                rw [heq] at hstep
                calc
                  ‖P (m - (k' + 1))‖ < r * ‖P (m - k')‖ := hstep
                  _ < r * (‖P m‖ * r ^ k') :=
                    mul_lt_mul_of_pos_left (ihk hk'1 (by omega)) hr_pos
                  _ = ‖P m‖ * r ^ (k' + 1) := by ring
          have hsum_lt :
              ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * ‖P (m - k)‖ <
                ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * (‖P m‖ * r ^ k) := by
            refine Finset.sum_lt_sum ?_ ⟨k₀, hk₀_mem, ?_⟩
            · intro k hk
              have hk_icc := Finset.mem_Icc.mp hk
              exact mul_le_mul_of_nonneg_left (hk_bound k hk_icc.1 hk_icc.2).le (norm_nonneg _)
            · exact mul_lt_mul_of_pos_left (hk_bound k₀ hk₀_icc.1 hk₀_icc.2)
                (norm_pos_iff.mpr hk₀_ne)
          have hr_lt_T : r < T := by
            dsimp [r]
            rw [div_lt_iff₀ (mul_pos h1ε hxpos)]
            have hmul : h m < (1 - ε) * T * ‖x‖ := by
              rw [kappaA_def] at hx_step
              have h1 : (1 / (1 - ε) * (1 / T)) * h m < ‖x‖ := hx_step
              have hpos : 0 < (1 - ε) * T := mul_pos h1ε hT₀
              calc
                h m = ((1 - ε) * T) * ((1 / (1 - ε) * (1 / T)) * h m) := by
                  field_simp
                _ < ((1 - ε) * T) * ‖x‖ := mul_lt_mul_of_pos_left h1 hpos
                _ = (1 - ε) * T * ‖x‖ := by ring
            linarith
          have hs_T : Summable (gOneTerm g T) := summable_gOneTerm_of_lt_radius hT₀.le hR
          have hseries_le :
              ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * r ^ k ≤ ε := by
            calc
              ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * r ^ k
                  ≤ ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * T ^ k :=
                Finset.sum_le_sum fun k _ ↦
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_lt_T.le k)
                    (norm_nonneg _)
              _ ≤ gOneSeries g T := sum_Icc_norm_mul_pow_le_gOneSeries hT₀.le hs_T m
              _ ≤ ε := hG
          have hsum_bound :
              ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * ‖P (m - k)‖ < ‖P m‖ * ε := by
            calc
              ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * ‖P (m - k)‖
                  < ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * (‖P m‖ * r ^ k) := hsum_lt
              _ = ‖P m‖ * ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * r ^ k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
              _ ≤ ‖P m‖ * ε := mul_le_mul_of_nonneg_left hseries_le (norm_nonneg _)
          calc
            ‖P (m + 1) - (x / (h (m + 1) : ℂ)) * P m‖
                ≤ (‖x‖ / h (m + 1)) * ∑ k ∈ Finset.Icc 1 m, ‖g (k + 1)‖ * ‖P (m - k)‖ := hdiff_le
            _ < (‖x‖ / h (m + 1)) * (‖P m‖ * ε) :=
              mul_lt_mul_of_pos_left hsum_bound (by positivity)
            _ = ε * (‖x‖ / h (m + 1)) * ‖P m‖ := by ring
      have hnorm_lead : ‖(x / (h (m + 1) : ℂ)) * P m‖ = (‖x‖ / h (m + 1)) * ‖P m‖ := by
        rw [norm_mul, hnorm_div]
      have hdiff_lt' :
          ‖P (m + 1) - (x / (h (m + 1) : ℂ)) * P m‖ < ε * ‖(x / (h (m + 1) : ℂ)) * P m‖ := by
        rwa [hnorm_lead, ← mul_assoc]
      have hlow_succ := (norm_bounds_of_norm_sub_lt hdiff_lt').1
      rw [hnorm_lead] at hlow_succ
      have hpos_succ : 0 < ‖P (m + 1)‖ := hlow_succ.trans' (by positivity)
      exact ⟨hpos_succ, fun _ ↦ hdiff_lt⟩

/-- Growth remainder estimate: for `g 1 = 1`, `h 0 = 0` with `0 < h k ≤ h (k + 1)` for `k ≥ 1`,
`0 < ε < 1`, `0 < T` strictly within the convergence radius of `gOneSeries g`, `gOneSeries g T ≤ ε`,
`1 ≤ n`, and `kappaA ε T * h (n - 1) < ‖x‖`, the difference
`(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x - (x / h n) * (attachedPoly g ... (n - 1)).eval x`
has norm strictly less than `ε * (‖x‖ / h n) * ‖(attachedPoly g ... (n - 1)).eval x‖`. -/
theorem eval_attachedPoly_sub_div_lt {g : ℕ → ℂ} {h : ℕ → ℝ} {ε T : ℝ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hR : ENNReal.ofReal T < gOneRadius g) (hG : gOneSeries g T ≤ ε)
    {n : ℕ} (hn : 1 ≤ n) {x : ℂ} (hx : kappaA ε T * h (n - 1) < ‖x‖) :
    ‖(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x -
        (x / (h n : ℂ)) * (attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ <
      ε * (‖x‖ / h n) * ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ :=
  (eval_attachedPoly_sub_div_lt_and_pos hg hh₀ hh_pos hh_mono hε₀ hε₁ hT₀ hR hG n x hx).2 hn

/-- Two-sided multiplicative growth bounds: under `g 1 = 1`, `h 0 = 0`, `0 < h k ≤ h (k + 1)` for
`k ≥ 1`, `0 < ε < 1`, `0 < T` strictly within the convergence radius of `gOneSeries g`, and
`gOneSeries g T ≤ ε`, we have for `1 ≤ n` and `kappaA ε T * h (n - 1) < ‖x‖` that
`(1 - ε) * (‖x‖ / h n) * ‖P_{n-1}(x)‖ < ‖P_n(x)‖ < (1 + ε) * (‖x‖ / h n) * ‖P_{n-1}(x)‖`. -/
theorem norm_eval_attachedPoly_bounds_A {g : ℕ → ℂ} {h : ℕ → ℝ} {ε T : ℝ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hR : ENNReal.ofReal T < gOneRadius g) (hG : gOneSeries g T ≤ ε)
    {n : ℕ} (hn : 1 ≤ n) {x : ℂ} (hx : kappaA ε T * h (n - 1) < ‖x‖) :
    (1 - ε) * (‖x‖ / h n) * ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ <
        ‖(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x‖ ∧
      ‖(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x‖ <
        (1 + ε) * (‖x‖ / h n) * ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ := by
  have hn_pos : 0 < h n := hh_pos n hn
  have hnorm_lead :
      ‖(x / (h n : ℂ)) * (attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ =
        (‖x‖ / h n) * ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ := by
    rw [norm_mul, norm_div, Complex.norm_of_nonneg hn_pos.le]
  have hsub := eval_attachedPoly_sub_div_lt hg hh₀ hh_pos hh_mono hε₀ hε₁ hT₀ hR hG hn hx
  have hsub' :
      ‖(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x -
          (x / (h n : ℂ)) * (attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ <
        ε * ‖(x / (h n : ℂ)) * (attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ := by
    rwa [hnorm_lead, ← mul_assoc]
  have hbounds := norm_bounds_of_norm_sub_lt hsub'
  rwa [hnorm_lead, ← mul_assoc, ← mul_assoc] at hbounds

/-- Non-vanishing criterion: under the growth series assumptions for `g` and monotonicity
assumptions for `h`, `(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x ≠ 0` whenever
`kappaA ε T * h (n - 1) < ‖x‖`. -/
theorem eval_attachedPoly_ne_zero_A {g : ℕ → ℂ} {h : ℕ → ℝ} {ε T : ℝ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hR : ENNReal.ofReal T < gOneRadius g) (hG : gOneSeries g T ≤ ε)
    (n : ℕ) {x : ℂ} (hx : kappaA ε T * h (n - 1) < ‖x‖) :
    (attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x ≠ 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hκ : 0 < kappaA ε T := kappaA_pos hε₁ hT₀
    have hxm : kappaA ε T * h (m - 1) < ‖x‖ := by
      have hmle : h (m - 1) ≤ h m := h_mono hh₀ hh_pos hh_mono (by omega)
      exact (mul_le_mul_of_nonneg_left hmle hκ.le).trans_lt hx
    have hPm_ne : (attachedPoly g (fun k ↦ (h k : ℂ)) m).eval x ≠ 0 := ih hxm
    have hPm_pos : 0 < ‖(attachedPoly g (fun k ↦ (h k : ℂ)) m).eval x‖ := norm_pos_iff.mpr hPm_ne
    have hlow :=
      (norm_eval_attachedPoly_bounds_A hg hh₀ hh_pos hh_mono hε₀ hε₁ hT₀ hR hG
        (n := m + 1) (by omega) hx).1
    simp only [Nat.add_sub_cancel] at hlow
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
    have hxpos : 0 < ‖x‖ := norm_x_pos_of_kappaA_lt hh₀ hh_pos hε₁ hT₀ hx
    have hm1_pos : 0 < h (m + 1) := hh_pos (m + 1) (by omega)
    have hsucc_pos : 0 < ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (m + 1)).eval x‖ :=
      hlow.trans' (by positivity)
    exact norm_pos_iff.mp hsucc_pos

/-- Alternating sign property on the negative real ray: for real sequences `g, h` with `g 1 = 1`,
`h 0 = 0`, and `0 < h k ≤ h (k + 1)` for `k ≥ 1`, under the growth series conditions for `g`
embedded into `ℂ`, we have `0 < (-1 : ℝ) ^ n * (attachedPoly g h n).eval x` whenever
`x < -kappaA ε T * h (n - 1)`. -/
theorem eval_attachedPoly_real_sign_A {g h : ℕ → ℝ} {ε T : ℝ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hR : ENNReal.ofReal T < gOneRadius fun k ↦ (g k : ℂ))
    (hG : gOneSeries (fun k ↦ (g k : ℂ)) T ≤ ε)
    (n : ℕ) {x : ℝ} (hx : x < -kappaA ε T * h (n - 1)) :
    0 < (-1 : ℝ) ^ n * (attachedPoly g h n).eval x := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at hx
    have hκ : 0 < kappaA ε T := kappaA_pos hε₁ hT₀
    have hmono : Monotone h := h_mono hh₀ hh_pos hh_mono
    have hxm : x < -kappaA ε T * h (m - 1) := by
      have hmle : h (m - 1) ≤ h m := hmono (by omega)
      have hneg : -kappaA ε T * h m ≤ -kappaA ε T * h (m - 1) := by nlinarith
      exact hx.trans_le hneg
    have ih_m : 0 < (-1 : ℝ) ^ m * (attachedPoly g h m).eval x := ih hxm
    have hm_nonneg : 0 ≤ h m := h_nonneg hh₀ hh_pos m
    have hx_neg : x < 0 := by nlinarith
    have hxℂ : kappaA ε T * h m < ‖(x : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx_neg]
      linarith
    have hgℂ : (fun k ↦ (g k : ℂ)) 1 = 1 := by simp [hg]
    have hsubℂ :=
      eval_attachedPoly_sub_div_lt hgℂ hh₀ hh_pos hh_mono hε₀ hε₁ hT₀ hR hG
        (n := m + 1) (by omega) hxℂ
    simp only [Nat.add_sub_cancel] at hsubℂ
    have heval_cast : ∀ k,
        (attachedPoly (fun j ↦ (g j : ℂ)) (fun j ↦ (h j : ℂ)) k).eval (x : ℂ) =
          (((attachedPoly g h k).eval x : ℝ) : ℂ) := by
      intro k
      have hmap :
          (attachedPoly g h k).map Complex.ofRealHom =
            attachedPoly (fun j ↦ (g j : ℂ)) (fun j ↦ (h j : ℂ)) k :=
        map_attachedPoly Complex.ofRealHom g h k
      have hx_hom : (x : ℂ) = Complex.ofRealHom x := rfl
      rw [hx_hom, ← hmap, Polynomial.eval_map]
      simpa using
        (Polynomial.hom_eval₂ (attachedPoly g h k) (RingHom.id ℝ) Complex.ofRealHom x).symm
    rw [heval_cast (m + 1), heval_cast m] at hsubℂ
    have hcast_diff :
        (((attachedPoly g h (m + 1)).eval x : ℝ) : ℂ) -
            ((x : ℂ) / (h (m + 1) : ℂ)) * (((attachedPoly g h m).eval x : ℝ) : ℂ) =
          (((attachedPoly g h (m + 1)).eval x -
              (x / h (m + 1)) * (attachedPoly g h m).eval x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast_diff, Complex.norm_real, Complex.norm_real, Complex.norm_real] at hsubℂ
    set p : ℝ := (attachedPoly g h m).eval x
    set q : ℝ := (attachedPoly g h (m + 1)).eval x
    have ih_p : 0 < (-1 : ℝ) ^ m * p := ih_m
    have hpm_abs : ‖p‖ = (-1 : ℝ) ^ m * p := by
      have habs : |p| = (-1 : ℝ) ^ m * p := by
        have h1 : |(-1 : ℝ) ^ m * p| = |(-1 : ℝ) ^ m| * |p| := abs_mul _ _
        have h2 : |(-1 : ℝ) ^ m| = 1 := by simp
        rw [h2, one_mul, abs_of_pos ih_p] at h1
        exact h1.symm
      simpa [Real.norm_eq_abs] using habs
    have hx_abs : ‖x‖ = -x := by
      rw [Real.norm_eq_abs, abs_of_neg hx_neg]
    have hdiff_abs :
        |q - (x / h (m + 1)) * p| < ε * (-x / h (m + 1)) * ((-1 : ℝ) ^ m * p) := by
      simpa [Real.norm_eq_abs, hpm_abs, hx_abs] using hsubℂ
    have hsign_abs :
        (-1 : ℝ) ^ (m + 1) * ((x / h (m + 1)) * p) - (-1 : ℝ) ^ (m + 1) * q ≤
          |q - (x / h (m + 1)) * p| := by
      have hpow : |(-1 : ℝ) ^ (m + 1)| = 1 := by simp
      calc
        (-1 : ℝ) ^ (m + 1) * ((x / h (m + 1)) * p) - (-1 : ℝ) ^ (m + 1) * q
            = (-1 : ℝ) ^ (m + 1) * ((x / h (m + 1)) * p - q) := by ring
        _ ≤ |(-1 : ℝ) ^ (m + 1) * ((x / h (m + 1)) * p - q)| := le_abs_self _
        _ = |(-1 : ℝ) ^ (m + 1)| * |((x / h (m + 1)) * p - q)| := abs_mul _ _
        _ = |q - (x / h (m + 1)) * p| := by rw [hpow, one_mul, abs_sub_comm]
    have hlead :
        (-1 : ℝ) ^ (m + 1) * ((x / h (m + 1)) * p) = (-x / h (m + 1)) * ((-1 : ℝ) ^ m * p) := by
      rw [pow_succ]
      ring
    have hlt :
        (1 - ε) * (-x / h (m + 1)) * ((-1 : ℝ) ^ m * p) < (-1 : ℝ) ^ (m + 1) * q := by
      linarith [hsign_abs, hdiff_abs, hlead]
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
    have hnx : 0 < -x := neg_pos.mpr hx_neg
    have hm1_pos : 0 < h (m + 1) := hh_pos (m + 1) (by omega)
    exact hlt.trans' (by positivity)

private lemma kappaA_half_two_div {κ : ℝ} (hκ : 0 < κ) : kappaA (1 / 2) (2 / κ) = κ := by
  rw [kappaA_def]
  field_simp
  norm_num

/-- Two-sided multiplicative growth bounds at `ε = 1 / 2` and `T = 2 / κ`: if `0 < κ`,
`ENNReal.ofReal (2 / κ) < gOneRadius g`, and `gOneSeries g (2 / κ) ≤ 1 / 2`, then for `1 ≤ n` and
`κ * h (n - 1) < ‖x‖`,
`(‖x‖ / (2 * h n)) * ‖P_{n-1}(x)‖ < ‖P_n(x)‖ < (3 * ‖x‖ / (2 * h n)) * ‖P_{n-1}(x)‖`. -/
theorem norm_eval_attachedPoly_old_bounds {g : ℕ → ℂ} {h : ℕ → ℝ} {κ : ℝ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hκ : 0 < κ) (hR : ENNReal.ofReal (2 / κ) < gOneRadius g)
    (hG : gOneSeries g (2 / κ) ≤ 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) {x : ℂ} (hx : κ * h (n - 1) < ‖x‖) :
    (‖x‖ / (2 * h n)) * ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ <
        ‖(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x‖ ∧
      ‖(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x‖ <
        (3 * ‖x‖ / (2 * h n)) * ‖(attachedPoly g (fun k ↦ (h k : ℂ)) (n - 1)).eval x‖ := by
  have hx' : kappaA (1 / 2) (2 / κ) * h (n - 1) < ‖x‖ := by
    rwa [kappaA_half_two_div hκ]
  have hb :=
    norm_eval_attachedPoly_bounds_A hg hh₀ hh_pos hh_mono (ε := 1 / 2) (T := 2 / κ)
      (by norm_num) (by norm_num) (by positivity) hR hG hn hx'
  have hlhs : (1 - (1 / 2 : ℝ)) * (‖x‖ / h n) = ‖x‖ / (2 * h n) := by ring
  have hrhs : (1 + (1 / 2 : ℝ)) * (‖x‖ / h n) = 3 * ‖x‖ / (2 * h n) := by ring
  rw [hlhs, hrhs] at hb
  exact hb

/-- Non-vanishing criterion at `ε = 1 / 2` and `T = 2 / κ`: if `0 < κ`,
`ENNReal.ofReal (2 / κ) < gOneRadius g`, and `gOneSeries g (2 / κ) ≤ 1 / 2`, then
`(attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x ≠ 0` whenever `κ * h (n - 1) < ‖x‖`. -/
theorem eval_attachedPoly_old_ne_zero {g : ℕ → ℂ} {h : ℕ → ℝ} {κ : ℝ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hκ : 0 < κ) (hR : ENNReal.ofReal (2 / κ) < gOneRadius g)
    (hG : gOneSeries g (2 / κ) ≤ 1 / 2)
    (n : ℕ) {x : ℂ} (hx : κ * h (n - 1) < ‖x‖) :
    (attachedPoly g (fun k ↦ (h k : ℂ)) n).eval x ≠ 0 := by
  have hx' : kappaA (1 / 2) (2 / κ) * h (n - 1) < ‖x‖ := by
    rwa [kappaA_half_two_div hκ]
  exact eval_attachedPoly_ne_zero_A hg hh₀ hh_pos hh_mono (ε := 1 / 2) (T := 2 / κ)
    (by norm_num) (by norm_num) (by positivity) hR hG n hx'

/-- Alternating sign property on the negative real ray at `ε = 1 / 2` and `T = 2 / κ`: for real
sequences `g, h` with `g 1 = 1`, `h 0 = 0`, `0 < h k ≤ h (k + 1)` for `k ≥ 1`, `0 < κ`,
`ENNReal.ofReal (2 / κ) < gOneRadius (fun k ↦ (g k : ℂ))`, and
`gOneSeries (fun k ↦ (g k : ℂ)) (2 / κ) ≤ 1 / 2`, we have
`0 < (-1 : ℝ) ^ n * (attachedPoly g h n).eval x` whenever `x < -κ * h (n - 1)`. -/
theorem eval_attachedPoly_old_real_sign {g h : ℕ → ℝ} {κ : ℝ}
    (hg : g 1 = 1) (hh₀ : h 0 = 0) (hh_pos : ∀ k, 1 ≤ k → 0 < h k)
    (hh_mono : ∀ k, 1 ≤ k → h k ≤ h (k + 1))
    (hκ : 0 < κ) (hR : ENNReal.ofReal (2 / κ) < gOneRadius fun k ↦ (g k : ℂ))
    (hG : gOneSeries (fun k ↦ (g k : ℂ)) (2 / κ) ≤ 1 / 2)
    (n : ℕ) {x : ℝ} (hx : x < -κ * h (n - 1)) :
    0 < (-1 : ℝ) ^ n * (attachedPoly g h n).eval x := by
  have hx' : x < -kappaA (1 / 2) (2 / κ) * h (n - 1) := by
    rwa [kappaA_half_two_div hκ]
  exact eval_attachedPoly_real_sign_A hg hh₀ hh_pos hh_mono (ε := 1 / 2) (T := 2 / κ)
    (by norm_num) (by norm_num) (by positivity) hR hG n hx'

/-- Lower bound on `kappaA ε T` depending on `ε`: for `0 < ε < 1`, `0 < T`, and a summable
growth series satisfying `gOneSeries g T ≤ ε`, we have `‖g 2‖ / ((1 - ε) * ε) ≤ kappaA ε T`. -/
theorem kappaA_ge_div {g : ℕ → ℂ} {ε T : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hs : Summable (gOneTerm g T)) (hG : gOneSeries g T ≤ ε) :
    ‖g 2‖ / ((1 - ε) * ε) ≤ kappaA ε T := by
  have hmul : ‖g 2‖ * T ≤ ε := (norm_mul_le_gOneSeries hT₀.le hs).trans hG
  have hg2_le : ‖g 2‖ ≤ ε / T := (le_div_iff₀ hT₀).mpr hmul
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hden : 0 < (1 - ε) * ε := mul_pos h1ε hε₀
  rw [kappaA_def]
  calc
    ‖g 2‖ / ((1 - ε) * ε) ≤ (ε / T) / ((1 - ε) * ε) :=
      div_le_div_of_nonneg_right hg2_le hden.le
    _ = 1 / (1 - ε) * (1 / T) := by field_simp

/-- Radius-of-convergence specialization of `kappaA_ge_div`. -/
theorem kappaA_ge_div_of_lt_radius {g : ℕ → ℂ} {ε T : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hR : ENNReal.ofReal T < gOneRadius g) (hG : gOneSeries g T ≤ ε) :
    ‖g 2‖ / ((1 - ε) * ε) ≤ kappaA ε T :=
  kappaA_ge_div hε₀ hε₁ hT₀ (summable_gOneTerm_of_lt_radius hT₀.le hR) hG

/-- Universal `ε`-independent lower bound on `kappaA ε T`: for `0 < ε < 1`, `0 < T`, and a
summable growth series satisfying `gOneSeries g T ≤ ε`, we have `4 * ‖g 2‖ ≤ kappaA ε T`. -/
theorem kappaA_ge_four_mul_norm {g : ℕ → ℂ} {ε T : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hs : Summable (gOneTerm g T)) (hG : gOneSeries g T ≤ ε) :
    4 * ‖g 2‖ ≤ kappaA ε T := by
  have hdiv := kappaA_ge_div hε₀ hε₁ hT₀ hs hG
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hden : 0 < (1 - ε) * ε := mul_pos h1ε hε₀
  have hquad : 4 * ((1 - ε) * ε) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * ε)]
  have hle : 4 * ‖g 2‖ ≤ ‖g 2‖ / ((1 - ε) * ε) := by
    rw [le_div_iff₀ hden]
    calc
      4 * ‖g 2‖ * ((1 - ε) * ε) = ‖g 2‖ * (4 * ((1 - ε) * ε)) := by ring
      _ ≤ ‖g 2‖ * 1 := mul_le_mul_of_nonneg_left hquad (norm_nonneg _)
      _ = ‖g 2‖ := mul_one _
  exact hle.trans hdiv

/-- Radius-of-convergence specialization of `kappaA_ge_four_mul_norm`. -/
theorem kappaA_ge_four_mul_norm_of_lt_radius {g : ℕ → ℂ} {ε T : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hT₀ : 0 < T)
    (hR : ENNReal.ofReal T < gOneRadius g) (hG : gOneSeries g T ≤ ε) :
    4 * ‖g 2‖ ≤ kappaA ε T :=
  kappaA_ge_four_mul_norm hε₀ hε₁ hT₀ (summable_gOneTerm_of_lt_radius hT₀.le hR) hG

private lemma nat_add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- Non-vacuity check on the identity sequences `g = idSeq ℂ` and `h = idSeq ℝ`: for `ε = 1 / 2`
and `T = 1 / 6`, all growth and monotonicity hypotheses hold jointly with
`kappaA (1 / 2) (1 / 6) = 12`, yielding non-vanishing of
`attachedPoly (idSeq ℂ) (fun k ↦ (idSeq ℝ k : ℂ)) n` whenever `12 * ((n - 1 : ℕ) : ℝ) < ‖x‖`. -/
theorem improvementA_idSeq_nonvacuous :
    idSeq ℂ 1 = 1 ∧
      idSeq ℝ 0 = 0 ∧
      (∀ k, 1 ≤ k → 0 < idSeq ℝ k) ∧
      (∀ k, 1 ≤ k → idSeq ℝ k ≤ idSeq ℝ (k + 1)) ∧
      ENNReal.ofReal (1 / 6 : ℝ) < gOneRadius (idSeq ℂ) ∧
      gOneSeries (idSeq ℂ) (1 / 6) ≤ 1 / 2 ∧
      kappaA (1 / 2) (1 / 6) = 12 ∧
      (∀ n : ℕ, ∀ x : ℂ, 12 * ((n - 1 : ℕ) : ℝ) < ‖x‖ →
        (attachedPoly (idSeq ℂ) (fun k ↦ (idSeq ℝ k : ℂ)) n).eval x ≠ 0) := by
  have hg1 : idSeq ℂ 1 = 1 := by simp [idSeq_apply]
  have hh0 : idSeq ℝ 0 = 0 := by simp [idSeq_apply]
  have hh_pos : ∀ k, 1 ≤ k → 0 < idSeq ℝ k := by
    intro k hk
    rw [idSeq_apply]
    exact_mod_cast hk
  have hh_mono : ∀ k, 1 ≤ k → idSeq ℝ k ≤ idSeq ℝ (k + 1) := by
    intro k _
    simp [idSeq_apply]
  have hs_third : Summable (gOneTerm (idSeq ℂ) (1 / 3)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1))
    · by_cases hk : k = 0
      · simp [hk]
      · rw [gOneTerm_def, ite_eq_right hk]
        positivity
    · by_cases hk : k = 0
      · simp [hk]
      · rw [gOneTerm_def, ite_eq_right hk, idSeq_apply, Complex.norm_natCast]
        have hle : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast nat_add_one_le_two_pow k
        calc
          ((k + 1 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k ≤ (2 : ℝ) ^ k * (1 / 3 : ℝ) ^ k := by gcongr
          _ = (2 / 3 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hR : ENNReal.ofReal (1 / 6 : ℝ) < gOneRadius (idSeq ℂ) := by
    have hrad : ENNReal.ofReal (1 / 3 : ℝ) ≤ gOneRadius (idSeq ℂ) :=
      le_gOneRadius_of_summable (by norm_num) hs_third
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num) |>.trans_le hrad
  have hG : gOneSeries (idSeq ℂ) (1 / 6) ≤ 1 / 2 := by
    rw [gOneSeries_eq_tsum_succ]
    have hgeom : Summable (fun k : ℕ ↦ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left _
    have hle : ∀ k : ℕ, ‖idSeq ℂ (k + 2)‖ * (1 / 6 : ℝ) ^ (k + 1) ≤
        (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
      intro k
      rw [idSeq_apply, Complex.norm_natCast]
      have hpow : ((k + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast nat_add_one_le_two_pow (k + 1)
      calc
        ((k + 2 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ (k + 1)
            ≤ (2 : ℝ) ^ (k + 1) * (1 / 6 : ℝ) ^ (k + 1) := by gcongr
        _ = (1 / 3 : ℝ) ^ (k + 1) := by rw [← mul_pow]; norm_num
        _ = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by ring
    have hs_succ : Summable (fun k : ℕ ↦ ‖idSeq ℂ (k + 2)‖ * (1 / 6 : ℝ) ^ (k + 1)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hgeom
    calc
      ∑' k : ℕ, ‖idSeq ℂ (k + 2)‖ * (1 / 6 : ℝ) ^ (k + 1)
          ≤ ∑' k : ℕ, (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := hs_succ.tsum_le_tsum hle hgeom
      _ = (1 / 3 : ℝ) * ∑' k : ℕ, (1 / 3 : ℝ) ^ k := tsum_mul_left
      _ = (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 1 / 2 := by norm_num
  have hκ : kappaA (1 / 2) (1 / 6) = 12 := by
    rw [kappaA_def]
    norm_num
  refine ⟨hg1, hh0, hh_pos, hh_mono, hR, hG, hκ, fun n x hx ↦ ?_⟩
  have hx' : kappaA (1 / 2) (1 / 6) * idSeq ℝ (n - 1) < ‖x‖ := by
    rwa [hκ, idSeq_apply]
  exact eval_attachedPoly_ne_zero_A hg1 hh0 hh_pos hh_mono (by norm_num) (by norm_num) (by norm_num)
    hR hG n hx'

end Papers.arxiv_2101_04654
