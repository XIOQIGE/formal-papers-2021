module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Minor-Arc Counterexample to Literal `(4.3)`

Elementary Euler--Maclaurin comparison and explicit oscillatory-integral counterexample refuting
the literal `(4.3)` minor-arc bound in Lemma 4.2 of Constantinos Poulias, *Diophantine
Inequalities of Fractional Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2107_14536.fracExpSum_sub_oscApprox_norm_le`: elementary Riemann-sum comparison
  $\|f(\beta; P) - \upsilon(\beta; P)\| \le 3 + 2\pi |\beta| P^\theta$.
- `Papers.arxiv_2107_14536.exists_minorArcsPos_gt_delta0_bound`,
  `Papers.arxiv_2107_14536.not_fracExpSum_minorArcs_delta0_bound`,
  `Papers.arxiv_2107_14536.not_fracExpSum_minorArcs_delta0_bound_five_halves`: quantitative and
  concrete counterexamples refuting the literal `(4.3)` bound
  $\sup_{\alpha \in \mathfrak{m}^+} |f(\lambda \alpha; P)| \ll
  P^{1 - 4^{-\theta} + \varepsilon}$ at $\alpha = P^{-\theta + 4^{-\theta}}$.

## Source correspondence

- `main.tex` (`\label{lemma2.4.2}`, `\label{eq2.4.3}`).

## Formalization notes

See `README.md#formalization-notes` for the literal `(4.3)` exponent note in Lemma 4.2:
the sharp bound has exponent $1 - 4^{-\theta}/\theta + \varepsilon$ rather than
$1 - 4^{-\theta} + \varepsilon$.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set
open scoped BigOperators Topology

private lemma rpow_one_div_sub_one_pos_and_neg {θ : ℝ} (hθ : 2 < θ) :
    0 < 1 / θ ∧ 1 / θ - 1 < 0 := by
  have hθ_pos : 0 < θ := by linarith
  exact ⟨by positivity, by rw [sub_lt_zero, div_lt_one hθ_pos]; linarith⟩

private lemma oscApprox_neg (θ P β : ℝ) :
    oscApprox θ P (-β) = star (oscApprox θ P β) := by
  rw [oscApprox_def, oscApprox_def, RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun γ _ ↦ ?_
  rw [← RCLike.star_def, CircleMethod.star_stdExp, neg_mul]

/-- Elementary comparison between `fracExpSum` and the oscillatory integral `oscApprox`:
$\|f(\beta; P) - \upsilon(\beta; P)\| \le 3 + 2\pi |\beta| P^\theta$ for all $\theta > 0$,
$P \ge 1$, and $\beta \in \mathbb{R}$. -/
theorem fracExpSum_sub_oscApprox_norm_le {θ P : ℝ} (hθ : 0 < θ) (hP : 1 ≤ P) (β : ℝ) :
    ‖fracExpSum θ P β - oscApprox θ P β‖ ≤ 3 + 2 * Real.pi * |β| * P ^ θ := by
  wlog hβ : 0 ≤ β generalizing β
  · have hneg := this (-β) (neg_nonneg.mpr (not_le.mp hβ).le)
    rw [abs_neg] at hneg
    have heq : ‖fracExpSum θ P β - oscApprox θ P β‖ =
        ‖fracExpSum θ P (-β) - oscApprox θ P (-β)‖ := by
      rw [← norm_star, star_sub, star_fracExpSum, ← oscApprox_neg]
    rwa [heq]
  have hcont_std : Continuous (fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ θ)) :=
    CircleMethod.continuous_stdExp.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hθ.le))
  have hint_all : ∀ a b : ℝ,
      IntervalIntegrable (fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ θ)) volume a b :=
    fun a b ↦ hcont_std.intervalIntegrable a b
  set N : ℕ := ⌊P⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hP)
  have hN_le_P : (N : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hP_lt_N1 : P < (N : ℝ) + 1 := Nat.lt_floor_add_one P
  have hsum_split : fracExpSum θ P β = CircleMethod.stdExp (β * (N : ℝ) ^ θ) +
      ∑ x ∈ Finset.Ico 1 N, CircleMethod.stdExp (β * (x : ℝ) ^ θ) := by
    rw [fracExpSum_def, show Finset.Icc 1 N = insert N (Finset.Ico 1 N) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
  have hint_split : oscApprox θ P β =
      (∫ γ in (0 : ℝ)..1, CircleMethod.stdExp (β * γ ^ θ)) +
      (∑ x ∈ Finset.Ico 1 N, ∫ γ in (x : ℝ)..((x + 1 : ℕ) : ℝ),
        CircleMethod.stdExp (β * γ ^ θ)) +
      (∫ γ in (N : ℝ)..P, CircleMethod.stdExp (β * γ ^ θ)) := by
    rw [oscApprox_def]
    have h0N : ∫ γ in (0 : ℝ)..P, CircleMethod.stdExp (β * γ ^ θ) =
        (∫ γ in (0 : ℝ)..(N : ℝ), CircleMethod.stdExp (β * γ ^ θ)) +
          ∫ γ in (N : ℝ)..P, CircleMethod.stdExp (β * γ ^ θ) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_all 0 N) (hint_all N P)).symm
    have h1N : ∫ γ in (0 : ℝ)..(N : ℝ), CircleMethod.stdExp (β * γ ^ θ) =
        (∫ γ in (0 : ℝ)..1, CircleMethod.stdExp (β * γ ^ θ)) +
          ∫ γ in (1 : ℝ)..(N : ℝ), CircleMethod.stdExp (β * γ ^ θ) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_all 0 1) (hint_all 1 N)).symm
    have hIco_int : ∀ M : ℕ, 1 ≤ M →
        ∫ γ in (1 : ℝ)..(M : ℝ), CircleMethod.stdExp (β * γ ^ θ) =
          ∑ x ∈ Finset.Ico 1 M, ∫ γ in (x : ℝ)..((x + 1 : ℕ) : ℝ),
            CircleMethod.stdExp (β * γ ^ θ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
        rw [Finset.sum_Ico_succ_top hM, ← ih]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint_all 1 M) (hint_all M ((M + 1 : ℕ) : ℝ))).symm
    rw [h0N, h1N, hIco_int N hN1]
  have hunit : ∀ x : ℕ, CircleMethod.stdExp (β * (x : ℝ) ^ θ) =
      ∫ _γ in (x : ℝ)..((x + 1 : ℕ) : ℝ), CircleMethod.stdExp (β * (x : ℝ) ^ θ) :=
    fun x ↦ by
      rw [intervalIntegral.integral_const, sub_eq_add_neg, Nat.cast_add, Nat.cast_one]
      simp
  have hdiff_unit : ∀ x ∈ Finset.Ico 1 N,
      ‖(∫ _γ in (x : ℝ)..((x + 1 : ℕ) : ℝ), CircleMethod.stdExp (β * (x : ℝ) ^ θ)) -
        ∫ γ in (x : ℝ)..((x + 1 : ℕ) : ℝ), CircleMethod.stdExp (β * γ ^ θ)‖ ≤
      2 * Real.pi * β * (((x + 1 : ℕ) : ℝ) ^ θ - (x : ℝ) ^ θ) := fun x _ ↦ by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_const (μ := volume)) (hint_all x ((x + 1 : ℕ) : ℝ))]
    have hle_len : (x : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hlen : |((x + 1 : ℕ) : ℝ) - (x : ℝ)| = 1 := by
      push_cast; rw [add_sub_cancel_left, abs_one]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun γ hγ ↦ ?_).trans_eq
      (by rw [hlen, mul_one])
    rw [Set.uIoc_of_le hle_len] at hγ
    refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ?_
    have hx_le_γ : (x : ℝ) ^ θ ≤ γ ^ θ :=
      Real.rpow_le_rpow (Nat.cast_nonneg x) hγ.1.le hθ.le
    have hγ_le_x1 : γ ^ θ ≤ ((x + 1 : ℕ) : ℝ) ^ θ :=
      Real.rpow_le_rpow ((Nat.cast_nonneg x).trans hγ.1.le) hγ.2 hθ.le
    have hdiff_eq : |β * (x : ℝ) ^ θ - β * γ ^ θ| = β * (γ ^ θ - (x : ℝ) ^ θ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hβ, abs_of_nonpos (sub_nonpos.mpr hx_le_γ), neg_sub]
    rw [hdiff_eq]
    have hpi : 0 ≤ 2 * Real.pi * β := by positivity
    nlinarith
  have hsum_diff :
      ‖∑ x ∈ Finset.Ico 1 N, (CircleMethod.stdExp (β * (x : ℝ) ^ θ) -
          ∫ γ in (x : ℝ)..((x + 1 : ℕ) : ℝ), CircleMethod.stdExp (β * γ ^ θ))‖ ≤
        2 * Real.pi * β * P ^ θ := by
    calc ‖∑ x ∈ Finset.Ico 1 N, (CircleMethod.stdExp (β * (x : ℝ) ^ θ) -
            ∫ γ in (x : ℝ)..((x + 1 : ℕ) : ℝ), CircleMethod.stdExp (β * γ ^ θ))‖
        ≤ ∑ x ∈ Finset.Ico 1 N, ‖CircleMethod.stdExp (β * (x : ℝ) ^ θ) -
            ∫ γ in (x : ℝ)..((x + 1 : ℕ) : ℝ), CircleMethod.stdExp (β * γ ^ θ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x ∈ Finset.Ico 1 N, 2 * Real.pi * β * (((x + 1 : ℕ) : ℝ) ^ θ - (x : ℝ) ^ θ) :=
          Finset.sum_le_sum fun x hx ↦ by rw [hunit x]; exact hdiff_unit x hx
      _ = 2 * Real.pi * β * ∑ x ∈ Finset.Ico 1 N, (((x + 1 : ℕ) : ℝ) ^ θ - (x : ℝ) ^ θ) :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * Real.pi * β * ((N : ℝ) ^ θ - (1 : ℝ) ^ θ) := by
          rw [Finset.sum_Ico_sub (fun n : ℕ ↦ (n : ℝ) ^ θ) hN1]; simp
      _ ≤ 2 * Real.pi * β * P ^ θ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hN_pow : (N : ℝ) ^ θ ≤ P ^ θ :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_P hθ.le
          linarith [Real.one_rpow θ]
  have h01_norm : ‖∫ γ in (0 : ℝ)..1, CircleMethod.stdExp (β * γ ^ θ)‖ ≤ 1 :=
    (intervalIntegral.norm_integral_le_of_norm_le_const fun γ _ ↦ by
      rw [CircleMethod.norm_stdExp]).trans_eq (by norm_num)
  have hNP_norm : ‖∫ γ in (N : ℝ)..P, CircleMethod.stdExp (β * γ ^ θ)‖ ≤ 1 := by
    have habs : |P - (N : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [mul_one] using (intervalIntegral.norm_integral_le_of_norm_le_const fun γ _ ↦ by
      rw [CircleMethod.norm_stdExp]).trans (mul_le_mul_of_nonneg_left habs zero_le_one)
  have hdecomp : fracExpSum θ P β - oscApprox θ P β =
      CircleMethod.stdExp (β * (N : ℝ) ^ θ) -
        (∫ γ in (0 : ℝ)..1, CircleMethod.stdExp (β * γ ^ θ)) -
        (∫ γ in (N : ℝ)..P, CircleMethod.stdExp (β * γ ^ θ)) +
        ∑ x ∈ Finset.Ico 1 N, (CircleMethod.stdExp (β * (x : ℝ) ^ θ) -
          ∫ γ in (x : ℝ)..((x + 1 : ℕ) : ℝ), CircleMethod.stdExp (β * γ ^ θ)) := by
    rw [hsum_split, hint_split, Finset.sum_sub_distrib]; ring
  rw [hdecomp, abs_of_nonneg hβ]
  have htri1 := norm_add_le
    (CircleMethod.stdExp (β * (N : ℝ) ^ θ) -
      (∫ γ in (0 : ℝ)..1, CircleMethod.stdExp (β * γ ^ θ)) -
      (∫ γ in (N : ℝ)..P, CircleMethod.stdExp (β * γ ^ θ)))
    (∑ x ∈ Finset.Ico 1 N, (CircleMethod.stdExp (β * (x : ℝ) ^ θ) -
      ∫ γ in (x : ℝ)..((x + 1 : ℕ) : ℝ), CircleMethod.stdExp (β * γ ^ θ)))
  have htri2 := norm_sub_le (CircleMethod.stdExp (β * (N : ℝ) ^ θ) -
      ∫ γ in (0 : ℝ)..1, CircleMethod.stdExp (β * γ ^ θ))
    (∫ γ in (N : ℝ)..P, CircleMethod.stdExp (β * γ ^ θ))
  have htri3 := norm_sub_le (CircleMethod.stdExp (β * (N : ℝ) ^ θ))
    (∫ γ in (0 : ℝ)..1, CircleMethod.stdExp (β * γ ^ θ))
  rw [CircleMethod.norm_stdExp] at htri3
  linarith

private lemma oscApprox_im_eq {θ P β : ℝ} (hθ : 0 < θ) :
    (oscApprox θ P β).im = ∫ γ in (0 : ℝ)..P, Real.sin (2 * Real.pi * β * γ ^ θ) := by
  rw [oscApprox_def]
  have hcont : Continuous (fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ θ)) :=
    CircleMethod.continuous_stdExp.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hθ.le))
  rw [← Complex.imCLM_apply,
    ← Complex.imCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 P)]
  refine intervalIntegral.integral_congr fun γ _ ↦ ?_
  rw [Complex.imCLM_apply, CircleMethod.stdExp_def]
  have harg : (2 * (Real.pi : ℂ) * Complex.I * ((β * γ ^ θ : ℝ) : ℂ)) =
      ((2 * Real.pi * β * γ ^ θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, zero_add,
    Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma sin_two_pi_add_half_period (m : ℕ) (t : ℝ) :
    Real.sin (2 * Real.pi * ((m : ℝ) + 1 / 2 + t)) = -Real.sin (2 * Real.pi * t) := by
  have harg : 2 * Real.pi * ((m : ℝ) + 1 / 2 + t) =
      (2 * Real.pi * t + Real.pi) + (m : ℕ) * (2 * Real.pi) := by ring
  rw [harg, Real.sin_periodic.nat_mul, Real.sin_add_pi]

private lemma sin_two_pi_add_nat (m : ℕ) (t : ℝ) :
    Real.sin (2 * Real.pi * ((m : ℝ) + t)) = Real.sin (2 * Real.pi * t) := by
  have harg : 2 * Real.pi * ((m : ℝ) + t) =
      2 * Real.pi * t + (m : ℕ) * (2 * Real.pi) := by ring
  rw [harg, Real.sin_periodic.nat_mul]

private lemma sin_two_pi_nonneg_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    0 ≤ Real.sin (2 * Real.pi * t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma half_le_sin_two_pi_of_mem_Icc {t : ℝ} (ht1 : 1 / 8 ≤ t) (ht2 : t ≤ 1 / 4) :
    1 / 2 ≤ Real.sin (2 * Real.pi * t) := by
  have harg1 : Real.pi / 4 ≤ 2 * Real.pi * t := by nlinarith [Real.pi_pos]
  have harg2 : 2 * Real.pi * t ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hmono := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], harg2⟩ harg1
  rw [Real.sin_pi_div_four] at hmono
  have hsq : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    linarith
  exact hsq.trans hmono

private lemma intervalIntegral_rpow_sin_period_nonneg {θ : ℝ} (hθ : 2 < θ) (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) := by
  obtain ⟨_, hexp_neg⟩ := rpow_one_div_sub_one_pos_and_neg hθ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hint_fn : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable
      (fun u : ℝ ↦ u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ (by fun_prop))
    rw [Set.uIcc_of_le hab]
    exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (ha.trans_le hu.1).ne'
  have hsplit :
      ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) =
      (∫ u in (m : ℝ)..((m : ℝ) + 1 / 2), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) +
      (∫ u in ((m : ℝ) + 1 / 2)..((m + 1 : ℕ) : ℝ),
        u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_fn m (m + 1 / 2) hm_pos (by linarith))
      (hint_fn (m + 1 / 2) ((m + 1 : ℕ) : ℝ) (by linarith) (by push_cast; linarith))).symm
  have h1 : ∫ u in (m : ℝ)..((m : ℝ) + 1 / 2), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ((m : ℝ) + t) ^ (1 / θ - 1) * Real.sin (2 * Real.pi * t) := by
    have hc := intervalIntegral.integral_comp_add_left
      (fun u ↦ u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) (m : ℝ) (a := 0) (b := 1 / 2)
    simp only [add_zero] at hc
    rw [← hc]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [sin_two_pi_add_nat m t]
  have h2 : ∫ u in ((m : ℝ) + 1 / 2)..((m + 1 : ℕ) : ℝ),
        u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) =
      -∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        ((m : ℝ) + 1 / 2 + t) ^ (1 / θ - 1) * Real.sin (2 * Real.pi * t) := by
    have hc := intervalIntegral.integral_comp_add_left
      (fun u ↦ u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u))
      ((m : ℝ) + 1 / 2) (a := 0) (b := 1 / 2)
    simp only [add_zero,
      show (m : ℝ) + 1 / 2 + 1 / 2 = ((m + 1 : ℕ) : ℝ) by push_cast; ring] at hc
    rw [← hc, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [sin_two_pi_add_half_period m t]; ring
  rw [hsplit, h1, h2, ← sub_eq_add_neg, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
    have ht_pos : 0 < (m : ℝ) + t := by linarith [ht.1]
    have hpow : ((m : ℝ) + 1 / 2 + t) ^ (1 / θ - 1) ≤ ((m : ℝ) + t) ^ (1 / θ - 1) :=
      Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) hexp_neg.le
    rw [sub_nonneg]
    exact mul_le_mul_of_nonneg_right hpow (sin_two_pi_nonneg_of_mem_Icc ht.1 ht.2)
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ (by fun_prop))
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact Or.inl (by linarith [ht.1])
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ (by fun_prop))
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact Or.inl (by linarith [ht.1])

private lemma oscApprox_im_lower_bound {θ : ℝ} (hθ : 2 < θ) :
    ∃ c₀ U₀ : ℝ, 0 < c₀ ∧ 2 ≤ U₀ ∧ ∀ {P β : ℝ}, 0 < P → 0 < β →
      U₀ ≤ β * P ^ θ → (c₀ / (2 * θ)) * β ^ (-(1 / θ)) ≤ (oscApprox θ P β).im := by
  obtain ⟨hinv_pos, hexp_neg⟩ := rpow_one_div_sub_one_pos_and_neg hθ
  have hθ_pos : 0 < θ := by linarith
  set c₀ : ℝ :=
    (1 / 8 : ℝ) * ((1 / 4 : ℝ) ^ (1 / θ - 1) - (5 / 8 : ℝ) ^ (1 / θ - 1)) * (1 / 2)
  have hc₀_pos : 0 < c₀ := by
    have hpow : (5 / 8 : ℝ) ^ (1 / θ - 1) < (1 / 4 : ℝ) ^ (1 / θ - 1) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) hexp_neg
    dsimp [c₀]; nlinarith
  set ε₀ : ℝ := min (1 / 16 : ℝ) (c₀ / (4 * (1 / 2 : ℝ) ^ (1 / θ - 1)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le16 : ε₀ ≤ 1 / 16 := min_le_left _ _
  have hε₀_le_c : ε₀ * (1 / 2 : ℝ) ^ (1 / θ - 1) ≤ c₀ / 4 := by
    have hmin := min_le_right (1 / 16 : ℝ) (c₀ / (4 * (1 / 2 : ℝ) ^ (1 / θ - 1)))
    have hpos : 0 < (1 / 2 : ℝ) ^ (1 / θ - 1) := by positivity
    calc ε₀ * (1 / 2 : ℝ) ^ (1 / θ - 1)
        ≤ (c₀ / (4 * (1 / 2 : ℝ) ^ (1 / θ - 1))) * (1 / 2 : ℝ) ^ (1 / θ - 1) :=
          mul_le_mul_of_nonneg_right hmin hpos.le
      _ = c₀ / 4 := by field_simp [hpos.ne']
  set U₀ : ℝ := max 2 ((4 / c₀) ^ (1 / (1 - 1 / θ)) + 1)
  refine ⟨c₀, U₀, hc₀_pos, le_max_left _ _, fun {P β} hP hβ hU ↦ ?_⟩
  set umax : ℝ := β * P ^ θ
  have humax_ge2 : 2 ≤ umax := (le_max_left _ _).trans hU
  have humax_gt_ε : ε₀ < umax := by linarith
  set γ₀ : ℝ := (ε₀ / β) ^ (1 / θ)
  have hγ₀_pos : 0 < γ₀ := Real.rpow_pos_of_pos (by positivity) _
  have hβγ₀ : β * γ₀ ^ θ = ε₀ := by
    dsimp [γ₀]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
    field_simp [hβ.ne']
  have hγ₀_lt_P : γ₀ < P := by
    have hβP_lt : β * γ₀ ^ θ < β * P ^ θ := by linarith
    have hpow_lt : γ₀ ^ θ < P ^ θ := lt_of_mul_lt_mul_left hβP_lt hβ.le
    calc γ₀ = (γ₀ ^ θ) ^ (1 / θ) := by
          rw [← Real.rpow_mul hγ₀_pos.le, mul_one_div_cancel hθ_pos.ne', Real.rpow_one]
      _ < (P ^ θ) ^ (1 / θ) := Real.rpow_lt_rpow (by positivity) hpow_lt hinv_pos
      _ = P := by rw [← Real.rpow_mul hP.le, mul_one_div_cancel hθ_pos.ne', Real.rpow_one]
  have hcont_sin : Continuous (fun γ : ℝ ↦ Real.sin (2 * Real.pi * β * γ ^ θ)) :=
    Real.continuous_sin.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hθ_pos.le))
  rw [oscApprox_im_eq hθ_pos,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_sin.intervalIntegrable 0 γ₀) (hcont_sin.intervalIntegrable γ₀ P)]
  have hfirst_nn : 0 ≤ ∫ γ in (0 : ℝ)..γ₀, Real.sin (2 * Real.pi * β * γ ^ θ) := by
    refine intervalIntegral.integral_nonneg hγ₀_pos.le fun γ hγ ↦ ?_
    refine Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (by positivity) (Real.rpow_nonneg hγ.1 _)) ?_
    have hγθ : γ ^ θ ≤ γ₀ ^ θ := Real.rpow_le_rpow hγ.1 hγ.2 hθ_pos.le
    calc 2 * Real.pi * β * γ ^ θ ≤ 2 * Real.pi * (β * γ₀ ^ θ) := by
          rw [mul_assoc (2 * Real.pi)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγθ hβ.le) (by positivity)
      _ = 2 * Real.pi * ε₀ := by rw [hβγ₀]
      _ ≤ 2 * Real.pi * (1 / 16) := mul_le_mul_of_nonneg_left hε₀_le16 (by positivity)
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  let g : ℝ → ℝ := fun u ↦ (u / β) ^ (1 / θ)
  let g' : ℝ → ℝ := fun u ↦ (1 / θ) * β ^ (-(1 / θ)) * u ^ (1 / θ - 1)
  have hg_deriv : ∀ u ∈ Set.uIcc ε₀ umax, HasDerivAt g (g' u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le humax_gt_ε.le] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hε₀_pos hu.1
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / β) (1 / β) u := (hasDerivAt_id u).div_const β
    have hpow := (Real.hasDerivAt_rpow_const (x := u / β) (p := 1 / θ)
      (Or.inl (div_pos hu_pos hβ).ne')).comp u hdiv
    dsimp [g]
    refine hpow.congr_deriv ?_
    dsimp [g']
    have hβ_pow : (β ^ (1 / θ - 1))⁻¹ * (1 / β) = β ^ (-(1 / θ)) := by
      have hbi : (1 : ℝ) / β = β ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg_one]
      rw [← Real.rpow_neg hβ.le, hbi, ← Real.rpow_add hβ]
      congr 1; ring
    rw [Real.div_rpow hu_pos.le hβ.le]
    calc 1 / θ * (u ^ (1 / θ - 1) / β ^ (1 / θ - 1)) * (1 / β)
        = 1 / θ * ((β ^ (1 / θ - 1))⁻¹ * (1 / β)) * u ^ (1 / θ - 1) := by ring
      _ = 1 / θ * β ^ (-(1 / θ)) * u ^ (1 / θ - 1) := by rw [hβ_pow]
  have hg'_cont : ContinuousOn g' (Set.uIcc ε₀ umax) := by
    rw [Set.uIcc_of_le humax_gt_ε.le]
    exact ContinuousOn.mul continuousOn_const
      (continuousOn_id.rpow_const fun u hu ↦ Or.inl (hε₀_pos.trans_le hu.1).ne')
  have hsub_int : ∫ γ in γ₀..P, Real.sin (2 * Real.pi * β * γ ^ θ) =
      (1 / θ) * β ^ (-(1 / θ)) *
        ∫ u in ε₀..umax, u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := g) (f' := g') (g := fun γ : ℝ ↦ Real.sin (2 * Real.pi * β * γ ^ θ))
      hg_deriv hg'_cont hcont_sin.continuousOn
    have hg_ε : g ε₀ = γ₀ := rfl
    have hg_max : g umax = P := by
      dsimp [g, umax]
      rw [mul_div_cancel_left₀ _ hβ.ne', ← Real.rpow_mul hP.le, mul_one_div_cancel hθ_pos.ne',
        Real.rpow_one]
    rw [hg_ε, hg_max] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le humax_gt_ε.le] at hu
    have hu_pos : 0 < u := hε₀_pos.trans_le hu.1
    have hguθ : β * (g u) ^ θ = u := by
      dsimp [g]
      rw [← Real.rpow_mul (div_pos hu_pos hβ).le, one_div_mul_cancel hθ_pos.ne', Real.rpow_one,
        mul_div_cancel₀ _ hβ.ne']
    dsimp [Function.comp_def, g']
    rw [mul_assoc (2 * Real.pi), hguθ]; ring
  have hint_fn : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable
      (fun u : ℝ ↦ u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ (by fun_prop))
    rw [Set.uIcc_of_le hab]
    exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (ha.trans_le hu.1).ne'
  set N : ℕ := ⌊umax⌋₊
  have hN_ge2 : 2 ≤ N := Nat.le_floor (by simpa using humax_ge2)
  have hN_le : (N : ℝ) ≤ umax := Nat.floor_le (by linarith)
  have hu_lt_N1 : umax < (N : ℝ) + 1 := Nat.lt_floor_add_one umax
  have hu_split : ∫ u in ε₀..umax, u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) =
      (∫ u in ε₀..(1 / 2 : ℝ), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) +
      (∫ u in (1 / 2 : ℝ)..(1 / 2 + ε₀), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) +
      (∫ u in (1 / 2 + ε₀)..(1 : ℝ), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) +
      (∫ u in (1 : ℝ)..(N : ℝ), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) +
      (∫ u in (N : ℝ)..umax, u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) := by
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_fn ε₀ (1 / 2) hε₀_pos (by linarith))
      (hint_fn (1 / 2) (1 / 2 + ε₀) (by norm_num) (by linarith))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_fn ε₀ (1 / 2 + ε₀) hε₀_pos (by linarith))
      (hint_fn (1 / 2 + ε₀) 1 (by linarith) (by linarith))
    have ha3 := intervalIntegral.integral_add_adjacent_intervals
      (hint_fn ε₀ 1 hε₀_pos (by linarith))
      (hint_fn 1 N one_pos h1N)
    have ha4 := intervalIntegral.integral_add_adjacent_intervals
      (hint_fn ε₀ N hε₀_pos (by linarith))
      (hint_fn N umax (by positivity) hN_le)
    linarith
  have hpair0 : ∫ u in (1 / 2 + ε₀)..(1 : ℝ), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) =
      -∫ u in ε₀..(1 / 2 : ℝ), (1 / 2 + u) ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) := by
    have hc := intervalIntegral.integral_comp_add_left
      (fun u ↦ u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u))
      (1 / 2 : ℝ) (a := ε₀) (b := 1 / 2)
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hc
    rw [← hc, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [show (1 / 2 : ℝ) + u = (0 : ℕ) + 1 / 2 + u by simp, sin_two_pi_add_half_period 0 u]
      simp [add_comm]
  have hmain_pair : c₀ ≤
      (∫ u in ε₀..(1 / 2 : ℝ), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) +
      (∫ u in (1 / 2 + ε₀)..(1 : ℝ), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) := by
    rw [hpair0, ← sub_eq_add_neg]
    let d : ℝ → ℝ := fun u ↦
      (u ^ (1 / θ - 1) - (1 / 2 + u) ^ (1 / θ - 1)) * Real.sin (2 * Real.pi * u)
    have hd_eq : (∫ u in ε₀..(1 / 2 : ℝ), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) -
        (∫ u in ε₀..(1 / 2 : ℝ), (1 / 2 + u) ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)) =
        ∫ u in ε₀..(1 / 2 : ℝ), d u := by
      rw [← intervalIntegral.integral_sub (hint_fn ε₀ (1 / 2) hε₀_pos (by linarith))]
      · exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [d]; ring
      · refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ (by fun_prop))
        refine ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hu
        exact Or.inl (by linarith [hu.1])
    have hd_int : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable d volume a b := by
      intro a b ha hab
      refine ContinuousOn.intervalIntegrable
        (ContinuousOn.mul (ContinuousOn.sub ?_ ?_) (by fun_prop))
      · rw [Set.uIcc_of_le hab]
        exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (ha.trans_le hu.1).ne'
      · rw [Set.uIcc_of_le hab]
        refine ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ ?_
        exact Or.inl (by linarith [ha.trans_le hu.1])
    have hd_nn : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 / 2 → 0 ≤ ∫ u in a..b, d u := by
      intro a b ha hab hb
      refine intervalIntegral.integral_nonneg hab fun u hu ↦ ?_
      have hu_pos : 0 < u := ha.trans_le hu.1
      have hpow : (1 / 2 + u) ^ (1 / θ - 1) ≤ u ^ (1 / θ - 1) :=
        Real.rpow_le_rpow_of_nonpos hu_pos (by linarith) hexp_neg.le
      exact mul_nonneg (sub_nonneg.mpr hpow)
        (sin_two_pi_nonneg_of_mem_Icc (ha.le.trans hu.1) (hu.2.trans hb))
    have hd_mid : c₀ ≤ ∫ u in (1 / 8 : ℝ)..(1 / 4 : ℝ), d u := by
      have hconst : c₀ = ∫ _u in (1 / 8 : ℝ)..(1 / 4 : ℝ),
          ((1 / 4 : ℝ) ^ (1 / θ - 1) - (5 / 8 : ℝ) ^ (1 / θ - 1)) * (1 / 2) := by
        rw [intervalIntegral.integral_const]; dsimp [c₀]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hd_int (1 / 8) (1 / 4) (by norm_num) (by norm_num)) fun u hu ↦ ?_
      have h1 : (1 / 4 : ℝ) ^ (1 / θ - 1) ≤ u ^ (1 / θ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 hexp_neg.le
      have h2 : (1 / 2 + u) ^ (1 / θ - 1) ≤ (5 / 8 : ℝ) ^ (1 / θ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.1]) hexp_neg.le
      have hsin := half_le_sin_two_pi_of_mem_Icc hu.1 hu.2
      have h_diff_nn : (1 / 4 : ℝ) ^ (1 / θ - 1) - (5 / 8 : ℝ) ^ (1 / θ - 1) ≤
          u ^ (1 / θ - 1) - (1 / 2 + u) ^ (1 / θ - 1) := by linarith
      have hc4_nn : 0 ≤ (1 / 4 : ℝ) ^ (1 / θ - 1) - (5 / 8 : ℝ) ^ (1 / θ - 1) :=
        sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) hexp_neg.le)
      exact mul_le_mul h_diff_nn hsin (by norm_num) (hc4_nn.trans h_diff_nn)
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hd_int ε₀ (1 / 8) hε₀_pos (by linarith))
      (hd_int (1 / 8) (1 / 4) (by norm_num) (by norm_num))
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hd_int ε₀ (1 / 4) hε₀_pos (by linarith))
      (hd_int (1 / 4) (1 / 2) (by norm_num) (by norm_num))
    have hnn1 := hd_nn ε₀ (1 / 8) hε₀_pos (by linarith) (by norm_num)
    have hnn2 := hd_nn (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [hd_eq]; linarith
  have hmid_err : -(c₀ / 4) ≤
      ∫ u in (1 / 2 : ℝ)..(1 / 2 + ε₀), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u : ℝ ↦ u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u))
      (a := (1 / 2 : ℝ)) (b := 1 / 2 + ε₀) (C := (1 / 2 : ℝ) ^ (1 / θ - 1)) fun u hu ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hu
      have hu_pos : 0 < u := by linarith [hu.1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos (1 / θ - 1))]
      have hpow : u ^ (1 / θ - 1) ≤ (1 / 2 : ℝ) ^ (1 / θ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1.le hexp_neg.le
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans hpow
    have habs : |(1 / 2 + ε₀ : ℝ) - 1 / 2| = ε₀ := by
      rw [add_sub_cancel_left, abs_of_pos hε₀_pos]
    rw [Real.norm_eq_abs, habs, mul_comm ((1 / 2 : ℝ) ^ (1 / θ - 1)) ε₀] at hbd
    exact neg_le_of_abs_le (hbd.trans hε₀_le_c)
  have htail_periods :
      0 ≤ ∫ u in (1 : ℝ)..(N : ℝ), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) := by
    have hsum : ∀ M : ℕ, 1 ≤ M →
        0 ≤ ∫ u in (1 : ℝ)..(M : ℝ), u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_fn 1 M one_pos (by exact_mod_cast hM))
          (hint_fn M ((M + 1 : ℕ) : ℝ) (by exact_mod_cast hM) (by push_cast; linarith))]
        exact add_nonneg ih (intervalIntegral_rpow_sin_period_nonneg hθ M hM)
    exact hsum N (by omega)
  have htail_rem : -(c₀ / 4) ≤
      ∫ u in (N : ℝ)..umax, u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) := by
    have hN_gt : (4 / c₀) ^ (1 / (1 - 1 / θ)) < (N : ℝ) := by
      have hU_le : (4 / c₀) ^ (1 / (1 - 1 / θ)) + 1 ≤ umax := (le_max_right _ _).trans hU
      linarith
    have hN_pow : (N : ℝ) ^ (1 / θ - 1) ≤ c₀ / 4 := by
      have hexp : (1 - 1 / θ : ℝ) > 0 := by linarith
      have h1 : ((4 / c₀) ^ (1 / (1 - 1 / θ))) ^ (1 - 1 / θ) = 4 / c₀ := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp.ne', Real.rpow_one]
      have h2 : 4 / c₀ ≤ (N : ℝ) ^ (1 - 1 / θ) :=
        h1 ▸ Real.rpow_le_rpow (by positivity) hN_gt.le hexp.le
      calc (N : ℝ) ^ (1 / θ - 1) = ((N : ℝ) ^ (1 - 1 / θ))⁻¹ := by
            rw [← Real.rpow_neg (Nat.cast_nonneg N)]; ring_nf
        _ ≤ (4 / c₀)⁻¹ := inv_anti₀ (by positivity) h2
        _ = c₀ / 4 := inv_div 4 c₀
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u : ℝ ↦ u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u))
      (a := (N : ℝ)) (b := umax) (C := (N : ℝ) ^ (1 / θ - 1)) fun u hu ↦ by
      rw [Set.uIoc_of_le hN_le] at hu
      have hu_pos : 0 < u := (Nat.cast_nonneg N : (0 : ℝ) ≤ N).trans_lt hu.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu_pos (1 / θ - 1))]
      have hpow : u ^ (1 / θ - 1) ≤ (N : ℝ) ^ (1 / θ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hu.1.le hexp_neg.le
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans hpow
    have hlen : |umax - (N : ℝ)| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs] at hbd
    have hbd2 :
        |∫ u in (N : ℝ)..umax, u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u)| ≤ c₀ / 4 :=
      hbd.trans ((mul_le_of_le_one_right (by positivity) hlen).trans hN_pow)
    linarith [neg_le_of_abs_le hbd2]
  have hinner : c₀ / 2 ≤ ∫ u in ε₀..umax, u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) := by
    rw [hu_split]; linarith
  have hprod : (c₀ / (2 * θ)) * β ^ (-(1 / θ)) ≤
      (1 / θ) * β ^ (-(1 / θ)) *
        ∫ u in ε₀..umax, u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) := by
    calc (c₀ / (2 * θ)) * β ^ (-(1 / θ))
        = (1 / θ) * β ^ (-(1 / θ)) * (c₀ / 2) := by ring
      _ ≤ (1 / θ) * β ^ (-(1 / θ)) *
            ∫ u in ε₀..umax, u ^ (1 / θ - 1) * Real.sin (2 * Real.pi * u) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
  linarith [hfirst_nn, hsub_int, hprod]

/-- Quantitative counterexample showing that for every $C$ and $P_0$, the literal `(4.3)`
bound $\sup_{\alpha \in \mathfrak{m}^+} |f(\lambda \alpha; P)| \le C P^{1 - 4^{-\theta} +
\varepsilon}$ fails for some $P \ge \max(1, P_0)$ whenever
$\varepsilon < 4^{-\theta}(1 - 1/\theta)$ and $\lambda \ne 0$. -/
theorem exists_minorArcsPos_gt_delta0_bound {θ lam ε : ℝ} (hθ : 2 < θ) (hlam : lam ≠ 0)
    (hε : ε < arcDelta0 θ * (1 - 1 / θ)) :
    ∀ C P₀ : ℝ, ∃ P ≥ max 1 P₀, ∃ α ∈ minorArcsPos θ P,
      C * P ^ (1 - arcDelta0 θ + ε) < ‖fracExpSum θ P (lam * α)‖ := by
  obtain ⟨c₀, U₀, hc₀_pos, _, hosc⟩ := oscApprox_im_lower_bound hθ
  have hθ_pos : 0 < θ := by linarith
  have hδ₀_pos : 0 < arcDelta0 θ := arcDelta0_pos θ
  have hδ₀_lt_one : arcDelta0 θ < 1 := by
    rw [arcDelta0_def]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hδ₀_le16 : arcDelta0 θ ≤ 1 / 16 := by
    rw [arcDelta0_def, show (1 / 16 : ℝ) = (4 : ℝ) ^ (-2 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  set c₁ : ℝ := (c₀ / (2 * θ)) * |lam| ^ (-(1 / θ))
  have hc₁_pos : 0 < c₁ := by positivity
  set gap₁ : ℝ := 1 - arcDelta0 θ / θ - arcDelta0 θ
  have hgap₁_pos : 0 < gap₁ := by
    have hdiv : arcDelta0 θ / θ < arcDelta0 θ / 2 :=
      div_lt_div_of_pos_left hδ₀_pos (by norm_num) hθ
    dsimp [gap₁]; linarith
  set gap₂ : ℝ := (1 - arcDelta0 θ / θ) - (1 - arcDelta0 θ + ε)
  have hgap₂_pos : 0 < gap₂ := by
    have heq : gap₂ = arcDelta0 θ * (1 - 1 / θ) - ε := by dsimp [gap₂]; ring
    rw [heq]; linarith
  intro C P₀
  set K₁ : ℝ := max (3 + 2 * Real.pi * |lam|) (max C 0)
  set P : ℝ := max (max 2 P₀)
    (max ((U₀ / |lam|) ^ (1 / arcDelta0 θ))
      (max ((4 * K₁ / c₁) ^ (1 / gap₁)) ((4 * K₁ / c₁) ^ (1 / gap₂))))
  have hP_ge2 : 2 ≤ P := (le_max_left 2 P₀).trans (le_max_left _ _)
  have hP_gt1 : 1 < P := by linarith
  have hP_ge1 : 1 ≤ P := hP_gt1.le
  have hP_ge_max : max 1 P₀ ≤ P :=
    max_le hP_ge1 ((le_max_right 2 P₀).trans (le_max_left _ _))
  have hP_pos : 0 < P := by linarith
  set α : ℝ := P ^ (-θ + arcDelta0 θ)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hP_pos _
  have hα_mem : α ∈ minorArcsPos θ P := by
    rw [minorArcsPos_def, Set.mem_Ico]
    refine ⟨le_rfl, Real.rpow_lt_rpow_of_exponent_lt hP_gt1 ?_⟩
    linarith [arcOmega_pos θ]
  set β : ℝ := |lam| * α
  have hβ_pos : 0 < β := by positivity
  have hU_le : U₀ ≤ β * P ^ θ := by
    have hP_u : (U₀ / |lam|) ^ (1 / arcDelta0 θ) ≤ P :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h1 : U₀ / |lam| ≤ P ^ arcDelta0 θ := by
      have hpow := Real.rpow_le_rpow (by positivity) hP_u hδ₀_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ₀_pos.ne',
        Real.rpow_one] at hpow
    have hβP : β * P ^ θ = |lam| * P ^ arcDelta0 θ := by
      dsimp [β, α]
      rw [mul_assoc, ← Real.rpow_add hP_pos]; congr 2; ring
    rw [hβP, ← div_le_iff₀' (abs_pos.mpr hlam)]
    exact h1
  have him_lo : c₁ * P ^ (1 - arcDelta0 θ / θ) ≤ (oscApprox θ P β).im := by
    have h1 := hosc hP_pos hβ_pos hU_le
    have hβ_pow : β ^ (-(1 / θ)) = |lam| ^ (-(1 / θ)) * P ^ (1 - arcDelta0 θ / θ) := by
      dsimp [β, α]
      rw [Real.mul_rpow (abs_nonneg lam) hα_pos.le, ← Real.rpow_mul hP_pos.le]
      congr 2; field_simp [hθ_pos.ne']; ring
    rw [hβ_pow] at h1
    exact h1.trans_eq' (by dsimp [c₁]; ring)
  have herr_hi : ‖fracExpSum θ P β - oscApprox θ P β‖ ≤ K₁ * P ^ arcDelta0 θ := by
    have h2 := fracExpSum_sub_oscApprox_norm_le hθ_pos hP_ge1 β
    have hβP : β * P ^ θ = |lam| * P ^ arcDelta0 θ := by
      dsimp [β, α]; rw [mul_assoc, ← Real.rpow_add hP_pos]; congr 2; ring
    rw [abs_of_pos hβ_pos, mul_assoc (2 * Real.pi), hβP] at h2
    have h1_le : 1 ≤ P ^ arcDelta0 θ := Real.one_le_rpow hP_ge1 hδ₀_pos.le
    calc ‖fracExpSum θ P β - oscApprox θ P β‖
        ≤ 3 * 1 + 2 * Real.pi * |lam| * P ^ arcDelta0 θ := by linarith
      _ ≤ (3 + 2 * Real.pi * |lam|) * P ^ arcDelta0 θ := by nlinarith
      _ ≤ K₁ * P ^ arcDelta0 θ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hdom₁ : K₁ * P ^ arcDelta0 θ ≤ (c₁ / 4) * P ^ (1 - arcDelta0 θ / θ) := by
    have hP_d1 : (4 * K₁ / c₁) ^ (1 / gap₁) ≤ P :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hpow := Real.rpow_le_rpow (by positivity) hP_d1 hgap₁_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap₁_pos.ne',
      Real.rpow_one] at hpow
    have hdiv : 4 * K₁ * P ^ arcDelta0 θ ≤ c₁ * P ^ (1 - arcDelta0 θ / θ) := by
      calc 4 * K₁ * P ^ arcDelta0 θ
          ≤ c₁ * P ^ gap₁ * P ^ arcDelta0 θ :=
            mul_le_mul_of_nonneg_right
              ((div_le_iff₀ hc₁_pos).mp hpow |>.trans_eq (mul_comm _ _)) (by positivity)
        _ = c₁ * P ^ (1 - arcDelta0 θ / θ) := by
            rw [mul_assoc, ← Real.rpow_add hP_pos]; congr 2; dsimp [gap₁]; ring
    linarith
  have hdom₂ : C * P ^ (1 - arcDelta0 θ + ε) < (c₁ / 2) * P ^ (1 - arcDelta0 θ / θ) := by
    have hP_d2 : (4 * K₁ / c₁) ^ (1 / gap₂) ≤ P :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hpow := Real.rpow_le_rpow (by positivity) hP_d2 hgap₂_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hgap₂_pos.ne',
      Real.rpow_one] at hpow
    have hC_le : C ≤ K₁ := (le_max_left C 0).trans (le_max_right _ _)
    have h1 : 4 * K₁ * P ^ (1 - arcDelta0 θ + ε) ≤ c₁ * P ^ (1 - arcDelta0 θ / θ) := by
      calc 4 * K₁ * P ^ (1 - arcDelta0 θ + ε)
          ≤ c₁ * P ^ gap₂ * P ^ (1 - arcDelta0 θ + ε) :=
            mul_le_mul_of_nonneg_right
              ((div_le_iff₀ hc₁_pos).mp hpow |>.trans_eq (mul_comm _ _)) (by positivity)
        _ = c₁ * P ^ (1 - arcDelta0 θ / θ) := by
            rw [mul_assoc, ← Real.rpow_add hP_pos]; congr 2; dsimp [gap₂]; ring
    have h2 : C * P ^ (1 - arcDelta0 θ + ε) ≤ (c₁ / 4) * P ^ (1 - arcDelta0 θ / θ) := by
      calc C * P ^ (1 - arcDelta0 θ + ε)
          ≤ K₁ * P ^ (1 - arcDelta0 θ + ε) :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
        _ ≤ (c₁ / 4) * P ^ (1 - arcDelta0 θ / θ) := by linarith
    have h3 : 0 < (c₁ / 4) * P ^ (1 - arcDelta0 θ / θ) := by positivity
    linarith
  have hnorm_eq : ‖fracExpSum θ P (lam * α)‖ = ‖fracExpSum θ P β‖ := by
    rcases le_or_gt 0 lam with hpos | hneg
    · simp [β, abs_of_nonneg hpos]
    · rw [← norm_star, star_fracExpSum]; simp [β, abs_of_neg hneg, neg_mul]
  refine ⟨P, hP_ge_max, α, hα_mem, ?_⟩
  have hosc_norm : c₁ * P ^ (1 - arcDelta0 θ / θ) ≤ ‖oscApprox θ P β‖ :=
    him_lo.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have htri : ‖oscApprox θ P β‖ ≤
      ‖fracExpSum θ P β‖ + ‖fracExpSum θ P β - oscApprox θ P β‖ := by
    simpa [sub_eq_add_neg] using
      norm_sub_le (fracExpSum θ P β) (fracExpSum θ P β - oscApprox θ P β)
  have hq1 : (c₁ / 4) * P ^ (1 - arcDelta0 θ / θ) = c₁ * P ^ (1 - arcDelta0 θ / θ) / 4 := by ring
  have hq2 : (c₁ / 2) * P ^ (1 - arcDelta0 θ / θ) = c₁ * P ^ (1 - arcDelta0 θ / θ) / 2 := by ring
  rw [hq1] at hdom₁; rw [hq2] at hdom₂
  have hpos : 0 < c₁ * P ^ (1 - arcDelta0 θ / θ) := by positivity
  rw [hnorm_eq]
  linarith

/-- Disproof of the literal `(4.3)` minor-arc bound
$\sup_{\alpha \in \mathfrak{m}^+} |f(\lambda \alpha; P)| \ll P^{1 - 4^{-\theta} + \varepsilon}$
for every $\theta > 2$, $\lambda \ne 0$, and $\varepsilon < 4^{-\theta}(1 - 1/\theta)$. -/
theorem not_fracExpSum_minorArcs_delta0_bound {θ lam ε : ℝ} (hθ : 2 < θ) (hlam : lam ≠ 0)
    (hε : ε < arcDelta0 θ * (1 - 1 / θ)) :
    ¬ ∃ C : ℝ, ∀ {P : ℝ}, 1 ≤ P → ∀ α ∈ minorArcsPos θ P,
      ‖fracExpSum θ P (lam * α)‖ ≤ C * P ^ (1 - arcDelta0 θ + ε) := by
  rintro ⟨C, hC⟩
  obtain ⟨P, hP, α, hα, hgt⟩ := exists_minorArcsPos_gt_delta0_bound hθ hlam hε C 1
  exact hgt.not_ge (hC (le_trans (le_max_left 1 1) hP) α hα)

/-- Explicit concrete counterexample refuting literal `(4.3)` at $\theta = 5/2$, $\lambda = 1$,
and $\varepsilon = 1/160 < 3/160 = 4^{-5/2}(1 - 2/5)$. -/
theorem not_fracExpSum_minorArcs_delta0_bound_five_halves :
    ¬ ∃ C : ℝ, ∀ {P : ℝ}, 1 ≤ P → ∀ α ∈ minorArcsPos (5 / 2) P,
      ‖fracExpSum (5 / 2) P (1 * α)‖ ≤ C * P ^ (1 - arcDelta0 (5 / 2) + 1 / 160) := by
  have hδ : arcDelta0 (5 / 2) = 1 / 32 := by
    rw [arcDelta0_def, show (-(5 / 2) : ℝ) = (-5 : ℝ) / 2 by norm_num,
      show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  refine not_fracExpSum_minorArcs_delta0_bound (by norm_num) one_ne_zero ?_
  rw [hδ]; norm_num

end Papers.arxiv_2107_14536
