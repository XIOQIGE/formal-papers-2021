module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Rödl, Marcelo Sales, "A blurred
   view of Van der Waerden type theorems", arXiv:2102.04651, https://arxiv.org/abs/2102.04651,
   DOI: https://doi.org/10.1017/s0963548321000535. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04651.InductiveScales
public import Papers.arxiv_2102_04651.LargeProportion

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Sided Bounds for Blurred Van der Waerden Numbers

This module combines the inductive scale transitions (`InductiveScales`), the hierarchical coloring
and large-proportion contradiction (`LargeProportion`), and the iterated blow-up upper bound
(`AlternateLabeling`) to prove the lower-bound coloring theorem and main two-sided bounds on
$W_\varepsilon(k, r)$ in Rödl and Sales, *A blurred view of Van der Waerden type theorems*
(`arXiv:2102.04651`, `arXiv:2102.04651v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.04651».exists_coloring_no_approxArithProg_lower_bound`: for every $r \ge 1$,
  exhibits $\varepsilon_0, c_r > 0$ such that for $0 < \varepsilon \le \varepsilon_0$ and
  $k \ge 2^r r! \varepsilon^{-1} \log^r(1/(5\varepsilon))$, there exists an integer
  $N \ge c_r k^r / (\varepsilon^{r-1} \log(1/\varepsilon)^{\binom{r+1}{2}-1})$ admitting an
  $r$-coloring of $[N]$ without monochromatic $\mathrm{AP}_k(\varepsilon)$.
* `Papers.«arxiv-2102.04651».approxVanDerWaerden_bounds`: main two-sided bounds
  $$c_r \frac{k^r}{\varepsilon^{r-1} \log(1/\varepsilon)^{\binom{r+1}{2}-1}}
    \le W_\varepsilon(k, r) \le \frac{2 k^r}{\varepsilon^{r-1}}.$$
* `Papers.«arxiv-2102.04651».approxVanDerWaerden_bounds_nonvacuous`: intended-domain joint
  instantiation at $r = 2$.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 1
and Section 2.2:
* `\label{th:lowerboundwaerden}`:
  `Papers.«arxiv-2102.04651».exists_coloring_no_approxArithProg_lower_bound`.
* `\label{th:approximatewaerden}`:
  `Papers.«arxiv-2102.04651».approxVanDerWaerden_bounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04651

section MainApproxVanDerWaerden

/-- Inductive lower-bound coloring construction: for every `r ≥ 1`, there exist constants
`ε₀ > 0` and `c_r > 0` depending only on `r` such that whenever `0 < ε ≤ ε₀` and
`2 ^ r * r! * ε⁻¹ * (log(1 / (5 * ε))) ^ r ≤ k`, there exists an integer `N ≥ 1` with
`c_r * k ^ r / (ε ^ (r - 1) * (log(1 / ε)) ^ (choose (r + 1) 2 - 1)) ≤ N` such that `[1, N]`
admits an `r`-coloring with no monochromatic `AP_k(ε)`. -/
theorem exists_coloring_no_approxArithProg_lower_bound :
    ∀ r : ℕ, 1 ≤ r →
      ∃ ε₀ c_r : ℝ, 0 < ε₀ ∧ 0 < c_r ∧
        ∀ {ε : ℝ} {k : ℕ}, 0 < ε → ε ≤ ε₀ →
          (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * ε⁻¹ *
            (Real.log (1 / (5 * ε))) ^ r ≤ (k : ℝ) →
          ∃ (N : ℕ) (φ : ℕ → Fin r), 1 ≤ N ∧
            c_r * (k : ℝ) ^ r /
              (ε ^ (r - 1) * (Real.log (1 / ε)) ^ (Nat.choose (r + 1) 2 - 1)) ≤ (N : ℝ) ∧
            ¬ HasMonoApproxArithProg ε k r (Finset.Icc 1 N) φ
  | 0, hr => absurd hr (by omega)
  | 1, _ => by
    refine ⟨(1 / 5 : ℝ) * Real.exp (-2), 1 / 2, by positivity, by norm_num, ?_⟩
    intro ε k hε₀ hε_top hk
    have hexp2_le : Real.exp 2 ≤ 1 / (5 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hε_top (by positivity : (0 : ℝ) ≤ 5 * Real.exp 2)
      have hid : 5 * Real.exp 2 * ((1 / 5 : ℝ) * Real.exp (-2)) = 1 := by
        calc
          5 * Real.exp 2 * ((1 / 5 : ℝ) * Real.exp (-2))
            = Real.exp 2 * Real.exp (-2) := by ring
          _ = Real.exp (2 + (-2)) := (Real.exp_add 2 (-2)).symm
          _ = 1 := by norm_num
      linarith
    have hlog_ge2 : (2 : ℝ) ≤ Real.log (1 / (5 * ε)) := by
      have h := Real.log_le_log (Real.exp_pos 2) hexp2_le
      rwa [Real.log_exp] at h
    have heps_inv_ge5 : (5 : ℝ) ≤ ε⁻¹ := by
      have hexp2_gt1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      have h1 : (5 : ℝ) * ε ≤ 1 := by
        have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < 5 * ε)).mp
          (le_trans hexp2_gt1 hexp2_le)
        linarith
      rw [← one_div, le_div_iff₀ hε₀]
      linarith
    have hk_ge20 : (20 : ℝ) ≤ (k : ℝ) := by
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one] at hk
      nlinarith
    have hk2 : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ (k : ℝ) by linarith)
    refine ⟨k - 1, fun _ ↦ 0, by omega, ?_, ?_⟩
    · have hchoose : Nat.choose (1 + 1) 2 - 1 = 0 := by decide
      rw [hchoose]
      simp only [Nat.sub_self, pow_zero, pow_one, mul_one, div_one,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      linarith
    · intro hmono
      obtain ⟨_, X, hX_sub, hX_ap, _⟩ := hasMonoApproxArithProg_iff.mp hmono
      have hcard := Finset.card_le_card hX_sub
      rw [hX_ap.card_eq, Nat.card_Icc] at hcard
      omega
  | m + 2, _ => by
    obtain ⟨ε₀_prev, c_prev, hε₀_prev, hc_prev, h_ih⟩ :=
      exists_coloring_no_approxArithProg_lower_bound (m + 1) (by omega)
    obtain ⟨ε₀, c_r, hε₀_pos, hε₀_le_prev, hε₀_lt_2r, hc_r_pos, hscales⟩ :=
      exists_inductive_scales (r := m + 2) (by omega) hε₀_prev hc_prev
    refine ⟨ε₀, c_r, hε₀_pos, hc_r_pos, ?_⟩
    intro ε k hε₀ hε_le hk
    obtain ⟨hk₀_thresh, hstep⟩ := hscales hε₀ hε_le hk
    obtain ⟨N_ind, φ₀, _, hN_ind_low, hφ₀_free⟩ :=
      h_ih hε₀ (le_trans hε_le hε₀_le_prev) hk₀_thresh
    obtain ⟨hbase_le, hM0, hlcm, h7, hw, ht, h16s, h1_εk, h4rst, hrt_low, hw_le, hexp_up,
      hk_spec, hk0_le, htot_pos, htot_low⟩ := hstep hN_ind_low
    set s_half := inductiveSHalf ε
    set w := inductiveW (m + 2) s_half
    set t := inductiveT k (m + 2) s_half
    set k₀ := inductiveK0 k (m + 2) s_half
    set M₀ := inductiveM0 N_ind (m + 2) s_half
    have hφ₀_base :
        ¬ HasMonoApproxArithProg ε k₀ (m + 1)
          (Finset.Icc 1 (baseSize M₀ (m + 2) s_half)) φ₀ :=
      fun h ↦ hφ₀_free (h.mono_subset (Finset.Icc_subset_Icc_right hbase_le))
    have hε_top : ε < 1 / (2 * ((m + 2 : ℕ) : ℝ)) := lt_of_le_of_lt hε_le hε₀_lt_2r
    refine ⟨totalGridSize M₀ (m + 2) s_half w t,
      inductiveColoring M₀ (m + 2) s_half t (by omega) φ₀,
      htot_pos, htot_low, ?_⟩
    exact not_hasMonoApproxArithProg_inductiveColoring (by omega) hM0 hlcm h7 hw ht h16s
      hε₀ hε_top h1_εk h4rst hrt_low hw_le hexp_up hk_spec hk0_le hφ₀_base

/-- **Two-sided bounds for blurred Van der Waerden numbers**: for every integer `r ≥ 1`, there
exist positive constants `ε₀ > 0` and `c_r > 0` depending only on `r` such that whenever
`0 < ε ≤ ε₀` and `2 ^ r * r! * ε⁻¹ * (log(1 / (5 * ε))) ^ r ≤ k`,
$$c_r \frac{k^r}{\varepsilon^{r-1} (\log(1/\varepsilon))^{\binom{r+1}{2}-1}}
  \le W_\varepsilon(k, r) \le \frac{2 k^r}{\varepsilon^{r-1}}.$$ -/
theorem approxVanDerWaerden_bounds (r : ℕ) (hr : 1 ≤ r) :
    ∃ ε₀ c_r : ℝ, 0 < ε₀ ∧ 0 < c_r ∧
      ∀ {ε : ℝ} {k : ℕ}, 0 < ε → ε ≤ ε₀ →
        (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * ε⁻¹ *
          (Real.log (1 / (5 * ε))) ^ r ≤ (k : ℝ) →
        c_r * (k : ℝ) ^ r /
          (ε ^ (r - 1) * (Real.log (1 / ε)) ^ (Nat.choose (r + 1) 2 - 1)) ≤
            (approxVanDerWaerden ε k r : ℝ) ∧
        (approxVanDerWaerden ε k r : ℝ) ≤ 2 * (k : ℝ) ^ r / ε ^ (r - 1) := by
  obtain ⟨ε₁, c_r, hε₁, hc_r, hlow⟩ := exists_coloring_no_approxArithProg_lower_bound r hr
  let ε₀ : ℝ := min ε₁ ((1 / 5 : ℝ) * Real.exp (-1))
  have hε₀_pos : 0 < ε₀ := lt_min hε₁ (by positivity)
  have hexp_neg1_lt : (1 / 5 : ℝ) * Real.exp (-1) ≤ 1 / 10 := by
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
    nlinarith
  refine ⟨ε₀, c_r, hε₀_pos, hc_r, ?_⟩
  intro ε k hε_pos hε_le hk
  have hε_le₁ : ε ≤ ε₁ := le_trans hε_le (min_le_left _ _)
  have hε_le_exp : ε ≤ (1 / 5 : ℝ) * Real.exp (-1) := le_trans hε_le (min_le_right _ _)
  have hε_le_tenth : ε ≤ 1 / 10 := le_trans hε_le_exp hexp_neg1_lt
  have hk_pos : 1 ≤ k := by
    have hexp1_le : Real.exp 1 ≤ 1 / (5 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hε_le_exp (by positivity : (0 : ℝ) ≤ 5 * Real.exp 1)
      have hid : 5 * Real.exp 1 * ((1 / 5 : ℝ) * Real.exp (-1)) = 1 := by
        calc
          5 * Real.exp 1 * ((1 / 5 : ℝ) * Real.exp (-1))
            = Real.exp 1 * Real.exp (-1) := by ring
          _ = Real.exp (1 + (-1)) := (Real.exp_add 1 (-1)).symm
          _ = 1 := by norm_num
      linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (1 / (5 * ε)) := by
      have h := Real.log_le_log (Real.exp_pos 1) hexp1_le
      rwa [Real.log_exp] at h
    have h1_le_pow2 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have h1_le_fact : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have h1_le_inv : (1 : ℝ) ≤ ε⁻¹ := by
      rw [← one_div, le_div_iff₀ hε_pos]; linarith
    have h1_le_logpow : (1 : ℝ) ≤ (Real.log (1 / (5 * ε))) ^ r := one_le_pow₀ hlog_ge1
    have hprod_ge1 : (1 : ℝ) ≤
        (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * ε⁻¹ * (Real.log (1 / (5 * ε))) ^ r := by
      have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ r * (Nat.factorial r : ℝ) := by nlinarith
      have h123 : (1 : ℝ) ≤ (2 : ℝ) ^ r * (Nat.factorial r : ℝ) * ε⁻¹ := by nlinarith
      nlinarith
    exact_mod_cast le_trans hprod_ge1 hk
  obtain ⟨N, φ, _, hN_low, hφ_free⟩ := hlow hε_pos hε_le₁ hk
  have hnot_ramsey : ¬ IsApproxArithProgRamsey ε r k N := by
    rw [isApproxArithProgRamsey_iff]
    exact fun hall ↦ hφ_free (hall φ)
  have hN_lt_W : N < approxVanDerWaerden ε k r :=
    (lt_approxVanDerWaerden_iff hε_pos r k N hk_pos).mpr hnot_ramsey
  have hN_le_WR : (N : ℝ) ≤ (approxVanDerWaerden ε k r : ℝ) := by exact_mod_cast hN_lt_W.le
  exact ⟨le_trans hN_low hN_le_WR, approxVanDerWaerden_upper_bound hr hε_pos hε_le_tenth hk⟩

/-- Non-vacuity witness on a genuine multicolor configuration (`r = 2`): exhibits positive
constants `ε₀, c₂ > 0`, a tolerance `0 < ε ≤ ε₀`, and a progression length `k ≥ 3` satisfying the
hypothesis of `approxVanDerWaerden_bounds` simultaneously with a strictly positive lower bound and
finite upper bound on `W_ε(k, 2)`. -/
theorem approxVanDerWaerden_bounds_nonvacuous :
    ∃ (ε₀ c₂ ε : ℝ) (k : ℕ),
      0 < ε₀ ∧ 0 < c₂ ∧ 0 < ε ∧ ε ≤ ε₀ ∧ 3 ≤ k ∧
      (2 : ℝ) ^ 2 * (Nat.factorial 2 : ℝ) * ε⁻¹ *
        (Real.log (1 / (5 * ε))) ^ 2 ≤ (k : ℝ) ∧
      0 < c₂ * (k : ℝ) ^ 2 / (ε * (Real.log (1 / ε)) ^ 2) ∧
      c₂ * (k : ℝ) ^ 2 / (ε * (Real.log (1 / ε)) ^ 2) ≤
        (approxVanDerWaerden ε k 2 : ℝ) ∧
      (approxVanDerWaerden ε k 2 : ℝ) ≤ 2 * (k : ℝ) ^ 2 / ε := by
  obtain ⟨ε₀, c₂, hε₀, hc₂, hbounds⟩ := approxVanDerWaerden_bounds 2 (by decide)
  let ε : ℝ := min ε₀ (1 / 100)
  have hε_pos : 0 < ε := lt_min hε₀ (by norm_num)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε_le_100 : ε ≤ 1 / 100 := min_le_right _ _
  set B : ℝ := (2 : ℝ) ^ 2 * (Nat.factorial 2 : ℝ) * ε⁻¹ * (Real.log (1 / (5 * ε))) ^ 2
  let k : ℕ := max 3 (Nat.ceil B)
  have hk3 : 3 ≤ k := le_max_left _ _
  have hk_ge_B : B ≤ (k : ℝ) := by
    have hceil : (Nat.ceil B : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 3 (Nat.ceil B)
    exact le_trans (Nat.le_ceil B) hceil
  obtain ⟨hlo, hhi⟩ := hbounds hε_pos hε_le hk_ge_B
  have hchoose : Nat.choose (2 + 1) 2 - 1 = 2 := by decide
  rw [hchoose] at hlo
  rw [show 2 - 1 = 1 from rfl, pow_one] at hlo hhi
  have h1_lt_inv : (1 : ℝ) < 1 / ε := by
    rw [one_lt_div hε_pos]; linarith
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos h1_lt_inv
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact ⟨ε₀, c₂, ε, k, hε₀, hc₂, hε_pos, hε_le, hk3, hk_ge_B, by positivity, hlo, hhi⟩

end MainApproxVanDerWaerden

end Papers.arxiv_2102_04651
