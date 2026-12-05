module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bogoya, S. M. Grudsky, S.
   Serra-Capizzano, C. Tablino-Possio, "Fine spectral estimates with applications to the
   optimally fast solution of large FDE linear systems", arXiv:2112.02681,
   https://arxiv.org/abs/2112.02681. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02681.Symbol

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lower Bound for the Smallest Eigenvalue of `A_n` (`arXiv:2112.02681`)

This module formalizes Section 2.2 (`\subsection{Lower bound for $\lambda_1(A_n)$}`) of
M. Bogoya, S. M. Grudsky, S. Serra-Capizzano, and C. Tablino-Possio,
*Fine spectral estimates with applications to the optimally fast solution of large FDE linear
systems* (`FirstEigenvaluePP.tex`, lines 317–374):

1. **Asymptotic constant `SpectralFDE.k2`**:
   $k_2 = \pi^{-1} \int_0^\pi g(\sigma)\,d\sigma =
   \pi^{-1} \int_0^\pi \frac{\sigma^2-\sigma}{\log\sigma}\,d\sigma$,
   rewritten via Fubini's theorem as $\int_0^1 \frac{\pi^{1+t}}{2+t}\,dt$
   (`SpectralFDE.k2_eq_integral_rpow_div`), yielding certified numerical bounds
   $2.25 < k_2 < 2.35$ (`SpectralFDE.k2_bounds`) and $0 < k_2$ (`SpectralFDE.k2_pos`) matching
   $k_2 \approx 2.2945$.
2. **Periodic annihilating perturbation `SpectralFDE.lowerBoundPerturb`**:
   $p(\sigma) = k_2 - g(\arccos(\cos \sigma))$, proved to be $2\pi$-periodic, even, continuous,
   interval integrable, equal to $k_2 - g(|\sigma|)$ on $[-\pi, \pi]$, mean zero on
   $[-\pi, \pi]$, and annihilated by $T_n(\theta \mapsto p(n|\theta|)) = 0$
   (`SpectralFDE.realToeplitzSymbol_comp_nat_mul_abs_lowerBoundPerturb`).
3. **Modified symbol `SpectralFDE.lowerBoundSymbol` and main lower bound**:
   $g_n(\theta) = n f_n(\theta) + p(n|\theta|)$ satisfies $T_n(g_n) = n A_n$ and
   $g_n(\theta) \ge k_2 - (4n)^{-1}$ globally, giving the non-asymptotic eigenvalue bound
   $k_2 - (4n)^{-1} \le n \lambda_{\min}(A_n)$ for all $n \ge 1$
   (`SpectralFDE.le_nat_mul_minEigenvalue_anMatrix`), the asymptotic `O(1/n)` theorem
   (`SpectralFDE.th_lbound`, `SpectralFDE.th_lbound_isBigO`), and an explicit `Fin 2`
   non-vacuity witness (`SpectralFDE.le_nat_mul_minEigenvalue_anMatrix_two`).
4. **Source-erratum witness**:
   `SpectralFDE.counterexample_line370_overlap_mismatch` exhibits an explicit overlap mismatch
   for the literal piecewise formula on $[\pi j, \pi(j + 2)]$ from line 370 at $\sigma = 5\pi/2$.

## Main declarations

- `SpectralFDE.k2`, `SpectralFDE.k2_def`, `SpectralFDE.k2_eq_div_log`,
  `SpectralFDE.k2_eq_integral_rpow_div`, `SpectralFDE.k2_bounds`, `SpectralFDE.k2_pos`.
- `SpectralFDE.lowerBoundPerturb`, `SpectralFDE.lowerBoundPerturb_def`,
  `SpectralFDE.lowerBoundPerturb_apply`, `SpectralFDE.lowerBoundPerturb_periodic`,
  `SpectralFDE.lowerBoundPerturb_neg`, `SpectralFDE.lowerBoundPerturb_eq_on_Icc`,
  `SpectralFDE.continuous_lowerBoundPerturb`, `SpectralFDE.intervalIntegrable_lowerBoundPerturb`,
  `SpectralFDE.integral_lowerBoundPerturb_neg_pi_pi`,
  `SpectralFDE.realToeplitzSymbol_comp_nat_mul_abs_lowerBoundPerturb`.
- `SpectralFDE.lowerBoundSymbol`, `SpectralFDE.lowerBoundSymbol_def`,
  `SpectralFDE.lowerBoundSymbol_apply`, `SpectralFDE.continuous_lowerBoundSymbol`,
  `SpectralFDE.intervalIntegrable_lowerBoundSymbol`,
  `SpectralFDE.realToeplitzSymbol_lowerBoundSymbol`,
  `SpectralFDE.k2_le_gAux_add_lowerBoundPerturb`,
  `SpectralFDE.k2_sub_inv_le_lowerBoundSymbol`.
- `SpectralFDE.le_nat_mul_minEigenvalue_anMatrix`, `SpectralFDE.th_lbound`,
  `SpectralFDE.th_lbound_isBigO`, `SpectralFDE.le_nat_mul_minEigenvalue_anMatrix_two`,
  `SpectralFDE.counterexample_line370_overlap_mismatch`,
  `SpectralFDE.counterexample_line369_370_positive_overlap`.

## Source correspondence

`FirstEigenvaluePP.tex`, Section 2.2
(`\subsection{Lower bound for $\mathbf{\la_{1}(A_{n})}$}`, lines 317–374):
- Lines 319–323 (`\label{eq:hn}`) & lines 336–347: `SpectralFDE.lowerBoundPerturb`,
  `SpectralFDE.realToeplitzSymbol_comp_nat_mul_abs_lowerBoundPerturb`,
  `SpectralFDE.lowerBoundSymbol`, `SpectralFDE.realToeplitzSymbol_lowerBoundSymbol`.
- Lines 325–331 (`\label{th:LBound}`): `SpectralFDE.k2`, `SpectralFDE.k2_eq_div_log`,
  `SpectralFDE.k2_bounds`, `SpectralFDE.le_nat_mul_minEigenvalue_anMatrix`,
  `SpectralFDE.th_lbound`, `SpectralFDE.th_lbound_isBigO`.
- Lines 361–373 (`\label{eq:lb}`): `SpectralFDE.k2_le_gAux_add_lowerBoundPerturb`,
  `SpectralFDE.k2_sub_inv_le_lowerBoundSymbol`.

-/

@[expose] public section

open Asymptotics MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2112_02681

/-! ### Constant `k2` and Certified Numerical Bounds -/

section ConstantK2

/-- The lower-bound constant `k_2 = π⁻¹ * ∫ σ in 0..π, gAux σ`. -/
noncomputable def k2 : ℝ :=
  Real.pi⁻¹ * ∫ σ in (0 : ℝ)..Real.pi, gAux σ

/-- Definitional expansion of `SpectralFDE.k2`. -/
theorem k2_def : k2 = Real.pi⁻¹ * ∫ σ in (0 : ℝ)..Real.pi, gAux σ :=
  rfl

/-- Integral formula `k2 = π⁻¹ * ∫ σ in 0..π, (σ ^ 2 - σ) / log σ` matching the literal
integrand in the source. -/
theorem k2_eq_div_log :
    k2 = Real.pi⁻¹ * ∫ σ in (0 : ℝ)..Real.pi, (σ ^ 2 - σ) / Real.log σ := by
  rw [k2_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ σ ∂volume, σ ≠ (1 : ℝ) := Measure.ae_ne volume 1
  filter_upwards [hne] with σ hσ1 hσI
  rw [Set.uIoc_of_le Real.pi_pos.le] at hσI
  exact gAux_apply_pos hσI.1 hσ1

/-- Fubini-interchanged integral formula `k2 = ∫ t in 0..1, π ^ (1 + t) / (2 + t)`. -/
theorem k2_eq_integral_rpow_div :
    k2 = ∫ t in (0 : ℝ)..1, Real.pi ^ (1 + t) / (2 + t) := by
  rw [k2_def]
  have hswap_lhs :
      ∫ σ in (0 : ℝ)..Real.pi, gAux σ =
        ∫ σ in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..1, σ ^ (1 + t) := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ ↦ ?_
    rw [Set.uIoc_of_le Real.pi_pos.le] at hσ
    exact gAux_eq_integral_rpow hσ.1
  have hcont : ContinuousOn (Function.uncurry fun σ t : ℝ ↦ σ ^ (1 + t))
      (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 1) := by
    refine ContinuousOn.rpow continuous_fst.continuousOn
      (continuous_const.add continuous_snd).continuousOn fun p hp ↦ ?_
    right
    linarith [hp.2.1]
  have hint_prod : IntegrableOn (Function.uncurry fun σ t : ℝ ↦ σ ^ (1 + t))
      (Set.uIoc 0 Real.pi ×ˢ Set.uIoc 0 1) := by
    have hcomp : IntegrableOn (Function.uncurry fun σ t : ℝ ↦ σ ^ (1 + t))
        (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 1) :=
      hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hcomp.mono_set (Set.prod_mono ?_ ?_)
    · rw [← Set.uIcc_of_le Real.pi_pos.le]
      exact Set.uIoc_subset_uIcc
    · rw [← Set.uIcc_of_le zero_le_one]
      exact Set.uIoc_subset_uIcc
  have hfub := MeasureTheory.intervalIntegral_intervalIntegral_swap hint_prod
  rw [hswap_lhs, hfub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hgt : (-1 : ℝ) < 1 + t := by linarith [ht.1]
  have hpos : 0 < 2 + t := by linarith [ht.1]
  rw [_root_.integral_rpow (Or.inl hgt),
    show 1 + t + 1 = 2 + t by ring, Real.zero_rpow hpos.ne', sub_zero]
  have hpi_pow : Real.pi ^ (2 + t) = Real.pi * Real.pi ^ (1 + t) := by
    rw [show (2 + t : ℝ) = 1 + (1 + t) by ring, Real.rpow_add Real.pi_pos, Real.rpow_one]
  rw [hpi_pow]
  field_simp [Real.pi_pos.ne', hpos.ne']

private lemma monotoneOn_pi_rpow_div :
    MonotoneOn (fun t : ℝ ↦ Real.pi ^ (1 + t) / (2 + t)) (Set.Icc 0 1) := by
  intro s hs t ht hst
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hs_pos : 0 < 2 + s := by linarith [hs.1]
  have ht_pos : 0 < 2 + t := by linarith [ht.1]
  have hpow_s_pos : 0 < Real.pi ^ (1 + s) := Real.rpow_pos_of_pos hpi_pos _
  have hexp_one_lt : Real.exp 1 < Real.pi := by
    have hbd := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      one_pow, Nat.cast_one, div_one, zero_add, Nat.cast_ofNat] at hbd
    norm_num at hbd
    have hexp_lt_three : Real.exp 1 < 3 := by linarith
    exact hexp_lt_three.trans Real.pi_gt_three
  have hts_nonneg : 0 ≤ t - s := sub_nonneg.mpr hst
  have hstep1 : 1 + (t - s) / (2 + s) ≤ Real.exp (t - s) := by
    have hdiv : (t - s) / (2 + s) ≤ t - s :=
      div_le_self hts_nonneg (by linarith [hs.1])
    linarith [Real.add_one_le_exp (t - s)]
  have hstep2 : Real.exp (t - s) ≤ Real.pi ^ (t - s) := by
    have hexp_eq : Real.exp (t - s) = (Real.exp 1) ^ (t - s) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, mul_comm, mul_one]
    rw [hexp_eq]
    exact Real.rpow_le_rpow (Real.exp_pos 1).le hexp_one_lt.le hts_nonneg
  have hstep3 : 2 + t ≤ Real.pi ^ (t - s) * (2 + s) := by
    have hmul := mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hs_pos.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hs_pos.ne'] at hmul
    linarith
  have hpow_mul : Real.pi ^ (1 + t) = Real.pi ^ (1 + s) * Real.pi ^ (t - s) := by
    rw [← Real.rpow_add hpi_pos]
    congr 1
    ring
  rw [div_le_div_iff₀ hs_pos ht_pos, hpow_mul]
  calc Real.pi ^ (1 + s) * (2 + t)
      ≤ Real.pi ^ (1 + s) * (Real.pi ^ (t - s) * (2 + s)) :=
        mul_le_mul_of_nonneg_left hstep3 hpow_s_pos.le
    _ = Real.pi ^ (1 + s) * Real.pi ^ (t - s) * (2 + s) := by ring

private lemma rpow_one_div_24_bounds :
    (43 / 41 : ℝ) ≤ Real.pi ^ ((1 : ℝ) / 24) ∧ Real.pi ^ ((1 : ℝ) / 24) ≤ 64 / 61 := by
  have hlo24 : ((43 / 41 : ℝ) ^ 24) ≤ Real.pi := by
    have hnum : (43 / 41 : ℝ) ^ 24 ≤ 3.1415 := by norm_num
    exact hnum.trans Real.pi_gt_d4.le
  have hhi24 : Real.pi ≤ (64 / 61 : ℝ) ^ 24 := by
    have hnum : (3.1416 : ℝ) ≤ (64 / 61 : ℝ) ^ 24 := by norm_num
    exact Real.pi_lt_d4.le.trans hnum
  have hlo : (43 / 41 : ℝ) ≤ Real.pi ^ ((1 : ℝ) / 24) := by
    have h := Real.rpow_le_rpow (by positivity) hlo24 (by norm_num : (0 : ℝ) ≤ 1 / 24)
    rwa [← Real.rpow_natCast (43 / 41 : ℝ) 24, ← Real.rpow_mul (by norm_num),
      show ((24 : ℕ) : ℝ) * ((1 : ℝ) / 24) = 1 by norm_num, Real.rpow_one] at h
  have hhi : Real.pi ^ ((1 : ℝ) / 24) ≤ 64 / 61 := by
    have h := Real.rpow_le_rpow Real.pi_pos.le hhi24 (by norm_num : (0 : ℝ) ≤ 1 / 24)
    rwa [← Real.rpow_natCast (64 / 61 : ℝ) 24, ← Real.rpow_mul (by norm_num),
      show ((24 : ℕ) : ℝ) * ((1 : ℝ) / 24) = 1 by norm_num, Real.rpow_one] at h
  exact ⟨hlo, hhi⟩

private def k2LowerRatSum : ℚ :=
  (31415 / 10000 : ℚ) *
    (∑ k ∈ Finset.range 24, ((43 / 41 : ℚ) ^ k / (2 + (k : ℚ) / 24))) / 24

private def k2UpperRatSum : ℚ :=
  (31416 / 10000 : ℚ) *
    (∑ k ∈ Finset.range 24, ((64 / 61 : ℚ) ^ (k + 1) / (2 + ((k : ℚ) + 1) / 24))) / 24

private lemma k2LowerRatSum_gt : (9 / 4 : ℚ) < k2LowerRatSum := by
  dsimp only [k2LowerRatSum]
  norm_num [Finset.sum_range_succ]

private lemma k2UpperRatSum_lt : k2UpperRatSum < (47 / 20 : ℚ) := by
  dsimp only [k2UpperRatSum]
  norm_num [Finset.sum_range_succ]

/-- Certified numerical bounds `2.25 < k2 ∧ k2 < 2.35`, matching `k_2 ≈ 2.2945`. -/
theorem k2_bounds : (2.25 : ℝ) < k2 ∧ k2 < (2.35 : ℝ) := by
  rw [k2_eq_integral_rpow_div]
  let f : ℝ → ℝ := fun t ↦ Real.pi ^ (1 + t) / (2 + t)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    refine ContinuousOn.div ?_ (continuous_const.add continuous_id).continuousOn ?_
    · exact continuousOn_const.rpow (continuousOn_const.add continuousOn_id)
        (fun _ _ ↦ Or.inl Real.pi_pos.ne')
    · intro t ht
      linarith [ht.1]
  let pts : ℕ → ℝ := fun k ↦ (k : ℝ) / 24
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hpts24 : pts 24 = 1 := by norm_num [pts]
  have hint_sub : ∀ k < 24, IntervalIntegrable f volume (pts k) (pts (k + 1)) := by
    intro k hk
    have hsub : Set.Icc (pts k) (pts (k + 1)) ⊆ Set.Icc 0 1 := by
      intro t ht
      have h0 : 0 ≤ pts k := by positivity
      have h1 : pts (k + 1) ≤ 1 := by
        dsimp only [pts]
        rw [div_le_one (by norm_num)]
        exact_mod_cast hk
      exact ⟨h0.trans ht.1, ht.2.trans h1⟩
    have hk_le : pts k ≤ pts (k + 1) := by
      dsimp only [pts]
      gcongr
      norm_num
    exact (hf_cont.mono hsub).intervalIntegrable_of_Icc hk_le
  have hsum_int :
      ∑ k ∈ Finset.range 24, ∫ t in pts k..pts (k + 1), f t = ∫ t in (0 : ℝ)..1, f t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (μ := volume) (n := 24)
      (f := f) fun k hk ↦ hint_sub k hk
    rwa [hpts0, hpts24] at h
  have hstep : ∀ k ∈ Finset.range 24,
      (1 / 24 : ℝ) * f (pts k) ≤ ∫ t in pts k..pts (k + 1), f t ∧
        ∫ t in pts k..pts (k + 1), f t ≤ (1 / 24 : ℝ) * f (pts (k + 1)) := by
    intro k hk
    have hk_lt : k < 24 := Finset.mem_range.mp hk
    have hk_le : pts k ≤ pts (k + 1) := by
      dsimp only [pts]
      gcongr
      norm_num
    have hsub_len : pts (k + 1) - pts k = 1 / 24 := by
      dsimp only [pts]
      push_cast
      ring
    have hk_mem0 : pts k ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [pts]
      exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hk_lt.le)⟩
    have hk_mem1 : pts (k + 1) ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [pts]
      exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hk_lt)⟩
    have hlow : (1 / 24 : ℝ) * f (pts k) ≤ ∫ t in pts k..pts (k + 1), f t := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) hk_le intervalIntegrable_const
        (hint_sub k hk_lt) fun t ht ↦ by
          have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hk_mem0.1.trans ht.1, ht.2.trans hk_mem1.2⟩
          exact monotoneOn_pi_rpow_div hk_mem0 ht_mem ht.1
      rwa [intervalIntegral.integral_const, hsub_len, smul_eq_mul] at hm
    have hhigh : ∫ t in pts k..pts (k + 1), f t ≤ (1 / 24 : ℝ) * f (pts (k + 1)) := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) hk_le (hint_sub k hk_lt)
        intervalIntegrable_const fun t ht ↦ by
          have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hk_mem0.1.trans ht.1, ht.2.trans hk_mem1.2⟩
          exact monotoneOn_pi_rpow_div ht_mem hk_mem1 ht.2
      rwa [intervalIntegral.integral_const, hsub_len, smul_eq_mul] at hm
    exact ⟨hlow, hhigh⟩
  obtain ⟨hr_lo, hr_hi⟩ := rpow_one_div_24_bounds
  have hpi_pow_nat : ∀ m : ℕ, Real.pi ^ (1 + (m : ℝ) / 24) =
      Real.pi * (Real.pi ^ ((1 : ℝ) / 24)) ^ m := by
    intro m
    rw [Real.rpow_add Real.pi_pos, Real.rpow_one,
      show (m : ℝ) / 24 = ((1 : ℝ) / 24) * (m : ℕ) by ring,
      Real.rpow_mul Real.pi_pos.le, Real.rpow_natCast]
  have hterm_lo : ∀ k : ℕ,
      (31415 / 10000 : ℝ) * ((43 / 41 : ℝ) ^ k / (2 + (k : ℝ) / 24)) ≤ f (pts k) := by
    intro k
    have hden_pos : 0 < 2 + (k : ℝ) / 24 := by positivity
    have hnum : (31415 / 10000 : ℝ) * (43 / 41 : ℝ) ^ k ≤ Real.pi ^ (1 + (k : ℝ) / 24) := by
      rw [hpi_pow_nat k]
      have hpi_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by
        linarith [Real.pi_gt_d4]
      exact mul_le_mul hpi_lo (pow_le_pow_left₀ (by positivity) hr_lo k) (by positivity)
        Real.pi_pos.le
    dsimp only [f, pts]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  have hterm_hi : ∀ k : ℕ,
      f (pts (k + 1)) ≤
        (31416 / 10000 : ℝ) * ((64 / 61 : ℝ) ^ (k + 1) / (2 + ((k : ℝ) + 1) / 24)) := by
    intro k
    have hden_pos : 0 < 2 + ((k : ℝ) + 1) / 24 := by positivity
    have hnum : Real.pi ^ (1 + ((k + 1 : ℕ) : ℝ) / 24) ≤
        (31416 / 10000 : ℝ) * (64 / 61 : ℝ) ^ (k + 1) := by
      rw [hpi_pow_nat (k + 1)]
      have hpi_hi : Real.pi ≤ (31416 / 10000 : ℝ) := by
        linarith [Real.pi_lt_d4]
      exact mul_le_mul hpi_hi
        (pow_le_pow_left₀ (Real.rpow_nonneg Real.pi_pos.le _) hr_hi (k + 1))
        (pow_nonneg (Real.rpow_nonneg Real.pi_pos.le _) _) (by norm_num)
    dsimp only [f, pts]
    rw [mul_div_assoc']
    have hden_eq : (2 : ℝ) + ((k + 1 : ℕ) : ℝ) / 24 = 2 + ((k : ℝ) + 1) / 24 := by
      push_cast
      ring
    rw [hden_eq]
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  have hlower_real : (k2LowerRatSum : ℝ) ≤ ∫ t in (0 : ℝ)..1, f t := by
    calc (k2LowerRatSum : ℝ)
        = ∑ k ∈ Finset.range 24,
            (1 / 24 : ℝ) * ((31415 / 10000 : ℝ) * ((43 / 41 : ℝ) ^ k / (2 + (k : ℝ) / 24))) := by
          simp only [k2LowerRatSum, Rat.cast_div, Rat.cast_mul, Rat.cast_sum, Rat.cast_pow,
            Rat.cast_natCast, Rat.cast_add, Rat.cast_ofNat, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k ∈ Finset.range 24, (1 / 24 : ℝ) * f (pts k) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm_lo k) (by positivity)
      _ ≤ ∑ k ∈ Finset.range 24, ∫ t in pts k..pts (k + 1), f t :=
          Finset.sum_le_sum fun k hk ↦ (hstep k hk).1
      _ = ∫ t in (0 : ℝ)..1, f t := hsum_int
  have hupper_real : ∫ t in (0 : ℝ)..1, f t ≤ (k2UpperRatSum : ℝ) := by
    calc ∫ t in (0 : ℝ)..1, f t
        = ∑ k ∈ Finset.range 24, ∫ t in pts k..pts (k + 1), f t := hsum_int.symm
      _ ≤ ∑ k ∈ Finset.range 24, (1 / 24 : ℝ) * f (pts (k + 1)) :=
          Finset.sum_le_sum fun k hk ↦ (hstep k hk).2
      _ ≤ ∑ k ∈ Finset.range 24, (1 / 24 : ℝ) *
            ((31416 / 10000 : ℝ) *
              ((64 / 61 : ℝ) ^ (k + 1) / (2 + ((k : ℝ) + 1) / 24))) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm_hi k) (by positivity)
      _ = (k2UpperRatSum : ℝ) := by
          simp only [k2UpperRatSum, Rat.cast_div, Rat.cast_mul, Rat.cast_sum, Rat.cast_pow,
            Rat.cast_natCast, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, Finset.mul_sum,
            Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hq_lo : (2.25 : ℝ) < (k2LowerRatSum : ℝ) := by
    have hq : ((9 / 4 : ℚ) : ℝ) < (k2LowerRatSum : ℝ) := Rat.cast_lt.mpr k2LowerRatSum_gt
    norm_num at hq ⊢
    exact hq
  have hq_hi : (k2UpperRatSum : ℝ) < (2.35 : ℝ) := by
    have hq : (k2UpperRatSum : ℝ) < ((47 / 20 : ℚ) : ℝ) := Rat.cast_lt.mpr k2UpperRatSum_lt
    norm_num at hq ⊢
    exact hq
  exact ⟨hq_lo.trans_le hlower_real, hupper_real.trans_lt hq_hi⟩

/-- Positivity of the constant `k2`. -/
theorem k2_pos : 0 < k2 := by
  linarith [k2_bounds.1]

end ConstantK2

/-! ### Periodic Annihilating Perturbation `lowerBoundPerturb` -/

section LowerBoundPerturb

/-- The `2π`-periodic even annihilating perturbation `p(σ) = k_2 - gAux (arccos (cos σ))`. -/
noncomputable def lowerBoundPerturb (σ : ℝ) : ℝ :=
  k2 - gAux (Real.arccos (Real.cos σ))

/-- Definitional expansion of `SpectralFDE.lowerBoundPerturb`. -/
theorem lowerBoundPerturb_def (σ : ℝ) :
    lowerBoundPerturb σ = k2 - gAux (Real.arccos (Real.cos σ)) :=
  rfl

/-- Evaluation formula for `SpectralFDE.lowerBoundPerturb`. -/
@[simp, grind =]
theorem lowerBoundPerturb_apply (σ : ℝ) :
    lowerBoundPerturb σ = k2 - gAux (Real.arccos (Real.cos σ)) :=
  rfl

/-- `lowerBoundPerturb` is `2π`-periodic. -/
theorem lowerBoundPerturb_periodic : Function.Periodic lowerBoundPerturb (2 * Real.pi) := by
  intro σ
  simp only [lowerBoundPerturb_def, Real.cos_periodic σ]

/-- `lowerBoundPerturb` is an even function. -/
theorem lowerBoundPerturb_neg (σ : ℝ) : lowerBoundPerturb (-σ) = lowerBoundPerturb σ := by
  simp only [lowerBoundPerturb_def, Real.cos_neg]

private lemma arccos_cos_eq_abs_of_mem_Icc {σ : ℝ} (hσ : σ ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.arccos (Real.cos σ) = |σ| := by
  rcases le_total 0 σ with h0 | h0
  · rw [abs_of_nonneg h0, Real.arccos_cos h0 hσ.2]
  · rw [abs_of_nonpos h0, ← Real.cos_neg, Real.arccos_cos (neg_nonneg.mpr h0) (by linarith [hσ.1])]

private lemma arccos_cos_le_of_nonneg {σ : ℝ} (hσ : 0 ≤ σ) :
    Real.arccos (Real.cos σ) ≤ σ := by
  rcases le_or_gt σ Real.pi with hpi | hpi
  · rw [Real.arccos_cos hσ hpi]
  · exact (Real.arccos_le_pi _).trans hpi.le

/-- On `[-π, π]`, `lowerBoundPerturb σ` coincides with `k2 - gAux |σ|`. -/
theorem lowerBoundPerturb_eq_on_Icc {σ : ℝ} (hσ : σ ∈ Set.Icc (-Real.pi) Real.pi) :
    lowerBoundPerturb σ = k2 - gAux |σ| := by
  rw [lowerBoundPerturb_def, arccos_cos_eq_abs_of_mem_Icc hσ]

/-- `lowerBoundPerturb` is continuous everywhere on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_lowerBoundPerturb : Continuous lowerBoundPerturb := by
  rw [show lowerBoundPerturb = fun σ ↦ k2 - gAux (Real.arccos (Real.cos σ)) from
    funext lowerBoundPerturb_def]
  exact continuous_const.sub
    (continuous_gAux.comp (Real.continuous_arccos.comp Real.continuous_cos))

/-- `lowerBoundPerturb` is interval integrable on every interval `a..b`. -/
theorem intervalIntegrable_lowerBoundPerturb (a b : ℝ) :
    IntervalIntegrable lowerBoundPerturb volume a b :=
  continuous_lowerBoundPerturb.intervalIntegrable a b

/-- The mean of `lowerBoundPerturb` over `[-π, π]` vanishes. -/
theorem integral_lowerBoundPerturb_neg_pi_pi :
    ∫ σ in -Real.pi..Real.pi, lowerBoundPerturb σ = 0 := by
  have hzero_pi : ∫ σ in (0 : ℝ)..Real.pi, lowerBoundPerturb σ = 0 := by
    have hcongr : ∫ σ in (0 : ℝ)..Real.pi, lowerBoundPerturb σ =
        ∫ σ in (0 : ℝ)..Real.pi, (k2 - gAux σ) := by
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hσ
      have hmem : σ ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos, hσ.1], hσ.2⟩
      rw [lowerBoundPerturb_eq_on_Icc hmem, abs_of_nonneg hσ.1]
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_gAux 0 Real.pi), intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      k2_def]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]
    ring
  have hneg_pi_zero : ∫ σ in -Real.pi..0, lowerBoundPerturb σ = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg lowerBoundPerturb (a := (0 : ℝ)) (b := Real.pi)
    rw [neg_zero] at hcomp
    have heven : ∫ σ in (0 : ℝ)..Real.pi, lowerBoundPerturb (-σ) =
        ∫ σ in (0 : ℝ)..Real.pi, lowerBoundPerturb σ :=
      intervalIntegral.integral_congr fun σ _ ↦ lowerBoundPerturb_neg σ
    rw [heven, hzero_pi] at hcomp
    exact hcomp.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_lowerBoundPerturb (-Real.pi) 0)
    (intervalIntegrable_lowerBoundPerturb 0 Real.pi), hneg_pi_zero, hzero_pi, add_zero]

/-- For every `n : ℕ`, `realToeplitzSymbol n (fun θ ↦ lowerBoundPerturb (n * |θ|)) = 0`. -/
theorem realToeplitzSymbol_comp_nat_mul_abs_lowerBoundPerturb (n : ℕ) :
    Matrix.realToeplitzSymbol n (fun θ ↦ lowerBoundPerturb ((n : ℝ) * |θ|)) = 0 :=
  Matrix.realToeplitzSymbol_comp_nat_mul_abs_eq_zero n lowerBoundPerturb_periodic
    lowerBoundPerturb_neg (intervalIntegrable_lowerBoundPerturb (-Real.pi) Real.pi)
    integral_lowerBoundPerturb_neg_pi_pi

end LowerBoundPerturb

/-! ### Modified Symbol `lowerBoundSymbol` and Global Lower Bound -/

section LowerBoundSymbol

/-- The modified symbol `g_n(θ) = n * fnSymbol n θ + lowerBoundPerturb (n * |θ|)`. -/
noncomputable def lowerBoundSymbol (n : ℕ) (θ : ℝ) : ℝ :=
  (n : ℝ) * fnSymbol n θ + lowerBoundPerturb ((n : ℝ) * |θ|)

/-- Definitional expansion of `SpectralFDE.lowerBoundSymbol`. -/
theorem lowerBoundSymbol_def (n : ℕ) (θ : ℝ) :
    lowerBoundSymbol n θ = (n : ℝ) * fnSymbol n θ + lowerBoundPerturb ((n : ℝ) * |θ|) :=
  rfl

/-- Evaluation formula for `SpectralFDE.lowerBoundSymbol`. -/
@[simp, grind =]
theorem lowerBoundSymbol_apply (n : ℕ) (θ : ℝ) :
    lowerBoundSymbol n θ = (n : ℝ) * fnSymbol n θ + lowerBoundPerturb ((n : ℝ) * |θ|) :=
  rfl

/-- For every order `n`, `lowerBoundSymbol n` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_lowerBoundSymbol (n : ℕ) : Continuous (lowerBoundSymbol n) := by
  rw [show lowerBoundSymbol n =
      fun θ ↦ (n : ℝ) * fnSymbol n θ + lowerBoundPerturb ((n : ℝ) * |θ|) from
    funext (lowerBoundSymbol_def n)]
  exact (continuous_const.mul (continuous_fnSymbol n)).add
    (continuous_lowerBoundPerturb.comp (continuous_const.mul continuous_abs))

/-- For every order `n` and endpoints `a b : ℝ`, `lowerBoundSymbol n` is interval integrable on
`a..b`. -/
theorem intervalIntegrable_lowerBoundSymbol (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (lowerBoundSymbol n) volume a b :=
  (continuous_lowerBoundSymbol n).intervalIntegrable a b

/-- The Toeplitz matrix generated by `lowerBoundSymbol n` equals `n • anMatrix n`. -/
theorem realToeplitzSymbol_lowerBoundSymbol (n : ℕ) :
    Matrix.realToeplitzSymbol n (lowerBoundSymbol n) = (n : ℝ) • anMatrix n := by
  have hsplit : lowerBoundSymbol n =
      ((n : ℝ) • fnSymbol n) + (fun θ ↦ lowerBoundPerturb ((n : ℝ) * |θ|)) := by
    ext θ
    rw [lowerBoundSymbol_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : IntervalIntegrable ((n : ℝ) • fnSymbol n) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_fnSymbol n (-Real.pi) Real.pi).smul (n : ℝ)
  have h2 : IntervalIntegrable (fun θ ↦ lowerBoundPerturb ((n : ℝ) * |θ|))
      volume (-Real.pi) Real.pi :=
    (continuous_lowerBoundPerturb.comp (continuous_const.mul continuous_abs)).intervalIntegrable
      (-Real.pi) Real.pi
  rw [hsplit, Matrix.realToeplitzSymbol_add n h1 h2, Matrix.realToeplitzSymbol_smul,
    realToeplitzSymbol_comp_nat_mul_abs_lowerBoundPerturb n, add_zero, ← anMatrix_def]

/-- For every `σ ≥ 0`, `k2 ≤ gAux σ + lowerBoundPerturb σ`. -/
theorem k2_le_gAux_add_lowerBoundPerturb {σ : ℝ} (hσ : 0 ≤ σ) :
    k2 ≤ gAux σ + lowerBoundPerturb σ := by
  rw [lowerBoundPerturb_def]
  have harc_nonneg : 0 ≤ Real.arccos (Real.cos σ) := Real.arccos_nonneg _
  have harc_le : Real.arccos (Real.cos σ) ≤ σ := arccos_cos_le_of_nonneg hσ
  have hg_le : gAux (Real.arccos (Real.cos σ)) ≤ gAux σ :=
    monotoneOn_gAux harc_nonneg hσ harc_le
  linarith

/-- Global uniform lower bound: `k2 - (4 * n)⁻¹ ≤ lowerBoundSymbol n θ` for all `n ≥ 1` and
`θ : ℝ`. -/
theorem k2_sub_inv_le_lowerBoundSymbol (n : ℕ) [NeZero n] (θ : ℝ) :
    k2 - (4 * (n : ℝ))⁻¹ ≤ lowerBoundSymbol n θ := by
  rw [lowerBoundSymbol_def, nat_mul_fnSymbol_eq_gAux_add_remSymbol]
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hσ_nonneg : 0 ≤ (n : ℝ) * |θ| := mul_nonneg hn_nonneg (abs_nonneg θ)
  have hg := k2_le_gAux_add_lowerBoundPerturb hσ_nonneg
  have hrem := neg_one_div_four_mul_le_remSymbol n θ
  rw [one_div] at hrem
  linarith

end LowerBoundSymbol

/-! ### Main Lower Bound Theorems and Witnesses -/

section MainTheorems

/-- Non-asymptotic eigenvalue lower bound: for every `n ≥ 1`,
`k2 - (4 * n)⁻¹ ≤ n * λ_min(A_n)`. -/
theorem le_nat_mul_minEigenvalue_anMatrix (n : ℕ) [NeZero n] :
    k2 - (4 * (n : ℝ))⁻¹ ≤ (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue := by
  have hsym := Matrix.le_minEigenvalue_realToeplitzSymbol (N := n)
    (intervalIntegrable_lowerBoundSymbol n (-Real.pi) Real.pi)
    (c := k2 - (4 * (n : ℝ))⁻¹) fun θ _ ↦ k2_sub_inv_le_lowerBoundSymbol n θ
  set hM := Matrix.isHermitian_realToeplitzSymbol n (lowerBoundSymbol n)
  set hA := isHermitian_anMatrix n
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  set v : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hsq : ‖(WithLp.toLp 2 v.ofLp : EuclideanSpace ℝ (Fin n))‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    simpa [hv_norm] using hsq.symm
  have hv_eig : anMatrix n *ᵥ v.ofLp = hA.minEigenvalue • v.ofLp := by
    simpa [hi, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
  have hray := hM.minEigenvalue_mul_dotProduct_le v.ofLp
  conv_rhs at hray => rw [realToeplitzSymbol_lowerBoundSymbol n]
  rw [Matrix.smul_mulVec, hv_eig, smul_smul, dotProduct_smul, smul_eq_mul, hv_dot, mul_one,
    mul_one] at hray
  exact hsym.trans hray

/-- Explicit `O(1/n)` eigenvalue lower bound: there exists `C ≥ 0` such that
`k2 - C / n ≤ n * λ_min(A_n)` for every `n ≥ 1`. -/
theorem th_lbound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n],
      k2 - C / (n : ℝ) ≤ (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue := by
  refine ⟨1 / 4, by norm_num, fun n _ ↦ ?_⟩
  have hdiv : (1 / 4 : ℝ) / (n : ℝ) = (4 * (n : ℝ))⁻¹ := by ring
  rw [hdiv]
  exact le_nat_mul_minEigenvalue_anMatrix n

/-- Asymptotic `O(1/n)` eigenvalue lower bound formulated with `Asymptotics.IsBigO`. -/
theorem th_lbound_isBigO :
    ∃ r : ℕ → ℝ, (r =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)⁻¹) ∧
      ∀ (n : ℕ) [NeZero n], k2 + r n ≤ (n : ℝ) * (isHermitian_anMatrix n).minEigenvalue := by
  refine ⟨fun n : ℕ ↦ -(4 * (n : ℝ))⁻¹, ?_, fun n _ ↦ ?_⟩
  · refine Asymptotics.IsBigO.of_bound (1 / 4 : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) hn_pos)),
      abs_of_pos (inv_pos.mpr hn_pos), mul_inv]
    linarith
  · simpa [sub_eq_add_neg] using le_nat_mul_minEigenvalue_anMatrix n

/-- Concrete `Fin 2` non-vacuity witness for `le_nat_mul_minEigenvalue_anMatrix`. -/
theorem le_nat_mul_minEigenvalue_anMatrix_two :
    k2 - (4 * (2 : ℝ))⁻¹ ≤ (2 : ℝ) * (isHermitian_anMatrix 2).minEigenvalue :=
  le_nat_mul_minEigenvalue_anMatrix 2

/-- Overlap-inconsistency counterexample for the piecewise formula
`patch j σ = k2 - gAux (σ - 2 * π * j)` on `[π * j, π * (j + 2)]`: at `σ = 5π / 2`, which lies
in both `[π, 3π]` (`j = 1`) and `[2π, 4π]` (`j = 2`), the `j = 1` branch agrees with
`lowerBoundPerturb (5π / 2) = k2 - gAux (π / 2)` whereas the `j = 2` branch evaluates at
`-3π / 2 < 0` to `k2`, giving strictly unequal values on the overlap. -/
theorem counterexample_line370_overlap_mismatch :
    let patch : ℤ → ℝ → ℝ := fun j σ ↦ k2 - gAux (σ - 2 * Real.pi * (j : ℝ))
    let σ : ℝ := 5 * Real.pi / 2
    σ ∈ Set.Icc (Real.pi * ((1 : ℤ) : ℝ)) (Real.pi * (((1 : ℤ) : ℝ) + 2)) ∧
      σ ∈ Set.Icc (Real.pi * ((2 : ℤ) : ℝ)) (Real.pi * (((2 : ℤ) : ℝ) + 2)) ∧
      patch 1 σ = lowerBoundPerturb σ ∧
      patch 2 σ = k2 ∧
      patch 1 σ ≠ patch 2 σ ∧
      patch 2 σ ≠ lowerBoundPerturb σ := by
  dsimp only
  have hmem1 : 5 * Real.pi / 2 ∈
      Set.Icc (Real.pi * ((1 : ℤ) : ℝ)) (Real.pi * (((1 : ℤ) : ℝ) + 2)) := by
    norm_num
    constructor <;> linarith [Real.pi_pos]
  have hmem2 : 5 * Real.pi / 2 ∈
      Set.Icc (Real.pi * ((2 : ℤ) : ℝ)) (Real.pi * (((2 : ℤ) : ℝ) + 2)) := by
    norm_num
    constructor <;> linarith [Real.pi_pos]
  have hcos : Real.cos (5 * Real.pi / 2) = Real.cos (Real.pi / 2) := by
    have hp := Real.cos_periodic (Real.pi / 2)
    rw [show Real.pi / 2 + 2 * Real.pi = 5 * Real.pi / 2 by ring] at hp
    exact hp
  have harc : Real.arccos (Real.cos (5 * Real.pi / 2)) = Real.pi / 2 := by
    rw [hcos]
    exact Real.arccos_cos Real.pi_div_two_pos.le (by linarith [Real.pi_pos])
  have hp1 : k2 - gAux (5 * Real.pi / 2 - 2 * Real.pi * ((1 : ℤ) : ℝ)) =
      lowerBoundPerturb (5 * Real.pi / 2) := by
    rw [lowerBoundPerturb_def, harc]
    norm_num
    ring_nf
  have hp2 : k2 - gAux (5 * Real.pi / 2 - 2 * Real.pi * ((2 : ℤ) : ℝ)) = k2 := by
    have hnonpos : 5 * Real.pi / 2 - 2 * Real.pi * ((2 : ℤ) : ℝ) ≤ 0 := by
      norm_num
      linarith [Real.pi_pos]
    rw [gAux_of_nonpos hnonpos, sub_zero]
  have hg_pos : 0 < gAux (Real.pi / 2) := gAux_pos Real.pi_div_two_pos
  have hlt : lowerBoundPerturb (5 * Real.pi / 2) < k2 := by
    rw [lowerBoundPerturb_def, harc]
    linarith
  refine ⟨hmem1, hmem2, hp1, hp2, ?_, ?_⟩
  · rw [hp1, hp2]
    exact hlt.ne
  · rw [hp2]
    exact hlt.ne'

/-- Overlap and parity counterexample evaluated strictly inside `(1, ∞)` where
`g(x) = (x ^ 2 - x) / log x` requires no extension: at `σ = π / 2 ∈ [-π, π]`, the `j = -1`
branch of line 370 evaluates at `5π / 2 > 1` rather than `π / 2 > 1`, while at `-π / 2 ∈ [-π, π]`
the literal formula without `|·|` disagrees with the even extension `lowerBoundPerturb`. -/
theorem counterexample_line369_370_positive_overlap :
    let gLit : ℝ → ℝ := fun x ↦ (x ^ 2 - x) / Real.log x
    let σ : ℝ := Real.pi / 2
    σ ∈ Set.Icc (-Real.pi) Real.pi ∧
      σ ∈ Set.Icc (Real.pi * ((-1 : ℤ) : ℝ)) (Real.pi * (((-1 : ℤ) : ℝ) + 2)) ∧
      1 < σ ∧ 1 < σ - 2 * Real.pi * ((-1 : ℤ) : ℝ) ∧
      k2 - gLit σ ≠ k2 - gLit (σ - 2 * Real.pi * ((-1 : ℤ) : ℝ)) ∧
      k2 - ((-σ) ^ 2 - (-σ)) / Real.log |(-σ)| ≠ lowerBoundPerturb (-σ) := by
  dsimp only
  have hpi2_gt : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have h5pi2_gt : (1 : ℝ) < Real.pi / 2 - 2 * Real.pi * ((-1 : ℤ) : ℝ) := by
    norm_num
    linarith [Real.pi_gt_three]
  have hmem0 : Real.pi / 2 ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmem1 : Real.pi / 2 ∈
      Set.Icc (Real.pi * ((-1 : ℤ) : ℝ)) (Real.pi * (((-1 : ℤ) : ℝ) + 2)) := by
    norm_num
    constructor <;> linarith [Real.pi_pos]
  have hlt : Real.pi / 2 < Real.pi / 2 - 2 * Real.pi * ((-1 : ℤ) : ℝ) := by
    norm_num
    linarith [Real.pi_pos]
  have hg1 : ((Real.pi / 2) ^ 2 - Real.pi / 2) / Real.log (Real.pi / 2) = gAux (Real.pi / 2) :=
    (gAux_apply_pos (by positivity) hpi2_gt.ne').symm
  have hg2 :
      ((Real.pi / 2 - 2 * Real.pi * ((-1 : ℤ) : ℝ)) ^ 2 -
          (Real.pi / 2 - 2 * Real.pi * ((-1 : ℤ) : ℝ))) /
          Real.log (Real.pi / 2 - 2 * Real.pi * ((-1 : ℤ) : ℝ)) =
        gAux (Real.pi / 2 - 2 * Real.pi * ((-1 : ℤ) : ℝ)) :=
    (gAux_apply_pos (zero_lt_one.trans h5pi2_gt) h5pi2_gt.ne').symm
  have hmono : gAux (Real.pi / 2) < gAux (Real.pi / 2 - 2 * Real.pi * ((-1 : ℤ) : ℝ)) :=
    strictMonoOn_gAux (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (zero_lt_one.trans h5pi2_gt).le) hlt
  have hlog_pos : 0 < Real.log (Real.pi / 2) := Real.log_pos hpi2_gt
  have heven : lowerBoundPerturb (-(Real.pi / 2)) = k2 - gAux (Real.pi / 2) := by
    rw [lowerBoundPerturb_neg, lowerBoundPerturb_eq_on_Icc hmem0,
      abs_of_pos Real.pi_div_two_pos]
  have hodd_num : ((- (Real.pi / 2)) ^ 2 - (- (Real.pi / 2))) / Real.log |-(Real.pi / 2)| ≠
      gAux (Real.pi / 2) := by
    rw [abs_neg, abs_of_pos Real.pi_div_two_pos, ← hg1]
    intro heq
    have hnum_eq : (- (Real.pi / 2)) ^ 2 - (- (Real.pi / 2)) =
        (Real.pi / 2) ^ 2 - Real.pi / 2 := by
      exact (div_left_inj₀ hlog_pos.ne').mp heq
    linarith [Real.pi_pos]
  refine ⟨hmem0, hmem1, hpi2_gt, h5pi2_gt, ?_, ?_⟩
  · rw [hg1, hg2]
    linarith
  · rw [heven]
    intro heq
    exact hodd_num (by linarith)

end MainTheorems

end Papers.arxiv_2112_02681
