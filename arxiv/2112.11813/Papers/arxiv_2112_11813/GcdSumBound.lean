module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos,
   "Weak Poissonian Correlations", arXiv:2112.11813, https://arxiv.org/abs/2112.11813, DOI:
   https://doi.org/10.1007/s10231-024-01463-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier Indicator GCD Sum and General GCD-Sum Bounds

This module establishes the two elementary analytic number theory estimates used in the variance
bound of the weak zero-one law in Hauke and Zafeiropoulos, *Weak Poissonian Correlations*
(`main.tex`, lines 802–828):

1. **Fourier coefficient GCD sum**: for the Fourier coefficients
   `Papers.arxiv_2112_11813.indicatorFourierCoeff` of the centered indicator
   $\mathbf{1}_{[-\delta, \delta]}$ on $\mathbb{R} / \mathbb{Z}$, summability and the explicit
   bound
   $$
     2 \sum_{t = 1}^{\infty} |c_{t n'} c_{t m'}|
       \le \frac{20}{\pi} \delta \frac{\gcd(m, n)}{\sqrt{m n}},
   $$
   where $m' = m / \gcd(m, n)$ and $n' = n / \gcd(m, n)$.
2. **General GCD-sum $K^\eta$ bound**: for every $\eta > 0$, there exists $C > 0$ such that for any
   finite set $M$ of positive integers and nonnegative weights $c_m$,
   $$
     \sum_{m, n \in M} c_m c_n \frac{\gcd(m, n)}{\sqrt{m n}}
       \le C \max(|M|, 1)^\eta \sum_{m \in M} c_m^2,
   $$
   proved via prime separation, Meissel–Mertens prime reciprocal bounds, the circle Poisson kernel,
   product integration on $[0, 1]^R$, and Hölder's inequality.

## Main declarations

- `Papers.arxiv_2112_11813.indicatorFourierCoeff`,
  `Papers.arxiv_2112_11813.indicatorFourierCoeff_def`,
  `Papers.arxiv_2112_11813.indicatorFourierCoeff_zero`,
  `Papers.arxiv_2112_11813.indicatorFourierCoeff_neg`,
  `Papers.arxiv_2112_11813.indicatorFourierCoeff_of_ne_zero`,
  `Papers.arxiv_2112_11813.abs_indicatorFourierCoeff_le_two_mul`,
  `Papers.arxiv_2112_11813.abs_indicatorFourierCoeff_le_one_div`
- `Papers.arxiv_2112_11813.summable_indicatorFourierCoeff_gcd_prod`,
  `Papers.arxiv_2112_11813.fourier_indicator_coeff_gcd_sum_bound`
- `Papers.arxiv_2112_11813.poissonKernel`, `Papers.arxiv_2112_11813.poissonKernel_def`,
  `Papers.arxiv_2112_11813.poissonKernel_zero_left`,
  `Papers.arxiv_2112_11813.poissonKernel_pos`,
  `Papers.arxiv_2112_11813.poissonKernel_nonneg`,
  `Papers.arxiv_2112_11813.integral_poissonKernel_mul_exp`,
  `Papers.arxiv_2112_11813.integral_poissonKernel`,
  `Papers.arxiv_2112_11813.integral_poissonKernel_pow_le`
- `Papers.arxiv_2112_11813.gcd_sum_bound_of_pos`

## Source correspondence

- `main.tex` (Section 8, proof of Theorem 6 `\label{weak01law}` and
  Lemma 13):
  - Equation `\label{parseval}` and the Fourier GCD series bound (lines 808–820):
    `Papers.arxiv_2112_11813.indicatorFourierCoeff`,
    `Papers.arxiv_2112_11813.summable_indicatorFourierCoeff_gcd_prod`,
    `Papers.arxiv_2112_11813.fourier_indicator_coeff_gcd_sum_bound`.
  - GCD-sum estimate `\label{gcd_sum}` (lines 821–827):
    `Papers.arxiv_2112_11813.gcd_sum_bound_of_pos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Real
open scoped BigOperators Interval

namespace Papers.arxiv_2112_11813

/-! ### 1. Fourier Coefficient GCD Sum -/

section FourierIndicatorCoeff

/-- The `n`-th Fourier coefficient of the centered indicator $\mathbf{1}_{[-\delta, \delta]}$
on $\mathbb{R} / \mathbb{Z}$, equal to $2 \delta$ for $n = 0$ and $\sin(2 \pi n \delta) / (\pi n)$
for $n \ne 0$. -/
def indicatorFourierCoeff (δ : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 2 * δ else Real.sin (2 * Real.pi * (n : ℝ) * δ) / (Real.pi * (n : ℝ))

/-- Function-level defining equation for `Papers.arxiv_2112_11813.indicatorFourierCoeff`. -/
lemma indicatorFourierCoeff_def (δ : ℝ) (n : ℤ) :
    indicatorFourierCoeff δ n =
      if n = 0 then 2 * δ else Real.sin (2 * Real.pi * (n : ℝ) * δ) / (Real.pi * (n : ℝ)) :=
  rfl

/-- At frequency `0`, `indicatorFourierCoeff δ 0 = 2 * δ`. -/
@[simp, grind =]
lemma indicatorFourierCoeff_zero (δ : ℝ) : indicatorFourierCoeff δ 0 = 2 * δ := by
  simp [indicatorFourierCoeff]

/-- `indicatorFourierCoeff δ` is an even function of the integer frequency `n`. -/
@[simp, grind =]
lemma indicatorFourierCoeff_neg (δ : ℝ) (n : ℤ) :
    indicatorFourierCoeff δ (-n) = indicatorFourierCoeff δ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [indicatorFourierCoeff_def, ite_eq_right (neg_ne_zero.mpr hn), indicatorFourierCoeff_def,
      ite_eq_right hn]
    push_cast
    rw [show 2 * Real.pi * -(n : ℝ) * δ = -(2 * Real.pi * (n : ℝ) * δ) by ring, Real.sin_neg]
    ring

/-- Evaluation of `indicatorFourierCoeff δ n` at nonzero integer frequency `n ≠ 0`. -/
lemma indicatorFourierCoeff_of_ne_zero (δ : ℝ) {n : ℤ} (hn : n ≠ 0) :
    indicatorFourierCoeff δ n = Real.sin (2 * Real.pi * (n : ℝ) * δ) / (Real.pi * (n : ℝ)) := by
  rw [indicatorFourierCoeff_def, ite_eq_right hn]

/-- Uniform bound `|indicatorFourierCoeff δ n| ≤ 2 * δ` for `0 ≤ δ`. -/
theorem abs_indicatorFourierCoeff_le_two_mul {δ : ℝ} (hδ : 0 ≤ δ) (n : ℤ) :
    |indicatorFourierCoeff δ n| ≤ 2 * δ := by
  by_cases hn : n = 0
  · subst hn; rw [indicatorFourierCoeff_zero, abs_of_nonneg (by positivity)]
  · rw [indicatorFourierCoeff_of_ne_zero δ hn, abs_div]
    have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    rw [abs_mul, abs_of_pos Real.pi_pos, div_le_iff₀ (mul_pos Real.pi_pos hn')]
    calc |Real.sin (2 * Real.pi * (n : ℝ) * δ)|
        ≤ |2 * Real.pi * (n : ℝ) * δ| := Real.abs_sin_le_abs
      _ = 2 * δ * (Real.pi * |(n : ℝ)|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_pos Real.pi_pos,
            abs_of_nonneg hδ]; ring

/-- Decay bound `|indicatorFourierCoeff δ n| ≤ 1 / (Real.pi * |(n : ℝ)|)` for `n ≠ 0`. -/
theorem abs_indicatorFourierCoeff_le_one_div (δ : ℝ) {n : ℤ} (hn : n ≠ 0) :
    |indicatorFourierCoeff δ n| ≤ 1 / (Real.pi * |(n : ℝ)|) := by
  rw [indicatorFourierCoeff_of_ne_zero δ hn, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

private lemma sum_Ioc_inv_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / (k : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hba ih =>
    rw [Finset.sum_Ioc_succ_top hba]
    have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (ha.trans hba)
    have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hstep : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hb0 hb1_pos)
      rw [Real.log_div hb0.ne' hb1_pos.ne'] at hlog
      rw [Real.log_div hb1_pos.ne' hb0.ne']
      have hrw : (b : ℝ) / ((b : ℝ) + 1) - 1 = -((1 : ℝ) / ((b : ℝ) + 1)) := by field_simp; ring
      linarith
    have hmul : Real.log ((b : ℝ) / (a : ℝ)) + Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) =
        Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) := by
      rw [← Real.log_mul (div_pos hb0 ha0).ne' (div_pos (by positivity) hb0).ne']
      congr 1; field_simp
    linarith

private lemma sum_Icc_one_inv_le_one_add_log {b : ℕ} (hb : 1 ≤ b) :
    ∑ k ∈ Finset.Icc 1 b, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (b : ℝ) := by
  rw [← Finset.add_sum_Ioc_eq_sum_Icc hb, Nat.cast_one, div_one]
  have h := sum_Ioc_inv_le_log le_rfl hb; rw [Nat.cast_one, div_one] at h; linarith

private lemma summable_one_div_add_sq (T : ℕ) :
    Summable (fun s : ℕ ↦ (1 : ℝ) / ((T + 1 + s : ℕ) : ℝ) ^ 2) := by
  have hbase : Summable (fun s : ℕ ↦ (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2) := by
    simpa [Function.comp_def] using
      (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
  exact hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun s ↦ one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (by omega : s + 1 ≤ T + 1 + s)) 2)

private lemma tsum_one_div_add_sq_le_of_pos {T : ℕ} (hT : 1 ≤ T) :
    ∑' s : ℕ, (1 : ℝ) / ((T + 1 + s : ℕ) : ℝ) ^ 2 ≤ 1 / (T : ℝ) := by
  refine (summable_one_div_add_sq T).tsum_le_of_sum_le fun F ↦ ?_
  let N : ℕ := F.sup id + 1
  have hsub : F ⊆ Finset.range N := fun s hs ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hs))
  calc _ ≤ ∑ s ∈ Finset.range N, (1 : ℝ) / ((T + 1 + s : ℕ) : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ s ∈ Finset.range N,
          ((1 : ℝ) / ((T + s : ℕ) : ℝ) - (1 : ℝ) / ((T + (s + 1) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun s _ ↦ by
          have hTs : (0 : ℝ) < ((T + s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < T + s)
          have hcast : ((T + (s + 1) : ℕ) : ℝ) = ((T + s : ℕ) : ℝ) + 1 := by push_cast; ring
          have hcast2 : ((T + 1 + s : ℕ) : ℝ) = ((T + s : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast, hcast2, div_sub_div _ _ hTs.ne' (by positivity),
            div_le_div_iff₀ (sq_pos_of_pos (by positivity)) (mul_pos hTs (by positivity))]
          nlinarith
    _ = (1 : ℝ) / (T : ℝ) - (1 : ℝ) / ((T + N : ℕ) : ℝ) := by
        simpa [add_zero] using Finset.sum_range_sub' (fun s : ℕ ↦ (1 : ℝ) / ((T + s : ℕ) : ℝ)) N
    _ ≤ 1 / (T : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((T + N : ℕ) : ℝ) by positivity]

private lemma tsum_one_div_sq_succ_le :
    ∑' s : ℕ, (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  have hsum : Summable (fun s : ℕ ↦ (1 : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2) := by
    simpa [Nat.zero_add, Nat.add_comm 1] using summable_one_div_add_sq 0
  rw [hsum.tsum_eq_zero_add]
  have h1 : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
  have htail : (∑' s : ℕ, (1 : ℝ) / ((s + 1 + 1 : ℕ) : ℝ) ^ 2) =
      ∑' s : ℕ, (1 : ℝ) / ((1 + 1 + s : ℕ) : ℝ) ^ 2 := tsum_congr fun s ↦ by ring_nf
  rw [h1, htail]; linarith [tsum_one_div_add_sq_le_of_pos (T := 1) le_rfl]

private lemma fourier_indicator_coeff_gcd_prod_le_mid {δ : ℝ} (hδ : 0 ≤ δ) {m' n' : ℕ}
    (hn' : 0 < n') (t : ℕ) :
    |indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (n' : ℤ)) *
        indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (m' : ℤ))| ≤
      (2 * δ / (Real.pi * (n' : ℝ))) * (1 / ((t + 1 : ℕ) : ℝ)) := by
  rw [abs_mul]
  have h1 := abs_indicatorFourierCoeff_le_one_div δ (by positivity : ((t + 1 : ℕ) : ℤ) * n' ≠ 0)
  have habs : |((((t + 1 : ℕ) : ℤ) * (n' : ℤ) : ℤ) : ℝ)| = ((t + 1 : ℕ) : ℝ) * (n' : ℝ) := by
    push_cast; exact abs_of_pos (by positivity)
  rw [habs] at h1
  calc _ ≤ (1 / (Real.pi * (((t + 1 : ℕ) : ℝ) * (n' : ℝ)))) * (2 * δ) :=
        mul_le_mul h1 (abs_indicatorFourierCoeff_le_two_mul hδ _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma fourier_indicator_coeff_gcd_prod_le_tail (δ : ℝ) {m' n' : ℕ}
    (hm' : 0 < m') (hn' : 0 < n') (t : ℕ) :
    |indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (n' : ℤ)) *
        indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (m' : ℤ))| ≤
      (1 / (Real.pi ^ 2 * (m' : ℝ) * (n' : ℝ))) * (1 / ((t + 1 : ℕ) : ℝ) ^ 2) := by
  rw [abs_mul]
  have h1 := abs_indicatorFourierCoeff_le_one_div δ (by positivity : ((t + 1 : ℕ) : ℤ) * n' ≠ 0)
  have h2 := abs_indicatorFourierCoeff_le_one_div δ (by positivity : ((t + 1 : ℕ) : ℤ) * m' ≠ 0)
  have habs1 : |((((t + 1 : ℕ) : ℤ) * (n' : ℤ) : ℤ) : ℝ)| = ((t + 1 : ℕ) : ℝ) * (n' : ℝ) := by
    push_cast; exact abs_of_pos (by positivity)
  have habs2 : |((((t + 1 : ℕ) : ℤ) * (m' : ℤ) : ℤ) : ℝ)| = ((t + 1 : ℕ) : ℝ) * (m' : ℝ) := by
    push_cast; exact abs_of_pos (by positivity)
  rw [habs1] at h1; rw [habs2] at h2
  calc _ ≤ (1 / (Real.pi * (((t + 1 : ℕ) : ℝ) * (n' : ℝ)))) *
          (1 / (Real.pi * (((t + 1 : ℕ) : ℝ) * (m' : ℝ)))) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma fourier_indicator_coeff_gcd_prod_summable (δ : ℝ) {m' n' : ℕ}
    (hm' : 0 < m') (hn' : 0 < n') :
    Summable (fun t : ℕ ↦
      |indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (n' : ℤ)) *
        indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (m' : ℤ))|) := by
  have hbase : Summable (fun t : ℕ ↦ (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 2) := by
    simpa [Nat.zero_add, Nat.add_comm 1] using summable_one_div_add_sq 0
  exact (hbase.mul_left (1 / (Real.pi ^ 2 * (m' : ℝ) * (n' : ℝ)))).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) (fourier_indicator_coeff_gcd_prod_le_tail δ hm' hn')

private lemma sum_Ico_inv_succ_le {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) {m' n' : ℕ}
    (hBA : B / A = (n' : ℝ) / (m' : ℝ)) :
    ∑ t ∈ Finset.Ico ⌊A⌋₊ ⌊B⌋₊, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ≤
      1 + Real.log ((n' : ℝ) / (m' : ℝ)) := by
  set T₁ : ℕ := ⌊A⌋₊; set T₂ : ℕ := ⌊B⌋₊
  have hT₁T₂ : T₁ ≤ T₂ := Nat.floor_mono hAB
  have hB_pos : 0 < B := hA.trans_le hAB
  have himg : ∑ t ∈ Finset.Ico T₁ T₂, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Ioc T₁ T₂, (1 : ℝ) / (k : ℝ) :=
    Finset.sum_nbij' (fun t ↦ t + 1) (fun k ↦ k - 1)
      (fun t ht ↦ by rw [Finset.mem_Ico] at ht; rw [Finset.mem_Ioc]; omega)
      (fun k hk ↦ by rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Ico]; omega)
      (fun _ _ ↦ by omega) (fun k hk ↦ by rw [Finset.mem_Ioc] at hk; omega) (fun _ _ ↦ rfl)
  rw [himg]
  rcases Nat.eq_zero_or_pos T₁ with hT₁0 | hT₁_pos
  · rw [hT₁0]
    rcases Nat.eq_zero_or_pos T₂ with hT₂0 | hT₂_pos
    · rw [hT₂0]; simp
      linarith [Real.log_nonneg (hBA ▸ (one_le_div hA).mpr hAB)]
    · have hIoc : Finset.Ioc 0 T₂ = Finset.Icc 1 T₂ := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIoc]
      have hT₂_le_B : (T₂ : ℝ) ≤ B := Nat.floor_le hB_pos.le
      have hA_lt_one : A < 1 := by simpa [T₁, hT₁0] using Nat.lt_floor_add_one A
      have hlog_le : Real.log (T₂ : ℝ) ≤ Real.log ((n' : ℝ) / (m' : ℝ)) := by
        rw [← hBA]
        exact Real.log_le_log (by exact_mod_cast hT₂_pos)
          (hT₂_le_B.trans ((le_div_iff₀ hA).mpr (by nlinarith)))
      linarith [sum_Icc_one_inv_le_one_add_log hT₂_pos]
  · have hT₁_pos_real : (0 : ℝ) < (T₁ : ℝ) := by exact_mod_cast hT₁_pos
    have hA_lt_two_T₁ : A < 2 * (T₁ : ℝ) := by
      have h1 : A < (T₁ : ℝ) + 1 := Nat.lt_floor_add_one A
      have h2 : (1 : ℝ) ≤ (T₁ : ℝ) := by exact_mod_cast hT₁_pos
      linarith
    have hratio : (T₂ : ℝ) / (T₁ : ℝ) ≤ 2 * (B / A) := by
      rw [div_le_iff₀ hT₁_pos_real]
      calc (T₂ : ℝ) ≤ B := Nat.floor_le hB_pos.le
        _ = (B / A) * A := by field_simp [hA.ne']
        _ ≤ (B / A) * (2 * (T₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hA_lt_two_T₁.le (div_nonneg hB_pos.le hA.le)
        _ = 2 * (B / A) * (T₁ : ℝ) := by ring
    have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    calc ∑ k ∈ Finset.Ioc T₁ T₂, (1 : ℝ) / (k : ℝ)
        ≤ Real.log ((T₂ : ℝ) / (T₁ : ℝ)) := sum_Ioc_inv_le_log hT₁_pos hT₁T₂
      _ ≤ Real.log (2 * (B / A)) := Real.log_le_log
          (div_pos (by exact_mod_cast lt_of_lt_of_le hT₁_pos hT₁T₂) hT₁_pos_real) hratio
      _ = Real.log 2 + Real.log (B / A) := Real.log_mul two_ne_zero (div_pos hB_pos hA).ne'
      _ ≤ 1 + Real.log ((n' : ℝ) / (m' : ℝ)) := by rw [hBA]; linarith

private lemma tsum_fourier_indicator_coeff_gcd_tail {δ : ℝ} (hδ : 0 < δ)
    {m' n' : ℕ} (hm' : 0 < m') (hn' : 0 < n') :
    let B : ℝ := 1 / (2 * Real.pi * δ * (m' : ℝ))
    ∑' s : ℕ, |indicatorFourierCoeff δ (((⌊B⌋₊ + s + 1 : ℕ) : ℤ) * (n' : ℤ)) *
        indicatorFourierCoeff δ (((⌊B⌋₊ + s + 1 : ℕ) : ℤ) * (m' : ℤ))| ≤
      4 * δ / (Real.pi * (n' : ℝ)) := by
  intro B
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'
  have hB_pos : 0 < B := by dsimp [B]; positivity
  set T₂ : ℕ := ⌊B⌋₊
  have hf_shift : Summable (fun s : ℕ ↦
      |indicatorFourierCoeff δ (((T₂ + s + 1 : ℕ) : ℤ) * (n' : ℤ)) *
        indicatorFourierCoeff δ (((T₂ + s + 1 : ℕ) : ℤ) * (m' : ℤ))|) :=
    ((summable_nat_add_iff T₂).mpr
      (fourier_indicator_coeff_gcd_prod_summable δ hm' hn')).congr fun s ↦ by
      rw [Nat.add_comm s T₂]
  have htail_le :
      ∑' s : ℕ, |indicatorFourierCoeff δ (((T₂ + s + 1 : ℕ) : ℤ) * (n' : ℤ)) *
          indicatorFourierCoeff δ (((T₂ + s + 1 : ℕ) : ℤ) * (m' : ℤ))| ≤
        (1 / (Real.pi ^ 2 * (m' : ℝ) * (n' : ℝ))) *
          ∑' s : ℕ, (1 : ℝ) / ((T₂ + 1 + s : ℕ) : ℝ) ^ 2 := by
    rw [← tsum_mul_left]
    refine hf_shift.tsum_le_tsum (fun s ↦ ?_) ((summable_one_div_add_sq T₂).mul_left _)
    simpa [Nat.add_assoc, Nat.add_comm 1 s] using
      fourier_indicator_coeff_gcd_prod_le_tail δ hm' hn' (T₂ + s)
  rcases Nat.eq_zero_or_pos T₂ with hT₂0 | hT₂_pos
  · rw [hT₂0] at htail_le ⊢
    have hB_lt_one : B < 1 := by simpa [T₂, hT₂0] using Nat.lt_floor_add_one B
    have hm'_inv : 1 / (Real.pi * (m' : ℝ)) < 2 * δ := by
      have : 1 < 2 * Real.pi * δ * (m' : ℝ) := by
        dsimp [B] at hB_lt_one; rwa [div_lt_one (by positivity)] at hB_lt_one
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hsum2 : (∑' s : ℕ, (1 : ℝ) / ((0 + 1 + s : ℕ) : ℝ) ^ 2) ≤ 2 := by
      simpa [Nat.zero_add, add_comm 1] using tsum_one_div_sq_succ_le
    calc _ ≤ (1 / (Real.pi ^ 2 * (m' : ℝ) * (n' : ℝ))) * 2 :=
          htail_le.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
      _ = (2 / (Real.pi * (n' : ℝ))) * (1 / (Real.pi * (m' : ℝ))) := by ring
      _ ≤ (2 / (Real.pi * (n' : ℝ))) * (2 * δ) :=
          mul_le_mul_of_nonneg_left hm'_inv.le (by positivity)
      _ = 4 * δ / (Real.pi * (n' : ℝ)) := by ring
  · have hB_lt_two_T₂ : B < 2 * (T₂ : ℝ) := by
      have h1 : B < (T₂ : ℝ) + 1 := Nat.lt_floor_add_one B
      have h2 : (1 : ℝ) ≤ (T₂ : ℝ) := by exact_mod_cast hT₂_pos
      linarith
    have hinv_T₂ : 1 / (T₂ : ℝ) ≤ 4 * Real.pi * δ * (m' : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast hT₂_pos)]
      have h2B : 1 / B = 2 * Real.pi * δ * (m' : ℝ) := by
        dsimp [B]; field_simp [Real.pi_ne_zero, hδ.ne', hm'_pos.ne']
      have : 1 ≤ B⁻¹ * (2 * (T₂ : ℝ)) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hB_pos]; linarith
      calc 1 ≤ 2 * (T₂ : ℝ) * B⁻¹ := by linarith
        _ = 2 * (T₂ : ℝ) * (2 * Real.pi * δ * (m' : ℝ)) := by rw [← one_div, h2B]
        _ = 4 * Real.pi * δ * (m' : ℝ) * (T₂ : ℝ) := by ring
    calc _ ≤ (1 / (Real.pi ^ 2 * (m' : ℝ) * (n' : ℝ))) * (1 / (T₂ : ℝ)) :=
          htail_le.trans (mul_le_mul_of_nonneg_left
            (tsum_one_div_add_sq_le_of_pos hT₂_pos) (by positivity))
      _ ≤ (1 / (Real.pi ^ 2 * (m' : ℝ) * (n' : ℝ))) * (4 * Real.pi * δ * (m' : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_T₂ (by positivity)
      _ = 4 * δ / (Real.pi * (n' : ℝ)) := by
          field_simp [Real.pi_ne_zero, hm'_pos.ne', hn'_pos.ne']

private lemma fourier_indicator_coeff_gcd_sum_bound_le {δ : ℝ} (hδ : 0 < δ)
    {m' n' : ℕ} (hm' : 0 < m') (hle : m' ≤ n') :
    2 * ∑' t : ℕ,
      |indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (n' : ℤ)) *
        indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (m' : ℤ))| ≤
      (20 / Real.pi) * δ * (1 / Real.sqrt ((m' : ℝ) * (n' : ℝ))) := by
  have hn' : 0 < n' := hm'.trans_le hle
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'
  let f : ℕ → ℝ := fun t ↦
    |indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (n' : ℤ)) *
      indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (m' : ℤ))|
  let A : ℝ := 1 / (2 * Real.pi * δ * (n' : ℝ))
  let B : ℝ := 1 / (2 * Real.pi * δ * (m' : ℝ))
  have hA_pos : 0 < A := by positivity
  have hAB : A ≤ B := by dsimp [A, B]; gcongr
  let T₁ : ℕ := ⌊A⌋₊; let T₂ : ℕ := ⌊B⌋₊
  have hrange_split : Finset.range T₂ = Finset.range T₁ ∪ Finset.Ico T₁ T₂ := by
    have := Nat.floor_mono hAB
    ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hrange_disj : Disjoint (Finset.range T₁) (Finset.Ico T₁ T₂) :=
    Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
      rw [Finset.mem_range] at ht1; rw [Finset.mem_Ico] at ht2; omega
  have hsplit_sum : ∑' t : ℕ, f t =
      (∑ t ∈ Finset.range T₁, f t) + (∑ t ∈ Finset.Ico T₁ T₂, f t) + ∑' s : ℕ, f (T₂ + s) := by
    have hs := (fourier_indicator_coeff_gcd_prod_summable δ hm' hn').sum_add_tsum_nat_add T₂
    rw [hrange_split, Finset.sum_union hrange_disj] at hs
    rw [← hs]; congr 1; exact tsum_congr fun s ↦ by
      dsimp [f]; rw [add_comm (s : ℤ) (T₂ : ℤ)]
  have hpiece1 : ∑ t ∈ Finset.range T₁, f t ≤ 2 * δ / (Real.pi * (n' : ℝ)) := by
    have hle_c (t : ℕ) : f t ≤ 4 * δ ^ 2 := by
      dsimp [f]; rw [abs_mul]
      calc _ ≤ (2 * δ) * (2 * δ) := mul_le_mul (abs_indicatorFourierCoeff_le_two_mul hδ.le _)
            (abs_indicatorFourierCoeff_le_two_mul hδ.le _) (abs_nonneg _) (by positivity)
        _ = 4 * δ ^ 2 := by ring
    calc _ ≤ ∑ _t ∈ Finset.range T₁, (4 * δ ^ 2) := Finset.sum_le_sum fun t _ ↦ hle_c t
      _ = (T₁ : ℝ) * (4 * δ ^ 2) := by simp
      _ ≤ A * (4 * δ ^ 2) := mul_le_mul_of_nonneg_right (Nat.floor_le hA_pos.le) (by positivity)
      _ = 2 * δ / (Real.pi * (n' : ℝ)) := by
          dsimp [A]; field_simp [Real.pi_ne_zero, hδ.ne', hn'_pos.ne']; ring
  have hB_div_A : B / A = (n' : ℝ) / (m' : ℝ) := by
    dsimp [A, B]; field_simp [Real.pi_ne_zero, hδ.ne', hm'_pos.ne', hn'_pos.ne']
  have hpiece2 : ∑ t ∈ Finset.Ico T₁ T₂, f t ≤
      (2 * δ / (Real.pi * (n' : ℝ))) * (1 + Real.log ((n' : ℝ) / (m' : ℝ))) :=
    calc _ ≤ ∑ t ∈ Finset.Ico T₁ T₂, (2 * δ / (Real.pi * (n' : ℝ))) * (1 / ((t + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun t _ ↦ fourier_indicator_coeff_gcd_prod_le_mid hδ.le hn' t
      _ = (2 * δ / (Real.pi * (n' : ℝ))) * ∑ t ∈ Finset.Ico T₁ T₂, (1 : ℝ) / ((t + 1 : ℕ) : ℝ) :=
          by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Ico_inv_succ_le hA_pos hAB hB_div_A) (by positivity)
  have hpiece3 : ∑' s : ℕ, f (T₂ + s) ≤ 4 * δ / (Real.pi * (n' : ℝ)) :=
    (tsum_congr fun s ↦ by dsimp [f, T₂, B]).trans_le
      (tsum_fourier_indicator_coeff_gcd_tail hδ hm' hn')
  have htotal : ∑' t : ℕ, f t ≤
      (2 * δ / (Real.pi * (n' : ℝ))) * (4 + Real.log ((n' : ℝ) / (m' : ℝ))) := by
    calc _ = (∑ t ∈ Finset.range T₁, f t) + (∑ t ∈ Finset.Ico T₁ T₂, f t) +
            ∑' s : ℕ, f (T₂ + s) := hsplit_sum
      _ ≤ 2 * δ / (Real.pi * (n' : ℝ)) +
            (2 * δ / (Real.pi * (n' : ℝ))) * (1 + Real.log ((n' : ℝ) / (m' : ℝ))) +
            4 * δ / (Real.pi * (n' : ℝ)) := add_le_add (add_le_add hpiece1 hpiece2) hpiece3
      _ = _ := by ring
  let u : ℝ := (n' : ℝ) / (m' : ℝ)
  have hu_ge : 1 ≤ u := (one_le_div hm'_pos).mpr (by exact_mod_cast hle)
  have hsqrt_u_ge : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu_ge
  have hlog_u_le : 4 + Real.log u ≤ 4 * Real.sqrt u := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.sqrt u)
    have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by rw [Real.log_sqrt (by linarith)]; ring
    linarith
  have hsqrt_prod : Real.sqrt ((m' : ℝ) * (n' : ℝ)) * Real.sqrt u = (n' : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have : (m' : ℝ) * (n' : ℝ) * u = (n' : ℝ) ^ 2 := by dsimp [u]; field_simp [hm'_pos.ne']
    rw [this, Real.sqrt_sq hn'_pos.le]
  calc 2 * ∑' t : ℕ, f t
      ≤ 2 * ((2 * δ / (Real.pi * (n' : ℝ))) * (4 + Real.log u)) := by linarith
    _ ≤ 2 * ((2 * δ / (Real.pi * (n' : ℝ))) * (4 * Real.sqrt u)) := by gcongr
    _ = (16 / Real.pi) * δ * (Real.sqrt u / (n' : ℝ)) := by ring
    _ = (16 / Real.pi) * δ * (1 / Real.sqrt ((m' : ℝ) * (n' : ℝ))) := by
        congr 1
        rw [div_eq_div_iff hn'_pos.ne' (Real.sqrt_pos.mpr (mul_pos hm'_pos hn'_pos)).ne',
          one_mul, mul_comm, hsqrt_prod]
    _ ≤ (20 / Real.pi) * δ * (1 / Real.sqrt ((m' : ℝ) * (n' : ℝ))) := by gcongr; norm_num

private lemma gcd_div_sqrt_eq_one_div_sqrt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (Nat.gcd m n : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ)) =
      1 / Real.sqrt (((m / Nat.gcd m n : ℕ) : ℝ) * ((n / Nat.gcd m n : ℕ) : ℝ)) := by
  set g : ℕ := Nat.gcd m n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hm_div_pos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hg
  have hn_div_pos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hg
  have hm_eq : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have hn_eq : n = g * (n / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hsqrt_mn : Real.sqrt ((m : ℝ) * (n : ℝ)) =
      (g : ℝ) * Real.sqrt (((m / g : ℕ) : ℝ) * ((n / g : ℕ) : ℝ)) := by
    conv_lhs => rw [hm_eq, hn_eq]
    push_cast
    rw [show (g : ℝ) * ((m / g : ℕ) : ℝ) * ((g : ℝ) * ((n / g : ℕ) : ℝ)) =
        (g : ℝ) ^ 2 * (((m / g : ℕ) : ℝ) * ((n / g : ℕ) : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg_pos.le]
  rw [hsqrt_mn, div_eq_div_iff (by positivity) (by positivity)]; ring

/-- Summability of the Fourier indicator GCD series for positive `m` and `n`. -/
theorem summable_indicatorFourierCoeff_gcd_prod (δ : ℝ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    Summable (fun t : ℕ ↦
      |indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * ((n / Nat.gcd m n : ℕ) : ℤ)) *
        indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * ((m / Nat.gcd m n : ℕ) : ℤ))|) := by
  set g : ℕ := Nat.gcd m n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  exact fourier_indicator_coeff_gcd_prod_summable δ
    (Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hg)
    (Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hg)

/-- Explicit bound on the Fourier indicator GCD series: for `0 < δ` and positive `m, n`,
`2 * ∑' t, |c((t + 1) * (n / gcd m n)) * c((t + 1) * (m / gcd m n))|`
is at most `(20 / π) * δ * gcd(m, n) / √(m n)`. -/
theorem fourier_indicator_coeff_gcd_sum_bound {δ : ℝ} (hδ : 0 < δ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    2 * ∑' t : ℕ,
      |indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * ((n / Nat.gcd m n : ℕ) : ℤ)) *
        indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * ((m / Nat.gcd m n : ℕ) : ℤ))| ≤
      (20 / Real.pi) * δ * ((Nat.gcd m n : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ))) := by
  set g : ℕ := Nat.gcd m n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hm_div_pos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hg
  have hn_div_pos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hg
  rw [gcd_div_sqrt_eq_one_div_sqrt hm hn]
  rcases le_total (m / g) (n / g) with hle | hle
  · exact fourier_indicator_coeff_gcd_sum_bound_le hδ hm_div_pos hle
  · simpa [mul_comm] using fourier_indicator_coeff_gcd_sum_bound_le hδ hn_div_pos hle

end FourierIndicatorCoeff

/-! ### 2. Poisson Kernel on the Circle and Moment Estimates -/

section PoissonKernel

/-- The Poisson kernel on the circle parameterized by `[0, 1]`:
`poissonKernel r t = (1 - r^2) / (1 - 2 r cos(2 π t) + r^2)`. -/
def poissonKernel (r t : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2)

/-- Function-level defining equation for `Papers.arxiv_2112_11813.poissonKernel`. -/
lemma poissonKernel_def (r t : ℝ) :
    poissonKernel r t =
      (1 - r ^ 2) / (1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2) :=
  rfl

/-- At radius `r = 0`, the Poisson kernel is identically `1`. -/
@[simp, grind =]
lemma poissonKernel_zero_left (t : ℝ) : poissonKernel 0 t = 1 := by
  simp [poissonKernel]

private lemma poissonKernel_denom_ge {r : ℝ} (hr0 : 0 ≤ r) (t : ℝ) :
    (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2 := by
  nlinarith [Real.cos_le_one (2 * Real.pi * t)]

/-- Strict positivity of `poissonKernel r t` for `0 ≤ r < 1`. -/
theorem poissonKernel_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    0 < poissonKernel r t := by
  rw [poissonKernel_def]
  exact div_pos (by nlinarith)
    (lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hr1)) (poissonKernel_denom_ge hr0 t))

/-- Nonnegativity of `poissonKernel r t` for `0 ≤ r < 1`. -/
theorem poissonKernel_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    0 ≤ poissonKernel r t :=
  (poissonKernel_pos hr0 hr1 t).le

private lemma poissonKernel_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    poissonKernel r t ≤ (1 + r) / (1 - r) := by
  rw [poissonKernel_def]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  calc (1 - r ^ 2) / (1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2)
      ≤ ((1 - r) * (1 + r)) / (1 - r) ^ 2 := by
        rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1r)
          (poissonKernel_denom_ge hr0 t)
    _ = (1 + r) / (1 - r) := by field_simp [h1r.ne']

private lemma continuous_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (poissonKernel r) := by
  rw [show poissonKernel r = fun t ↦
      (1 - r ^ 2) / (1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2) by
    ext t; exact poissonKernel_def r t]
  exact Continuous.div continuous_const (by fun_prop) fun t ↦
    (lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hr1)) (poissonKernel_denom_ge hr0 t)).ne'

private lemma norm_exp_two_pi_I_mul (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma poissonKernel_eq_tsum_int {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    (poissonKernel r t : ℂ) =
      ∑' m : ℤ, ((r : ℂ) ^ m.natAbs) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * t) := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)
  have hwnorm : ‖w‖ = 1 := norm_exp_two_pi_I_mul t
  have hw_inv : w⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I * t)) := (Complex.exp_neg _).symm
  have hrw_norm : ‖(r : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hwnorm, mul_one]; exact hr1
  have hrwinv_norm : ‖(r : ℂ) * w⁻¹‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_inv, hwnorm, inv_one, mul_one]
    exact hr1
  have hne1 : 1 - (r : ℂ) * w ≠ 0 := fun h ↦ by
    have h1 : ‖(r : ℂ) * w‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
    linarith
  have hne2 : 1 - (r : ℂ) * w⁻¹ ≠ 0 := fun h ↦ by
    have h1 : ‖(r : ℂ) * w⁻¹‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
    linarith
  have hw_add_inv : w + w⁻¹ = (2 * Real.cos (2 * Real.pi * t) : ℂ) := by
    rw [hw_inv]; dsimp [w]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
        ((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hrat : (1 - (r : ℂ) * w)⁻¹ + (1 - (r : ℂ) * w⁻¹)⁻¹ - 1 = (poissonKernel r t : ℂ) := by
    rw [poissonKernel_def]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hw1 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw_ne
    have hmul : (1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹) =
        1 - 2 * (r : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ) + (r : ℂ) ^ 2 := by
      calc (1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹)
          = 1 - (r : ℂ) * (w + w⁻¹) + (r : ℂ) ^ 2 * (w * w⁻¹) := by ring
        _ = 1 - 2 * (r : ℂ) * (Real.cos (2 * Real.pi * t) : ℂ) + (r : ℂ) ^ 2 := by
            rw [hw_add_inv, hw1]; ring
    have hnum : (1 - (r : ℂ) * w⁻¹) + (1 - (r : ℂ) * w) -
        (1 - (r : ℂ) * w) * (1 - (r : ℂ) * w⁻¹) = 1 - (r : ℂ) ^ 2 := by
      linear_combination -(r : ℂ) ^ 2 * hw1
    rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hne1 hne2, one_mul, mul_one,
      div_sub_one (mul_ne_zero hne1 hne2), hnum, hmul]
  let F : ℤ → ℂ := fun m ↦
    ((r : ℂ) ^ m.natAbs) * Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * t)
  have hF_nat (n : ℕ) : F (n : ℤ) = ((r : ℂ) * w) ^ n := by
    dsimp [F, w]; rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hF_neg (n : ℕ) : F (-((n : ℤ) + 1)) = ((r : ℂ) * w⁻¹) ^ (n + 1) := by
    dsimp [F]
    have habs : (-((n : ℤ) + 1)).natAbs = n + 1 := by
      rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast]
    rw [habs, mul_pow]; congr 1; rw [hw_inv, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsum1 : Summable (fun n : ℕ ↦ F (n : ℤ)) := by
    simp_rw [hF_nat]; exact summable_geometric_of_norm_lt_one hrw_norm
  have hsum2_full : Summable (fun n : ℕ ↦ ((r : ℂ) * w⁻¹) ^ n) :=
    summable_geometric_of_norm_lt_one hrwinv_norm
  have hsum2 : Summable (fun n : ℕ ↦ F (-((n : ℤ) + 1))) := by
    simp_rw [hF_neg]
    exact ((summable_nat_add_iff 1).mpr hsum2_full).congr fun n ↦ by rw [add_comm]
  have htsum1 : ∑' n : ℕ, F (n : ℤ) = (1 - (r : ℂ) * w)⁻¹ := by
    simp_rw [hF_nat]; exact tsum_geometric_of_norm_lt_one hrw_norm
  have htsum2 : ∑' n : ℕ, F (-((n : ℤ) + 1)) = (1 - (r : ℂ) * w⁻¹)⁻¹ - 1 := by
    have hsplit := hsum2_full.tsum_eq_zero_add
    rw [tsum_geometric_of_norm_lt_one hrwinv_norm, pow_zero] at hsplit
    rw [tsum_congr hF_neg]; exact eq_sub_of_add_eq' hsplit.symm
  rw [← hrat, add_sub_assoc, ← htsum1, ← htsum2, ← tsum_of_nat_of_neg_add_one hsum1 hsum2]

private lemma intervalIntegral_exp_two_pi_I_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℤ) * t) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have heq : (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℤ) * t)) =
        fun t : ℝ ↦ Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * t) := by
      ext t; congr 1
    rw [heq, _root_.integral_exp_mul_complex hc]
    have hexp1 : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (1 : ℝ)) = 1 := by
      rw [Complex.ofReal_one, mul_one,
        show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
          ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp1, sub_self, zero_div]

/-- The `k`-th Fourier coefficient of the Poisson kernel `poissonKernel r` over `[0, 1]` equals
`r ^ |k|` for `0 ≤ r < 1`. -/
theorem integral_poissonKernel_mul_exp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℤ) :
    ∫ t in (0 : ℝ)..1,
      (poissonKernel r t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℤ) * t) =
      ((r ^ k.natAbs : ℝ) : ℂ) := by
  let G : ℤ → ℝ → ℂ := fun m t ↦
    ((r : ℂ) ^ m.natAbs) * Complex.exp (2 * Real.pi * Complex.I * ((m + k : ℤ) : ℂ) * t)
  have hpoint (t : ℝ) :
      (poissonKernel r t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℤ) * t) =
        ∑' m : ℤ, G m t := by
    rw [poissonKernel_eq_tsum_int hr0 hr1 t, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    dsimp [G]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hG_int (m : ℤ) : Integrable (G m) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  have hG_norm (m : ℤ) : ∫ t in Set.Ioc (0 : ℝ) 1, ‖G m t‖ = r ^ m.natAbs := by
    have hnorm (t : ℝ) : ‖G m t‖ = r ^ m.natAbs := by
      dsimp [G]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
        show 2 * (Real.pi : ℂ) * Complex.I * ((m + k : ℤ) : ℂ) * (t : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((((m + k : ℤ) : ℝ) * t : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I_mul, mul_one]
    have hvol : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real Set.univ = 1 := by
      simp [measureReal_def, Real.volume_Ioc]
    simp_rw [hnorm]; rw [integral_const, smul_eq_mul, hvol, one_mul]
  have hsum_norm : Summable (fun m : ℤ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖G m t‖) := by
    simp_rw [hG_norm]
    have h1 : Summable (fun n : ℕ ↦ r ^ (n : ℤ).natAbs) := by
      simpa using summable_geometric_of_lt_one hr0 hr1
    have h2 : Summable (fun n : ℕ ↦ r ^ (-((n : ℤ) + 1)).natAbs) := by
      have hrw (n : ℕ) : (-((n : ℤ) + 1)).natAbs = n + 1 := by
        rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_neg, Int.natAbs_natCast]
      simp_rw [hrw]
      exact ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)).congr
        fun n ↦ by rw [add_comm]
    exact Summable.of_nat_of_neg_add_one h1 h2
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp_rw [hpoint]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hsum_norm]
  have hterm (m : ℤ) :
      ∫ t in Set.Ioc (0 : ℝ) 1, G m t = if m = -k then ((r ^ k.natAbs : ℝ) : ℂ) else 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp [G]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_two_pi_I_int (m + k)]
    by_cases hmk : m = -k
    · subst hmk; simp
    · rw [ite_eq_right (fun h ↦ hmk (eq_neg_of_add_eq_zero_left h)), ite_eq_right hmk, mul_zero]
  simp_rw [hterm]
  exact tsum_ite_eq (-k) (fun _ ↦ ((r ^ k.natAbs : ℝ) : ℂ))

/-- The Poisson kernel integrates to `1` on `[0, 1]` for `0 ≤ r < 1`. -/
theorem integral_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in (0 : ℝ)..1, poissonKernel r t = 1 := by
  have h := integral_poissonKernel_mul_exp hr0 hr1 0
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Int.natAbs_zero,
    pow_zero, Complex.ofReal_one] at h
  have hre := congrArg Complex.re h
  rw [intervalIntegral.integral_ofReal] at hre
  simpa using hre

private lemma abs_poissonKernel_sub_one_le {r : ℝ} (hr0 : 0 ≤ r) (hr_le : r ≤ 1 / Real.sqrt 2)
    (t : ℝ) : |poissonKernel r t - 1| ≤ 50 * r := by
  have hsqrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr_57 : r ≤ 5 / 7 := hr_le.trans
    ((one_div_le_one_div_of_le (by norm_num) hsqrt2.le).trans_eq (by norm_num))
  have h1r : (2 / 7 : ℝ) ≤ 1 - r := by linarith
  have hden_ge : (4 / 49 : ℝ) ≤ 1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2 := by
    calc (4 / 49 : ℝ) = (2 / 7 : ℝ) ^ 2 := by norm_num
      _ ≤ (1 - r) ^ 2 := by gcongr
      _ ≤ 1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2 := poissonKernel_denom_ge hr0 t
  have hden_pos : 0 < 1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2 := by linarith
  have hsub : poissonKernel r t - 1 =
      2 * r * (Real.cos (2 * Real.pi * t) - r) /
        (1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2) := by
    rw [poissonKernel_def, div_sub_one hden_pos.ne']; congr 1; ring
  have hnum_abs : |2 * r * (Real.cos (2 * Real.pi * t) - r)| ≤ 2 * r * (12 / 7) := by
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg hr0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |Real.cos (2 * Real.pi * t) - r|
        ≤ |Real.cos (2 * Real.pi * t)| + |r| := abs_sub _ _
      _ ≤ 1 + r := add_le_add (Real.abs_cos_le_one _) (by rw [abs_of_nonneg hr0])
      _ ≤ 12 / 7 := by linarith
  rw [hsub, abs_div, abs_of_pos hden_pos]
  calc |2 * r * (Real.cos (2 * Real.pi * t) - r)| /
        (1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2)
      ≤ (2 * r * (12 / 7)) / (4 / 49) :=
        div_le_div₀ (by positivity) hnum_abs (by norm_num) hden_ge
    _ = 42 * r := by ring
    _ ≤ 50 * r := by linarith

/-- Moment bound for the Poisson kernel on `[0, 1]`: for `0 ≤ r ≤ 1 / √2` and `q : ℕ`,
`∫ t in 0..1, (poissonKernel r t) ^ q ≤ 1 + 51 ^ q * r ^ 2`. -/
theorem integral_poissonKernel_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr_le : r ≤ 1 / Real.sqrt 2)
    (q : ℕ) :
    ∫ t in (0 : ℝ)..1, (poissonKernel r t) ^ q ≤ 1 + (51 : ℝ) ^ q * r ^ 2 := by
  have hr1 : r < 1 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    exact hr_le.trans_lt ((div_lt_one (by positivity)).mpr h1)
  let g : ℝ → ℝ := fun t ↦ poissonKernel r t - 1
  have hg_cont : Continuous g := (continuous_poissonKernel hr0 hr1).sub continuous_const
  have hg_int : ∫ t in (0 : ℝ)..1, g t = 0 := by
    have hsub : ∫ t in (0 : ℝ)..1, (poissonKernel r t - 1) =
        (∫ t in (0 : ℝ)..1, poissonKernel r t) - ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_sub ((continuous_poissonKernel hr0 hr1).intervalIntegrable 0 1)
        intervalIntegrable_const
    simp only [g, hsub, integral_poissonKernel hr0 hr1, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, sub_self]
  rcases q with _ | _ | m
  · simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    linarith [sq_nonneg r]
  · simp only [Nat.zero_add, pow_one, integral_poissonKernel hr0 hr1]; linarith [sq_nonneg r]
  · set q' : ℕ := m + 2
    have hpow_eq (t : ℝ) : (poissonKernel r t) ^ q' =
        ∑ j ∈ Finset.range (q' + 1), (q'.choose j : ℝ) * (g t) ^ j := by
      rw [show poissonKernel r t = g t + 1 by dsimp [g]; ring, add_pow]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
    simp_rw [hpow_eq]
    rw [intervalIntegral.integral_finsetSum
      (f := fun j t ↦ (q'.choose j : ℝ) * (g t) ^ j)
      fun j _ ↦ (continuous_const.mul (hg_cont.pow j)).intervalIntegrable 0 1]
    simp_rw [intervalIntegral.integral_const_mul]
    have hsplit : Finset.range (q' + 1) = insert 0 (insert 1 (Finset.Ico 2 (q' + 1))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, Nat.choose_one_right, pow_one, hg_int, mul_zero]
    have htail_j {j : ℕ} (hj : j ∈ Finset.Ico 2 (q' + 1)) :
        (q'.choose j : ℝ) * ∫ t in (0 : ℝ)..1, (g t) ^ j ≤
          (q'.choose j : ℝ) * (50 : ℝ) ^ j * r ^ 2 := by
      have hpt (t : ℝ) : (g t) ^ j ≤ (50 : ℝ) ^ j * r ^ 2 :=
        calc (g t) ^ j ≤ |g t| ^ j := (le_abs_self _).trans_eq (by rw [abs_pow])
          _ ≤ (50 * r) ^ j := by gcongr; exact abs_poissonKernel_sub_one_le hr0 hr_le t
          _ = (50 : ℝ) ^ j * r ^ j := mul_pow _ _ _
          _ ≤ (50 : ℝ) ^ j * r ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hr0 hr1.le (Finset.mem_Ico.mp hj).1) (by positivity)
      calc _ ≤ (q'.choose j : ℝ) * ∫ _t in (0 : ℝ)..1, (50 : ℝ) ^ j * r ^ 2 :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
              ((hg_cont.pow j).intervalIntegrable 0 1) intervalIntegrable_const fun t _ ↦ hpt t)
              (Nat.cast_nonneg _)
        _ = _ := by simp; ring
    have hsum_tail : ∑ j ∈ Finset.Ico 2 (q' + 1), (q'.choose j : ℝ) * ∫ t in (0 : ℝ)..1, (g t) ^ j ≤
        (∑ j ∈ Finset.Ico 2 (q' + 1), (q'.choose j : ℝ) * (50 : ℝ) ^ j) * r ^ 2 := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j hj ↦ htail_j hj
    have hbinom :
        ∑ j ∈ Finset.Ico 2 (q' + 1), (q'.choose j : ℝ) * (50 : ℝ) ^ j ≤ (51 : ℝ) ^ q' := by
      calc _ ≤ ∑ j ∈ Finset.range (q' + 1), (50 : ℝ) ^ j * (1 : ℝ) ^ (q' - j) * (q'.choose j : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
              (fun _ _ _ ↦ by positivity)).trans_eq
                (Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm])
        _ = (50 + 1 : ℝ) ^ q' := (add_pow (50 : ℝ) 1 q').symm
        _ = (51 : ℝ) ^ q' := by norm_num
    nlinarith [sq_nonneg r]

end PoissonKernel

/-! ### 3. Prime Separation, Prime Reciprocal Sums, and General GCD-Sum Bound -/

section GcdSumBound

private lemma exists_prime_finset_separating_aux :
    ∀ (k : ℕ) (M : Finset ℕ), M.card ≤ k → (∀ m ∈ M, 0 < m) →
      ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ (M.Nonempty → S.card + 1 ≤ M.card) ∧
        ∀ m ∈ M, ∀ n ∈ M, (∀ p ∈ S, m.factorization p = n.factorization p) → m = n := by
  intro k
  induction k with
  | zero =>
    intro M hcard _
    have hM0 : M = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hM0; exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    intro M hcard hpos
    by_cases hle1 : M.card ≤ 1
    · exact ⟨∅, by simp, fun hne ↦ hne.card_pos, fun m hm n hn _ ↦
        Finset.card_le_one.mp hle1 m hm n hn⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hle1)
      have hfac_ne : a.factorization ≠ b.factorization :=
        fun h ↦ hab (Nat.factorization_inj (hpos a ha).ne' (hpos b hb).ne' h)
      obtain ⟨p, hp_ne⟩ := Finsupp.ne_iff.mp hfac_ne
      have hp_prime : Nat.Prime p := by
        by_contra hnp
        rw [Nat.factorization_eq_zero_of_not_prime a hnp,
          Nat.factorization_eq_zero_of_not_prime b hnp] at hp_ne
        exact hp_ne rfl
      let V : Finset ℕ := M.image (fun m ↦ m.factorization p)
      let fiber : ℕ → Finset ℕ := fun e ↦ M.filter (fun m ↦ m.factorization p = e)
      have hV_gt1 : 1 < V.card := Finset.one_lt_card.mpr ⟨_, Finset.mem_image_of_mem _ ha,
        _, Finset.mem_image_of_mem _ hb, hp_ne⟩
      have hfib_nonempty (e : ℕ) (he : e ∈ V) : (fiber e).Nonempty := by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he; exact ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
      have hM_eq : M = V.biUnion fiber := by
        ext m; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, V, fiber]
        exact ⟨fun hm ↦ ⟨m.factorization p, ⟨m, hm, rfl⟩, hm, rfl⟩, fun ⟨_, _, hm, _⟩ ↦ hm⟩
      have hcard_sum : M.card = ∑ e ∈ V, (fiber e).card := by
        conv_lhs => rw [hM_eq]
        exact Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦
          hne ((Finset.mem_filter.mp hm₁).2.symm.trans (Finset.mem_filter.mp hm₂).2)
      have hfib_le (e : ℕ) (he : e ∈ V) : (fiber e).card ≤ k := by
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hV_gt1
        obtain ⟨e', he', hne'⟩ : ∃ e' ∈ V, e' ≠ e :=
          if hxe : x = e then ⟨y, hy, fun h ↦ hxy (hxe.trans h.symm)⟩ else ⟨x, hx, hxe⟩
        have h1 := Finset.add_sum_erase V (fun z ↦ (fiber z).card) he
        have h2 : (fiber e').card ≤ ∑ z ∈ V.erase e, (fiber z).card :=
          Finset.single_le_sum (f := fun z ↦ (fiber z).card) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hne', he'⟩)
        have h3 : 1 ≤ (fiber e').card := (hfib_nonempty e' he').card_pos
        omega
      choose S_sub hS_prime hS_card hS_sep using fun e : V ↦
        ih (fiber e.1) (hfib_le e.1 e.2) fun m hm ↦ hpos m (Finset.mem_filter.mp hm).1
      let S : Finset ℕ := insert p (Finset.univ.biUnion fun e : V ↦ S_sub e)
      refine ⟨S, fun q hq ↦ ?_, fun _ ↦ ?_, fun m hm n hn hfac ↦ ?_⟩
      · rw [Finset.mem_insert, Finset.mem_biUnion] at hq
        rcases hq with rfl | ⟨e, _, hqe⟩ <;> [exact hp_prime; exact hS_prime e q hqe]
      · have hcard_union : (Finset.univ.biUnion fun e : V ↦ S_sub e).card ≤
            ∑ e : V, (S_sub e).card := Finset.card_biUnion_le
        have hsum_sub : ∑ e : V, ((S_sub e).card + 1) ≤ ∑ e : V, (fiber e.1).card :=
          Finset.sum_le_sum fun e _ ↦ hS_card e (hfib_nonempty e.1 e.2)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          smul_eq_mul, mul_one] at hsum_sub
        have hsum_eq : ∑ e : V, (fiber e.1).card = M.card :=
          hcard_sum ▸ Finset.sum_coe_sort V (fun e ↦ (fiber e).card)
        have hS_le : S.card ≤ (Finset.univ.biUnion fun e : V ↦ S_sub e).card + 1 :=
          Finset.card_insert_le _ _
        omega
      · have hmp : m.factorization p = n.factorization p := hfac p (Finset.mem_insert_self p _)
        let e : V := ⟨m.factorization p, Finset.mem_image_of_mem _ hm⟩
        exact hS_sep e m (Finset.mem_filter.mpr ⟨hm, rfl⟩)
          n (Finset.mem_filter.mpr ⟨hn, hmp.symm⟩) fun q hq ↦ hfac q
            (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hq⟩))

private lemma exists_prime_finset_separating {M : Finset ℕ} (hpos : ∀ m ∈ M, 0 < m) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ S.card ≤ M.card ∧
      ∀ m ∈ M, ∀ n ∈ M, (∀ p ∈ S, m.factorization p = n.factorization p) → m = n := by
  rcases M.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp⟩
  · obtain ⟨S, hp, hcard, hsep⟩ := exists_prime_finset_separating_aux M.card M le_rfl hpos
    exact ⟨S, hp, Nat.le_of_succ_le (hcard hne), hsep⟩

private lemma sum_inv_prime_le_log_log {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {K : ℕ} (hK : 1 ≤ K) (hcard : S.card ≤ K) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
      (|EulerProduct.meisselMertensConstant| + 16) +
        Real.log (Real.log ((K : ℝ) ^ 2 + 3)) := by
  let X : ℝ := (K : ℝ) ^ 2 + 3
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hX2 : 2 ≤ X := by dsimp [X]; linarith [sq_nonneg (K : ℝ)]
  have hlogX_gt1 : 1 < Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (by dsimp [X]; linarith [Real.exp_one_lt_d9, sq_nonneg (K : ℝ)])
  let S₁ : Finset ℕ := S.filter (fun p ↦ p ≤ K ^ 2)
  let S₂ : Finset ℕ := S.filter (fun p ↦ ¬ (p ≤ K ^ 2))
  have hS₁_sub : S₁ ⊆ Nat.primesLE ⌊X⌋₊ := fun p hp ↦ by
    obtain ⟨hpS, hp_le⟩ := Finset.mem_filter.mp hp
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hS p hpS⟩
    have : (p : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hp_le
    dsimp [X]; linarith
  have hsum1 : ∑ p ∈ S₁, (1 : ℝ) / (p : ℝ) ≤
      |EulerProduct.meisselMertensConstant| + 15 + Real.log (Real.log X) := by
    have hsub_le : ∑ p ∈ S₁, (1 : ℝ) / (p : ℝ) ≤ EulerProduct.mertensSecondSum X := by
      rw [EulerProduct.mertensSecondSum_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub fun _ _ _ ↦ by positivity
    have hmert :=
      EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hX2
    rw [abs_le] at hmert
    have h15 : 15 / Real.log X ≤ 15 := div_le_self (by norm_num) hlogX_gt1.le
    linarith [hmert.2, le_abs_self EulerProduct.meisselMertensConstant]
  have hsum2 : ∑ p ∈ S₂, (1 : ℝ) / (p : ℝ) ≤ 1 := by
    have hS₂_card : (S₂.card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (Finset.card_filter_le S (fun p ↦ ¬ (p ≤ K ^ 2))).trans hcard
    calc ∑ p ∈ S₂, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ S₂, (1 : ℝ) / (K : ℝ) ^ 2 := Finset.sum_le_sum fun p hp ↦
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2).le)
      _ = (S₂.card : ℝ) * (1 / (K : ℝ) ^ 2) := by simp
      _ ≤ (K : ℝ) * (1 / (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hS₂_card (by positivity)
      _ = 1 / (K : ℝ) := by field_simp
      _ ≤ 1 := div_le_self zero_le_one hK1
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun p ↦ p ≤ K ^ 2)
    (fun p ↦ (1 : ℝ) / (p : ℝ))).symm
  rw [hsplit]; dsimp [X] at hsum1; linarith

private lemma sqrt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sqrt_pow_nat (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = (Real.sqrt x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

private lemma gcd_div_sqrt_mul_le_prod_factorization {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (Nat.gcd m n : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ)) ≤
      ∏ p ∈ S, (1 / Real.sqrt (p : ℝ)) ^
        ((m.factorization p : ℤ) - (n.factorization p : ℤ)).natAbs := by
  set g : ℕ := Nat.gcd m n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  set m' : ℕ := m / g; set n' : ℕ := n / g
  have hm_eq : m = g * m' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have hn_eq : n = g * n' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have hm' : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hg
  have hn' : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hg
  let D : ℕ := m' * n'
  have hD : 0 < D := Nat.mul_pos hm' hn'
  have hD_fac (p : ℕ) :
      D.factorization p = ((m.factorization p : ℤ) - (n.factorization p : ℤ)).natAbs := by
    have h1 : m.factorization p = g.factorization p + m'.factorization p := by
      conv_lhs => rw [hm_eq]
      rw [Nat.factorization_mul hg.ne' hm'.ne', Finsupp.coe_add, Pi.add_apply]
    have h2 : n.factorization p = g.factorization p + n'.factorization p := by
      conv_lhs => rw [hn_eq]
      rw [Nat.factorization_mul hg.ne' hn'.ne', Finsupp.coe_add, Pi.add_apply]
    have h3 : D.factorization p = m'.factorization p + n'.factorization p := by
      dsimp [D]; rw [Nat.factorization_mul hm'.ne' hn'.ne', Finsupp.coe_add, Pi.add_apply]
    have h4 : g.factorization p = min (m.factorization p) (n.factorization p) := by
      rw [Nat.factorization_gcd hm.ne' hn.ne']; rfl
    omega
  have hprod_le_D : ∏ p ∈ S, p ^ D.factorization p ≤ D := by
    let T : Finset ℕ := S ∩ D.primeFactors
    have hprod_eq : ∏ p ∈ S, p ^ D.factorization p = ∏ p ∈ T, p ^ D.factorization p := by
      refine (Finset.prod_subset Finset.inter_subset_left fun p hpS hpT ↦ ?_).symm
      have hnot : p ∉ D.primeFactors := fun hmem ↦ hpT (Finset.mem_inter.mpr ⟨hpS, hmem⟩)
      rw [Nat.mem_primeFactors] at hnot
      have hz : D.factorization p = 0 := by
        by_contra hne; exact hnot ⟨hS p hpS, Nat.dvd_of_factorization_pos hne, hD.ne'⟩
      rw [hz, pow_zero]
    have hsplit_D : ∏ p ∈ D.primeFactors, p ^ D.factorization p =
        (∏ p ∈ D.primeFactors \ T, p ^ D.factorization p) *
          ∏ p ∈ T, p ^ D.factorization p := by
      rw [← Finset.prod_sdiff Finset.inter_subset_right, mul_comm]
    have hrest_ge1 : 1 ≤ ∏ p ∈ D.primeFactors \ T, p ^ D.factorization p :=
      Finset.one_le_prod fun p hp ↦ Nat.one_le_pow _ _
        (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
    have hD_self : ∏ p ∈ D.primeFactors, p ^ D.factorization p = D := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hD.ne'
    calc _ = ∏ p ∈ T, p ^ D.factorization p := hprod_eq
      _ ≤ (∏ p ∈ D.primeFactors \ T, p ^ D.factorization p) *
            ∏ p ∈ T, p ^ D.factorization p := Nat.le_mul_of_pos_left _ hrest_ge1
      _ = D := by rw [← hsplit_D, hD_self]
  have hsqrt_le := Real.sqrt_le_sqrt (by exact_mod_cast hprod_le_D :
    ∏ p ∈ S, (p : ℝ) ^ D.factorization p ≤ (D : ℝ))
  have hsqrt_prod : Real.sqrt (∏ p ∈ S, (p : ℝ) ^ D.factorization p) =
      ∏ p ∈ S, (Real.sqrt (p : ℝ)) ^ D.factorization p := by
    rw [sqrt_finset_prod S _ fun p _ ↦ by positivity]
    exact Finset.prod_congr rfl fun p _ ↦ sqrt_pow_nat (p : ℝ) (Nat.cast_nonneg p) _
  have hprod_pos : 0 < ∏ p ∈ S, (Real.sqrt (p : ℝ)) ^ D.factorization p :=
    Finset.prod_pos fun p hp ↦ pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast (hS p hp).pos)) _
  rw [gcd_div_sqrt_eq_one_div_sqrt hm hn]
  have hD_cast : (D : ℝ) = ((m / Nat.gcd m n : ℕ) : ℝ) * ((n / Nat.gcd m n : ℕ) : ℝ) := by
    dsimp [D, m', n', g]; push_cast; rfl
  rw [← hD_cast]
  calc _ ≤ 1 / ∏ p ∈ S, (Real.sqrt (p : ℝ)) ^ D.factorization p :=
        one_div_le_one_div_of_le (hsqrt_prod ▸ hprod_pos) (hsqrt_prod ▸ hsqrt_le)
    _ = ∏ p ∈ S, (1 / Real.sqrt (p : ℝ)) ^ D.factorization p := by
        rw [one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun p _ ↦ by rw [one_div, inv_pow]
    _ = _ := Finset.prod_congr rfl fun p _ ↦ by rw [hD_fac p]

private lemma isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private def expTrigPoly {R : ℕ} (M : Finset ℕ) (c : ℕ → ℝ) (v : ℕ → Fin R → ℕ)
    (θ : Fin R → ℝ) : ℂ :=
  ∑ m ∈ M, (c m : ℂ) *
    ∏ j : Fin R, Complex.exp (2 * Real.pi * Complex.I * ((v m j : ℕ) : ℝ) * θ j)

private def unitCubeMeasure (R : ℕ) : Measure (Fin R → ℝ) :=
  Measure.pi (fun _ : Fin R ↦ volume.restrict (Set.Icc (0 : ℝ) 1))

private lemma isProbabilityMeasure_unitCubeMeasure (R : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure R) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  dsimp [unitCubeMeasure]; infer_instance

private lemma continuous_expTrigPoly {R : ℕ} (M : Finset ℕ) (c : ℕ → ℝ) (v : ℕ → Fin R → ℕ) :
    Continuous (expTrigPoly M c v) :=
  continuous_finsetSum _ fun _ _ ↦ Continuous.mul continuous_const
    (continuous_finsetProd _ fun j _ ↦ Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))

private lemma norm_expTrigPoly_sq_le {R : ℕ} {M : Finset ℕ} {c : ℕ → ℝ}
    (hc : ∀ m ∈ M, 0 ≤ c m) (v : ℕ → Fin R → ℕ) (θ : Fin R → ℝ) :
    ‖expTrigPoly M c v θ‖ ^ 2 ≤ (M.card : ℝ) * ∑ m ∈ M, (c m) ^ 2 := by
  have htri : ‖expTrigPoly M c v θ‖ ≤ ∑ m ∈ M, c m := by
    calc ‖expTrigPoly M c v θ‖
        ≤ ∑ m ∈ M, ‖(c m : ℂ) * ∏ j : Fin R, Complex.exp
            (2 * Real.pi * Complex.I * ((v m j : ℕ) : ℝ) * θ j)‖ := norm_sum_le _ _
      _ = ∑ m ∈ M, c m := Finset.sum_congr rfl fun m hm ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc m hm), norm_prod,
            Finset.prod_eq_one (fun j _ ↦ by
              rw [mul_assoc (2 * (Real.pi : ℂ) * Complex.I), ← Complex.ofReal_mul,
                norm_exp_two_pi_I_mul]), mul_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (by simpa using Finset.sum_mul_sq_le_sq_mul_sq M (fun _ ↦ (1 : ℝ)) c)

private lemma ofReal_norm_expTrigPoly_sq {R : ℕ} (M : Finset ℕ) (c : ℕ → ℝ)
    (v : ℕ → Fin R → ℕ) (θ : Fin R → ℝ) :
    ((‖expTrigPoly M c v θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ M, ∑ n ∈ M, (c m * c n : ℂ) *
        ∏ j : Fin R, Complex.exp (2 * Real.pi * Complex.I *
          (((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℂ) * θ j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hconj : starRingEnd ℂ (expTrigPoly M c v θ) =
      ∑ n ∈ M, (c n : ℂ) *
        ∏ j : Fin R, Complex.exp (-(2 * Real.pi * Complex.I * ((v n j : ℕ) : ℝ) * θ j)) := by
    dsimp [expTrigPoly]; rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, map_prod]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  rw [hconj]; dsimp [expTrigPoly]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmul : (c m : ℂ) * (c n : ℂ) = ((c m * c n : ℝ) : ℂ) := by push_cast; rfl
  rw [mul_mul_mul_comm, hmul, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma integral_norm_expTrigPoly_sq {R : ℕ} {M : Finset ℕ} (c : ℕ → ℝ)
    {v : ℕ → Fin R → ℕ} (hv_inj : ∀ m ∈ M, ∀ n ∈ M, (∀ j, v m j = v n j) → m = n) :
    ∫ θ, ‖expTrigPoly M c v θ‖ ^ 2 ∂unitCubeMeasure R = ∑ m ∈ M, (c m) ^ 2 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  have : IsProbabilityMeasure (unitCubeMeasure R) := isProbabilityMeasure_unitCubeMeasure R
  have h1D (k : ℤ) : ∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * (k : ℤ) * t)
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = if k = 0 then 1 else 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral_exp_two_pi_I_int k
  have hint (m n : ℕ) : Integrable (fun θ : Fin R → ℝ ↦ (c m * c n : ℂ) *
      ∏ j : Fin R, Complex.exp (2 * Real.pi * Complex.I *
        (((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℂ) * θ j)) (unitCubeMeasure R) := by
    refine (MemLp.of_bound (p := 1) ?_ |c m * c n| (.of_forall fun θ ↦ ?_)).integrable le_rfl
    · exact (Continuous.mul continuous_const (continuous_finsetProd _ fun j _ ↦
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_apply j))))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul, norm_prod, Finset.prod_eq_one (fun j _ ↦ by
          rw [show 2 * (Real.pi : ℂ) * Complex.I *
                (((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℂ) * (θ j : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I *
                (((((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℝ) * θ j : ℝ) : ℂ) by push_cast; ring,
            norm_exp_two_pi_I_mul]), mul_one]
  have hc_int : ((∫ θ, ‖expTrigPoly M c v θ‖ ^ 2 ∂unitCubeMeasure R : ℝ) : ℂ) =
      ((∑ m ∈ M, (c m) ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; simp_rw [ofReal_norm_expTrigPoly_sq]
    rw [integral_finsetSum M fun m _ ↦ integrable_finsetSum M fun n _ ↦ hint m n]
    have hterm (m n : ℕ) (hm : m ∈ M) (hn : n ∈ M) :
        ∫ θ, (c m * c n : ℂ) * ∏ j : Fin R, Complex.exp (2 * Real.pi * Complex.I *
          (((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℂ) * θ j) ∂unitCubeMeasure R =
        if m = n then ((c m) ^ 2 : ℂ) else 0 := by
      dsimp only [unitCubeMeasure]
      rw [integral_const_mul, MeasureTheory.integral_fin_nat_prod_eq_prod (𝕜 := ℂ) (E := fun _ ↦ ℝ)
        (fun j t ↦ Complex.exp (2 * Real.pi * Complex.I *
          (((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℂ) * t))]
      simp_rw [h1D]
      by_cases hmn : m = n
      · subst hmn; simp [sq]
      · have hex : ∃ j : Fin R, v m j ≠ v n j := by
          by_contra hall; push Not at hall; exact hmn (hv_inj m hm n hn hall)
        obtain ⟨j₀, hj₀⟩ := hex
        have hsub0 : (v m j₀ : ℤ) - (v n j₀ : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj₀)
        have hprod0 : ∏ j : Fin R, (if (v m j : ℤ) - (v n j : ℤ) = 0 then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hsub0)
        simp [hprod0, hmn]
    calc _ = ∑ m ∈ M, ∑ n ∈ M, ∫ θ, (c m * c n : ℂ) * ∏ j : Fin R, Complex.exp _
            ∂unitCubeMeasure R := Finset.sum_congr rfl fun m _ ↦
              integral_finsetSum M fun n _ ↦ hint m n
      _ = ∑ m ∈ M, ∑ n ∈ M, (if m = n then ((c m) ^ 2 : ℂ) else 0) :=
          Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hterm m n hm hn
      _ = ∑ m ∈ M, ((c m) ^ 2 : ℂ) :=
          Finset.sum_congr rfl fun m hm ↦ by rw [Finset.sum_ite_eq, ite_eq_left hm]
      _ = _ := by push_cast; rfl
  exact_mod_cast hc_int

private lemma integral_prod_poissonKernel_mul_norm_expTrigPoly_sq {R : ℕ} (M : Finset ℕ)
    (c : ℕ → ℝ) (v : ℕ → Fin R → ℕ) {r : Fin R → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (hr1 : ∀ j, r j < 1) :
    ∑ m ∈ M, ∑ n ∈ M, c m * c n *
      ∏ j : Fin R, (r j) ^ ((v m j : ℤ) - (v n j : ℤ)).natAbs =
    ∫ θ, (∏ j : Fin R, poissonKernel (r j) (θ j)) * ‖expTrigPoly M c v θ‖ ^ 2
      ∂unitCubeMeasure R := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  have : IsProbabilityMeasure (unitCubeMeasure R) := isProbabilityMeasure_unitCubeMeasure R
  have hint (m n : ℕ) : Integrable (fun θ : Fin R → ℝ ↦ (c m * c n : ℂ) *
      ∏ j : Fin R, (poissonKernel (r j) (θ j) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        (((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℂ) * θ j)) (unitCubeMeasure R) := by
    refine (MemLp.of_bound (p := 1) ?_ (|c m * c n| * ∏ j : Fin R, (1 + r j) / (1 - r j))
      (.of_forall fun θ ↦ ?_)).integrable le_rfl
    · exact (Continuous.mul continuous_const (continuous_finsetProd _ fun j _ ↦
        Continuous.mul (Complex.continuous_ofReal.comp
          ((continuous_poissonKernel (hr0 j) (hr1 j)).comp (continuous_apply j)))
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_apply j)))))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun j _ ↦ ?_) (abs_nonneg _)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (poissonKernel_nonneg (hr0 j) (hr1 j) (θ j)),
        show 2 * (Real.pi : ℂ) * Complex.I *
              (((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℂ) * (θ j : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I *
              (((((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℝ) * θ j : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I_mul, mul_one]
      exact poissonKernel_le (hr0 j) (hr1 j) (θ j)
  have h1D (j : Fin R) (k : ℤ) :
      ∫ t : ℝ, (poissonKernel (r j) t : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℤ) * t)
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = ((r j ^ k.natAbs : ℝ) : ℂ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_poissonKernel_mul_exp (hr0 j) (hr1 j) k
  have hc_eq : ((∑ m ∈ M, ∑ n ∈ M, c m * c n *
        ∏ j : Fin R, (r j) ^ ((v m j : ℤ) - (v n j : ℤ)).natAbs : ℝ) : ℂ) =
      ((∫ θ, (∏ j : Fin R, poissonKernel (r j) (θ j)) * ‖expTrigPoly M c v θ‖ ^ 2
        ∂unitCubeMeasure R : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have hpoint (θ : Fin R → ℝ) :
        (((∏ j : Fin R, poissonKernel (r j) (θ j)) * ‖expTrigPoly M c v θ‖ ^ 2 : ℝ) : ℂ) =
          ∑ m ∈ M, ∑ n ∈ M, (c m * c n : ℂ) *
            ∏ j : Fin R, (poissonKernel (r j) (θ j) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
              (((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℂ) * θ j) := by
      rw [Complex.ofReal_mul, ofReal_norm_expTrigPoly_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.ofReal_prod, mul_left_comm, ← Finset.prod_mul_distrib]
    simp_rw [hpoint]
    rw [integral_finsetSum M fun m _ ↦ integrable_finsetSum M fun n _ ↦ hint m n]
    have hswap (m : ℕ) :
        ∫ θ, ∑ n ∈ M, (c m * c n : ℂ) *
          ∏ j : Fin R, (poissonKernel (r j) (θ j) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
            (((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℂ) * θ j) ∂unitCubeMeasure R =
        ∑ n ∈ M, ((c m * c n : ℝ) : ℂ) *
          ∏ j : Fin R, ((r j ^ ((v m j : ℤ) - (v n j : ℤ)).natAbs : ℝ) : ℂ) := by
      rw [integral_finsetSum M fun n _ ↦ hint m n]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp only [unitCubeMeasure]
      rw [integral_const_mul, MeasureTheory.integral_fin_nat_prod_eq_prod (𝕜 := ℂ) (E := fun _ ↦ ℝ)
        (fun j t ↦ (poissonKernel (r j) t : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
          (((v m j : ℤ) - (v n j : ℤ) : ℤ) : ℂ) * t))]
      simp_rw [h1D]; rw [← Complex.ofReal_mul]
    simp_rw [hswap]; push_cast; rfl
  exact_mod_cast hc_eq

private lemma log_log_rpow_le {η A : ℝ} (hη : 0 < η) (hA : 0 < A) {K : ℕ} (hK : 1 ≤ K) :
    let ε : ℝ := η / (4 * A)
    (Real.log ((K : ℝ) ^ 2 + 3)) ^ A ≤ (4 ^ ε / ε) ^ A * (K : ℝ) ^ (η / 2) := by
  intro ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : 0 < (K : ℝ) := by linarith
  have hlogK_nonneg : 0 ≤ Real.log ((K : ℝ) ^ 2 + 3) := by refine Real.log_nonneg ?_; nlinarith
  have h1 : Real.log ((K : ℝ) ^ 2 + 3) ≤ (4 ^ ε / ε) * (K : ℝ) ^ (2 * ε) := by
    have hK_4 : (K : ℝ) ^ 2 + 3 ≤ 4 * (K : ℝ) ^ 2 := by nlinarith
    have hstep2 : ((K : ℝ) ^ 2 + 3) ^ ε ≤ (4 * (K : ℝ) ^ 2) ^ ε :=
      Real.rpow_le_rpow (by positivity) hK_4 hε.le
    have hstep3 : (4 * (K : ℝ) ^ 2) ^ ε = 4 ^ ε * (K : ℝ) ^ (2 * ε) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
        ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul hK_pos.le, Nat.cast_ofNat]
    calc Real.log ((K : ℝ) ^ 2 + 3) ≤ ((K : ℝ) ^ 2 + 3) ^ ε / ε :=
          Real.log_le_rpow_div (by positivity : 0 ≤ (K : ℝ) ^ 2 + 3) hε
      _ ≤ (4 * (K : ℝ) ^ 2) ^ ε / ε := div_le_div_of_nonneg_right hstep2 hε.le
      _ = (4 ^ ε / ε) * (K : ℝ) ^ (2 * ε) := by rw [hstep3]; ring
  calc (Real.log ((K : ℝ) ^ 2 + 3)) ^ A ≤ ((4 ^ ε / ε) * (K : ℝ) ^ (2 * ε)) ^ A :=
        Real.rpow_le_rpow hlogK_nonneg h1 hA.le
    _ = (4 ^ ε / ε) ^ A * (K : ℝ) ^ (η / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK_pos.le,
          (show (2 : ℝ) * ε * A = η / 2 by dsimp [ε]; field_simp [hA.ne']; norm_num)]

private lemma first_factor_holder_bound {η : ℝ} (hη : 0 < η) {q K : ℕ} (hq : 3 ≤ q)
    (hK : 1 ≤ K) {S : Finset ℕ} (hS_prime : ∀ p ∈ S, Nat.Prime p) (hS_le_K : S.card ≤ K)
    (e : Fin S.card ≃ S) :
    let C₀ : ℝ := |EulerProduct.meisselMertensConstant| + 16
    let A : ℝ := (51 : ℝ) ^ q / (q : ℝ)
    let ε : ℝ := η / (4 * A)
    let C₁ : ℝ := Real.exp (A * C₀) * (4 ^ ε / ε) ^ A
    let r : Fin S.card → ℝ := fun j ↦ 1 / Real.sqrt (((e j : ℕ) : ℝ))
    (∫ θ, (∏ j : Fin S.card, poissonKernel (r j) (θ j)) ^ (q : ℝ) ∂unitCubeMeasure S.card) ^
        (1 / (q : ℝ)) ≤
      C₁ * (K : ℝ) ^ (η / 2) := by
  intro C₀ A ε C₁ r
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_volume_restrict_Icc
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hr_pos (j : Fin S.card) : 0 < r j := by
    have hp_pos : (0 : ℝ) < ((e j : ℕ) : ℝ) := by exact_mod_cast (hS_prime (e j).1 (e j).2).pos
    dsimp [r]; positivity
  have hr_le_sqrt2 (j : Fin S.card) : r j ≤ 1 / Real.sqrt 2 :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr two_pos)
      (Real.sqrt_le_sqrt (by exact_mod_cast (hS_prime (e j).1 (e j).2).two_le))
  have hr_lt1 (j : Fin S.card) : r j < 1 := (hr_le_sqrt2 j).trans_lt
    ((div_lt_one (by positivity)).mpr (by rw [Real.lt_sqrt zero_le_one]; norm_num))
  have hr_sq (j : Fin S.card) : (r j) ^ 2 = 1 / ((e j : ℕ) : ℝ) := by
    dsimp [r]; rw [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div]
  have hpow_eq (θ : Fin S.card → ℝ) :
      (∏ j : Fin S.card, poissonKernel (r j) (θ j)) ^ (q : ℝ) =
        ∏ j : Fin S.card, (poissonKernel (r j) (θ j)) ^ q := by
    rw [Real.rpow_natCast, Finset.prod_pow]
  have hfactor (j : Fin S.card) :
      ∫ t, (poissonKernel (r j) t) ^ q ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
        Real.exp ((51 : ℝ) ^ q / ((e j : ℕ) : ℝ)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h1 := (integral_poissonKernel_pow_le (hr_pos j).le (hr_le_sqrt2 j) q).trans_eq
      (by rw [hr_sq j, mul_one_div])
    exact h1.trans (by linarith [Real.add_one_le_exp ((51 : ℝ) ^ q / ((e j : ℕ) : ℝ))])
  have hprod_le :
      ∫ θ, (∏ j : Fin S.card, poissonKernel (r j) (θ j)) ^ (q : ℝ) ∂unitCubeMeasure S.card ≤
        ∏ j : Fin S.card, Real.exp ((51 : ℝ) ^ q / ((e j : ℕ) : ℝ)) := by
    simp_rw [hpow_eq]; dsimp only [unitCubeMeasure]
    rw [MeasureTheory.integral_fin_nat_prod_eq_prod (fun j t ↦ (poissonKernel (r j) t) ^ q)]
    exact Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun t ↦
      pow_nonneg (poissonKernel_nonneg (hr_pos j).le (hr_lt1 j) t) q) (fun j _ ↦ hfactor j)
  have hsum_exp : ∏ j : Fin S.card, Real.exp ((51 : ℝ) ^ q / ((e j : ℕ) : ℝ)) =
      Real.exp ((51 : ℝ) ^ q * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]; congr 1
    exact Fintype.sum_equiv e (fun j ↦ (51 : ℝ) ^ q / ((e j : ℕ) : ℝ))
      (fun i : S ↦ (51 : ℝ) ^ q * ((1 : ℝ) / ((i : ℕ) : ℝ))) fun j ↦ by rw [mul_one_div]
  have hprime_sum := sum_inv_prime_le_log_log hS_prime hK hS_le_K
  have hlogK_nonneg : 0 ≤ Real.log ((K : ℝ) ^ 2 + 3) := by refine Real.log_nonneg ?_; nlinarith
  have hlogK_pos : 0 < Real.log ((K : ℝ) ^ 2 + 3) := by
    have : 1 < Real.log ((K : ℝ) ^ 2 + 3) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, sq_nonneg (K : ℝ)])
    linarith
  have hfirst_pow :
      ∫ θ, (∏ j : Fin S.card, poissonKernel (r j) (θ j)) ^ (q : ℝ) ∂unitCubeMeasure S.card ≤
        Real.exp ((51 : ℝ) ^ q * C₀) * (Real.log ((K : ℝ) ^ 2 + 3)) ^ ((51 : ℝ) ^ q) :=
    calc _ ≤ Real.exp ((51 : ℝ) ^ q * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := hprod_le.trans_eq hsum_exp
      _ ≤ Real.exp ((51 : ℝ) ^ q * (C₀ + Real.log (Real.log ((K : ℝ) ^ 2 + 3)))) := by gcongr
      _ = _ := by
          rw [mul_add, Real.exp_add, Real.rpow_def_of_pos hlogK_pos,
            mul_comm (Real.log (Real.log ((K : ℝ) ^ 2 + 3)))]
  have hint_nonneg : 0 ≤ ∫ θ, (∏ j : Fin S.card, poissonKernel (r j) (θ j)) ^ (q : ℝ)
      ∂unitCubeMeasure S.card := integral_nonneg fun θ ↦ Real.rpow_nonneg
    (Finset.prod_nonneg fun j _ ↦ poissonKernel_nonneg (hr_pos j).le (hr_lt1 j) (θ j)) _
  calc _ ≤ ((Real.exp ((51 : ℝ) ^ q * C₀) *
          (Real.log ((K : ℝ) ^ 2 + 3)) ^ ((51 : ℝ) ^ q))) ^ (1 / (q : ℝ)) :=
        Real.rpow_le_rpow hint_nonneg hfirst_pow (by positivity)
    _ = Real.exp (A * C₀) * (Real.log ((K : ℝ) ^ 2 + 3)) ^ A := by
        rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hlogK_nonneg _),
          ← Real.exp_mul, ← Real.rpow_mul hlogK_nonneg]
        congr 2 <;> [ (dsimp [A]; ring); (dsimp [A]; ring) ]
    _ ≤ Real.exp (A * C₀) * ((4 ^ ε / ε) ^ A * (K : ℝ) ^ (η / 2)) :=
        mul_le_mul_of_nonneg_left (log_log_rpow_le hη hA_pos hK) (Real.exp_pos _).le
    _ = C₁ * (K : ℝ) ^ (η / 2) := by dsimp [C₁]; ring

private lemma second_factor_holder_bound {R K : ℕ} {η : ℝ} (hK : 1 ≤ K)
    {q : ℕ} (hq_inv_lt : 1 / (q : ℝ) ≤ η / 2) (hq : 1 < (q : ℝ))
    {M : Finset ℕ} (hMK : (M.card : ℝ) ≤ (K : ℝ)) {c : ℕ → ℝ} (hc : ∀ m ∈ M, 0 ≤ c m)
    {v : ℕ → Fin R → ℕ} (hv_inj : ∀ m ∈ M, ∀ n ∈ M, (∀ j, v m j = v n j) → m = n) :
    let q₀ : ℝ := Real.conjExponent (q : ℝ)
    (∫ θ, (‖expTrigPoly M c v θ‖ ^ 2) ^ q₀ ∂unitCubeMeasure R) ^ (1 / q₀) ≤
      (K : ℝ) ^ (η / 2) * ∑ m ∈ M, (c m) ^ 2 := by
  intro q₀
  have : IsProbabilityMeasure (unitCubeMeasure R) := isProbabilityMeasure_unitCubeMeasure R
  have hpq : ((q : ℝ)).HolderConjugate q₀ := Real.HolderConjugate.conjExponent hq
  have hq₀_gt1 : 1 < q₀ := hpq.symm.lt; have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀_gt1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : 0 < (K : ℝ) := by linarith
  let E : ℝ := ∑ m ∈ M, (c m) ^ 2
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hF_cont := continuous_expTrigPoly M c v
  have hF_sq_bd (θ : Fin R → ℝ) : ‖expTrigPoly M c v θ‖ ^ 2 ≤ (K : ℝ) * E :=
    (norm_expTrigPoly_sq_le hc v θ).trans (mul_le_mul_of_nonneg_right hMK hE_nonneg)
  have hpt (θ : Fin R → ℝ) :
      (‖expTrigPoly M c v θ‖ ^ 2) ^ q₀ ≤ ((K : ℝ) * E) ^ (q₀ - 1) * ‖expTrigPoly M c v θ‖ ^ 2 := by
    have h1 := Real.rpow_le_rpow (sq_nonneg _) (hF_sq_bd θ) (sub_nonneg.mpr hq₀_gt1.le)
    have h2 : (‖expTrigPoly M c v θ‖ ^ 2) ^ q₀ =
        (‖expTrigPoly M c v θ‖ ^ 2) ^ (q₀ - 1) * ‖expTrigPoly M c v θ‖ ^ 2 := by
      rcases eq_or_lt_of_le (sq_nonneg (‖expTrigPoly M c v θ‖)) with h0 | hpos_f
      · rw [← h0, Real.zero_rpow hq₀_pos.ne', mul_zero]
      · conv_lhs => rw [show q₀ = (q₀ - 1) + 1 by ring, Real.rpow_add hpos_f, Real.rpow_one]
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hint_g : Integrable (fun θ ↦ ‖expTrigPoly M c v θ‖ ^ 2) (unitCubeMeasure R) :=
    (MemLp.of_bound (p := 1) (hF_cont.norm.pow 2).aestronglyMeasurable ((K : ℝ) * E)
      (.of_forall fun θ ↦ by
        change ‖‖expTrigPoly M c v θ‖ ^ 2‖ ≤ (K : ℝ) * E
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hF_sq_bd θ)).integrable le_rfl
  have hint_gq : Integrable (fun θ ↦ (‖expTrigPoly M c v θ‖ ^ 2) ^ q₀) (unitCubeMeasure R) :=
    (MemLp.of_bound (p := 1)
      ((hF_cont.norm.pow 2).rpow_const (fun _ ↦ Or.inr hq₀_pos.le)).aestronglyMeasurable
      (((K : ℝ) * E) ^ q₀) (.of_forall fun θ ↦ by
        change ‖(‖expTrigPoly M c v θ‖ ^ 2) ^ q₀‖ ≤ ((K : ℝ) * E) ^ q₀
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
        exact Real.rpow_le_rpow (sq_nonneg _) (hF_sq_bd θ) hq₀_pos.le)).integrable le_rfl
  have hint_le :
      ∫ θ, (‖expTrigPoly M c v θ‖ ^ 2) ^ q₀ ∂unitCubeMeasure R ≤ (K : ℝ) ^ (q₀ - 1) * E ^ q₀ :=
    calc _ ≤ ∫ θ, ((K : ℝ) * E) ^ (q₀ - 1) * ‖expTrigPoly M c v θ‖ ^ 2 ∂unitCubeMeasure R :=
          integral_mono hint_gq (hint_g.const_mul _) hpt
      _ = ((K : ℝ) * E) ^ (q₀ - 1) * E := by
          rw [integral_const_mul, integral_norm_expTrigPoly_sq c hv_inj]
      _ = (K : ℝ) ^ (q₀ - 1) * (E ^ (q₀ - 1) * E) := by
          rw [Real.mul_rpow hK_pos.le hE_nonneg]; ring
      _ = _ := by
          congr 1; rcases eq_or_lt_of_le hE_nonneg with hE0 | hEpos
          · rw [← hE0, mul_zero, Real.zero_rpow hq₀_pos.ne']
          · conv_rhs => rw [show q₀ = (q₀ - 1) + 1 by ring, Real.rpow_add hEpos, Real.rpow_one]
  have hpow_le : (∫ θ, (‖expTrigPoly M c v θ‖ ^ 2) ^ q₀ ∂unitCubeMeasure R) ^ (1 / q₀) ≤
      (K : ℝ) ^ (1 / (q : ℝ)) * E := by
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
      hint_le (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hK_pos.le _) (Real.rpow_nonneg hE_nonneg _),
      ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hE_nonneg, mul_one_div_cancel hq₀_pos.ne',
      Real.rpow_one]
    congr 2
    have h1 : 1 - 1 / q₀ = 1 / (q : ℝ) := by simpa [one_div] using hpq.symm.one_sub_inv
    calc (q₀ - 1) * (1 / q₀) = 1 - 1 / q₀ := by field_simp [hq₀_pos.ne']
      _ = _ := h1
  exact hpow_le.trans
    (mul_le_mul_of_nonneg_right (Real.monotone_rpow_of_base_ge_one hK_ge1 hq_inv_lt) hE_nonneg)

private lemma gcd_sum_bound_of_pos_core {η : ℝ} (hη : 0 < η) :
    let q : ℕ := Nat.ceil (2 / η) + 2
    let C₀ : ℝ := |EulerProduct.meisselMertensConstant| + 16
    let A : ℝ := (51 : ℝ) ^ q / (q : ℝ)
    let ε : ℝ := η / (4 * A)
    let C₁ : ℝ := Real.exp (A * C₀) * (4 ^ ε / ε) ^ A
    ∀ (M : Finset ℕ), (∀ m ∈ M, 0 < m) →
      ∀ (c : ℕ → ℝ), (∀ m ∈ M, 0 ≤ c m) →
        ∑ m ∈ M, ∑ n ∈ M,
          c m * c n * ((Nat.gcd m n : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ))) ≤
          C₁ * (max (M.card : ℝ) 1) ^ η * ∑ m ∈ M, (c m) ^ 2 := by
  intro q C₀ A ε C₁ M hpos c hc
  have hq3 : 3 ≤ q := by
    dsimp [q]; have : 1 ≤ Nat.ceil (2 / η) := Nat.ceil_pos.mpr (by positivity); omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : 1 < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_inv_lt : 1 / (q : ℝ) < η / 2 := by
    have hq_gt : 2 / η < (q : ℝ) := by
      have : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (2 / η) + 2 : ℕ) : ℝ) = (Nat.ceil (2 / η) : ℝ) + 2 := by push_cast; rfl
      dsimp [q]; linarith
    rw [div_lt_div_iff₀ hq_pos two_pos]
    calc 1 * 2 = η * (2 / η) := by field_simp [hη.ne']
      _ < η * (q : ℝ) := mul_lt_mul_of_pos_left hq_gt hη
  let K : ℕ := max M.card 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK_real : (K : ℝ) = max (M.card : ℝ) 1 := by dsimp [K]; push_cast; rfl
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK1
  have hM_le_K : (M.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left M.card 1
  obtain ⟨S, hS_prime, hS_card, hS_sep⟩ := exists_prime_finset_separating hpos
  have hS_le_K : S.card ≤ K := hS_card.trans (le_max_left M.card 1)
  let R : ℕ := S.card; let e : Fin R ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let r : Fin R → ℝ := fun j ↦ 1 / Real.sqrt (((e j : ℕ) : ℝ))
  let v : ℕ → Fin R → ℕ := fun m j ↦ m.factorization (e j)
  have hr_pos (j : Fin R) : 0 < r j := by
    have hp_pos : (0 : ℝ) < ((e j : ℕ) : ℝ) := by exact_mod_cast (hS_prime (e j).1 (e j).2).pos
    dsimp [r]; positivity
  have hr_lt1 (j : Fin R) : r j < 1 :=
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr two_pos)
      (Real.sqrt_le_sqrt (by exact_mod_cast (hS_prime (e j).1 (e j).2).two_le))).trans_lt
      ((div_lt_one (by positivity)).mpr (by rw [Real.lt_sqrt zero_le_one]; norm_num))
  have hv_inj : ∀ m ∈ M, ∀ n ∈ M, (∀ j, v m j = v n j) → m = n := fun m hm n hn h ↦
    hS_sep m hm n hn fun p hp ↦ by simpa [v] using h (e.symm ⟨p, hp⟩)
  have hgcd_le (m n : ℕ) (hm : m ∈ M) (hn : n ∈ M) :
      (Nat.gcd m n : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ)) ≤
        ∏ j : Fin R, (r j) ^ ((v m j : ℤ) - (v n j : ℤ)).natAbs := by
    have h1 := gcd_div_sqrt_mul_le_prod_factorization hS_prime (hpos m hm) (hpos n hn)
    rw [← Finset.prod_coe_sort S] at h1
    exact h1.trans_eq (Fintype.prod_equiv e.symm
      (fun i : S ↦ (1 / Real.sqrt ((i : ℕ) : ℝ)) ^
        ((m.factorization (i : ℕ) : ℤ) - (n.factorization (i : ℕ) : ℤ)).natAbs)
      (fun j ↦ (r j) ^ ((v m j : ℤ) - (v n j : ℤ)).natAbs) fun x ↦ by simp [r, v])
  have : IsProbabilityMeasure (unitCubeMeasure R) := isProbabilityMeasure_unitCubeMeasure R
  let E : ℝ := ∑ m ∈ M, (c m) ^ 2
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let K_prod : (Fin R → ℝ) → ℝ := fun θ ↦ ∏ j : Fin R, poissonKernel (r j) (θ j)
  have hK_prod_nonneg (θ : Fin R → ℝ) : 0 ≤ K_prod θ :=
    Finset.prod_nonneg fun j _ ↦ poissonKernel_nonneg (hr_pos j).le (hr_lt1 j) (θ j)
  have hlhs_le : ∑ m ∈ M, ∑ n ∈ M,
        c m * c n * ((Nat.gcd m n : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ))) ≤
      ∫ θ, K_prod θ * ‖expTrigPoly M c v θ‖ ^ 2 ∂unitCubeMeasure R := by
    rw [← integral_prod_poissonKernel_mul_norm_expTrigPoly_sq M c v (fun j ↦ (hr_pos j).le) hr_lt1]
    exact Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦
      mul_le_mul_of_nonneg_left (hgcd_le m n hm hn) (mul_nonneg (hc m hm) (hc n hn))
  let p₀ : ℝ := (q : ℝ); let q₀ : ℝ := Real.conjExponent p₀
  have hK_memLp : MemLp K_prod (ENNReal.ofReal p₀) (unitCubeMeasure R) :=
    MemLp.of_bound (continuous_finsetProd _ fun j _ ↦
      (continuous_poissonKernel (hr_pos j).le (hr_lt1 j)).comp
        (continuous_apply j)).aestronglyMeasurable
      (∏ j : Fin R, (1 + r j) / (1 - r j)) (.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (hK_prod_nonneg θ)]
        exact Finset.prod_le_prod₀ (fun j _ ↦ poissonKernel_nonneg (hr_pos j).le (hr_lt1 j) (θ j))
          fun j _ ↦ poissonKernel_le (hr_pos j).le (hr_lt1 j) (θ j))
  have hF_memLp : MemLp (fun θ ↦ ‖expTrigPoly M c v θ‖ ^ 2) (ENNReal.ofReal q₀)
      (unitCubeMeasure R) :=
    MemLp.of_bound ((continuous_expTrigPoly M c v).norm.pow 2).aestronglyMeasurable ((K : ℝ) * E)
      (.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (norm_expTrigPoly_sq_le hc v θ).trans (mul_le_mul_of_nonneg_right hM_le_K hE_nonneg))
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.HolderConjugate.conjExponent hq_gt1) (.of_forall hK_prod_nonneg)
    (.of_forall fun θ ↦ sq_nonneg (‖expTrigPoly M c v θ‖)) hK_memLp hF_memLp
  have hfirst := first_factor_holder_bound hη hq3 hK1 hS_prime hS_le_K e
  have hsecond := second_factor_holder_bound hK1 hq_inv_lt.le hq_gt1 hM_le_K hc hv_inj
  calc _ ≤ ∫ θ, K_prod θ * ‖expTrigPoly M c v θ‖ ^ 2 ∂unitCubeMeasure R := hlhs_le
    _ ≤ (∫ θ, K_prod θ ^ p₀ ∂unitCubeMeasure R) ^ (1 / p₀) *
          (∫ θ, (‖expTrigPoly M c v θ‖ ^ 2) ^ q₀ ∂unitCubeMeasure R) ^ (1 / q₀) := hholder
    _ ≤ (C₁ * (K : ℝ) ^ (η / 2)) * ((K : ℝ) ^ (η / 2) * E) := mul_le_mul hfirst hsecond
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _) _)
        (by dsimp [C₁]; positivity)
    _ = C₁ * ((K : ℝ) ^ (η / 2) * (K : ℝ) ^ (η / 2)) * E := by ring
    _ = C₁ * (max (M.card : ℝ) 1) ^ η * ∑ m ∈ M, (c m) ^ 2 := by
        rw [← Real.rpow_add hK_pos, add_halves, hK_real]

/-- **General GCD-sum `K^η` bound**: for every `η > 0`, there exists `C > 0` such that for any
finite set `M` of positive natural numbers and nonnegative weights `c`,
`∑ m ∈ M, ∑ n ∈ M, c m * c n * (gcd m n / √(m n)) ≤ C * max(M.card, 1) ^ η * ∑ m ∈ M, (c m)^2`.
-/
theorem gcd_sum_bound_of_pos {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Finset ℕ), (∀ m ∈ M, 0 < m) →
      ∀ (c : ℕ → ℝ), (∀ m ∈ M, 0 ≤ c m) →
        ∑ m ∈ M, ∑ n ∈ M,
          c m * c n * ((Nat.gcd m n : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ))) ≤
          C * (max (M.card : ℝ) 1) ^ η * ∑ m ∈ M, (c m) ^ 2 := by
  let q : ℕ := Nat.ceil (2 / η) + 2; let C₀ : ℝ := |EulerProduct.meisselMertensConstant| + 16
  let A : ℝ := (51 : ℝ) ^ q / (q : ℝ); let ε : ℝ := η / (4 * A)
  let C₁ : ℝ := Real.exp (A * C₀) * (4 ^ ε / ε) ^ A
  have hq_pos : (0 : ℝ) < (q : ℝ) := by dsimp [q]; positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  exact ⟨C₁, by dsimp [C₁]; positivity, gcd_sum_bound_of_pos_core hη⟩

end GcdSumBound
end Papers.arxiv_2112_11813
