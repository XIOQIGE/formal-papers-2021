module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bai-Ni Guo, Dongkyu Lim, and Feng Qi, "Maclaurin's series expansions for positive integer powers
of inverse (hyperbolic) sine and related functions, specific values of partial Bell polynomials,
and two applications", arXiv:2101.10686 (v8), https://arxiv.org/abs/2101.10686v8,
DOI: 10.2298/AADM210401017G. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2101_10686.InverseSineSeries

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maclaurin Series of Inverse Hyperbolic Sine and Incomplete Gamma Composites

This module formalizes the inverse hyperbolic sine Maclaurin series, alternating series identities,
and upper incomplete gamma composite expansions from Bai-Ni Guo, Dongkyu Lim, and Feng Qi
(`arXiv:2101.10686v8`) together with their hyperbolic specializations and counterexamples. All
declarations reside in `namespace Papers.«arxiv-2101.10686»`:

1. **Powers of $\mathrm{arcsinh}$ and alternating series identities**
   (`hasSum_arsinh_div_pow`, `hasSum_arsinh_series_id_one`, `hasSum_arsinh_series_id_two`,
   `hasSum_arsinh_series_id_three`, `hasSum_exp_arsinh`): Maclaurin series of
   $(\mathrm{arcsinh}\, t / t)^m$, the three alternating $(\mathrm{arcsinh}\, t)^\ell$ series
   identities (with the factor $1 / 4$ in the $\ell + 3$ identity), and $e^{\mathrm{arcsinh}\, t}$
   on $|t| < 1$.
2. **Upper incomplete gamma composites** (`hasSum_upperIncompleteGamma_two_arsinh`,
   `hasSum_upperIncompleteGamma_three_arsinh`, `hasSum_upperIncompleteGamma_add_one_arsinh`):
   Maclaurin series of $\Gamma(m, \mathrm{arcsinh}\, t)$ on $0 \le t < 1$ via
   `Real.upperIncompleteGamma`.
3. **Hyperbolic specializations**: binomial specialization of $\mathrm{arcsinh}\, x / x$ on
   $|x| < 1$ (`hasSum_arsinh_div_self_binom`), substitution $t \mapsto \sinh t$ for $e^t$ and
   $\Gamma(m, t)$ (`hasSum_exp_sinh`, `hasSum_upperIncompleteGamma_two_sinh`,
   `hasSum_upperIncompleteGamma_three_sinh`, `hasSum_upperIncompleteGamma_add_one_sinh`), and the
   differentiated series $(\mathrm{arcsinh}\, t)^m / \sqrt{1 + t^2}$ on $|t| < 1$
   (`hasSum_arsinh_pow_div_sqrt`).
4. **Counterexamples for statement discrepancies**:
   - `not_summable_arsinh_div_pow_at_two`: the $(\mathrm{arcsinh}\, t / t)^m$ power series
     diverges at $t = 2$ (outside $|t| < 1$).
   - `arsinh_series_id_two_paper_coeff_false` and
     `upperIncompleteGamma_three_arsinh_paper_coeff_false`: the $\ell + 3$ alternating series
     identity and $\Gamma(3, \mathrm{arcsinh}\, t)$ expansion with prefactor $1 / 8$ (resp.
     $-1 / 8$) instead of $1 / 4$ (resp. $-1 / 4$) fail at $t = 1 / 2$.
   - `arsinh_div_self_remark_7_4_paper_false`: the $(2x)^{2k} / (2k + 1)!$ denominator in the
     $m = 1$ specialization of $\mathrm{arcsinh}\, x / x$ fails at $x = 1 / 2$.

## Source correspondence

All references are to `main.tex` (`arXiv:2101.10686v8`):
- `\label{arcsinh-identity-thm}`, `\label{arcsinh-series-expansion}`,
  `\label{arcsinh-series-id-1}`, `\label{arcsinh-series-id-2}`, `\label{arcsinh-series-id-3}`,
  `\label{exp-arcsinh-sereis-exapnsion}` (lines 471–497).
- `\label{arcsinh-idty-cor}`, `\label{arcsinh-series-incomp-1}`,
  `\label{arcsinh-series-incomp-2}`, `\label{arcsinh-series-incomp-3}` (lines 635–649).
- Section 7, fourth, seventh, and eighteenth remarks (Remarks 7.4, 7.7, 7.18; lines 810–811,
  896–908, 1181–1185).

## Formalization notes

1. `\label{arcsinh-series-expansion}` converges on $|t| < 1$ (branch points at $t = \pm \mathrm{i}$)
   rather than $|t| < \infty$.
2. `\label{arcsinh-series-id-2}` and `\label{arcsinh-series-incomp-2}` require prefactors $1 / 4$
   and $-1 / 4$ rather than $1 / 8$ and $-1 / 8$ (from $\binom{\ell + 2}{2} =
   (\ell + 1)(\ell + 2) / 2$).
3. The $m = 1$ specialization of $\mathrm{arcsinh}\, x / x$ on line 811 has denominator $2k + 1$
   rather than $(2k + 1)!$.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_10686

open Filter Finset MeasureTheory Polynomial Real Set
open scoped Nat Topology

/-! ### Powers of $\mathrm{arcsinh}$ and Alternating Series Identities -/

/-- Exact power series of $(2 \mathrm{arcsinh}\, t)^m / m!$ on $|t| < 1$, extracted from
`hasSum_exp_two_mul_arsinh`. -/
theorem hasSum_two_mul_arsinh_pow_div_factorial (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (arcsinhCoeffPoly n).coeff m * t ^ n / (n ! : ℝ))
      ((2 * arsinh t) ^ m / (m ! : ℝ)) := by
  have hsum_n := summable_coeff_poly_series (d := 0) abs_coeff_arcsinhCoeffPoly_le_majorant m ht
  suffices hval :
      (∑' n : ℕ, (arcsinhCoeffPoly n).coeff m * t ^ n / (n ! : ℝ)) =
        (2 * arsinh t) ^ m / (m ! : ℝ) by
    rw [← hval]
    simpa using hsum_n.hasSum
  have heq_m := powerSeries_coeff_eq
    (c := fun k ↦ ∑' n : ℕ, (arcsinhCoeffPoly n).coeff k * t ^ n / (n ! : ℝ))
    (d := fun k ↦ (2 * arsinh t) ^ k / (k ! : ℝ))
    (fun a _ ↦ by
      simpa using summable_tsum_coeff_poly_mul_pow (d := 0)
        abs_coeff_arcsinhCoeffPoly_le_majorant a ht)
    (fun a _ ↦ by
      have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * a * arsinh t)
      refine hexp.summable.congr fun k ↦ ?_
      rw [show 2 * a * arsinh t = (2 * arsinh t) * a by ring, mul_pow]
      ring)
    (fun a _ ↦ by
      have h1 := tsum_eval_poly_eq_tsum_coeff (d := 0)
        abs_coeff_arcsinhCoeffPoly_le_majorant a ht
      have h2 := (hasSum_exp_two_mul_arsinh a ht).tsum_eq
      have h3 : exp (2 * a * arsinh t) = ∑' k : ℕ, ((2 * arsinh t) ^ k / (k ! : ℝ)) * a ^ k := by
        have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * a * arsinh t)
        rw [Real.exp_eq_exp_ℝ, ← hexp.tsum_eq]
        congr 1; ext k
        rw [show 2 * a * arsinh t = (2 * arsinh t) * a by ring, mul_pow]
        ring
      simp only [Nat.add_zero] at h1 ⊢
      rw [← h1, h2, h3])
    m
  simpa using heq_m

/-- Expanded Maclaurin series of $(\mathrm{arcsinh}\, t)^m$ for $m \ge 1$ and $|t| < 1$. -/
theorem hasSum_arsinh_pow {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        t ^ m * ((stirlingQ m (2 * k) 2 / ((m + 2 * k).choose m : ℝ)) *
          (2 * t) ^ (2 * k) / ((2 * k)! : ℝ)))
      ((arsinh t) ^ m) := by
  have hraw := hasSum_two_mul_arsinh_pow_div_factorial m ht
  have hdeg : ∀ n < m, (arcsinhCoeffPoly n).coeff m = 0 := fun n hnm ↦ by
    have hle := abs_coeff_arcsinhCoeffPoly_le_majorant n m
    rw [coeff_majorantPoly_eq_zero_of_lt 0 n m hnm] at hle
    exact abs_nonpos_iff.mp hle
  have hshift :
      HasSum (fun n : ℕ ↦ (arcsinhCoeffPoly (n + m)).coeff m * t ^ (n + m) / ((n + m)! : ℝ))
        ((2 * arsinh t) ^ m / (m ! : ℝ)) := by
    have hinit : ∑ i ∈ Finset.range m,
        (arcsinhCoeffPoly i).coeff m * t ^ i / (i ! : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hdeg i (Finset.mem_range.mp hi), zero_mul, zero_div]
    have h1 := (hasSum_nat_add_iff' m).mpr hraw
    rwa [hinit, sub_zero] at h1
  let f_shift : ℕ → ℝ := fun n ↦
    (arcsinhCoeffPoly (n + m)).coeff m * t ^ (n + m) / ((n + m)! : ℝ)
  have hodd_zero : ∀ k : ℕ, f_shift (2 * k + 1) = 0 := fun k ↦ by
    dsimp only [f_shift]
    rw [add_comm (2 * k + 1) m, coeff_arcsinhCoeffPoly hm (2 * k + 1),
      stirlingQ_odd_eq_zero hm ⟨k, rfl⟩, mul_zero, zero_mul, zero_div]
  have heven :
      HasSum (fun k : ℕ ↦ f_shift (2 * k)) ((2 * arsinh t) ^ m / (m ! : ℝ)) := by
    have hev_summable : Summable fun k : ℕ ↦ f_shift (2 * k) :=
      hshift.summable.comp_injective (mul_right_injective₀ (by norm_num : 2 ≠ 0))
    have hodd_hasSum : HasSum (fun k : ℕ ↦ f_shift (2 * k + 1)) 0 := by
      simp_rw [hodd_zero]; exact hasSum_zero
    have hcomb := hev_summable.hasSum.even_add_odd hodd_hasSum
    rw [add_zero] at hcomb
    have heq_sum := hcomb.unique hshift
    rw [← heq_sum]
    exact hev_summable.hasSum
  have hscale := heven.mul_left ((m ! : ℝ) / (2 : ℝ) ^ m)
  have hrhs : ((m ! : ℝ) / (2 : ℝ) ^ m) * ((2 * arsinh t) ^ m / (m ! : ℝ)) = (arsinh t) ^ m := by
    have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [mul_pow]
    field_simp [hmfac, h2m]
  rw [hrhs] at hscale
  refine hscale.congr_fun fun k ↦ ?_
  dsimp only [f_shift]
  rw [add_comm (2 * k) m, coeff_arcsinhCoeffPoly hm (2 * k)]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m (2 * k))
  rw [Nat.add_sub_cancel_left] at hchoose
  have hchooseR : (((m + 2 * k).choose m : ℕ) : ℝ) * (m ! : ℝ) * ((2 * k)! : ℝ) =
      ((m + 2 * k)! : ℝ) := by exact_mod_cast hchoose
  have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2kfac : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_ne : (((m + 2 * k).choose m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m (2 * k))).ne'
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [← hchooseR, pow_add (2 : ℝ) m (2 * k), pow_add t m (2 * k), mul_pow 2 t (2 * k)]
  field_simp [hmfac, h2kfac, hch_ne, h2m]

/-- Maclaurin series expansion of $(\mathrm{arcsinh}\, t / t)^m$ (valued at $1$ when $t = 0$) on
its convergence domain $|t| < 1$: for every $m \ge 1$ and $|t| < 1$,
$$\left(\frac{\mathrm{arcsinh}\, t}{t}\right)^m
  = 1 + \sum_{k=1}^{\infty} \frac{Q(m, 2k; 2)}{\binom{m + 2k}{m}} \frac{(2t)^{2k}}{(2k)!}.$$ -/
theorem hasSum_arsinh_div_pow {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        if k = 0 then (1 : ℝ)
        else (stirlingQ m (2 * k) 2 / ((m + 2 * k).choose m : ℝ)) *
          (2 * t) ^ (2 * k) / ((2 * k)! : ℝ))
      (if t = 0 then 1 else (arsinh t / t) ^ m) := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [ite_eq_left rfl]
    refine hasSum_single 0 fun k hk ↦ ?_
    rw [ite_eq_right hk, mul_zero, zero_pow (by omega), mul_zero, zero_div]
  · rw [ite_eq_right ht0]
    have hpow := (hasSum_arsinh_pow hm ht).mul_left ((t ^ m)⁻¹)
    have hrhs : (t ^ m)⁻¹ * (arsinh t) ^ m = (arsinh t / t) ^ m := by
      rw [div_pow, inv_mul_eq_div]
    rw [hrhs] at hpow
    refine hpow.congr_fun fun k ↦ ?_
    have htm : t ^ m ≠ 0 := pow_ne_zero m ht0
    rw [← mul_assoc, inv_mul_cancel₀ htm, one_mul]
    by_cases hk : k = 0
    · subst hk
      simp [stirlingQ_zero_right]
    · rw [ite_eq_right hk]

/-- General alternating $(\mathrm{arcsinh}\, t)^{\ell + m + 1}$ series identity:
for every $m \in \mathbb{N}$ and $|t| < 1$, both sides converge absolutely and satisfy
$$\sum_{\ell = 0}^{\infty} (-1)^\ell \binom{\ell + m}{m}
    \frac{(\mathrm{arcsinh}\, t)^{\ell + m + 1}}{(\ell + m + 1)!}
  = \frac{1}{2^{m+1}} \sum_{k = m}^{\infty} Q(m + 1, k - m; 3) \frac{(2 t)^{k + 1}}{(k + 1)!}.$$ -/
theorem hasSum_arsinh_series_id_general (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    ∃ S : ℝ,
      HasSum (fun l : ℕ ↦
        (-1 : ℝ) ^ l * (((l + m).choose m : ℕ) : ℝ) *
          (arsinh t) ^ (l + m + 1) / ((l + m + 1)! : ℝ)) S ∧
      HasSum (fun j : ℕ ↦
        (1 / (2 : ℝ) ^ (m + 1)) *
          (stirlingQ (m + 1) j 3 * (2 * t) ^ (j + m + 1) / ((j + m + 1)! : ℝ))) S := by
  let y : ℝ := arsinh t
  have hlhs_prod : ∀ a : ℝ, Summable (Function.uncurry fun l q : ℕ ↦
      ((-1 : ℝ) ^ (l - q) * ((l.choose q : ℕ) : ℝ) * y ^ (l + 1) / ((l + 1)! : ℝ)) *
        (2 * a) ^ q) := fun a ↦ by
    refine Summable.of_norm ?_
    have hnonneg : ∀ p : ℕ × ℕ,
        0 ≤ (((p.1.choose p.2 : ℕ) : ℝ) * |2 * a| ^ p.2) * (|y| ^ (p.1 + 1) / ((p.1 + 1)! : ℝ)) :=
      fun p ↦ by positivity
    have hmaj : Summable (fun p : ℕ × ℕ ↦
        (((p.1.choose p.2 : ℕ) : ℝ) * |2 * a| ^ p.2) *
          (|y| ^ (p.1 + 1) / ((p.1 + 1)! : ℝ))) := by
      refine (summable_prod_of_nonneg hnonneg).mpr ⟨fun l ↦ ?_, ?_⟩
      · refine (summable_of_ne_finset_zero (s := Finset.range (l + 1)) fun q hq ↦ ?_).mul_right
          (|y| ^ (l + 1) / ((l + 1)! : ℝ))
        rw [Finset.mem_range, not_lt] at hq
        rw [Nat.choose_eq_zero_of_lt hq, Nat.cast_zero, zero_mul]
      · have hrow : ∀ l : ℕ,
            (∑' q : ℕ, (((l.choose q : ℕ) : ℝ) * |2 * a| ^ q) *
              (|y| ^ (l + 1) / ((l + 1)! : ℝ))) =
              (|2 * a| + 1) ^ l * |y| ^ (l + 1) / ((l + 1)! : ℝ) := fun l ↦ by
          rw [tsum_mul_right, tsum_eq_sum (s := Finset.range (l + 1)) (fun q hq ↦ by
            rw [Finset.mem_range, not_lt] at hq
            rw [Nat.choose_eq_zero_of_lt hq, Nat.cast_zero, zero_mul])]
          have hbin := add_pow |2 * a| 1 l
          have hbin' : (|2 * a| + 1) ^ l =
              ∑ q ∈ Finset.range (l + 1), ((l.choose q : ℕ) : ℝ) * |2 * a| ^ q := by
            rw [hbin]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            ring
          rw [← hbin', mul_div_assoc]
        simp_rw [hrow]
        have hexp := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ)
          ((|2 * a| + 1) * |y|)).summable
        have hshift := (summable_nat_add_iff 1).mpr hexp
        refine (hshift.mul_left ((|2 * a| + 1)⁻¹)).of_nonneg_of_le
          (fun _ ↦ by positivity) fun l ↦ ?_
        have hpos : 0 < |2 * a| + 1 := by positivity
        rw [mul_pow, pow_succ (|2 * a| + 1) l]
        have heq : (|2 * a| + 1) ^ l * |y| ^ (l + 1) / ((l + 1)! : ℝ) =
            (|2 * a| + 1)⁻¹ * (((|2 * a| + 1) ^ l * (|2 * a| + 1)) * |y| ^ (l + 1) /
              ((l + 1)! : ℝ)) := by field_simp [hpos.ne']
        exact heq.le
    refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_pow, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (show (0 : ℝ) ≤ ((p.1 + 1)! : ℝ) from Nat.cast_nonneg _)]
    exact le_of_eq (by ring)
  have hlhs_fubini : ∀ a : ℝ,
      (∑' l : ℕ, (2 * a - 1) ^ l * y ^ (l + 1) / ((l + 1)! : ℝ)) =
        ∑' q : ℕ, ((2 : ℝ) ^ q * ∑' l : ℕ,
          (-1 : ℝ) ^ (l - q) * ((l.choose q : ℕ) : ℝ) * y ^ (l + 1) / ((l + 1)! : ℝ)) *
          a ^ q := fun a ↦ by
    have hcomm := (hlhs_prod a).tsum_comm
    have h1 : (∑' l : ℕ, (2 * a - 1) ^ l * y ^ (l + 1) / ((l + 1)! : ℝ)) =
        ∑' (l : ℕ) (q : ℕ),
          ((-1 : ℝ) ^ (l - q) * ((l.choose q : ℕ) : ℝ) * y ^ (l + 1) / ((l + 1)! : ℝ)) *
            (2 * a) ^ q := by
      congr 1; ext l
      rw [tsum_eq_sum (s := Finset.range (l + 1)) (fun q hq ↦ by
        rw [Finset.mem_range, not_lt] at hq
        rw [Nat.choose_eq_zero_of_lt hq, Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_mul])]
      have hbin := add_pow (2 * a) (-1 : ℝ) l
      rw [show 2 * a - 1 = 2 * a + (-1 : ℝ) by ring, hbin, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [h1, ← hcomm]
    congr 1; ext q
    rw [mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
    congr 1; ext l
    rw [mul_pow 2 a q]
    ring
  have hcoeff := powerSeries_coeff_eq
    (c := fun q ↦ (2 : ℝ) ^ q * ∑' l : ℕ,
      (-1 : ℝ) ^ (l - q) * ((l.choose q : ℕ) : ℝ) * y ^ (l + 1) / ((l + 1)! : ℝ))
    (d := fun q ↦ ∑' n : ℕ, (arcsinhShiftPoly n).coeff q * t ^ (n + 1) / ((n + 1)! : ℝ))
    (fun a _ ↦ by
      have houter := (hlhs_prod a).prod_symm.prod
      refine houter.congr fun q ↦ ?_
      rw [mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
      congr 1; ext l
      dsimp only [Function.uncurry, Prod.swap]
      rw [mul_pow 2 a q]; ring)
    (fun a _ ↦ summable_tsum_coeff_poly_mul_pow (d := 1)
      abs_coeff_arcsinhShiftPoly_le_majorant a ht)
    (fun a _ ↦ by
      rw [← hlhs_fubini a, ← tsum_eval_poly_eq_tsum_coeff (d := 1)
        abs_coeff_arcsinhShiftPoly_le_majorant a ht]
      exact (hasSum_exp_mul_arsinh_sub_one_div_series a ht).tsum_eq.symm)
    m
  have hlhs_col_sum : Summable fun l : ℕ ↦
      (-1 : ℝ) ^ (l - m) * ((l.choose m : ℕ) : ℝ) * y ^ (l + 1) / ((l + 1)! : ℝ) := by
    have hcol := (hlhs_prod 1).prod_symm.prod_factor m
    refine (hcol.mul_right (((2 : ℝ) ^ m)⁻¹)).congr fun l ↦ ?_
    dsimp only [Function.uncurry, Prod.swap]
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [mul_one]
    field_simp [h2m]
  have hlhs_shift : HasSum (fun l : ℕ ↦
      (-1 : ℝ) ^ l * (((l + m).choose m : ℕ) : ℝ) * y ^ (l + m + 1) / ((l + m + 1)! : ℝ))
      (∑' l : ℕ, (-1 : ℝ) ^ (l - m) * ((l.choose m : ℕ) : ℝ) * y ^ (l + 1) / ((l + 1)! : ℝ)) := by
    have hinit : ∑ i ∈ Finset.range m,
        (-1 : ℝ) ^ (i - m) * ((i.choose m : ℕ) : ℝ) * y ^ (i + 1) / ((i + 1)! : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero,
          zero_mul, zero_div]
    have h1 := (hasSum_nat_add_iff' m).mpr hlhs_col_sum.hasSum
    rw [hinit, sub_zero] at h1
    refine h1.congr_fun fun l ↦ ?_
    rw [Nat.add_sub_cancel]
  have hrhs_col_sum := summable_coeff_poly_series (d := 1)
    abs_coeff_arcsinhShiftPoly_le_majorant m ht
  have hrhs_shift : HasSum (fun j : ℕ ↦
      (1 / (2 : ℝ) ^ (m + 1)) *
        (stirlingQ (m + 1) j 3 * (2 * t) ^ (j + m + 1) / ((j + m + 1)! : ℝ)))
      (((2 : ℝ) ^ m)⁻¹ * ∑' n : ℕ,
        (arcsinhShiftPoly n).coeff m * t ^ (n + 1) / ((n + 1)! : ℝ)) := by
    have hinit : ∑ i ∈ Finset.range m,
        (arcsinhShiftPoly i).coeff m * t ^ (i + 1) / ((i + 1)! : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hle := abs_coeff_arcsinhShiftPoly_le_majorant i m
        rw [coeff_majorantPoly_eq_zero_of_lt 1 i m (Finset.mem_range.mp hi)] at hle
        rw [abs_nonpos_iff.mp hle, zero_mul, zero_div]
    have h1 := ((hasSum_nat_add_iff' m).mpr hrhs_col_sum.hasSum).mul_left (((2 : ℝ) ^ m)⁻¹)
    rw [hinit, sub_zero] at h1
    refine h1.congr_fun fun j ↦ ?_
    rw [add_comm j m, coeff_arcsinhShiftPoly m j, mul_pow 2 t (m + j + 1),
      show m + j + 1 = (m + j) + 1 by omega, pow_succ (2 : ℝ) (m + j),
      pow_succ (2 : ℝ) m]
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2m]
  refine ⟨∑' l : ℕ, (-1 : ℝ) ^ (l - m) * ((l.choose m : ℕ) : ℝ) * y ^ (l + 1) / ((l + 1)! : ℝ),
    hlhs_shift, ?_⟩
  have hval_eq : (((2 : ℝ) ^ m)⁻¹ * ∑' n : ℕ,
      (arcsinhShiftPoly n).coeff m * t ^ (n + 1) / ((n + 1)! : ℝ)) =
      ∑' l : ℕ, (-1 : ℝ) ^ (l - m) * ((l.choose m : ℕ) : ℝ) * y ^ (l + 1) / ((l + 1)! : ℝ) := by
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [← hcoeff, ← mul_assoc, inv_mul_cancel₀ h2m, one_mul]
  rwa [hval_eq] at hrhs_shift

/-- Helper identity $2 \binom{\ell + 2}{2} = (\ell + 1)(\ell + 2)$ over $\mathbb{R}$. -/
private lemma two_mul_choose_two_add_two (l : ℕ) :
    (((l + 2).choose 2 : ℕ) : ℝ) * 2 = ((l : ℝ) + 1) * ((l : ℝ) + 2) := by
  have hn := Nat.choose_two_right (l + 2)
  have heven : 2 ∣ (l + 2) * (l + 1) := by
    rcases Nat.even_or_odd l with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
    · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
  have hmul : (l + 2).choose 2 * 2 = (l + 2) * (l + 1) := by
    rw [hn, show l + 2 - 1 = l + 1 by omega]
    exact Nat.div_mul_cancel heven
  have hcast : (((l + 2).choose 2 : ℕ) : ℝ) * 2 = ((l + 2 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ) := by
    exact_mod_cast hmul
  push_cast at hcast
  linarith

/-- First alternating $(\mathrm{arcsinh}\, t)^{\ell + 2}$ series identity for $|t| < 1$:
$$\sum_{\ell = 0}^{\infty} (-1)^\ell (\ell + 1)
    \frac{(\mathrm{arcsinh}\, t)^{\ell + 2}}{(\ell + 2)!}
  = \frac{1}{2} t^2 - \frac{1}{3} t^3
    + \frac{1}{4} \sum_{k = 3}^{\infty} Q(2, k - 1; 3) \frac{(2 t)^{k + 1}}{(k + 1)!}.$$ -/
theorem hasSum_arsinh_series_id_one {t : ℝ} (ht : |t| < 1) :
    ∃ S : ℝ,
      HasSum (fun l : ℕ ↦
        (-1 : ℝ) ^ l * ((l : ℝ) + 1) * (arsinh t) ^ (l + 2) / ((l + 2)! : ℝ)) S ∧
      HasSum (fun j : ℕ ↦
        (1 / 4 : ℝ) * (stirlingQ 2 (j + 2) 3 * (2 * t) ^ (j + 4) / ((j + 4)! : ℝ)))
        (S - (t ^ 2 / 2 - t ^ 3 / 3)) := by
  obtain ⟨S, hlhs, hrhs⟩ := hasSum_arsinh_series_id_general 1 ht
  refine ⟨S, ?_, ?_⟩
  · refine hlhs.congr_fun fun l ↦ ?_
    rw [Nat.choose_one_right]; push_cast; rfl
  · have hshift := (hasSum_nat_add_iff' 2).mpr hrhs
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hshift
    have hinit :
        (1 / (2 : ℝ) ^ (1 + 1) * (stirlingQ (1 + 1) 0 3 * (2 * t) ^ (0 + 1 + 1) /
            ((0 + 1 + 1)! : ℝ)) +
          1 / (2 : ℝ) ^ (1 + 1) * (stirlingQ (1 + 1) 1 3 * (2 * t) ^ (1 + 1 + 1) /
            ((1 + 1 + 1)! : ℝ))) = t ^ 2 / 2 - t ^ 3 / 3 := by
      rw [show 1 + 1 = 2 by rfl, stirlingQ_two_zero_three, stirlingQ_two_one_three]
      norm_num [Nat.factorial]
      ring
    rw [hinit] at hshift
    refine hshift.congr_fun fun j ↦ ?_
    rw [show j + 2 + 1 + 1 = j + 4 by omega]
    norm_num

/-- Second alternating $(\mathrm{arcsinh}\, t)^{\ell + 3}$ series identity for $|t| < 1$
(with prefactor $1 / 4$):
$$\sum_{\ell = 0}^{\infty} (-1)^\ell (\ell + 1)(\ell + 2)
    \frac{(\mathrm{arcsinh}\, t)^{\ell + 3}}{(\ell + 3)!}
  = \frac{1}{3} t^3 + \frac{1}{4} \sum_{k = 3}^{\infty} Q(3, k - 2; 3)
      \frac{(2 t)^{k + 1}}{(k + 1)!}.$$ -/
theorem hasSum_arsinh_series_id_two {t : ℝ} (ht : |t| < 1) :
    ∃ S : ℝ,
      HasSum (fun l : ℕ ↦
        (-1 : ℝ) ^ l * (((l : ℝ) + 1) * ((l : ℝ) + 2)) *
          (arsinh t) ^ (l + 3) / ((l + 3)! : ℝ)) S ∧
      HasSum (fun j : ℕ ↦
        (1 / 4 : ℝ) * (stirlingQ 3 (j + 1) 3 * (2 * t) ^ (j + 4) / ((j + 4)! : ℝ)))
        (S - t ^ 3 / 3) := by
  obtain ⟨S₀, hlhs, hrhs⟩ := hasSum_arsinh_series_id_general 2 ht
  refine ⟨2 * S₀, ?_, ?_⟩
  · refine (hlhs.mul_left 2).congr_fun fun l ↦ ?_
    rw [show l + 2 + 1 = l + 3 by omega, ← two_mul_choose_two_add_two l]
    ring
  · have hshift := ((hasSum_nat_add_iff' 1).mpr hrhs).mul_left 2
    rw [Finset.sum_range_one] at hshift
    have hinit :
        2 * (S₀ - 1 / (2 : ℝ) ^ (2 + 1) * (stirlingQ (2 + 1) 0 3 * (2 * t) ^ (0 + 2 + 1) /
          ((0 + 2 + 1)! : ℝ))) = 2 * S₀ - t ^ 3 / 3 := by
      rw [show 2 + 1 = 3 by rfl, stirlingQ_three_zero_three]
      norm_num [Nat.factorial]
      ring
    rw [hinit] at hshift
    refine hshift.congr_fun fun j ↦ ?_
    rw [show j + 1 + 2 + 1 = j + 4 by omega]
    norm_num
    ring

/-- Higher-order alternating $(\mathrm{arcsinh}\, t)^{\ell + m + 1}$ series identity (in particular
for $m \ge 3$) on $|t| < 1$:
$$\sum_{\ell = 0}^{\infty} (-1)^\ell \binom{\ell + m}{m}
    \frac{(\mathrm{arcsinh}\, t)^{\ell + m + 1}}{(\ell + m + 1)!}
  = \frac{1}{2^{m+1}} \sum_{k = m}^{\infty} Q(m + 1, k - m; 3) \frac{(2 t)^{k + 1}}{(k + 1)!}.$$ -/
theorem hasSum_arsinh_series_id_three (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    ∃ S : ℝ,
      HasSum (fun l : ℕ ↦
        (-1 : ℝ) ^ l * (((l + m).choose m : ℕ) : ℝ) *
          (arsinh t) ^ (l + m + 1) / ((l + m + 1)! : ℝ)) S ∧
      HasSum (fun j : ℕ ↦
        (1 / (2 : ℝ) ^ (m + 1)) *
          (stirlingQ (m + 1) j 3 * (2 * t) ^ (j + m + 1) / ((j + m + 1)! : ℝ))) S :=
  hasSum_arsinh_series_id_general m ht

/-- Maclaurin series expansion of $e^{\mathrm{arcsinh}\, t}$ for $|t| < 1$:
$$e^{\mathrm{arcsinh}\, t}
  = 1 + t - t^2 \sum_{k = 0}^{\infty} \binom{(2k - 1) / 2}{2k + 1} \frac{(2 t)^{2k}}{k + 1}.$$ -/
theorem hasSum_exp_arsinh {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        Ring.choose (((2 * (k : ℝ) - 1) / 2)) (2 * k + 1) * (2 * t) ^ (2 * k) / ((k : ℝ) + 1))
      (if t = 0 then -(1 / 2 : ℝ) else (1 + t - exp (arsinh t)) / t ^ 2) ∧
    exp (arsinh t) =
      1 + t - t ^ 2 * ∑' k : ℕ,
        Ring.choose (((2 * (k : ℝ) - 1) / 2)) (2 * k + 1) * (2 * t) ^ (2 * k) / ((k : ℝ) + 1) := by
  have hneg : |-t| < 1 := by rwa [abs_neg]
  obtain ⟨S, hlhs, hrhs⟩ := hasSum_arsinh_series_id_general 0 hneg
  have hS_val : S = 1 - exp (arsinh t) := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (arsinh t)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have h1 := ((hasSum_nat_add_iff' 1).mpr hexp).neg
    rw [Finset.sum_range_one] at h1
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, neg_sub] at h1
    have hcongr : HasSum (fun l : ℕ ↦
        (-1 : ℝ) ^ l * (((l + 0).choose 0 : ℕ) : ℝ) * (arsinh (-t)) ^ (l + 0 + 1) /
          ((l + 0 + 1)! : ℝ)) (1 - exp (arsinh t)) := by
      refine h1.congr_fun fun l ↦ ?_
      have hneg_sq : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by
        rw [← mul_pow]; norm_num
      rw [arsinh_neg, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        neg_eq_neg_one_mul (arsinh t), mul_pow, pow_succ (-1 : ℝ) l]
      calc
        (-1 : ℝ) ^ l * ((-1 : ℝ) ^ l * -1 * arsinh t ^ (l + 1)) / ((l + 1)! : ℝ)
            = -(((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) * arsinh t ^ (l + 1) / ((l + 1)! : ℝ)) := by ring
        _ = -(arsinh t ^ (l + 1) / ((l + 1)! : ℝ)) := by rw [hneg_sq, one_mul]
    exact hlhs.unique hcongr
  rw [hS_val] at hrhs
  have hshift3 := (hasSum_nat_add_iff' 3).mpr hrhs
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hshift3
  have hq0 : stirlingQ 1 0 3 = 1 := stirlingQ_zero_right 1 3
  have hq1 : stirlingQ 1 1 3 = -1 / 2 := by
    rw [stirlingQ_one_left, Nat.factorial_one, Nat.cast_one, one_mul, Ring.choose_one_right]
    norm_num
  have hq2 : stirlingQ 1 2 3 = 0 := stirlingQ_one_three_even 0
  have hinit3 :
      1 / (2 : ℝ) ^ (0 + 1) *
          (stirlingQ (0 + 1) 0 3 * (2 * -t) ^ (0 + 0 + 1) / ((0 + 0 + 1)! : ℝ)) +
        1 / (2 : ℝ) ^ (0 + 1) * (stirlingQ (0 + 1) 1 3 * (2 * -t) ^ (1 + 0 + 1) /
          ((1 + 0 + 1)! : ℝ)) +
        1 / (2 : ℝ) ^ (0 + 1) * (stirlingQ (0 + 1) 2 3 * (2 * -t) ^ (2 + 0 + 1) /
          ((2 + 0 + 1)! : ℝ)) = -t - t ^ 2 / 2 := by
    simp only [Nat.zero_add, hq0, hq1, hq2, zero_mul, zero_div, mul_zero, add_zero]
    norm_num [Nat.factorial]
    ring
  rw [hinit3] at hshift3
  let g : ℕ → ℝ := fun j ↦
    (1 / (2 : ℝ) ^ (0 + 1)) *
      (stirlingQ (0 + 1) (j + 3) 3 * (2 * -t) ^ (j + 3 + 0 + 1) / ((j + 3 + 0 + 1)! : ℝ))
  have hg_odd : ∀ r : ℕ, g (2 * r + 1) = 0 := fun r ↦ by
    dsimp only [g]
    rw [Nat.zero_add, show 2 * r + 1 + 3 = 2 * (r + 1) + 2 by omega,
      stirlingQ_one_three_even (r + 1), zero_mul, zero_div, mul_zero]
  have hg_even : HasSum (fun r : ℕ ↦ g (2 * r)) (1 - exp (arsinh t) - (-t - t ^ 2 / 2)) := by
    have hshift3' : HasSum g (1 - exp (arsinh t) - (-t - t ^ 2 / 2)) := hshift3
    have hev_sum : Summable fun r : ℕ ↦ g (2 * r) :=
      hshift3'.summable.comp_injective (mul_right_injective₀ (by norm_num : 2 ≠ 0))
    have hodd_sum : HasSum (fun r : ℕ ↦ g (2 * r + 1)) 0 := by
      simp_rw [hg_odd]; exact hasSum_zero
    have hcomb := hev_sum.hasSum.even_add_odd hodd_sum
    rw [add_zero] at hcomb
    rw [← hcomb.unique hshift3']
    exact hev_sum.hasSum
  have hk0_term :
      Ring.choose (((2 * ((0 : ℕ) : ℝ) - 1) / 2)) (2 * 0 + 1) * (2 * t) ^ (2 * 0) /
        (((0 : ℕ) : ℝ) + 1) = -(1 / 2 : ℝ) := by
    simp
    norm_num
  have hg_even_simp : ∀ r : ℕ,
      g (2 * r) =
        t ^ 2 * (Ring.choose (((2 * ((r + 1 : ℕ) : ℝ) - 1) / 2)) (2 * (r + 1) + 1) *
          (2 * t) ^ (2 * (r + 1)) / (((r + 1 : ℕ) : ℝ) + 1)) := fun r ↦ by
    dsimp only [g]
    rw [Nat.zero_add, show 2 * r + 3 = 2 * (r + 1) + 1 by omega,
      stirlingQ_one_three_odd (r + 1)]
    have hpow_neg : (2 * -t) ^ (2 * (r + 1) + 1 + 0 + 1) =
        4 * t ^ 2 * (2 * t) ^ (2 * (r + 1)) := by
      rw [Nat.add_zero, show 2 * (r + 1) + 1 + 1 = 2 * (r + 1) + 2 by omega,
        show 2 * -t = -(2 * t) by ring, Even.neg_pow ⟨r + 2, by omega⟩,
        pow_add (2 * t) (2 * (r + 1)) 2, mul_pow 2 t 2]
      ring
    rw [hpow_neg, Nat.add_zero, Nat.factorial_succ (2 * (r + 1) + 1), Nat.cast_mul]
    have hfac_ne : (((2 * (r + 1) + 1)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hr2_ne : (((r + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have h2r_eq : (((2 * (r + 1) + 1 + 1 : ℕ) : ℝ)) = 2 * (((r + 1 : ℕ) : ℝ) + 1) := by
      push_cast; ring
    rw [h2r_eq]
    field_simp [hfac_ne, hr2_ne]
    ring
  let F : ℕ → ℝ := fun k ↦
    Ring.choose (((2 * (k : ℝ) - 1) / 2)) (2 * k + 1) * (2 * t) ^ (2 * k) / ((k : ℝ) + 1)
  have hF0 : F 0 = -(1 / 2 : ℝ) := hk0_term
  have hF_t2 : HasSum (fun k : ℕ ↦ t ^ 2 * F k) (1 + t - exp (arsinh t)) := by
    have hshift_F : HasSum (fun r : ℕ ↦ t ^ 2 * F (r + 1))
        ((1 + t - exp (arsinh t)) - t ^ 2 * F 0) := by
      have hrhs_eq : 1 - exp (arsinh t) - (-t - t ^ 2 / 2) =
          (1 + t - exp (arsinh t)) - t ^ 2 * F 0 := by
        rw [hF0]; ring
      rw [← hrhs_eq]
      exact hg_even.congr_fun fun r ↦ (hg_even_simp r).symm
    exact (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using hshift_F)
  have hF_hasSum : HasSum F (if t = 0 then -(1 / 2 : ℝ) else (1 + t - exp (arsinh t)) / t ^ 2) := by
    by_cases ht0 : t = 0
    · subst ht0
      rw [ite_eq_left rfl, ← hF0]
      refine hasSum_single 0 fun k hk ↦ ?_
      dsimp only [F]
      rw [mul_zero, zero_pow (by omega), mul_zero, zero_div]
    · rw [ite_eq_right ht0]
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      have hdiv := hF_t2.mul_left ((t ^ 2)⁻¹)
      rw [inv_mul_eq_div] at hdiv
      refine hdiv.congr_fun fun k ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ ht2, one_mul]
  refine ⟨hF_hasSum, ?_⟩
  have htsum := hF_t2.tsum_eq
  rw [tsum_mul_left] at htsum
  linarith

/-! ### Upper Incomplete Gamma Composites $\Gamma(m, \mathrm{arcsinh}\, t)$ -/

/-- Power series expansion of $1 - \Gamma(m + 1, x) / m!$ for all $m \in \mathbb{N}$ and $x \ge 0$:
$$\sum_{\ell = 0}^{\infty} (-1)^\ell \binom{\ell + m}{m} \frac{x^{\ell + m + 1}}{(\ell + m + 1)!}
  = 1 - \frac{\Gamma(m + 1, x)}{m!}.$$ -/
theorem hasSum_one_sub_upperIncompleteGamma_div_factorial (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum
      (fun l : ℕ ↦ (-1 : ℝ) ^ l * (((l + m).choose m : ℕ) : ℝ) * x ^ (l + m + 1) /
        ((l + m + 1)! : ℝ))
      (1 - upperIncompleteGamma (m + 1 : ℕ) x / (m ! : ℝ)) := by
  have hgamma : 1 - upperIncompleteGamma (m + 1 : ℕ) x / (m ! : ℝ) =
      1 - exp (-x) * ∑ k ∈ Finset.range (m + 1), x ^ k / (k ! : ℝ) := by
    rw [upperIncompleteGamma_nat_add_one m hx]
    have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hmfac]
  rw [hgamma]
  have hint_eq :
      ∫ y in (0 : ℝ)..x, exp (-y) * y ^ m / (m ! : ℝ) =
        1 - exp (-x) * ∑ k ∈ Finset.range (m + 1), x ^ k / (k ! : ℝ) := by
    let G : ℝ → ℝ := fun y ↦ 1 - exp (-y) * ∑ k ∈ Finset.range (m + 1), y ^ k / (k ! : ℝ)
    have hG_deriv : ∀ y : ℝ, HasDerivAt G (exp (-y) * y ^ m / (m ! : ℝ)) y := fun y ↦ by
      have hexp_d : HasDerivAt (fun z : ℝ ↦ exp (-z)) (-exp (-y)) y := by
        simpa using (hasDerivAt_neg y).exp
      have hsum_d : HasDerivAt (fun z : ℝ ↦ ∑ k ∈ Finset.range (m + 1), z ^ k / (k ! : ℝ))
          (∑ k ∈ Finset.range (m + 1),
            if k = 0 then 0 else (k : ℝ) * y ^ (k - 1) / (k ! : ℝ)) y := by
        have hd : ∀ k ∈ Finset.range (m + 1),
            HasDerivAt (fun z : ℝ ↦ z ^ k / (k ! : ℝ))
              (if k = 0 then 0 else (k : ℝ) * y ^ (k - 1) / (k ! : ℝ)) y := fun k _ ↦ by
          cases k with
          | zero => simpa using hasDerivAt_const y (1 : ℝ)
          | succ k =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            exact (hasDerivAt_pow (k + 1) y).div_const (((k + 1)! : ℕ) : ℝ)
        exact HasDerivAt.fun_sum hd
      have hsum_simp :
          (∑ k ∈ Finset.range (m + 1),
            if k = 0 then (0 : ℝ) else (k : ℝ) * y ^ (k - 1) / (k ! : ℝ)) =
            ∑ k ∈ Finset.range m, y ^ k / (k ! : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hk1]
      rw [hsum_simp] at hsum_d
      have hprod := (hexp_d.mul hsum_d).const_sub 1
      refine hprod.congr_deriv ?_
      rw [Finset.sum_range_succ]
      ring
    have hcont : Continuous fun y : ℝ ↦ exp (-y) * y ^ m / (m ! : ℝ) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hG_deriv y)
      (hcont.intervalIntegrable 0 x)]
    have hG0 : G 0 = 0 := by
      dsimp only [G]
      rw [Finset.sum_range_succ']
      simp
    rw [hG0, sub_zero]
  rw [← hint_eq]
  have hdom : Summable fun l : ℕ ↦ x ^ (l + m) / ((l ! : ℝ) * (m ! : ℝ)) := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x).summable
    refine (hexp.mul_left (x ^ m / (m ! : ℝ))).congr fun l ↦ ?_
    rw [pow_add x l m]
    ring
  have hyle : ∀ y ∈ Set.uIoc (0 : ℝ) x, |y| ≤ x := fun y hy ↦ by
    rw [Set.uIoc_of_le hx] at hy
    rw [abs_of_pos hy.1]; exact hy.2
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun l y ↦ (-1 : ℝ) ^ l * y ^ (l + m) / ((l ! : ℝ) * (m ! : ℝ)))
    (fun l _ ↦ x ^ (l + m) / ((l ! : ℝ) * (m ! : ℝ)))
    (fun l ↦ (by fun_prop : Continuous fun y : ℝ ↦
      (-1 : ℝ) ^ l * y ^ (l + m) / ((l ! : ℝ) * (m ! : ℝ))).aestronglyMeasurable)
    (fun l ↦ ae_of_all _ fun y hy ↦ by
      have h1 := hyle y hy
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l ! : ℝ) * (m ! : ℝ))]
      gcongr)
    (ae_of_all _ fun _ _ ↦ hdom) (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun y _ ↦ by
      have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-y)
      rw [← Real.exp_eq_exp_ℝ] at hexp
      refine (hexp.mul_right (y ^ m / (m ! : ℝ))).congr_fun fun l ↦ ?_
      rw [neg_eq_neg_one_mul y, mul_pow, pow_add y l m]
      ring)
  have hint_simp : (∫ y in (0 : ℝ)..x, exp (-y) * (y ^ m / (m ! : ℝ))) =
      ∫ y in (0 : ℝ)..x, exp (-y) * y ^ m / (m ! : ℝ) :=
    intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hint_simp] at hint
  refine hint.congr_fun fun l ↦ ?_
  rw [show (fun y : ℝ ↦ (-1 : ℝ) ^ l * y ^ (l + m) / ((l ! : ℝ) * (m ! : ℝ))) =
      fun y : ℝ ↦ ((-1 : ℝ) ^ l / ((l ! : ℝ) * (m ! : ℝ))) * y ^ (l + m) by ext y; ring,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m l)
  rw [Nat.add_sub_cancel_right] at hchoose
  have hchooseR : (((l + m).choose m : ℕ) : ℝ) * (m ! : ℝ) * (l ! : ℝ) = ((l + m)! : ℝ) := by
    exact_mod_cast hchoose
  have hfac_succ : (((l + m + 1)! : ℕ) : ℝ) = (((l + m : ℕ) : ℝ) + 1) * ((l + m)! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hlfac : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hch_ne : (((l + m).choose m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left m l)).ne'
  have hlm1 : (((l + m : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  rw [hfac_succ, ← hchooseR]
  push_cast at hlm1 ⊢
  field_simp [hlfac, hmfac, hch_ne, hlm1]

/-- Maclaurin series expansion of $\Gamma(2, \mathrm{arcsinh}\, t)$ for $0 \le t < 1$:
$$\Gamma(2, \mathrm{arcsinh}\, t)
  = 1 - \frac{1}{2} t^2 + \frac{1}{3} t^3
    - \frac{1}{4} \sum_{k = 3}^{\infty} Q(2, k - 1; 3) \frac{(2 t)^{k + 1}}{(k + 1)!}.$$ -/
theorem hasSum_upperIncompleteGamma_two_arsinh {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum
      (fun j : ℕ ↦
        -(1 / 4 : ℝ) * (stirlingQ 2 (j + 2) 3 * (2 * t) ^ (j + 4) / ((j + 4)! : ℝ)))
      (upperIncompleteGamma 2 (arsinh t) - (1 - t ^ 2 / 2 + t ^ 3 / 3)) := by
  have ht_abs : |t| < 1 := by rwa [abs_of_nonneg ht0]
  obtain ⟨S, hlhs, hrhs⟩ := hasSum_arsinh_series_id_one ht_abs
  have harsinh_nonneg : 0 ≤ arsinh t := arsinh_nonneg_iff.mpr ht0
  have hgamma := hasSum_one_sub_upperIncompleteGamma_div_factorial 1 harsinh_nonneg
  have hgamma' : HasSum (fun l : ℕ ↦
      (-1 : ℝ) ^ l * ((l : ℝ) + 1) * (arsinh t) ^ (l + 2) / ((l + 2)! : ℝ))
      (1 - upperIncompleteGamma 2 (arsinh t)) := by
    simpa [Nat.choose_one_right, Nat.factorial_one] using hgamma
  have hS : S = 1 - upperIncompleteGamma 2 (arsinh t) := hlhs.unique hgamma'
  rw [hS] at hrhs
  have hneg := hrhs.neg
  have hrhs_neg : -(1 - upperIncompleteGamma 2 (arsinh t) - (t ^ 2 / 2 - t ^ 3 / 3)) =
      upperIncompleteGamma 2 (arsinh t) - (1 - t ^ 2 / 2 + t ^ 3 / 3) := by ring
  rw [hrhs_neg] at hneg
  exact hneg.congr_fun fun j ↦ by ring

/-- Maclaurin series expansion of $\Gamma(3, \mathrm{arcsinh}\, t)$ for $0 \le t < 1$
(with prefactor $-1 / 4$):
$$\Gamma(3, \mathrm{arcsinh}\, t)
  = 2 - \frac{1}{3} t^3
    - \frac{1}{4} \sum_{k = 3}^{\infty} Q(3, k - 2; 3) \frac{(2 t)^{k + 1}}{(k + 1)!}.$$ -/
theorem hasSum_upperIncompleteGamma_three_arsinh {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum
      (fun j : ℕ ↦
        -(1 / 4 : ℝ) * (stirlingQ 3 (j + 1) 3 * (2 * t) ^ (j + 4) / ((j + 4)! : ℝ)))
      (upperIncompleteGamma 3 (arsinh t) - (2 - t ^ 3 / 3)) := by
  have ht_abs : |t| < 1 := by rwa [abs_of_nonneg ht0]
  obtain ⟨S, hlhs, hrhs⟩ := hasSum_arsinh_series_id_two ht_abs
  have harsinh_nonneg : 0 ≤ arsinh t := arsinh_nonneg_iff.mpr ht0
  have hgamma := (hasSum_one_sub_upperIncompleteGamma_div_factorial 2 harsinh_nonneg).mul_left 2
  have hgamma' : HasSum (fun l : ℕ ↦
      (-1 : ℝ) ^ l * (((l : ℝ) + 1) * ((l : ℝ) + 2)) * (arsinh t) ^ (l + 3) / ((l + 3)! : ℝ))
      (2 - upperIncompleteGamma 3 (arsinh t)) := by
    have hrhs_eq : 2 * (1 - upperIncompleteGamma (2 + 1 : ℕ) (arsinh t) / ((2 : ℕ)! : ℝ)) =
        2 - upperIncompleteGamma 3 (arsinh t) := by
      norm_num [Nat.factorial]
      ring
    rw [hrhs_eq] at hgamma
    refine hgamma.congr_fun fun l ↦ ?_
    rw [show l + 2 + 1 = l + 3 by omega, ← two_mul_choose_two_add_two l]
    ring
  have hS : S = 2 - upperIncompleteGamma 3 (arsinh t) := hlhs.unique hgamma'
  rw [hS] at hrhs
  have hneg := hrhs.neg
  have hrhs_neg : -(2 - upperIncompleteGamma 3 (arsinh t) - t ^ 3 / 3) =
      upperIncompleteGamma 3 (arsinh t) - (2 - t ^ 3 / 3) := by ring
  rw [hrhs_neg] at hneg
  exact hneg.congr_fun fun j ↦ by ring

/-- Maclaurin series expansion of $\Gamma(1 + m, \mathrm{arcsinh}\, t)$ for all $m \in \mathbb{N}$
(in particular $m \ge 3$) and $0 \le t < 1$:
$$\Gamma(1 + m, \mathrm{arcsinh}\, t)
  = m! - \frac{m!}{2^{m+1}} \sum_{k = m}^{\infty} Q(m + 1, k - m; 3)
      \frac{(2 t)^{k + 1}}{(k + 1)!}.$$ -/
theorem hasSum_upperIncompleteGamma_add_one_arsinh (m : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum
      (fun j : ℕ ↦
        -((m ! : ℝ) / (2 : ℝ) ^ (m + 1)) *
          (stirlingQ (m + 1) j 3 * (2 * t) ^ (j + m + 1) / ((j + m + 1)! : ℝ)))
      (upperIncompleteGamma (m + 1 : ℕ) (arsinh t) - (m ! : ℝ)) := by
  have ht_abs : |t| < 1 := by rwa [abs_of_nonneg ht0]
  obtain ⟨S, hlhs, hrhs⟩ := hasSum_arsinh_series_id_three m ht_abs
  have harsinh_nonneg : 0 ≤ arsinh t := arsinh_nonneg_iff.mpr ht0
  have hgamma := hasSum_one_sub_upperIncompleteGamma_div_factorial m harsinh_nonneg
  have hS : S = 1 - upperIncompleteGamma (m + 1 : ℕ) (arsinh t) / (m ! : ℝ) := hlhs.unique hgamma
  rw [hS] at hrhs
  have hscaled := hrhs.mul_left (-(m ! : ℝ))
  have hmfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hrhs_eq : -(m ! : ℝ) * (1 - upperIncompleteGamma (m + 1 : ℕ) (arsinh t) / (m ! : ℝ)) =
      upperIncompleteGamma (m + 1 : ℕ) (arsinh t) - (m ! : ℝ) := by
    field_simp [hmfac]; ring
  rw [hrhs_eq] at hscaled
  exact hscaled.congr_fun fun j ↦ by ring

/-! ### Hyperbolic Specializations -/

/-- Binomial Maclaurin series of $\mathrm{arcsinh}\, x / x$ (valued at $1$ when $x = 0$, with
denominator $2k + 1$) for $|x| < 1$:
$$\frac{\mathrm{arcsinh}\, x}{x}
  = 1 + \sum_{k = 1}^{\infty} \binom{(2k - 1)/2}{2k} \frac{(2 x)^{2k}}{2k + 1}.$$ -/
theorem hasSum_arsinh_div_self_binom {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun k : ℕ ↦
        if k = 0 then (1 : ℝ)
        else Ring.choose (((2 * (k : ℝ) - 1) / 2)) (2 * k) *
          (2 * x) ^ (2 * k) / (2 * (k : ℝ) + 1))
      (if x = 0 then 1 else arsinh x / x) := by
  have h1 := hasSum_arsinh_div_pow (m := 1) le_rfl hx
  simp only [pow_one] at h1
  refine h1.congr_fun fun k ↦ ?_
  by_cases hk : k = 0
  · simp [hk]
  · rw [ite_eq_right hk, ite_eq_right hk, stirlingQ_one_left, Nat.choose_one_right]
    have hfac : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have harg : ((1 + ((2 * k : ℕ) : ℝ) - 2) / 2) = (2 * (k : ℝ) - 1) / 2 := by push_cast; ring
    have hch : (((1 + 2 * k : ℕ) : ℝ)) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [harg, hch]
    field_simp [hfac, h2k1]

/-- Power-of-$\sinh$ series representation of $e^t$ for $|\sinh t| < 1$:
$$e^t = 1 + \sinh t
  - (\sinh t)^2 \sum_{k = 0}^{\infty} \binom{(2k - 1) / 2}{2k + 1}
      \frac{(2 \sinh t)^{2k}}{k + 1}.$$ -/
theorem hasSum_exp_sinh {t : ℝ} (ht : |sinh t| < 1) :
    HasSum
      (fun k : ℕ ↦
        Ring.choose (((2 * (k : ℝ) - 1) / 2)) (2 * k + 1) *
          (2 * sinh t) ^ (2 * k) / ((k : ℝ) + 1))
      (if sinh t = 0 then -(1 / 2 : ℝ) else (1 + sinh t - exp t) / (sinh t) ^ 2) ∧
    exp t =
      1 + sinh t - (sinh t) ^ 2 * ∑' k : ℕ,
        Ring.choose (((2 * (k : ℝ) - 1) / 2)) (2 * k + 1) *
          (2 * sinh t) ^ (2 * k) / ((k : ℝ) + 1) := by
  have h := hasSum_exp_arsinh ht
  rwa [arsinh_sinh] at h

/-- Power-of-$\sinh$ series representation of $\Gamma(2, t)$ for $0 \le t$ and $\sinh t < 1$:
$$\Gamma(2, t) = 1 - \frac{1}{2} (\sinh t)^2 + \frac{1}{3} (\sinh t)^3
  - \frac{1}{4} \sum_{k = 3}^{\infty} Q(2, k - 1; 3) \frac{(2 \sinh t)^{k + 1}}{(k + 1)!}.$$ -/
theorem hasSum_upperIncompleteGamma_two_sinh {t : ℝ} (ht0 : 0 ≤ t) (ht1 : sinh t < 1) :
    HasSum
      (fun j : ℕ ↦
        -(1 / 4 : ℝ) * (stirlingQ 2 (j + 2) 3 * (2 * sinh t) ^ (j + 4) / ((j + 4)! : ℝ)))
      (upperIncompleteGamma 2 t - (1 - (sinh t) ^ 2 / 2 + (sinh t) ^ 3 / 3)) := by
  have h := hasSum_upperIncompleteGamma_two_arsinh (sinh_nonneg_iff.mpr ht0) ht1
  rwa [arsinh_sinh] at h

/-- Power-of-$\sinh$ series representation of $\Gamma(3, t)$ for $0 \le t$ and $\sinh t < 1$
(with prefactor $-1 / 4$):
$$\Gamma(3, t) = 2 - \frac{1}{3} (\sinh t)^3
  - \frac{1}{4} \sum_{k = 3}^{\infty} Q(3, k - 2; 3) \frac{(2 \sinh t)^{k + 1}}{(k + 1)!}.$$ -/
theorem hasSum_upperIncompleteGamma_three_sinh {t : ℝ} (ht0 : 0 ≤ t) (ht1 : sinh t < 1) :
    HasSum
      (fun j : ℕ ↦
        -(1 / 4 : ℝ) * (stirlingQ 3 (j + 1) 3 * (2 * sinh t) ^ (j + 4) / ((j + 4)! : ℝ)))
      (upperIncompleteGamma 3 t - (2 - (sinh t) ^ 3 / 3)) := by
  have h := hasSum_upperIncompleteGamma_three_arsinh (sinh_nonneg_iff.mpr ht0) ht1
  rwa [arsinh_sinh] at h

/-- Power-of-$\sinh$ series representation of $\Gamma(1 + m, t)$ for all $m \in \mathbb{N}$
(in particular $m \ge 3$), $0 \le t$, and $\sinh t < 1$:
$$\Gamma(1 + m, t) = m!
  - \frac{m!}{2^{m+1}} \sum_{k = m}^{\infty} Q(m + 1, k - m; 3)
      \frac{(2 \sinh t)^{k + 1}}{(k + 1)!}.$$ -/
theorem hasSum_upperIncompleteGamma_add_one_sinh (m : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : sinh t < 1) :
    HasSum
      (fun j : ℕ ↦
        -((m ! : ℝ) / (2 : ℝ) ^ (m + 1)) *
          (stirlingQ (m + 1) j 3 * (2 * sinh t) ^ (j + m + 1) / ((j + m + 1)! : ℝ)))
      (upperIncompleteGamma (m + 1 : ℕ) t - (m ! : ℝ)) := by
  have h := hasSum_upperIncompleteGamma_add_one_arsinh m (sinh_nonneg_iff.mpr ht0) ht1
  rwa [arsinh_sinh] at h

/-- Differentiated inverse-hyperbolic-sine Maclaurin series for all $m \in \mathbb{N}$ and
$|t| < 1$:
$$\frac{(\mathrm{arcsinh}\, t)^m}{\sqrt{1 + t^2}}
  = t^m \left[1 + \sum_{k = 1}^{\infty} \frac{Q(m + 1, 2k; 2)}{\binom{m + 2k}{m}}
      \frac{(2 t)^{2k}}{(2k)!}\right].$$ -/
theorem hasSum_arsinh_pow_div_sqrt (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        t ^ m *
          (if k = 0 then (1 : ℝ)
           else (stirlingQ (m + 1) (2 * k) 2 / ((m + 2 * k).choose m : ℝ)) *
             (2 * t) ^ (2 * k) / ((2 * k)! : ℝ)))
      ((arsinh t) ^ m / √(1 + t ^ 2)) := by
  let r : ℝ := (|t| + 1) / 2
  have htr : |t| < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg t) htr
  let term : ℕ → ℝ → ℝ := fun k x ↦
    x ^ (m + 1) * ((stirlingQ (m + 1) (2 * k) 2 /
      ((m + 1 + 2 * k).choose (m + 1) : ℝ)) * (2 * x) ^ (2 * k) / ((2 * k)! : ℝ))
  let term' : ℕ → ℝ → ℝ := fun k x ↦
    ((m + 1 : ℕ) : ℝ) *
      (x ^ m *
        (if k = 0 then (1 : ℝ)
         else (stirlingQ (m + 1) (2 * k) 2 / ((m + 2 * k).choose m : ℝ)) *
           (2 * x) ^ (2 * k) / ((2 * k)! : ℝ)))
  have hchoose_rel_all : ∀ k : ℕ,
      (((m + 1 + 2 * k : ℕ) : ℝ) / (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ)) =
        ((m + 1 : ℕ) : ℝ) / (((m + 2 * k).choose m : ℕ) : ℝ) := fun k ↦ by
    have hnat := Nat.add_one_mul_choose_eq (m + 2 * k) m
    rw [show m + 2 * k + 1 = m + 1 + 2 * k by omega] at hnat
    have hcast : (((m + 1 + 2 * k : ℕ) : ℝ) * (((m + 2 * k).choose m : ℕ) : ℝ)) =
        (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hc1 : (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right (m + 1) (2 * k))).ne'
    have hc2 : (((m + 2 * k).choose m : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m (2 * k))).ne'
    rw [div_eq_div_iff hc1 hc2]
    linarith
  have hterm_deriv : ∀ (k : ℕ) (x : ℝ), HasDerivAt (term k) (term' k x) x := fun k x ↦ by
    by_cases hk : k = 0
    · subst hk
      have hsimp : term 0 = fun y ↦ y ^ (m + 1) := by
        ext y; simp [term, stirlingQ_zero_right]
      rw [hsimp]
      simpa [term'] using hasDerivAt_pow (m + 1) x
    · let Ck : ℝ := stirlingQ (m + 1) (2 * k) 2 * (2 : ℝ) ^ (2 * k) /
        ((((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ) * ((2 * k)! : ℝ))
      have hrew : term k = fun y ↦ Ck * y ^ (m + 1 + 2 * k) := by
        ext y
        dsimp only [term, Ck]
        rw [mul_pow 2 y (2 * k), pow_add y (m + 1) (2 * k)]
        ring
      rw [hrew]
      refine ((hasDerivAt_pow (m + 1 + 2 * k) x).const_mul Ck).congr_deriv ?_
      dsimp only [term', Ck]
      rw [ite_eq_right hk, show m + 1 + 2 * k - 1 = m + 2 * k by omega,
        pow_add x m (2 * k), mul_pow 2 x (2 * k)]
      calc
        stirlingQ (m + 1) (2 * k) 2 * (2 : ℝ) ^ (2 * k) /
            ((((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ) * ((2 * k)! : ℝ)) *
            (((m + 1 + 2 * k : ℕ) : ℝ) * (x ^ m * x ^ (2 * k)))
            = (((m + 1 + 2 * k : ℕ) : ℝ) / (((m + 1 + 2 * k).choose (m + 1) : ℕ) : ℝ)) *
                (stirlingQ (m + 1) (2 * k) 2 * (2 : ℝ) ^ (2 * k) *
                  x ^ m * x ^ (2 * k) / ((2 * k)! : ℝ)) := by ring
        _ = (((m + 1 : ℕ) : ℝ) / (((m + 2 * k).choose m : ℕ) : ℝ)) *
                (stirlingQ (m + 1) (2 * k) 2 * (2 : ℝ) ^ (2 * k) *
                  x ^ m * x ^ (2 * k) / ((2 * k)! : ℝ)) := by rw [hchoose_rel_all k]
        _ = ((m + 1 : ℕ) : ℝ) *
              (x ^ m * ((stirlingQ (m + 1) (2 * k) 2 / (((m + 2 * k).choose m : ℕ) : ℝ)) *
                ((2 : ℝ) ^ (2 * k) * x ^ (2 * k)) / ((2 * k)! : ℝ))) := by ring
  let u : ℕ → ℝ := fun k ↦
    ((m + 1 : ℕ) : ℝ) *
      (r ^ m *
        (if k = 0 then (1 : ℝ)
         else (-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 / ((m + 2 * k).choose m : ℝ)) *
           (2 * r) ^ (2 * k) / ((2 * k)! : ℝ)))
  have hu_sum : Summable u := by
    have hs :=
      (hasSum_arcsin_pow_div_sqrt m (show |r| < 1 by rw [abs_of_pos hrpos]; exact hr1)).summable
    exact hs.mul_left ((m + 1 : ℕ) : ℝ)
  have hmem : t ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact htr
  have hsum_t : Summable fun k : ℕ ↦ term k t :=
    (hasSum_arsinh_pow (m := m + 1) (Nat.succ_pos m) ht).summable
  have hbound : ∀ (k : ℕ) (x : ℝ), x ∈ Metric.ball (0 : ℝ) r → ‖term' k x‖ ≤ u k := by
    intro k x hx
    have hxr : |x| ≤ r := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx; exact hx.le
    rw [Real.norm_eq_abs]
    dsimp only [term', u]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, mul_one]
      rw [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) from Nat.cast_nonneg _)]
      gcongr
    · rw [ite_eq_right hk, ite_eq_right hk, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_pow,
        abs_mul 2 x, abs_of_pos (a := (2 : ℝ)) two_pos,
        abs_of_nonneg (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) from Nat.cast_nonneg _),
        abs_of_nonneg (show (0 : ℝ) ≤ ((2 * k)! : ℝ) from Nat.cast_nonneg _)]
      have hq := neg_one_pow_mul_stirlingQ_nonneg (Nat.succ_pos m) k
      have habs_q : |stirlingQ (m + 1) (2 * k) 2 / (((m + 2 * k).choose m : ℕ) : ℝ)| =
          (-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 / (((m + 2 * k).choose m : ℕ) : ℝ)) := by
        have h1 : |stirlingQ (m + 1) (2 * k) 2 / (((m + 2 * k).choose m : ℕ) : ℝ)| =
            |(-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 / (((m + 2 * k).choose m : ℕ) : ℝ))| := by
          rw [abs_mul, abs_neg_one_pow, one_mul]
        rw [h1]
        refine abs_of_nonneg ?_
        have hrew : (-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 /
            (((m + 2 * k).choose m : ℕ) : ℝ)) =
            ((-1 : ℝ) ^ k * stirlingQ (m + 1) (2 * k) 2) /
              (((m + 2 * k).choose m : ℕ) : ℝ) := by ring
        rw [hrew]; exact div_nonneg hq (Nat.cast_nonneg _)
      rw [habs_q, mul_pow 2 r (2 * k), mul_pow 2 |x| (2 * k)]
      have hq_div_nonneg :
          0 ≤ (-1 : ℝ) ^ k * (stirlingQ (m + 1) (2 * k) 2 / (((m + 2 * k).choose m : ℕ) : ℝ)) := by
        rw [← habs_q]; exact abs_nonneg _
      gcongr
  have hd_tsum := @hasDerivAt_tsum_of_isPreconnected ℕ ℝ ℝ _ _ _ _ u _ term term'
    (Metric.ball (0 : ℝ) r) t t hu_sum Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun k x _ ↦ hterm_deriv k x) hbound hmem hsum_t hmem
  have hfun_eq : EqOn (fun z : ℝ ↦ ∑' k : ℕ, term k z) (fun z : ℝ ↦ (arsinh z) ^ (m + 1))
      (Metric.ball (0 : ℝ) r) := fun z hz ↦ by
    have hz1 : |z| < 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz; exact hz.trans hr1
    exact (hasSum_arsinh_pow (m := m + 1) (Nat.succ_pos m) hz1).tsum_eq
  have hd_arsinh : HasDerivAt (fun z : ℝ ↦ (arsinh z) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * ((arsinh t) ^ m / √(1 + t ^ 2))) t := by
    convert (Real.hasDerivAt_arsinh t).pow (m + 1) using 1
    simp only [Nat.add_sub_cancel]
    ring
  have hd_eq : (∑' k : ℕ, term' k t) = ((m + 1 : ℕ) : ℝ) * ((arsinh t) ^ m / √(1 + t ^ 2)) := by
    have hd_congr := hd_tsum.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hmem) hfun_eq).symm
    exact hd_congr.unique hd_arsinh
  have hsum_term' : Summable fun k : ℕ ↦ term' k t :=
    Summable.of_norm_bounded hu_sum fun k ↦ hbound k t hmem
  have hhasSum := hsum_term'.hasSum
  rw [hd_eq] at hhasSum
  have hdiv := hhasSum.mul_left (((m + 1 : ℕ) : ℝ)⁻¹)
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrhs_div : (((m + 1 : ℕ) : ℝ)⁻¹) * (((m + 1 : ℕ) : ℝ) * ((arsinh t) ^ m / √(1 + t ^ 2))) =
      (arsinh t) ^ m / √(1 + t ^ 2) := by
    rw [← mul_assoc, inv_mul_cancel₀ hm1_ne, one_mul]
  rw [hrhs_div] at hdiv
  refine hdiv.congr_fun fun k ↦ ?_
  dsimp only [term']
  rw [← mul_assoc, inv_mul_cancel₀ hm1_ne, one_mul]

/-! ### Counterexamples for Statement Discrepancies -/

/-- Counterexample showing that the Maclaurin series of $(\mathrm{arcsinh}\, t / t)^m$ diverges
outside $|t| < 1$: at $m = 2$ and $t = 2$, every term for $k \ge 1$ has magnitude $\ge 1$, so the
series is not summable. -/
theorem not_summable_arsinh_div_pow_at_two :
    ¬ Summable (fun k : ℕ ↦
      if k = 0 then (1 : ℝ)
      else (stirlingQ 2 (2 * k) 2 / (((2 + 2 * k).choose 2 : ℕ) : ℝ)) *
        (2 * (2 : ℝ)) ^ (2 * k) / ((2 * k)! : ℝ)) := by
  have hfac_bound_aux : ∀ r : ℕ,
      (((2 * (r + 1) + 2)! : ℕ) : ℝ) ≤ (2 : ℝ) * (16 : ℝ) ^ (r + 1) * (((r + 1)! : ℕ) : ℝ) ^ 2 := by
    intro r
    induction r with
    | zero => norm_num [Nat.factorial]
    | succ r ih =>
      have hstep : (((2 * (r + 2) + 2)! : ℕ) : ℝ) =
          (((2 * r + 6 : ℕ) : ℝ) * ((2 * r + 5 : ℕ) : ℝ)) * (((2 * (r + 1) + 2)! : ℕ) : ℝ) := by
        rw [show 2 * (r + 2) + 2 = (2 * r + 5) + 1 by omega,
          show 2 * (r + 1) + 2 = 2 * r + 4 by omega,
          Nat.factorial_succ (2 * r + 5), Nat.factorial_succ (2 * r + 4)]
        push_cast; ring
      have hquad : (((2 * r + 6 : ℕ) : ℝ) * ((2 * r + 5 : ℕ) : ℝ)) ≤
          16 * (((r + 2 : ℕ) : ℝ) ^ 2) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      rw [hstep, pow_succ (16 : ℝ) (r + 1), Nat.factorial_succ (r + 1)]
      calc
        (((2 * r + 6 : ℕ) : ℝ) * ((2 * r + 5 : ℕ) : ℝ)) * (((2 * (r + 1) + 2)! : ℕ) : ℝ)
            ≤ (16 * (((r + 2 : ℕ) : ℝ) ^ 2)) *
                ((2 : ℝ) * (16 : ℝ) ^ (r + 1) * (((r + 1)! : ℕ) : ℝ) ^ 2) :=
          mul_le_mul hquad ih (Nat.cast_nonneg _) (by positivity)
        _ = 2 * ((16 : ℝ) ^ (r + 1) * 16) * ((((r + 1 + 1 : ℕ) * (r + 1)! : ℕ) : ℝ)) ^ 2 := by
          push_cast; ring
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  have hge1 : ∀ k : ℕ, 1 ≤ |if k = 0 then (1 : ℝ)
      else (stirlingQ 2 (2 * k) 2 / (((2 + 2 * k).choose 2 : ℕ) : ℝ)) *
        (2 * (2 : ℝ)) ^ (2 * k) / ((2 * k)! : ℝ)| := fun k ↦ by
    by_cases hk : k = 0
    · simp [hk]
    · rw [ite_eq_right hk, stirlingQ_two_two_mul k]
      have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right 2 (2 * k))
      rw [Nat.add_sub_cancel_left] at hchoose
      have hchooseR : (((2 + 2 * k).choose 2 : ℕ) : ℝ) * 2 * ((2 * k)! : ℝ) =
          (((2 * k + 2)! : ℕ) : ℝ) := by
        rw [show 2 * k + 2 = 2 + 2 * k by omega]
        have h2 : ((2 : ℕ)! : ℝ) = 2 := by norm_num
        rw [← h2]; exact_mod_cast hchoose
      have hfac_bound : (((2 * k + 2)! : ℕ) : ℝ) ≤ (2 : ℝ) * (16 : ℝ) ^ k * ((k ! : ℝ) ^ 2) := by
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        exact hfac_bound_aux r
      rw [abs_div, abs_mul, abs_div, abs_mul, abs_neg_one_pow, one_mul,
        abs_of_nonneg (sq_nonneg (k ! : ℝ)),
        abs_of_nonneg (Nat.cast_nonneg ((2 + 2 * k).choose 2)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (2 : ℝ)) ^ (2 * k)),
        abs_of_nonneg (Nat.cast_nonneg ((2 * k)!))]
      have hpow16 : (2 * (2 : ℝ)) ^ (2 * k) = (16 : ℝ) ^ k := by
        rw [pow_mul]; norm_num
      rw [hpow16]
      have hden_pos : 0 < (((2 + 2 * k).choose 2 : ℕ) : ℝ) * ((2 * k)! : ℝ) := by
        have hc : 0 < (2 + 2 * k).choose 2 := Nat.choose_pos (by omega)
        have hf : 0 < (2 * k)! := Nat.factorial_pos _
        positivity
      rw [div_mul_eq_mul_div, div_div, one_le_div hden_pos]
      linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hlt
  linarith [hge1 N]

/-- Counterexample showing that replacing the prefactor $1 / 4$ by $1 / 8$ before
$\sum_{k=3}^{\infty} Q(3, k - 2; 3) (2t)^{k+1} / (k + 1)!$ fails at $t = 1 / 2$: the infinite sum
is nonzero because $\Gamma(3, \mathrm{arcsinh}(1 / 2)) \ne 2 - (1 / 2)^3 / 3 = 47 / 24$. -/
theorem arsinh_series_id_two_paper_coeff_false :
    let t : ℝ := 1 / 2
    (∑' l : ℕ,
      (-1 : ℝ) ^ l * (((l : ℝ) + 1) * ((l : ℝ) + 2)) *
        (arsinh t) ^ (l + 3) / ((l + 3)! : ℝ)) ≠
      t ^ 3 / 3 +
        (1 / 8 : ℝ) * ∑' j : ℕ,
          stirlingQ 3 (j + 1) 3 * (2 * t) ^ (j + 4) / ((j + 4)! : ℝ) := by
  intro t hfalse
  have ht_abs : |t| < 1 := by norm_num [t]
  obtain ⟨S, hlhs, hrhs⟩ := hasSum_arsinh_series_id_two ht_abs
  have hS_eq := hlhs.tsum_eq
  rw [hS_eq] at hfalse
  have hrhs_tsum := hrhs.tsum_eq
  rw [tsum_mul_left] at hrhs_tsum
  have hS_val : S = t ^ 3 / 3 := by linarith
  have hy_pos : 0 < arsinh t := arsinh_pos_iff.mpr (by norm_num [t])
  have hy_lt_t : arsinh t < t := by
    have hmvt : ∃ c ∈ Set.Ioo (0 : ℝ) t,
        deriv arsinh c = (arsinh t - arsinh 0) / (t - 0) :=
      exists_deriv_eq_slope arsinh (by norm_num [t])
        Real.continuous_arsinh.continuousOn
        (fun x _ ↦ (Real.hasDerivAt_arsinh x).differentiableAt.differentiableWithinAt)
    obtain ⟨c, hc, hderiv⟩ := hmvt
    rw [(Real.hasDerivAt_arsinh c).deriv, arsinh_zero, sub_zero, sub_zero] at hderiv
    have hc_gt1 : 1 < √(1 + c ^ 2) := by
      have hsq1 : (1 : ℝ) = √1 := sqrt_one.symm
      rw [hsq1]
      exact sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_pos hc.1])
    have hlt1 : (√(1 + c ^ 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc_gt1
    have ht_pos : 0 < t := by norm_num [t]
    have hderiv' : (√(1 + c ^ 2))⁻¹ * t = arsinh t := (eq_div_iff ht_pos.ne').mp hderiv
    have hmul_lt : (√(1 + c ^ 2))⁻¹ * t < 1 * t := mul_lt_mul_of_pos_right hlt1 ht_pos
    rwa [hderiv', one_mul] at hmul_lt
  have hgamma := (hasSum_one_sub_upperIncompleteGamma_div_factorial 2 hy_pos.le).mul_left 2
  have hS_int : S = ∫ u in (0 : ℝ)..(arsinh t), exp (-u) * u ^ 2 := by
    have hgamma' : HasSum (fun l : ℕ ↦
        (-1 : ℝ) ^ l * (((l : ℝ) + 1) * ((l : ℝ) + 2)) * (arsinh t) ^ (l + 3) / ((l + 3)! : ℝ))
        (2 - upperIncompleteGamma (2 + 1 : ℕ) (arsinh t)) := by
      have hrhs_eq : 2 * (1 - upperIncompleteGamma (2 + 1 : ℕ) (arsinh t) / ((2 : ℕ)! : ℝ)) =
          2 - upperIncompleteGamma (2 + 1 : ℕ) (arsinh t) := by
        have h2 : ((2 : ℕ)! : ℝ) = 2 := by norm_num
        rw [h2]; ring
      rw [hrhs_eq] at hgamma
      refine hgamma.congr_fun fun l ↦ ?_
      rw [show l + 2 + 1 = l + 3 by omega, ← two_mul_choose_two_add_two l]
      ring
    rw [hlhs.unique hgamma', upperIncompleteGamma_nat_add_one 2 hy_pos.le]
    let H : ℝ → ℝ := fun u ↦ 2 - 2 * exp (-u) * ∑ k ∈ Finset.range 3, u ^ k / (k ! : ℝ)
    have hH_deriv : ∀ u : ℝ, HasDerivAt H (exp (-u) * u ^ 2) u := fun u ↦ by
      have hsum_eq : H = fun z ↦ 2 - exp (-z) * (2 + 2 * z + z ^ 2) := by
        ext z; dsimp only [H]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        norm_num [Nat.factorial]; ring
      rw [hsum_eq]
      have hd1 : HasDerivAt (fun z : ℝ ↦ exp (-z)) (-exp (-u)) u := by
        simpa using (hasDerivAt_neg u).exp
      have hd2 : HasDerivAt (fun z : ℝ ↦ 2 + 2 * z + z ^ 2) (2 + 2 * u) u := by
        have hlin : HasDerivAt (fun z : ℝ ↦ 2 + 2 * z) 2 u := by
          simpa using ((hasDerivAt_id u).const_mul 2).const_add 2
        convert hlin.add (hasDerivAt_pow 2 u) using 1
        ring
      exact ((hd1.mul hd2).const_sub 2).congr_deriv (by ring)
    have hcont : Continuous fun u : ℝ ↦ exp (-u) * u ^ 2 := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hH_deriv u)
      (hcont.intervalIntegrable 0 (arsinh t))]
    have hH0 : H 0 = 0 := by
      dsimp only [H]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    rw [hH0, sub_zero]
    dsimp only [H]
    have h2 : ((2 : ℕ)! : ℝ) = 2 := by norm_num
    rw [h2, show 2 + 1 = 3 by rfl]
  have hS_le : S ≤ (arsinh t) ^ 3 / 3 := by
    rw [hS_int]
    have hle_int : ∫ u in (0 : ℝ)..(arsinh t), exp (-u) * u ^ 2 ≤
        ∫ u in (0 : ℝ)..(arsinh t), u ^ 2 := by
      refine intervalIntegral.integral_mono_on hy_pos.le
        ((by fun_prop : Continuous fun u : ℝ ↦ exp (-u) * u ^ 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ ↦ u ^ 2).intervalIntegrable _ _) fun u hu ↦ ?_
      have hexp_le : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith [hu.1])
      exact mul_le_of_le_one_left (sq_nonneg u) hexp_le
    rw [integral_pow, zero_pow (by norm_num), sub_zero] at hle_int
    norm_num at hle_int
    exact hle_int
  have hcube_lt : (arsinh t) ^ 3 / 3 < t ^ 3 / 3 :=
    div_lt_div_of_pos_right (pow_lt_pow_left₀ hy_lt_t hy_pos.le (by norm_num)) (by norm_num)
  exact (hS_le.trans_lt hcube_lt).ne hS_val

/-- Direct counterexample for the $-1 / 8$ prefactor in $\Gamma(3, \mathrm{arcsinh}\, t)$ at
$t = 1 / 2 \in [0, 1)$ (Corollary 5.1, eq. (5.14)): the printed $-1 / 8$ series disagrees with
$\Gamma(3, \mathrm{arcsinh}(1 / 2))$. -/
theorem upperIncompleteGamma_three_arsinh_paper_coeff_false :
    let t : ℝ := 1 / 2
    upperIncompleteGamma 3 (arsinh t) ≠
      2 - t ^ 3 / 3 -
        (1 / 8 : ℝ) * ∑' j : ℕ,
          stirlingQ 3 (j + 1) 3 * (2 * t) ^ (j + 4) / ((j + 4)! : ℝ) := by
  intro t hfalse
  have htrue :=
    hasSum_upperIncompleteGamma_three_arsinh (t := t) (by norm_num [t]) (by norm_num [t])
  have htsum := htrue.tsum_eq
  rw [tsum_mul_left] at htsum
  have hsum_zero :
      (∑' j : ℕ, stirlingQ 3 (j + 1) 3 * (2 * t) ^ (j + 4) / ((j + 4)! : ℝ)) = 0 := by
    linarith
  obtain ⟨S, hlhs, hrhs⟩ := hasSum_arsinh_series_id_two (t := t) (by norm_num [t])
  have hrhs_tsum := hrhs.tsum_eq
  rw [tsum_mul_left, hsum_zero, mul_zero] at hrhs_tsum
  apply arsinh_series_id_two_paper_coeff_false
  change (∑' l : ℕ, (-1 : ℝ) ^ l * (((l : ℝ) + 1) * ((l : ℝ) + 2)) *
      (arsinh t) ^ (l + 3) / ((l + 3)! : ℝ)) =
    t ^ 3 / 3 +
      (1 / 8 : ℝ) * ∑' j : ℕ,
        stirlingQ 3 (j + 1) 3 * (2 * t) ^ (j + 4) / ((j + 4)! : ℝ)
  rw [hlhs.tsum_eq, hsum_zero]
  linarith

/-- Explicit value $\binom{1 / 2}{2} = -1 / 8$. -/
private lemma ring_choose_half_two : Ring.choose (1 / 2 : ℝ) 2 = -(1 / 8 : ℝ) := by
  have hq := stirlingQ_one_left 2 2
  have hcoeff := coeff_arcsinhCoeffPoly (m := 1) le_rfl 2
  rw [show 1 + 2 = 2 * 1 + 1 by rfl, arcsinhCoeffPoly_two_mul_add_one 1,
    Finset.prod_range_one] at hcoeff
  have hp : (C 2 * X * (C 4 * X ^ 2 - C (((2 * 0 + 1 : ℕ) : ℝ) ^ 2)) : ℝ[X]).coeff 1 = -2 := by
    have hexp_p : (C 2 * X * (C 4 * X ^ 2 - C (((2 * 0 + 1 : ℕ) : ℝ) ^ 2)) : ℝ[X]) =
        C 8 * X ^ 3 - C 2 * X := by
      rw [map_ofNat C 2, map_ofNat C 4, map_ofNat C 8]; simp; ring
    rw [hexp_p, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
    norm_num
  rw [hp] at hcoeff
  have hq_val : stirlingQ 1 2 2 = -(1 / 4 : ℝ) := by norm_num at hcoeff; linarith
  rw [hq_val] at hq
  have harg : ((1 + (2 : ℝ) - 2) / 2) = 1 / 2 := by norm_num
  push_cast at hq
  rw [harg] at hq
  norm_num [Nat.factorial] at hq
  linarith

/-- Nonnegativity of $(-1)^{k + 2} \binom{(2(k + 2) - 1) / 2}{2(k + 2)}$. -/
private lemma neg_one_pow_ring_choose_half_nonneg (k : ℕ) :
    0 ≤ (-1 : ℝ) ^ (k + 2) *
      Ring.choose (((2 * ((k + 2 : ℕ) : ℝ) - 1) / 2)) (2 * (k + 2)) := by
  have hq := neg_one_pow_mul_stirlingQ_nonneg (m := 1) le_rfl (k + 2)
  rw [stirlingQ_one_left] at hq
  have harg : ((1 + ((2 * (k + 2) : ℕ) : ℝ) - 2) / 2) =
      (2 * ((k + 2 : ℕ) : ℝ) - 1) / 2 := by push_cast; ring
  rw [harg] at hq
  have hfac_pos : (0 : ℝ) < (((2 * (k + 2))! : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hrew : (-1 : ℝ) ^ (k + 2) *
      ((((2 * (k + 2))! : ℕ) : ℝ) *
        Ring.choose (((2 * ((k + 2 : ℕ) : ℝ) - 1) / 2)) (2 * (k + 2))) =
      (((2 * (k + 2))! : ℕ) : ℝ) *
        ((-1 : ℝ) ^ (k + 2) *
          Ring.choose (((2 * ((k + 2 : ℕ) : ℝ) - 1) / 2)) (2 * (k + 2))) := by ring
  rw [hrew] at hq
  exact nonneg_of_mul_nonneg_right hq hfac_pos

/-- Counterexample showing that replacing the denominator $2k + 1$ by $(2k + 1)!$ in the binomial
series for $\mathrm{arcsinh}\, x / x$ fails at $x = 1 / 2$: the $k = 1$ discrepancy has magnitude
$1 / 48$, whereas the sum of the magnitudes of all remaining differences ($k \ge 2$) is bounded by
$\pi / 3 - 25 / 24 < 1 / 120$. -/
theorem arsinh_div_self_remark_7_4_paper_false :
    let x : ℝ := 1 / 2
    ¬ HasSum
      (fun k : ℕ ↦
        if k = 0 then (1 : ℝ)
        else Ring.choose (((2 * (k : ℝ) - 1) / 2)) (2 * k) *
          (2 * x) ^ (2 * k) / (((2 * k + 1)! : ℕ) : ℝ))
      (arsinh x / x) := by
  intro x hpaper
  have htrue := hasSum_arsinh_div_self_binom (x := x) (by norm_num [x])
  rw [ite_eq_right (by norm_num [x] : x ≠ 0)] at htrue
  have hdiff := htrue.sub hpaper
  rw [sub_self] at hdiff
  have hc2 := ring_choose_half_two
  have harcsin := hasSum_arcsin_div_self_binom (t := (1 / 2 : ℝ)) (by norm_num)
  have harcsin_half : arcsin (1 / 2 : ℝ) = π / 6 := by
    refine arcsin_eq_of_sin_eq sin_pi_div_six ⟨?_, ?_⟩ <;> linarith [pi_pos]
  rw [ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 0), harcsin_half,
    show (π / 6) / (1 / 2 : ℝ) = π / 3 by ring] at harcsin
  let a : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ (k + 2) * Ring.choose (((2 * ((k + 2 : ℕ) : ℝ) - 1) / 2)) (2 * (k + 2)) /
      (2 * ((k + 2 : ℕ) : ℝ) + 1)
  have ha_sum : HasSum a (π / 3 - 25 / 24) := by
    have hshift2 := (hasSum_nat_add_iff' 2).mpr harcsin
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hshift2
    have h01 :
        π / 3 -
          ((if (0 : ℕ) = 0 then (1 : ℝ)
            else (-1 : ℝ) ^ 0 * Ring.choose (((2 * ((0 : ℕ) : ℝ) - 1) / 2)) (2 * 0) *
              (2 * (1 / 2 : ℝ)) ^ (2 * 0) / (2 * ((0 : ℕ) : ℝ) + 1)) +
           (if (1 : ℕ) = 0 then (1 : ℝ)
            else (-1 : ℝ) ^ 1 * Ring.choose (((2 * ((1 : ℕ) : ℝ) - 1) / 2)) (2 * 1) *
              (2 * (1 / 2 : ℝ)) ^ (2 * 1) / (2 * ((1 : ℕ) : ℝ) + 1))) = π / 3 - 25 / 24 := by
      simp only [↓reduceIte, one_ne_zero, Nat.cast_one]
      norm_num [hc2]
    rw [h01] at hshift2
    refine hshift2.congr_fun fun k ↦ ?_
    dsimp only [a]
    rw [ite_eq_right (by omega)]
    have h1 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1, one_pow, mul_one]
  have hd_shift2 := (hasSum_nat_add_iff' 2).mpr hdiff
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hd_shift2
  have hd01 :
      0 -
        (((if (0 : ℕ) = 0 then (1 : ℝ)
           else Ring.choose (((2 * ((0 : ℕ) : ℝ) - 1) / 2)) (2 * 0) *
             (2 * x) ^ (2 * 0) / (2 * ((0 : ℕ) : ℝ) + 1)) -
          (if (0 : ℕ) = 0 then (1 : ℝ)
           else Ring.choose (((2 * ((0 : ℕ) : ℝ) - 1) / 2)) (2 * 0) *
             (2 * x) ^ (2 * 0) / (((2 * 0 + 1)! : ℕ) : ℝ))) +
         ((if (1 : ℕ) = 0 then (1 : ℝ)
           else Ring.choose (((2 * ((1 : ℕ) : ℝ) - 1) / 2)) (2 * 1) *
             (2 * x) ^ (2 * 1) / (2 * ((1 : ℕ) : ℝ) + 1)) -
          (if (1 : ℕ) = 0 then (1 : ℝ)
           else Ring.choose (((2 * ((1 : ℕ) : ℝ) - 1) / 2)) (2 * 1) *
             (2 * x) ^ (2 * 1) / (((2 * 1 + 1)! : ℕ) : ℝ)))) = 1 / 48 := by
    simp only [↓reduceIte, one_ne_zero, Nat.cast_one, x]
    norm_num [hc2, Nat.factorial]
  rw [hd01] at hd_shift2
  have hle_a : ∀ k : ℕ,
      |(if k + 2 = 0 then (1 : ℝ)
        else Ring.choose (((2 * ((k + 2 : ℕ) : ℝ) - 1) / 2)) (2 * (k + 2)) *
          (2 * x) ^ (2 * (k + 2)) / (2 * ((k + 2 : ℕ) : ℝ) + 1)) -
       (if k + 2 = 0 then (1 : ℝ)
        else Ring.choose (((2 * ((k + 2 : ℕ) : ℝ) - 1) / 2)) (2 * (k + 2)) *
          (2 * x) ^ (2 * (k + 2)) / (((2 * (k + 2) + 1)! : ℕ) : ℝ))| ≤ a k := fun k ↦ by
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2x : 2 * x = 1 := by norm_num [x]
    rw [h2x, one_pow, mul_one]
    set C := Ring.choose (((2 * ((k + 2 : ℕ) : ℝ) - 1) / 2)) (2 * (k + 2))
    have habsC : |C| = (-1 : ℝ) ^ (k + 2) * C := by
      have h1 : |C| = |(-1 : ℝ) ^ (k + 2) * C| := by rw [abs_mul, abs_neg_one_pow, one_mul]
      rw [h1, abs_of_nonneg (neg_one_pow_ring_choose_half_nonneg k)]
    have hfac_ge : 2 * ((k + 2 : ℕ) : ℝ) + 1 ≤ (((2 * (k + 2) + 1)! : ℕ) : ℝ) := by
      have hnat : 2 * (k + 2) + 1 ≤ (2 * (k + 2) + 1)! := Nat.self_le_factorial _
      have hcast : (((2 * (k + 2) + 1 : ℕ) : ℝ)) ≤ (((2 * (k + 2) + 1)! : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have heq_lhs : (((2 * (k + 2) + 1 : ℕ) : ℝ)) = 2 * ((k + 2 : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rwa [heq_lhs] at hcast
    have hpos1 : (0 : ℝ) < 2 * ((k + 2 : ℕ) : ℝ) + 1 := by positivity
    have hrecip_diff :
        0 ≤ 1 / (2 * ((k + 2 : ℕ) : ℝ) + 1) - 1 / (((2 * (k + 2) + 1)! : ℕ) : ℝ) ∧
        1 / (2 * ((k + 2 : ℕ) : ℝ) + 1) - 1 / (((2 * (k + 2) + 1)! : ℕ) : ℝ) ≤
          1 / (2 * ((k + 2 : ℕ) : ℝ) + 1) := by
      refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le hpos1 hfac_ge), ?_⟩
      linarith [show (0 : ℝ) ≤ 1 / (((2 * (k + 2) + 1)! : ℕ) : ℝ) by positivity]
    have hfactor :
        C / (2 * ((k + 2 : ℕ) : ℝ) + 1) - C / (((2 * (k + 2) + 1)! : ℕ) : ℝ) =
          C * (1 / (2 * ((k + 2 : ℕ) : ℝ) + 1) - 1 / (((2 * (k + 2) + 1)! : ℕ) : ℝ)) := by ring
    rw [hfactor, abs_mul, habsC, abs_of_nonneg hrecip_diff.1]
    dsimp only [a]
    calc
      ((-1 : ℝ) ^ (k + 2) * C) *
          (1 / (2 * ((k + 2 : ℕ) : ℝ) + 1) - 1 / (((2 * (k + 2) + 1)! : ℕ) : ℝ))
          ≤ ((-1 : ℝ) ^ (k + 2) * C) * (1 / (2 * ((k + 2 : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hrecip_diff.2 (neg_one_pow_ring_choose_half_nonneg k)
      _ = (-1 : ℝ) ^ (k + 2) * C / (2 * ((k + 2 : ℕ) : ℝ) + 1) := by ring
  have h148_le : (1 / 48 : ℝ) ≤ π / 3 - 25 / 24 := by
    have hnorm := norm_tsum_le_tsum_norm (ha_sum.summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ by rw [Real.norm_eq_abs]; exact hle_a k)
    rw [hd_shift2.tsum_eq, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 48)] at hnorm
    have hle_tsum :
        (∑' k : ℕ, ‖(if k + 2 = 0 then (1 : ℝ)
          else Ring.choose (((2 * ((k + 2 : ℕ) : ℝ) - 1) / 2)) (2 * (k + 2)) *
            (2 * x) ^ (2 * (k + 2)) / (2 * ((k + 2 : ℕ) : ℝ) + 1)) -
         (if k + 2 = 0 then (1 : ℝ)
          else Ring.choose (((2 * ((k + 2 : ℕ) : ℝ) - 1) / 2)) (2 * (k + 2)) *
            (2 * x) ^ (2 * (k + 2)) / (((2 * (k + 2) + 1)! : ℕ) : ℝ))‖) ≤ ∑' k : ℕ, a k :=
      (ha_sum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [Real.norm_eq_abs]; exact hle_a k).tsum_le_tsum
        (fun k ↦ by rw [Real.norm_eq_abs]; exact hle_a k) ha_sum.summable
    rw [ha_sum.tsum_eq] at hle_tsum
    exact hnorm.trans hle_tsum
  linarith [pi_lt_d2]

end Papers.arxiv_2101_10686
