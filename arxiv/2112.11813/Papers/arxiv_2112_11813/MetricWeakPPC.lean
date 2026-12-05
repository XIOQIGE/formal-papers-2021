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

public import Papers.arxiv_2112_11813.Definitions

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Papers.arxiv_2112_11813.GcdSumBound
import Papers.arxiv_2112_11813.ProbabilisticPPC

/-!
# Metric Weak Poissonian Pair Correlations

This module formalizes the metric weak zero-one law for $\beta$-Poissonian pair correlations
($0 < \beta < 1$) of dilated strictly increasing integer sequences $(a_n x)_{n \ge 1}$ from
Hauke and Zafeiropoulos, *Weak Poissonian Correlations* (`arXiv:2112.11813`):

1. **Expectation formula**: for $0 \le s$, $N \ge 1$, and $s / N^\beta \le 1 / 2$, the average of
   $R_2(\beta; s, N, x)$ over $x \in [0, 1]$ equals $2 (N - 1) s / N$.
2. **Variance decay via Parseval and GCD sums**: for $0 < \beta < 1$, $s > 0$, and
   $\varepsilon = (1 - \beta) / 2$, the $L^2$ deviation of $R_2(\beta; s, N, x)$ from
   $2 (N - 1) s / N$ over $[0, 1]$ is bounded by $C N^{-\varepsilon}$ for all $N \ge 1$.
3. **Metric weak zero-one law**: for every strictly increasing sequence $a : \mathbb{N} \to
   \mathbb{N}$ and every $0 < \beta < 1$, the dilated sequence $(a_n x)_{n \in \mathbb{N}}$ has
   $\beta$-PPC for Lebesgue-almost every $x \in [0, 1]$ (and hence for Lebesgue-almost every
   $x \in \mathbb{R}$ by $1$-periodicity).

## Main declarations

- `Papers.arxiv_2112_11813.integral_pairCorr_linear`: exact mean of
  $x \mapsto R_2(\beta; s, N, x)$ on $[0, 1]$ when $s / N^\beta \le 1 / 2$.
- `Papers.arxiv_2112_11813.integral_pairCorr_sub_mean_sq_le`: variance bound
  $\int_0^1 (R_2(\beta; s, N, x) - 2(N - 1)s / N)^2\,dx \le C N^{-(1 - \beta)/2}$ for all
  $N \ge 1$.
- `Papers.arxiv_2112_11813.ae_hasBetaPPC_mul`: almost-sure $\beta$-PPC of
  $(a_n x)_{n \in \mathbb{N}}$ on $[0, 1]$ for every strictly increasing $a : \mathbb{N} \to
  \mathbb{N}$ and $0 < \beta < 1$.
- `Papers.arxiv_2112_11813.ae_hasBetaPPC_mul_ae`: full-line Lebesgue almost-everywhere corollary
  obtained by $1$-periodicity.

## Source correspondence

Formalized from `main.tex` (`arXiv:2112.11813`):

- Section 8, expectation identity (line 800): `Papers.arxiv_2112_11813.integral_pairCorr_linear`.
- Section 8, Lemma 13 and equation `\label{parseval}` (lines 802–828):
  `Papers.arxiv_2112_11813.integral_pairCorr_sub_mean_sq_le`.
- Section 1.2 (Theorem 6 `\label{weak01law}`, lines 222–224) and Section 8 (lines 794–837):
  `Papers.arxiv_2112_11813.ae_hasBetaPPC_mul`, `Papers.arxiv_2112_11813.ae_hasBetaPPC_mul_ae`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset MeasureTheory Real
open scoped BigOperators ENNReal Interval

namespace Papers.arxiv_2112_11813

/-! ### 1. Periodic Indicator Integrals and Expectation of $R_2(\beta; s, N, x)$ -/

private def indBall (δ x : ℝ) : ℝ :=
  if Real.distInt x ≤ δ then 1 else 0

private lemma indBall_periodic (δ : ℝ) : Function.Periodic (indBall δ) 1 := fun x ↦ by
  simp only [indBall, Real.distInt_add_one]

private lemma indBall_neg (δ x : ℝ) : indBall δ (-x) = indBall δ x := by
  simp only [indBall]
  have h : Real.distInt (-x) = Real.distInt x := by
    simpa only [zero_sub, sub_zero] using Real.distInt_sub_comm 0 x
  rw [h]

private lemma measurable_indBall (δ : ℝ) : Measurable (indBall δ) :=
  Measurable.ite (Real.continuous_distInt.measurable measurableSet_Iic)
    measurable_const measurable_const

private lemma intervalIntegrable_indBall (δ a b : ℝ) :
    IntervalIntegrable (indBall δ) volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := 1) (by simp)
    (measurable_indBall δ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; simp only [indBall]; split_ifs <;> norm_num)

private lemma intervalIntegral_periodic_comp_int_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf_per : Function.Periodic f 1)
    (hf_int : ∀ a b, IntervalIntegrable f volume a b) {m : ℤ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, f ((m : ℝ) * x) = ∫ u in (0 : ℝ)..1, f u := by
  have hm_r : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  rw [intervalIntegral.integral_comp_mul_left f hm_r, mul_zero, mul_one]
  have hper := hf_per.intervalIntegral_add_zsmul_eq m 0 hf_int
  simp only [zero_add, zsmul_eq_mul, mul_one] at hper
  rw [hper, ← Int.cast_smul_eq_zsmul ℝ m, inv_smul_smul₀ hm_r]

private lemma intervalIntegral_indBall {δ : ℝ} (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1, indBall δ x = 2 * δ := by
  rcases eq_or_lt_of_le hδh with rfl | hδ_lt
  · have h1 : ∀ x : ℝ, indBall (1 / 2) x = 1 := fun x ↦ by
      simp only [indBall, Real.distInt_le_half, ↓reduceIte]
    simp_rw [h1]; simp
  · have hshift : ∫ x in (0 : ℝ)..1, indBall δ x = ∫ x in (-1 / 2 : ℝ)..(1 / 2), indBall δ x := by
      have h := (indBall_periodic δ).intervalIntegral_add_eq 0 (-1 / 2)
      simpa only [zero_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h
    rw [hshift, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    have hcongr : Set.EqOn (indBall δ) ((Set.Icc (-δ) δ).indicator (fun _ ↦ (1 : ℝ)))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
      intro x hx
      simp only [indBall, Set.indicator_apply, Set.mem_Icc,
        distInt_le_iff_signedDistModOne_mem_Icc, signedDistModOne_eq_self_of_mem_Ioc hx]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, mul_one,
      Set.inter_eq_right.mpr (Set.Icc_subset_Ioc (by linarith) hδ_lt.le),
      Real.volume_real_Icc_of_le (by linarith)]
    ring

private lemma card_offDiag_Icc (N : ℕ) :
    ((((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 ≠ p.2)).card : ℝ) =
      (N : ℝ) * ((N : ℝ) - 1) := by
  have hdiag : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 = p.2)).card = N := by
    have hbij : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 = p.2)).card =
        (Finset.Icc 1 N).card :=
      Finset.card_bij (fun p _ ↦ p.1)
        (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans
          (h.trans (Finset.mem_filter.mp hp₂).2)))
        (fun i hi ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
    simpa [Nat.card_Icc] using hbij
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)) (p := fun p ↦ p.1 = p.2)
  rw [Finset.card_product, Nat.card_Icc, hdiag] at hpart
  simp only [Nat.add_sub_cancel] at hpart
  change N + (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 ≠ p.2)).card =
    N * N at hpart
  have hle : N ≤ N * N := Nat.le_mul_self N
  have hcard : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 ≠ p.2)).card =
      N * N - N := by omega
  rw [hcard, Nat.cast_sub hle, Nat.cast_mul]; ring

/-- Expectation of the dilated pair correlation function $R_2(\beta; s, N, x)$ over $x \in [0, 1]$:
for any strictly increasing sequence $a : \mathbb{N} \to \mathbb{N}$, $s \ge 0$, $N \ge 1$, and
$s / N^\beta \le 1 / 2$, the integral equals $2 (N - 1) s / N$. -/
theorem integral_pairCorr_linear {a : ℕ → ℕ} (ha : StrictMono a) {β s : ℝ} (hs : 0 ≤ s)
    {N : ℕ} (hN : 1 ≤ N) (hsN : s / (N : ℝ) ^ β ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1, pairCorr (fun n ↦ (a n : ℝ) * x) β s N =
      2 * ((N : ℝ) - 1) * s / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  let δ : ℝ := s / (N : ℝ) ^ β
  have hδ0 : 0 ≤ δ := div_nonneg hs hNb.le
  let S : Finset (ℕ × ℕ) := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 ≠ p.2)
  have hfun : ∀ x : ℝ, pairCorr (fun n ↦ (a n : ℝ) * x) β s N =
      (∑ p ∈ S, indBall δ ((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * x)) / (N : ℝ) ^ (2 - β) := by
    intro x
    rw [pairCorr_eq_sum _ β s hN]; congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [indBall, δ, Int.cast_sub, Int.cast_natCast, sub_mul]
  simp_rw [hfun]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum]
  · have hterm : ∀ p ∈ S,
        ∫ x in (0 : ℝ)..1, indBall δ ((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * x) = 2 * δ := by
      intro p hp
      have hne : (a p.1 : ℤ) - (a p.2 : ℤ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast fun h ↦ (Finset.mem_filter.mp hp).2 (ha.injective h))
      rw [intervalIntegral_periodic_comp_int_mul (indBall_periodic δ)
        (intervalIntegrable_indBall δ) hne, intervalIntegral_indBall hδ0 hsN]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_offDiag_Icc N]
    have hpow : (N : ℝ) ^ (2 - β) * (N : ℝ) ^ β = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_two]
    calc ((N : ℝ) * ((N : ℝ) - 1) * (2 * δ)) / (N : ℝ) ^ (2 - β)
        = (2 * (N : ℝ) * ((N : ℝ) - 1) * s) / ((N : ℝ) ^ (2 - β) * (N : ℝ) ^ β) := by
            simp only [δ]; ring
      _ = (2 * (N : ℝ) * ((N : ℝ) - 1) * s) / (N : ℝ) ^ 2 := by rw [hpow]
      _ = 2 * ((N : ℝ) - 1) * s / (N : ℝ) := by field_simp [hNpos.ne']
  · intro p hp
    have hne_z : (a p.1 : ℤ) - (a p.2 : ℤ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne fun h ↦ (Finset.mem_filter.mp hp).2 (ha.injective h))
    set c : ℝ := (((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ)
    have hne : c ≠ 0 := Int.cast_ne_zero.mpr hne_z
    simpa only [zero_div, div_self hne] using
      (intervalIntegrable_indBall δ 0 c).comp_mul_left (c := c)

/-! ### 2. Fourier Expansion, Parseval Identity, and Variance Bound -/

private def centeredBall (δ x : ℝ) : ℝ :=
  indBall δ x - 2 * δ

private lemma centeredBall_periodic (δ : ℝ) : Function.Periodic (centeredBall δ) 1 := fun x ↦ by
  simp only [centeredBall, indBall_periodic δ x]

private lemma centeredBall_neg (δ x : ℝ) : centeredBall δ (-x) = centeredBall δ x := by
  simp only [centeredBall, indBall_neg]

private lemma measurable_centeredBall (δ : ℝ) : Measurable (centeredBall δ) :=
  (measurable_indBall δ).sub measurable_const

private lemma abs_centeredBall_le (δ x : ℝ) : |centeredBall δ x| ≤ 1 + 2 * |δ| := by
  calc |centeredBall δ x| ≤ |indBall δ x| + |2 * δ| := abs_sub _ _
    _ ≤ 1 + 2 * |δ| := by
        gcongr
        · simp only [indBall]; split_ifs <;> norm_num
        · rw [abs_mul, abs_of_nonneg zero_le_two]

private lemma norm_exp_neg_two_pi_I (k : ℤ) (x : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)))‖ = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) =
      ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma intervalIntegral_exp_neg_two_pi_I_int (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have heq : (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)))) =
        fun x : ℝ ↦ Complex.exp ((-(2 * Real.pi * Complex.I * (k : ℂ))) * (x : ℂ)) := by
      ext x; congr 1; ring
    rw [heq, _root_.integral_exp_mul_complex hc]
    have hexp1 : Complex.exp ((-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) * (1 : ℝ)) = 1 := by
      rw [Complex.ofReal_one, mul_one,
        show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp1, sub_self, zero_div]

private lemma fourierCoeffOn_zero_one_eq (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeffOn zero_lt_one f k =
      ∫ x in (0 : ℝ)..1,
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * f x := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  congr 2; push_cast; ring

private lemma periodic_exp_mul (k : ℤ) {g : ℝ → ℂ} (hg : Function.Periodic g 1) :
    Function.Periodic (fun x : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * g x) 1 := by
  intro x; dsimp only
  rw [hg x]; congr 1
  rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, neg_add, Complex.exp_add]
  have h1 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) = 1 := by
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) =
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  rw [h1, mul_one]

private lemma intervalIntegrable_exp_mul_centeredBall (δ : ℝ) (k : ℤ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (centeredBall δ x : ℂ))
      volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1 + 2 * |δ|) (by simp) ?_
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((Complex.continuous_exp.comp (by fun_prop)).measurable.mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_centeredBall δ))).aestronglyMeasurable
  · rw [norm_mul, norm_exp_neg_two_pi_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_centeredBall_le δ x

private lemma fourierCoeffOn_centeredBall {δ : ℝ} (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 2) (k : ℤ) :
    fourierCoeffOn zero_lt_one (fun x ↦ (centeredBall δ x : ℂ)) k =
      if k = 0 then 0 else (indicatorFourierCoeff δ k : ℂ) := by
  rw [fourierCoeffOn_zero_one_eq]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul,
      centeredBall, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have h1 : IntervalIntegrable (fun x : ℝ ↦ (indBall δ x : ℂ)) volume 0 1 := by
      rw [intervalIntegrable_iff]
      exact Measure.integrableOn_of_bounded (M := 1) (by simp)
        (Complex.continuous_ofReal.measurable.comp (measurable_indBall δ)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]; simp only [indBall]; split_ifs <;> norm_num)
    rw [intervalIntegral.integral_sub h1 intervalIntegrable_const,
      intervalIntegral.integral_ofReal, intervalIntegral_indBall hδ0 hδh]
    simp
  · have hconst : ∫ x in (0 : ℝ)..1,
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((2 * δ : ℝ) : ℂ) = 0 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral_exp_neg_two_pi_I_int k,
        ite_eq_right hk, zero_mul]
    have hsplit : ∫ x in (0 : ℝ)..1,
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (centeredBall δ x : ℂ) =
      ∫ x in (0 : ℝ)..1,
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (indBall δ x : ℂ) := by
      have heq : ∀ x : ℝ,
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (centeredBall δ x : ℂ) =
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (indBall δ x : ℂ) -
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((2 * δ : ℝ) : ℂ) :=
        fun x ↦ by simp only [centeredBall, Complex.ofReal_sub, mul_sub]
      simp_rw [heq]
      have h1 : IntervalIntegrable (fun x : ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (indBall δ x : ℂ))
          volume 0 1 := by
        rw [intervalIntegrable_iff]
        refine Measure.integrableOn_of_bounded (M := 1) (by simp)
          (((Complex.continuous_exp.comp (by fun_prop)).measurable.mul
            (Complex.continuous_ofReal.measurable.comp
              (measurable_indBall δ))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, norm_exp_neg_two_pi_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        simp only [indBall]; split_ifs <;> norm_num
      have h2 : IntervalIntegrable (fun x : ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * ((2 * δ : ℝ) : ℂ))
          volume 0 1 :=
        ((Complex.continuous_exp.comp (by fun_prop)).mul continuous_const).intervalIntegrable 0 1
      rw [intervalIntegral.integral_sub h1 h2, hconst, sub_zero]
    rw [hsplit]
    rcases eq_or_lt_of_le hδh with rfl | hδ_lt
    · have hind1 : ∀ x : ℝ, (indBall (1 / 2) x : ℂ) = 1 := fun x ↦ by
        simp only [indBall, Real.distInt_le_half, ↓reduceIte, Complex.ofReal_one]
      simp_rw [hind1, mul_one]
      rw [intervalIntegral_exp_neg_two_pi_I_int k, ite_eq_right hk,
        indicatorFourierCoeff_of_ne_zero _ hk]
      have hsin : Real.sin (2 * Real.pi * (k : ℝ) * (1 / 2)) = 0 := by
        rw [show 2 * Real.pi * (k : ℝ) * (1 / 2) = (k : ℝ) * Real.pi by ring]
        exact Real.sin_int_mul_pi k
      rw [hsin, zero_div, Complex.ofReal_zero]
    · have hper : Function.Periodic (fun x : ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (indBall δ x : ℂ)) 1 :=
        periodic_exp_mul k (fun x ↦ by simp only [indBall_periodic δ x])
      have hshift := hper.intervalIntegral_add_eq 0 (-1 / 2)
      simp only [zero_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hshift
      rw [hshift, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      have hcongr : Set.EqOn
          (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) *
            (indBall δ x : ℂ))
          ((Set.Icc (-δ) δ).indicator fun x : ℝ ↦
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))))
          (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
        intro x hx
        simp only [indBall, Set.indicator_apply, Set.mem_Icc,
          distInt_le_iff_signedDistModOne_mem_Icc, signedDistModOne_eq_self_of_mem_Ioc hx]
        split_ifs <;> simp
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr (Set.Icc_subset_Ioc (by linarith) hδ_lt.le),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
      have hc : -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
      have heq : (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)))) =
          fun x : ℝ ↦ Complex.exp ((-(2 * Real.pi * Complex.I * (k : ℂ))) * (x : ℂ)) := by
        ext x; congr 1; ring
      rw [heq, _root_.integral_exp_mul_complex hc, indicatorFourierCoeff_of_ne_zero δ hk]
      set θ : ℝ := 2 * Real.pi * (k : ℝ) * δ
      have h1 : (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) * (δ : ℂ) =
          ((-θ : ℝ) : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
      have h2 : (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))) * ((-δ : ℝ) : ℂ) =
          (θ : ℂ) * Complex.I := by simp only [θ]; push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      have hnum : ((Real.cos θ : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * Complex.I) -
          ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
          -(2 * (Real.sin θ : ℂ) * Complex.I) := by push_cast; ring
      rw [hnum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hk_c : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      field_simp [hpi, hk_c, Complex.I_ne_zero]

private lemma fourierCoeffOn_centeredBall_mul {δ : ℝ} (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 2)
    {m : ℕ} (hm : 0 < m) (k : ℤ) :
    fourierCoeffOn zero_lt_one (fun x ↦ (centeredBall δ ((m : ℝ) * x) : ℂ)) k =
      if k ≠ 0 ∧ (m : ℤ) ∣ k then (indicatorFourierCoeff δ (k / (m : ℤ)) : ℂ) else 0 := by
  have hm_z : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hdiv : (m : ℤ) ∣ k
  · obtain ⟨j, rfl⟩ := hdiv
    have hmul_eq :
        fourierCoeffOn zero_lt_one (fun x ↦ (centeredBall δ ((m : ℝ) * x) : ℂ)) ((m : ℤ) * j) =
        fourierCoeffOn zero_lt_one (fun u ↦ (centeredBall δ u : ℂ)) j := by
      rw [fourierCoeffOn_zero_one_eq, fourierCoeffOn_zero_one_eq]
      let F : ℝ → ℂ := fun u ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (u : ℂ))) * (centeredBall δ u : ℂ)
      have hF_eq : ∀ x : ℝ,
          Complex.exp (-(2 * Real.pi * Complex.I * (((m : ℤ) * j : ℤ) : ℂ) * (x : ℂ))) *
            (centeredBall δ ((m : ℝ) * x) : ℂ) = F (((m : ℤ) : ℝ) * x) := fun x ↦ by
        dsimp [F]; congr 2; push_cast; ring
      simp_rw [hF_eq]
      exact intervalIntegral_periodic_comp_int_mul
        (periodic_exp_mul j (fun x ↦ by simp only [centeredBall_periodic δ x]))
        (intervalIntegrable_exp_mul_centeredBall δ j) hm_z
    rw [hmul_eq, fourierCoeffOn_centeredBall hδ0 hδh j]
    by_cases hj : j = 0
    · subst hj; simp
    · have hmj : (m : ℤ) * j ≠ 0 := mul_ne_zero hm_z hj
      rw [ite_eq_right hj, ite_eq_left ⟨hmj, dvd_mul_right _ _⟩, Int.mul_ediv_cancel_left j hm_z]
  · rw [ite_eq_right (fun h ↦ hdiv h.2), fourierCoeffOn_zero_one_eq]
    let g : ℝ → ℂ := fun x ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) *
        (centeredBall δ ((m : ℝ) * x) : ℂ)
    have hg_per : Function.Periodic g 1 := by
      have hcm : Function.Periodic (fun x : ℝ ↦ (centeredBall δ ((m : ℝ) * x) : ℂ)) 1 :=
        fun x ↦ by
          dsimp only
          have hp := (centeredBall_periodic δ).nat_mul m ((m : ℝ) * x)
          rw [mul_add, mul_one, show ((m : ℝ) * x) + (m : ℝ) = ((m : ℝ) * x) + m * (1 : ℝ) by ring]
          exact congrArg Complex.ofReal hp
      exact periodic_exp_mul k hcm
    let c : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)))
    have hg_shift : ∀ x : ℝ, g (x + 1 / (m : ℝ)) = c * g x := fun x ↦ by
      dsimp [g, c]
      have harg : (m : ℝ) * (x + 1 / (m : ℝ)) = (m : ℝ) * x + 1 := by field_simp [hm_r]
      rw [harg, centeredBall_periodic δ ((m : ℝ) * x), ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hm_r]; ring
    have hI : ∫ x in (0 : ℝ)..1, g x = c * ∫ x in (0 : ℝ)..1, g x := by
      have h1 := hg_per.intervalIntegral_add_eq 0 (1 / (m : ℝ))
      simp only [zero_add] at h1
      have h2 : ∫ x in (1 / (m : ℝ))..(1 + 1 / (m : ℝ)), g x =
          ∫ x in (0 : ℝ)..1, g (x + 1 / (m : ℝ)) := by
        simpa only [zero_add] using
          (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1) g (1 / (m : ℝ))).symm
      conv_lhs => rw [h1, add_comm (1 / (m : ℝ)) 1, h2]
      simp_rw [hg_shift, intervalIntegral.integral_const_mul]
    have hc_ne : c ≠ 1 := by
      intro hc1
      rw [Complex.exp_eq_one_iff] at hc1
      obtain ⟨q, hq⟩ := hc1
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hkm : -(k : ℂ) = (q : ℂ) * (m : ℂ) := by
        rw [← neg_div] at hq
        have h' : -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) =
            (q : ℂ) * (2 * Real.pi * Complex.I) * (m : ℂ) := (div_eq_iff hmc).mp hq
        have h'' : (2 * (Real.pi : ℂ) * Complex.I) * (-(k : ℂ)) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((q : ℂ) * (m : ℂ)) := by linear_combination h'
        exact mul_left_cancel₀ h2pi h''
      have hkm_z : -k = q * (m : ℤ) := by exact_mod_cast hkm
      exact hdiv ⟨-q, by linarith⟩
    have hmul0 : (1 - c) * ∫ x in (0 : ℝ)..1, g x = 0 := by linear_combination hI
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hc_ne.symm)

private lemma pairCorr_sub_mean_eq_sum_pos {a : ℕ → ℕ} (ha : StrictMono a) (β s : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    let S_lt : Finset (ℕ × ℕ) :=
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 < p.2)
    let M_N : Finset ℕ := S_lt.image (fun p ↦ a p.2 - a p.1)
    let rPos : ℕ → ℕ := fun m ↦ (S_lt.filter (fun p ↦ a p.2 - a p.1 = m)).card
    pairCorr (fun n ↦ (a n : ℝ) * x) β s N - 2 * ((N : ℝ) - 1) * s / (N : ℝ) =
      (2 / (N : ℝ) ^ (2 - β)) *
        ∑ m ∈ M_N, (rPos m : ℝ) * centeredBall (s / (N : ℝ) ^ β) ((m : ℝ) * x) := by
  intro S_lt M_N rPos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let δ : ℝ := s / (N : ℝ) ^ β
  let S_off : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 ≠ p.2)
  let S_gt : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.2 < p.1)
  have hsplit : S_off = S_lt ∪ S_gt := by
    ext p; simp only [S_off, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hp, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
      fun h ↦ h.elim (fun ⟨hp, hlt⟩ ↦ ⟨hp, hlt.ne⟩) (fun ⟨hp, hgt⟩ ↦ ⟨hp, hgt.ne'⟩)⟩
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hswap_sum :
      ∑ p ∈ S_gt, centeredBall δ ((a p.1 : ℝ) * x - (a p.2 : ℝ) * x) =
      ∑ p ∈ S_lt, centeredBall δ ((a p.1 : ℝ) * x - (a p.2 : ℝ) * x) := by
    refine Finset.sum_nbij' Prod.swap Prod.swap
      (fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
    dsimp only [Prod.swap]
    rw [show (a p.2 : ℝ) * x - (a p.1 : ℝ) * x = -((a p.1 : ℝ) * x - (a p.2 : ℝ) * x) by ring,
      centeredBall_neg]
  have hS_off_sum :
      ∑ p ∈ S_off, centeredBall δ ((a p.1 : ℝ) * x - (a p.2 : ℝ) * x) =
      2 * ∑ p ∈ S_lt, centeredBall δ (((a p.2 - a p.1 : ℕ) : ℝ) * x) := by
    rw [hsplit, Finset.sum_union hdisj, hswap_sum, ← two_mul]
    congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlt : a p.1 < a p.2 := ha (Finset.mem_filter.mp hp).2
    rw [Nat.cast_sub hlt.le, sub_mul,
      show (a p.2 : ℝ) * x - (a p.1 : ℝ) * x = -((a p.1 : ℝ) * x - (a p.2 : ℝ) * x) by ring,
      centeredBall_neg]
  have hfiber :
      ∑ p ∈ S_lt, centeredBall δ (((a p.2 - a p.1 : ℕ) : ℝ) * x) =
      ∑ m ∈ M_N, (rPos m : ℝ) * centeredBall δ ((m : ℝ) * x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S_lt) (t := M_N) (g := fun p ↦ a p.2 - a p.1)
      (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcongr : ∀ p ∈ S_lt.filter (fun p ↦ a p.2 - a p.1 = m),
        centeredBall δ (((a p.2 - a p.1 : ℕ) : ℝ) * x) = centeredBall δ ((m : ℝ) * x) :=
      fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hlhs :
      pairCorr (fun n ↦ (a n : ℝ) * x) β s N - 2 * ((N : ℝ) - 1) * s / (N : ℝ) =
      (∑ p ∈ S_off, centeredBall δ ((a p.1 : ℝ) * x - (a p.2 : ℝ) * x)) / (N : ℝ) ^ (2 - β) := by
    rw [pairCorr_eq_sum _ β s hN]
    have hpow : (N : ℝ) ^ (2 - β) * (N : ℝ) ^ β = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_two]
    have hmean_eq : 2 * ((N : ℝ) - 1) * s / (N : ℝ) =
        ((S_off.card : ℝ) * (2 * δ)) / (N : ℝ) ^ (2 - β) := by
      rw [card_offDiag_Icc N]
      calc 2 * ((N : ℝ) - 1) * s / (N : ℝ)
          = (2 * (N : ℝ) * ((N : ℝ) - 1) * s) / (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
        _ = (2 * (N : ℝ) * ((N : ℝ) - 1) * s) / ((N : ℝ) ^ (2 - β) * (N : ℝ) ^ β) := by rw [hpow]
        _ = ((N : ℝ) * ((N : ℝ) - 1) * (2 * δ)) / (N : ℝ) ^ (2 - β) := by simp only [δ]; ring
    rw [hmean_eq, ← sub_div]; congr 1
    simp only [centeredBall, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
  rw [hlhs, hS_off_sum, hfiber]; ring

private lemma sum_rPos_sq_le {a : ℕ → ℕ} (ha : StrictMono a) (N : ℕ) :
    let S_lt : Finset (ℕ × ℕ) :=
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 < p.2)
    let M_N : Finset ℕ := S_lt.image (fun p ↦ a p.2 - a p.1)
    let rPos : ℕ → ℕ := fun m ↦ (S_lt.filter (fun p ↦ a p.2 - a p.1 = m)).card
    ∑ m ∈ M_N, (rPos m : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
  intro S_lt M_N rPos
  let Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (S_lt ×ˢ S_lt).filter (fun pq ↦ a pq.1.2 - a pq.1.1 = a pq.2.2 - a pq.2.1)
  have hsum_nat : ∑ m ∈ M_N, (rPos m) ^ 2 = Q.card := by
    have hsq (m : ℕ) : (rPos m) ^ 2 =
        (Q.filter (fun pq ↦ a pq.1.2 - a pq.1.1 = m)).card := by
      rw [sq, ← Finset.card_product]
      congr 1; ext pq
      simp only [Finset.mem_product, Finset.mem_filter, Q]
      exact ⟨fun ⟨⟨h1, hm1⟩, ⟨h2, hm2⟩⟩ ↦ ⟨⟨⟨h1, h2⟩, hm1.trans hm2.symm⟩, hm1⟩,
        fun ⟨⟨⟨h1, h2⟩, heq⟩, hm1⟩ ↦ ⟨⟨h1, hm1⟩, ⟨h2, heq.symm.trans hm1⟩⟩⟩
    simp_rw [hsq]
    rw [← Finset.card_biUnion]
    · congr 1; ext pq
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Q, M_N]
      exact ⟨fun ⟨_, _, hpq, _⟩ ↦ hpq, fun hpq ↦ ⟨a pq.1.2 - a pq.1.1,
        ⟨pq.1, (Finset.mem_product.mp hpq.1).1, rfl⟩, hpq, rfl⟩⟩
    · intro m₁ _ m₂ _ hne
      exact Finset.disjoint_left.mpr fun pq h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hQ_le : Q.card ≤ N ^ 3 := by
    let T : Finset (ℕ × (ℕ × ℕ)) := Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
    have hT_card : T.card = N ^ 3 := by
      simp only [T, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]; ring
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn (fun pq ↦ (pq.1.1, (pq.1.2, pq.2.1))) ?_ ?_
    · intro pq hpq
      simp only [Finset.mem_coe, Q, S_lt, Finset.mem_filter, Finset.mem_product] at hpq
      simp only [Finset.mem_coe, T, Finset.mem_product]
      exact ⟨hpq.1.1.1.1, hpq.1.1.1.2, hpq.1.2.1.1⟩
    · intro pq₁ hpq₁ pq₂ hpq₂ h
      simp only [Finset.mem_coe, Q, S_lt, Finset.mem_filter, Finset.mem_product] at hpq₁ hpq₂
      have h11 : pq₁.1.1 = pq₂.1.1 := congrArg (fun z : ℕ × (ℕ × ℕ) ↦ z.1) h
      have h12 : pq₁.1.2 = pq₂.1.2 := congrArg (fun z : ℕ × (ℕ × ℕ) ↦ z.2.1) h
      have h21 : pq₁.2.1 = pq₂.2.1 := congrArg (fun z : ℕ × (ℕ × ℕ) ↦ z.2.2) h
      have ha1 : a pq₁.1.1 < a pq₁.1.2 := ha hpq₁.1.1.2
      have ha2 : a pq₁.2.1 < a pq₁.2.2 := ha hpq₁.1.2.2
      have ha2' : a pq₂.2.1 < a pq₂.2.2 := ha hpq₂.1.2.2
      have ha_eq : a pq₁.2.2 = a pq₂.2.2 := by
        have hdiff : a pq₁.2.2 - a pq₁.2.1 = a pq₂.2.2 - a pq₂.2.1 := by
          rw [← hpq₁.2, h11, h12, hpq₂.2]
        rw [h21] at hdiff ha2; omega
      have h22 : pq₁.2.2 = pq₂.2.2 := ha.injective ha_eq
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  have hcast : ∑ m ∈ M_N, (rPos m : ℝ) ^ 2 = (Q.card : ℝ) := by
    rw [← hsum_nat]; push_cast; rfl
  rw [hcast]; exact_mod_cast hQ_le

private lemma summable_and_tsum_fourierCoeff_gcd (δ : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    let G : ℤ → ℝ := fun k ↦
      if k ≠ 0 ∧ (m : ℤ) ∣ k ∧ (n : ℤ) ∣ k then
        |indicatorFourierCoeff δ (k / (m : ℤ)) * indicatorFourierCoeff δ (k / (n : ℤ))|
      else 0
    Summable G ∧
      ∑' k : ℤ, G k =
        2 * ∑' t : ℕ,
          |indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * ((n / Nat.gcd m n : ℕ) : ℤ)) *
            indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * ((m / Nat.gcd m n : ℕ) : ℤ))| := by
  intro G
  set g : ℕ := Nat.gcd m n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  set L : ℕ := Nat.lcm m n
  have hL : 0 < L := Nat.lcm_pos hm hn
  have hL_z : (L : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  set m' : ℕ := m / g
  set n' : ℕ := n / g
  have hL_m : L = m * n' := by
    have h3 : g * L = g * (m * n') := calc
      g * L = m * n := Nat.gcd_mul_lcm m n
      _ = m * (g * n') := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]
      _ = g * (m * n') := by ring
    exact Nat.eq_of_mul_eq_mul_left hg h3
  have hL_n : L = n * m' := by
    have h3 : g * L = g * (n * m') := calc
      g * L = m * n := Nat.gcd_mul_lcm m n
      _ = (g * m') * n := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]
      _ = g * (n * m') := by ring
    exact Nat.eq_of_mul_eq_mul_left hg h3
  let ψ : ℤ → ℤ := fun q ↦ q * (L : ℤ)
  have hψ_inj : Function.Injective ψ := mul_left_injective₀ hL_z
  have hsupp : ∀ k ∉ Set.range ψ, G k = 0 := by
    intro k hk
    dsimp [G]; rw [ite_eq_right]; rintro ⟨_, hmk, hnk⟩
    have hLk_nat : L ∣ k.natAbs :=
      Nat.lcm_dvd (Int.natCast_dvd.mp hmk) (Int.natCast_dvd.mp hnk)
    obtain ⟨q, hq⟩ := Int.natCast_dvd.mpr hLk_nat
    exact hk ⟨q, by dsimp [ψ]; linarith⟩
  let f : ℕ → ℝ := fun t ↦
    |indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (n' : ℤ)) *
      indicatorFourierCoeff δ (((t + 1 : ℕ) : ℤ) * (m' : ℤ))|
  have hf_sum : Summable f := summable_indicatorFourierCoeff_gcd_prod δ hm hn
  have hG_psi_nz (q : ℤ) (hq : q ≠ 0) :
      G (ψ q) = |indicatorFourierCoeff δ (q * (n' : ℤ)) *
        indicatorFourierCoeff δ (q * (m' : ℤ))| := by
    have h1 : ψ q = (m : ℤ) * (q * (n' : ℤ)) := by
      dsimp only [ψ]; rw [hL_m, Nat.cast_mul]; ring
    have h2 : ψ q = (n : ℤ) * (q * (m' : ℤ)) := by
      dsimp only [ψ]; rw [hL_n, Nat.cast_mul]; ring
    have hψ_ne : ψ q ≠ 0 := mul_ne_zero hq hL_z
    have hm_z : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hn_z : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hk_m : ψ q / (m : ℤ) = q * (n' : ℤ) := by
      rw [h1, Int.mul_ediv_cancel_left _ hm_z]
    have hk_n : ψ q / (n : ℤ) = q * (m' : ℤ) := by
      rw [h2, Int.mul_ediv_cancel_left _ hn_z]
    dsimp only [G]
    rw [ite_eq_left ⟨hψ_ne, ⟨_, h1⟩, ⟨_, h2⟩⟩, hk_m, hk_n]
  have hG_nat_succ (t : ℕ) : G (ψ ((t + 1 : ℕ) : ℤ)) = f t :=
    hG_psi_nz ((t + 1 : ℕ) : ℤ) (by positivity)
  have hG_neg (t : ℕ) : G (ψ (-((t : ℤ) + 1))) = f t := by
    have hne : -((t : ℤ) + 1) ≠ 0 := by omega
    rw [hG_psi_nz _ hne]
    dsimp only [f]
    have harg1 : -((t : ℤ) + 1) * (n' : ℤ) = -(((t + 1 : ℕ) : ℤ) * (n' : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    have harg2 : -((t : ℤ) + 1) * (m' : ℤ) = -(((t + 1 : ℕ) : ℤ) * (m' : ℤ)) := by
      rw [Nat.cast_add, Nat.cast_one]; ring
    rw [harg1, harg2, indicatorFourierCoeff_neg, indicatorFourierCoeff_neg]
  have hsum_nat : Summable (fun t : ℕ ↦ G (ψ (t : ℤ))) := by
    rw [← summable_nat_add_iff 1]
    exact hf_sum.congr fun t ↦ (hG_nat_succ t).symm
  have hsum_neg : Summable (fun t : ℕ ↦ G (ψ (-((t : ℤ) + 1)))) :=
    hf_sum.congr fun t ↦ (hG_neg t).symm
  have hsum_comp : Summable (fun q : ℤ ↦ G (ψ q)) :=
    Summable.of_nat_of_neg_add_one hsum_nat hsum_neg
  have hsum_G : Summable G := (hψ_inj.summable_iff hsupp).mp hsum_comp
  have htsum_nat : ∑' t : ℕ, G (ψ (t : ℤ)) = ∑' t : ℕ, f t := by
    rw [hsum_nat.tsum_eq_zero_add]
    have h0 : G (ψ ((0 : ℕ) : ℤ)) = 0 := by simp [G, ψ]
    rw [h0, zero_add]
    exact tsum_congr fun t ↦ hG_nat_succ t
  have htsum_neg : ∑' t : ℕ, G (ψ (-((t : ℤ) + 1))) = ∑' t : ℕ, f t :=
    tsum_congr fun t ↦ hG_neg t
  have htsum_G : ∑' k : ℤ, G k = 2 * ∑' t : ℕ, f t := by
    have hsupp' : Function.support G ⊆ Set.range ψ := fun k hk ↦ by
      by_contra hnot; exact hk (hsupp k hnot)
    have h1 : ∑' q : ℤ, G (ψ q) = ∑' k : ℤ, G k := hψ_inj.tsum_eq hsupp'
    have h2 : ∑' q : ℤ, G (ψ q) =
        (∑' t : ℕ, G (ψ (t : ℤ))) + ∑' t : ℕ, G (ψ (-((t : ℤ) + 1))) :=
      tsum_of_nat_of_neg_add_one (f := fun q ↦ G (ψ q)) hsum_nat hsum_neg
    rw [← h1, h2, htsum_nat, htsum_neg, two_mul]
  exact ⟨hsum_G, htsum_G⟩

private lemma measurable_pairCorr_mul (a : ℕ → ℕ) (β s : ℝ) (N : ℕ) :
    Measurable (fun x : ℝ ↦ pairCorr (fun n ↦ (a n : ℝ) * x) β s N) := by
  by_cases hN : N = 0
  · subst hN; simp only [pairCorr_zero]; exact measurable_const
  · have hfun : (fun x : ℝ ↦ pairCorr (fun n ↦ (a n : ℝ) * x) β s N) = fun x ↦
        (∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 ≠ p.2),
          if Real.distInt ((a p.1 : ℝ) * x - (a p.2 : ℝ) * x) ≤ s / (N : ℝ) ^ β
            then (1 : ℝ) else 0) / (N : ℝ) ^ (2 - β) :=
      funext fun x ↦ pairCorr_eq_sum _ β s (Nat.pos_of_ne_zero hN)
    rw [hfun]
    refine Measurable.div_const (Finset.measurable_sum _ fun p _ ↦ Measurable.ite ?_
      measurable_const measurable_const) _
    exact (Real.continuous_distInt.comp
      ((continuous_const.mul continuous_id).sub (continuous_const.mul continuous_id))).measurable
      measurableSet_Iic

private lemma pairCorr_le_sq_div (x : ℕ → ℝ) (β s : ℝ) (N : ℕ) :
    pairCorr x β s N ≤ (N : ℝ) ^ 2 / (N : ℝ) ^ (2 - β) := by
  rw [pairCorr_def]; split_ifs with hN
  · subst hN; simp
  · refine div_le_div_of_nonneg_right ?_
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) _).le
    have hcard : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ) ^ β)).card ≤ N ^ 2 :=
      (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product, Nat.card_Icc]; simp [sq])
    exact_mod_cast hcard

private lemma fourierCoeffOn_pairCorr_sub_mean {a : ℕ → ℕ} (ha : StrictMono a)
    {β s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) (hsN : s / (N : ℝ) ^ β ≤ 1 / 2) (k : ℤ) :
    let S_lt : Finset (ℕ × ℕ) :=
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 < p.2)
    let M_N : Finset ℕ := S_lt.image (fun p ↦ a p.2 - a p.1)
    let rPos : ℕ → ℕ := fun m ↦ (S_lt.filter (fun p ↦ a p.2 - a p.1 = m)).card
    fourierCoeffOn zero_lt_one (fun x ↦
        ((pairCorr (fun n ↦ (a n : ℝ) * x) β s N - 2 * ((N : ℝ) - 1) * s / (N : ℝ) : ℝ) : ℂ)) k =
      if k = 0 then 0 else
        (((2 / (N : ℝ) ^ (2 - β)) * ∑ m ∈ M_N,
          if (m : ℤ) ∣ k then
            (rPos m : ℝ) * indicatorFourierCoeff (s / (N : ℝ) ^ β) (k / (m : ℤ))
          else 0 : ℝ) : ℂ) := by
  intro S_lt M_N rPos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let δ : ℝ := s / (N : ℝ) ^ β
  have hδ_pos : 0 < δ := div_pos hs (Real.rpow_pos_of_pos hNpos β)
  have hM_pos : ∀ m ∈ M_N, 0 < m := by
    intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact Nat.sub_pos_of_lt (ha (Finset.mem_filter.mp hp).2)
  have hg_sum : ∀ x : ℝ,
      ((pairCorr (fun n ↦ (a n : ℝ) * x) β s N - 2 * ((N : ℝ) - 1) * s / (N : ℝ) : ℝ) : ℂ) =
      ((2 / (N : ℝ) ^ (2 - β) : ℝ) : ℂ) *
        ∑ m ∈ M_N, (rPos m : ℂ) * (centeredBall δ ((m : ℝ) * x) : ℂ) := fun x ↦ by
    have h := pairCorr_sub_mean_eq_sum_pos ha β s hN x
    dsimp only [S_lt, M_N, rPos, δ] at h ⊢
    rw [h]; push_cast; rfl
  rw [fourierCoeffOn_zero_one_eq]
  simp_rw [hg_sum]
  have hdist : ∀ x : ℝ,
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) *
        (((2 / (N : ℝ) ^ (2 - β) : ℝ) : ℂ) *
          ∑ m ∈ M_N, (rPos m : ℂ) * (centeredBall δ ((m : ℝ) * x) : ℂ)) =
      ((2 / (N : ℝ) ^ (2 - β) : ℝ) : ℂ) *
        ∑ m ∈ M_N, (rPos m : ℂ) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) *
            (centeredBall δ ((m : ℝ) * x) : ℂ)) := fun x ↦ by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hdist]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · have hterm : ∀ m ∈ M_N,
        ∫ x in (0 : ℝ)..1, (rPos m : ℂ) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) *
            (centeredBall δ ((m : ℝ) * x) : ℂ)) =
        (rPos m : ℂ) * (if k ≠ 0 ∧ (m : ℤ) ∣ k
          then (indicatorFourierCoeff δ (k / (m : ℤ)) : ℂ) else 0) := by
      intro m hm
      rw [intervalIntegral.integral_const_mul, ← fourierCoeffOn_zero_one_eq,
        fourierCoeffOn_centeredBall_mul hδ_pos.le hsN (hM_pos m hm) k]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hk
    · subst hk; simp
    · push_cast; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [hk, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> simp [δ]
  · intro m _
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := (rPos m : ℝ) * (1 + 2 * |δ|)) (by simp) ?_
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (measurable_const.mul ((Complex.continuous_exp.comp (by fun_prop)).measurable.mul
        (Complex.continuous_ofReal.measurable.comp ((measurable_centeredBall δ).comp
          (measurable_const.mul measurable_id))))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_exp_neg_two_pi_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      gcongr; exact abs_centeredBall_le δ ((m : ℝ) * x)

private lemma integral_pairCorr_sub_mean_sq_le_of_le_half {a : ℕ → ℕ} (ha : StrictMono a)
    {β s C₁ : ℝ} (hβ1 : β < 1) (hs : 0 < s) (hC₁ : 0 < C₁)
    (hgcd : ∀ (M : Finset ℕ), (∀ m ∈ M, 0 < m) → ∀ (c : ℕ → ℝ), (∀ m ∈ M, 0 ≤ c m) →
      ∑ m ∈ M, ∑ n ∈ M, c m * c n * ((Nat.gcd m n : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ))) ≤
        C₁ * (max (M.card : ℝ) 1) ^ ((1 - β) / 4) * ∑ m ∈ M, (c m) ^ 2)
    {N : ℕ} (hN : 1 ≤ N) (hsN : s / (N : ℝ) ^ β ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1,
      (pairCorr (fun n ↦ (a n : ℝ) * x) β s N - 2 * ((N : ℝ) - 1) * s / (N : ℝ)) ^ 2 ≤
        (80 / Real.pi * C₁ * s) * (N : ℝ) ^ (-((1 - β) / 2)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNb : 0 < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  let δ : ℝ := s / (N : ℝ) ^ β
  have hδ_pos : 0 < δ := div_pos hs hNb
  let S_lt : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 < p.2)
  let M_N : Finset ℕ := S_lt.image (fun p ↦ a p.2 - a p.1)
  let rPos : ℕ → ℕ := fun m ↦ (S_lt.filter (fun p ↦ a p.2 - a p.1 = m)).card
  have hM_pos : ∀ m ∈ M_N, 0 < m := by
    intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact Nat.sub_pos_of_lt (ha (Finset.mem_filter.mp hp).2)
  let g : ℝ → ℝ := fun x ↦
    pairCorr (fun n ↦ (a n : ℝ) * x) β s N - 2 * ((N : ℝ) - 1) * s / (N : ℝ)
  have hg_L2 : MemLp (fun x : ℝ ↦ (g x : ℂ)) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    let B : ℝ := (N : ℝ) ^ 2 / (N : ℝ) ^ (2 - β) + |2 * ((N : ℝ) - 1) * s / (N : ℝ)|
    refine MemLp.of_bound
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_pairCorr_mul a β s N).sub measurable_const)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |g x| ≤ |pairCorr (fun n ↦ (a n : ℝ) * x) β s N| + |2 * ((N : ℝ) - 1) * s / (N : ℝ)| :=
          abs_sub _ _
      _ ≤ B := by
          dsimp only [B]; gcongr
          rw [abs_of_nonneg (pairCorr_nonneg _ _ _ _)]; exact pairCorr_le_sq_div _ _ _ _
  have hparseval := tsum_sq_fourierCoeffOn zero_lt_one hg_L2
  have hparseval_eq : ∫ x in (0 : ℝ)..1, (g x) ^ 2 =
      ∑' k : ℤ, ‖fourierCoeffOn zero_lt_one (fun x ↦ (g x : ℂ)) k‖ ^ 2 := by
    rw [hparseval]
    simp only [sub_zero, inv_one, one_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hfc_eq : ∀ k : ℤ,
      fourierCoeffOn zero_lt_one (fun x ↦ (g x : ℂ)) k =
        if k = 0 then 0 else
          (((2 / (N : ℝ) ^ (2 - β)) * ∑ m ∈ M_N,
            if (m : ℤ) ∣ k then (rPos m : ℝ) * indicatorFourierCoeff δ (k / (m : ℤ))
            else 0 : ℝ) : ℂ) :=
    fun k ↦ fourierCoeffOn_pairCorr_sub_mean ha hs hN hsN k
  let G : ℕ → ℕ → ℤ → ℝ := fun m n k ↦
    if k ≠ 0 ∧ (m : ℤ) ∣ k ∧ (n : ℤ) ∣ k then
      |indicatorFourierCoeff δ (k / (m : ℤ)) * indicatorFourierCoeff δ (k / (n : ℤ))|
    else 0
  have hterm_le : ∀ k : ℤ,
      ‖fourierCoeffOn zero_lt_one (fun x ↦ (g x : ℂ)) k‖ ^ 2 ≤
        (4 / ((N : ℝ) ^ (2 - β)) ^ 2) *
          ∑ m ∈ M_N, ∑ n ∈ M_N, (rPos m : ℝ) * (rPos n : ℝ) * G m n k := by
    intro k
    rw [hfc_eq k]
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦
        mul_nonneg (by positivity) (by simp [G]))
    · rw [ite_eq_right hk, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
      dsimp only [G]
      by_cases hmk : (m : ℤ) ∣ k <;> by_cases hnk : (n : ℤ) ∣ k
      · simp only [hmk, hnk, hk, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        calc (rPos m : ℝ) * indicatorFourierCoeff δ (k / (m : ℤ)) *
              ((rPos n : ℝ) * indicatorFourierCoeff δ (k / (n : ℤ)))
            = (rPos m : ℝ) * (rPos n : ℝ) *
                (indicatorFourierCoeff δ (k / (m : ℤ)) *
                  indicatorFourierCoeff δ (k / (n : ℤ))) := by ring
          _ ≤ (rPos m : ℝ) * (rPos n : ℝ) *
                |indicatorFourierCoeff δ (k / (m : ℤ)) *
                  indicatorFourierCoeff δ (k / (n : ℤ))| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      · simp [hmk, hnk]
      · simp [hmk, hnk]
      · simp [hmk, hnk]
  have hG_sum : ∀ m ∈ M_N, ∀ n ∈ M_N, Summable (G m n) := fun m hm n hn ↦
    (summable_and_tsum_fourierCoeff_gcd δ (hM_pos m hm) (hM_pos n hn)).1
  have hrhs_summable : Summable (fun k : ℤ ↦
      (4 / ((N : ℝ) ^ (2 - β)) ^ 2) *
        ∑ m ∈ M_N, ∑ n ∈ M_N, (rPos m : ℝ) * (rPos n : ℝ) * G m n k) := by
    refine Summable.mul_left _ (summable_sum fun m hm ↦ summable_sum fun n hn ↦ ?_)
    exact (hG_sum m hm n hn).mul_left _
  have hlhs_summable : Summable (fun k : ℤ ↦
      ‖fourierCoeffOn zero_lt_one (fun x ↦ (g x : ℂ)) k‖ ^ 2) :=
    (hasSum_sq_fourierCoeffOn zero_lt_one hg_L2).summable
  have htsum_le :
      ∫ x in (0 : ℝ)..1, (g x) ^ 2 ≤
        (4 / ((N : ℝ) ^ (2 - β)) ^ 2) *
          ∑ m ∈ M_N, ∑ n ∈ M_N, (rPos m : ℝ) * (rPos n : ℝ) * ∑' k : ℤ, G m n k := by
    rw [hparseval_eq]
    calc ∑' k : ℤ, ‖fourierCoeffOn zero_lt_one (fun x ↦ (g x : ℂ)) k‖ ^ 2
        ≤ ∑' k : ℤ, (4 / ((N : ℝ) ^ (2 - β)) ^ 2) *
            ∑ m ∈ M_N, ∑ n ∈ M_N, (rPos m : ℝ) * (rPos n : ℝ) * G m n k :=
          hlhs_summable.tsum_le_tsum hterm_le hrhs_summable
      _ = (4 / ((N : ℝ) ^ (2 - β)) ^ 2) *
            ∑' k : ℤ, ∑ m ∈ M_N, ∑ n ∈ M_N, (rPos m : ℝ) * (rPos n : ℝ) * G m n k :=
          tsum_mul_left
      _ = (4 / ((N : ℝ) ^ (2 - β)) ^ 2) *
            ∑ m ∈ M_N, ∑ n ∈ M_N, (rPos m : ℝ) * (rPos n : ℝ) * ∑' k : ℤ, G m n k := by
          congr 1
          rw [Summable.tsum_finsetSum fun m hm ↦
            summable_sum fun n hn ↦ (hG_sum m hm n hn).mul_left _]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Summable.tsum_finsetSum fun n hn ↦ (hG_sum m hm n hn).mul_left _]
          exact Finset.sum_congr rfl fun n _ ↦ tsum_mul_left
  have hinner_le :
      ∑ m ∈ M_N, ∑ n ∈ M_N, (rPos m : ℝ) * (rPos n : ℝ) * ∑' k : ℤ, G m n k ≤
        ((20 / Real.pi) * δ) *
          ∑ m ∈ M_N, ∑ n ∈ M_N,
            (rPos m : ℝ) * (rPos n : ℝ) *
              ((Nat.gcd m n : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hts := (summable_and_tsum_fourierCoeff_gcd δ (hM_pos m hm) (hM_pos n hn)).2
    have hbd := fourier_indicator_coeff_gcd_sum_bound hδ_pos (hM_pos m hm) (hM_pos n hn)
    calc (rPos m : ℝ) * (rPos n : ℝ) * ∑' k : ℤ, G m n k
        ≤ (rPos m : ℝ) * (rPos n : ℝ) *
            ((20 / Real.pi) * δ * ((Nat.gcd m n : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hts.trans_le hbd) (by positivity)
      _ = _ := by ring
  have hgcd_app := hgcd M_N hM_pos (fun m ↦ (rPos m : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  have hM_card_le : max (M_N.card : ℝ) 1 ≤ (N : ℝ) ^ 2 := by
    have h1 : (M_N.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hcard : M_N.card ≤ N ^ 2 :=
        Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq
          (by rw [Finset.card_product, Nat.card_Icc]; simp [sq]))
      exact_mod_cast hcard
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    exact max_le h1 h2
  have hM_rpow : (max (M_N.card : ℝ) 1) ^ ((1 - β) / 4) ≤ (N : ℝ) ^ ((1 - β) / 2) := by
    have hstep := Real.rpow_le_rpow (by positivity) hM_card_le (by linarith : (0 : ℝ) ≤ (1 - β) / 4)
    refine hstep.trans_eq ?_
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hNpos.le, Nat.cast_ofNat]
    congr 1; ring
  have hrPos_sq : ∑ m ∈ M_N, (rPos m : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := sum_rPos_sq_le ha N
  have hgcd_N :
      ∑ m ∈ M_N, ∑ n ∈ M_N,
        (rPos m : ℝ) * (rPos n : ℝ) * ((Nat.gcd m n : ℝ) / Real.sqrt ((m : ℝ) * (n : ℝ))) ≤
        C₁ * (N : ℝ) ^ ((1 - β) / 2) * (N : ℝ) ^ 3 := by
    calc _ ≤ C₁ * (max (M_N.card : ℝ) 1) ^ ((1 - β) / 4) * ∑ m ∈ M_N, (rPos m : ℝ) ^ 2 := hgcd_app
      _ ≤ C₁ * (N : ℝ) ^ ((1 - β) / 2) * (N : ℝ) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_rpow hC₁.le) hrPos_sq
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hpow_comb :
      ((N : ℝ) ^ ((1 - β) / 2) * (N : ℝ) ^ 3) / (((N : ℝ) ^ (2 - β)) ^ 2 * (N : ℝ) ^ β) =
        (N : ℝ) ^ (-((1 - β) / 2)) := by
    rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_natCast ((N : ℝ) ^ (2 - β)) 2,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
      ← Real.rpow_sub hNpos]
    congr 1; push_cast; ring
  calc ∫ x in (0 : ℝ)..1, (g x) ^ 2
      ≤ (4 / ((N : ℝ) ^ (2 - β)) ^ 2) *
          (((20 / Real.pi) * δ) * (C₁ * (N : ℝ) ^ ((1 - β) / 2) * (N : ℝ) ^ 3)) :=
        htsum_le.trans (mul_le_mul_of_nonneg_left
          (hinner_le.trans (mul_le_mul_of_nonneg_left hgcd_N (by positivity))) (by positivity))
    _ = (80 / Real.pi * C₁ * s) *
          (((N : ℝ) ^ ((1 - β) / 2) * (N : ℝ) ^ 3) / (((N : ℝ) ^ (2 - β)) ^ 2 * (N : ℝ) ^ β)) := by
        simp only [δ]; ring
    _ = (80 / Real.pi * C₁ * s) * (N : ℝ) ^ (-((1 - β) / 2)) := by rw [hpow_comb]

/-- Variance lemma: for any strictly increasing sequence $a : \mathbb{N} \to \mathbb{N}$,
$0 < \beta < 1$, and $s > 0$, there exists $C > 0$ such that for all $N \ge 1$,
$\int_0^1 (R_2(\beta; s, N, x) - 2 (N - 1) s / N)^2\,dx \le C N^{-(1 - \beta)/2}$. -/
theorem integral_pairCorr_sub_mean_sq_le {a : ℕ → ℕ} (ha : StrictMono a) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ N ≥ 1,
      ∫ x in (0 : ℝ)..1,
        (pairCorr (fun n ↦ (a n : ℝ) * x) β s N - 2 * ((N : ℝ) - 1) * s / (N : ℝ)) ^ 2 ≤
          C * (N : ℝ) ^ (-((1 - β) / 2)) := by
  obtain ⟨C₁, hC₁, hgcd⟩ := gcd_sum_bound_of_pos (show 0 < (1 - β) / 4 by linarith)
  have htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ β) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (2 * s))
  let I : ℕ → ℝ := fun N ↦
    ∫ x in (0 : ℝ)..1,
      (pairCorr (fun n ↦ (a n : ℝ) * x) β s N - 2 * ((N : ℝ) - 1) * s / (N : ℝ)) ^ 2
  let C_big : ℝ := 80 / Real.pi * C₁ * s
  let C_small : ℝ := ∑ k ∈ Finset.Ico 1 N₀, max (I k) 0 * (k : ℝ) ^ ((1 - β) / 2)
  have hC_big_pos : 0 < C_big := by dsimp [C_big]; positivity
  refine ⟨max C_big C_small, lt_of_lt_of_le hC_big_pos (le_max_left _ _), fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hlt : N < N₀
  · have hmem : N ∈ Finset.Ico 1 N₀ := Finset.mem_Ico.mpr ⟨hN, hlt⟩
    have hI_le : I N * (N : ℝ) ^ ((1 - β) / 2) ≤ C_small :=
      (mul_le_mul_of_nonneg_right (le_max_left (I N) 0) (Real.rpow_pos_of_pos hNpos _).le).trans
        (Finset.single_le_sum (f := fun k ↦ max (I k) 0 * (k : ℝ) ^ ((1 - β) / 2))
          (fun k _ ↦ mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)) hmem)
    have hmul : I N = (I N * (N : ℝ) ^ ((1 - β) / 2)) * (N : ℝ) ^ (-((1 - β) / 2)) := by
      rw [mul_assoc, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [show ∫ x in (0 : ℝ)..1, _ = I N from rfl, hmul]
    exact mul_le_mul_of_nonneg_right (hI_le.trans (le_max_right C_big C_small))
      (Real.rpow_pos_of_pos hNpos _).le
  · have hge : N₀ ≤ N := not_lt.mp hlt
    have hsN : s / (N : ℝ) ^ β ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos β) two_pos]; linarith [hN₀ N hge]
    exact (integral_pairCorr_sub_mean_sq_le_of_le_half ha hβ1 hs hC₁ hgcd hN hsN).trans
      (mul_le_mul_of_nonneg_right (le_max_left C_big C_small) (Real.rpow_pos_of_pos hNpos _).le)

/-! ### 3. Metric Weak Zero-One Law -/

private lemma tsum_ite_div_sq_ne_top (K₁ : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (∑' K : ℕ, if K ≥ K₁ then ENNReal.ofReal (C / (K : ℝ) ^ 2) else 1) ≠ ∞ := by
  have hsum_real : Summable (fun K : ℕ ↦ C / (K : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left C
  have hsum_ite : Summable (fun K : ℕ ↦ if K ≥ K₁ then C / (K : ℝ) ^ 2 else 1) := by
    rw [← summable_nat_add_iff K₁]
    exact (hsum_real.comp_injective (add_left_injective K₁)).congr fun K ↦ by
      simp [show K + K₁ ≥ K₁ by omega]
  have hcoe : ∀ K, (if K ≥ K₁ then ENNReal.ofReal (C / (K : ℝ) ^ 2) else 1) =
      ENNReal.ofReal (if K ≥ K₁ then C / (K : ℝ) ^ 2 else 1) := fun K ↦ by split_ifs <;> simp
  simp_rw [hcoe]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun K ↦ by split_ifs <;> positivity) hsum_ite]
  exact ENNReal.ofReal_ne_top

private lemma ae_tendsto_zero_of_integral_le_inv_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Z : ℕ → ℝ → ℝ} {C : ℝ}
    (hZ_nonneg : ∀ K ≥ 1, ∀ x, 0 ≤ Z K x)
    (hZ_int : ∀ K ≥ 1, Integrable (Z K) μ)
    (hZ_mean : ∀ K ≥ 1, ∫ x, Z K x ∂μ ≤ C / (K : ℝ) ^ 2) :
    ∀ᵐ x ∂μ, Filter.Tendsto (fun K ↦ Z K x) Filter.atTop (nhds 0) := by
  have heps : ∀ j : ℕ, ∀ᵐ x ∂μ, ∀ᶠ K in Filter.atTop, Z K x < 1 / ((j : ℝ) + 1) := by
    intro j; let ε : ℝ := 1 / ((j : ℝ) + 1); have hε : 0 < ε := by positivity
    have hle : ∀ K, μ {x | ε ≤ Z K x} ≤
        if K ≥ 1 then ENNReal.ofReal ((max C 0 / ε) / (K : ℝ) ^ 2) else 1 := fun K ↦ by
      by_cases hK : K ≥ 1
      · simp only [hK, ↓reduceIte]
        have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall (hZ_nonneg K hK)) (hZ_int K hK) ε
        have hle_real : μ.real {x | ε ≤ Z K x} ≤ (max C 0 / ε) / (K : ℝ) ^ 2 := by
          calc μ.real {x | ε ≤ Z K x} ≤ (∫ x, Z K x ∂μ) / ε := (le_div_iff₀' hε).mpr hmarkov
            _ ≤ (C / (K : ℝ) ^ 2) / ε := div_le_div_of_nonneg_right (hZ_mean K hK) hε.le
            _ ≤ (max C 0 / ε) / (K : ℝ) ^ 2 := by
                rw [div_div, div_div, mul_comm ((K : ℝ) ^ 2) ε]
                exact div_le_div_of_nonneg_right (le_max_left C 0) (by positivity)
        rw [← MeasureTheory.ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hle_real
      · simp only [hK, ↓reduceIte]; exact prob_le_one
    have hae := MeasureTheory.ae_eventually_notMem (μ := μ) (s := fun K ↦ {x | ε ≤ Z K x})
      (ne_top_of_le_ne_top (tsum_ite_div_sq_ne_top 1 (by positivity)) (tsum_le_tsum hle))
    exact hae.mono fun x hx ↦ hx.mono fun K hK ↦ not_le.mp hK
  filter_upwards [ae_all_iff.mpr heps] with x hx
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hx j)
  refine ⟨max K₁ 1, fun K hK ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hZ_nonneg K (le_max_right K₁ 1 |>.trans hK) x)]
  exact (hK₁ K ((le_max_left K₁ 1).trans hK)).trans hj

private lemma tendsto_pow_succ_div_pow (γ : ℕ) :
    Filter.Tendsto (fun K : ℕ ↦ (((K + 1 : ℕ) ^ γ : ℕ) : ℝ) / (((K : ℕ) ^ γ : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun K : ℕ ↦ (1 : ℝ) + 1 / (K : ℝ)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun K : ℕ ↦ ((1 : ℝ) + 1 / (K : ℝ)) ^ γ) Filter.atTop (nhds 1) := by
    simpa using h1.pow γ
  refine h2.congr' ((Filter.eventually_ge_atTop 1).mono fun K hK ↦ ?_)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  push_cast; rw [← div_pow]; congr 1; field_simp [hK_pos.ne']

private lemma pairCorr_subseq_sandwich (y : ℕ → ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {B₁ B₂ N : ℕ} (hB₁ : 1 ≤ B₁) (hBN₁ : B₁ ≤ N) (hNB₂ : N < B₂) {s : ℝ} (hs : 0 < s) :
    ((B₁ : ℝ) / (B₂ : ℝ)) ^ (2 - β) *
        pairCorr y β (s * ((B₁ : ℝ) / (B₂ : ℝ)) ^ β) B₁ ≤ pairCorr y β s N ∧
      pairCorr y β s N ≤
        ((B₂ : ℝ) / (B₁ : ℝ)) ^ (2 - β) *
          pairCorr y β (s * ((B₂ : ℝ) / (B₁ : ℝ)) ^ β) B₂ := by
  have hN : 1 ≤ N := hB₁.trans hBN₁
  have hB₂ : 1 ≤ B₂ := hN.trans hNB₂.le
  have hB₁_pos : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.mpr hB₁
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hB₂_pos : (0 : ℝ) < (B₂ : ℝ) := Nat.cast_pos.mpr hB₂
  have h2b : 0 ≤ 2 - β := by linarith
  have hthr_lo : s * ((B₁ : ℝ) / (B₂ : ℝ)) ^ β / (B₁ : ℝ) ^ β ≤ s / (N : ℝ) ^ β := by
    have heq : s * ((B₁ : ℝ) ^ β / (B₂ : ℝ) ^ β) / (B₁ : ℝ) ^ β = s / (B₂ : ℝ) ^ β := by
      field_simp [(Real.rpow_pos_of_pos hB₁_pos β).ne']
    rw [Real.div_rpow hB₁_pos.le hB₂_pos.le, heq]
    exact div_le_div_of_nonneg_left hs.le (Real.rpow_pos_of_pos hN_pos β)
      (Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hNB₂.le) hβ0.le)
  have hthr_hi : s / (N : ℝ) ^ β ≤ s * ((B₂ : ℝ) / (B₁ : ℝ)) ^ β / (B₂ : ℝ) ^ β := by
    have heq : s * ((B₂ : ℝ) ^ β / (B₁ : ℝ) ^ β) / (B₂ : ℝ) ^ β = s / (B₁ : ℝ) ^ β := by
      field_simp [(Real.rpow_pos_of_pos hB₂_pos β).ne']
    rw [Real.div_rpow hB₂_pos.le hB₁_pos.le, heq]
    exact div_le_div_of_nonneg_left hs.le (Real.rpow_pos_of_pos hB₁_pos β)
      (Real.rpow_le_rpow hB₁_pos.le (by exact_mod_cast hBN₁) hβ0.le)
  rw [pairCorr_def, pairCorr_def, pairCorr_def]
  simp only [show B₁ ≠ 0 by omega, show N ≠ 0 by omega, show B₂ ≠ 0 by omega, ↓reduceIte]
  constructor
  · let F₁ : Finset (ℕ × ℕ) := ((Finset.Icc 1 B₁) ×ˢ (Finset.Icc 1 B₁)).filter
      (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤
        s * ((B₁ : ℝ) / (B₂ : ℝ)) ^ β / (B₁ : ℝ) ^ β)
    have hcard : F₁.card ≤ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤ s / (N : ℝ) ^ β)).card := by
      refine Finset.card_le_card fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.product_subset_product (Finset.Icc_subset_Icc_right hBN₁)
          (Finset.Icc_subset_Icc_right hBN₁) hp.1, hp.2.1, hp.2.2.trans hthr_lo⟩
    have hmul : ((B₁ : ℝ) ^ (2 - β) / (B₂ : ℝ) ^ (2 - β)) *
        ((F₁.card : ℝ) / (B₁ : ℝ) ^ (2 - β)) = (F₁.card : ℝ) / (B₂ : ℝ) ^ (2 - β) := by
      field_simp [(Real.rpow_pos_of_pos hB₁_pos (2 - β)).ne']
    change ((B₁ : ℝ) / (B₂ : ℝ)) ^ (2 - β) * ((F₁.card : ℝ) / (B₁ : ℝ) ^ (2 - β)) ≤ _
    rw [Real.div_rpow hB₁_pos.le hB₂_pos.le, hmul]
    exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard)
      (Real.rpow_pos_of_pos hN_pos _) (Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hNB₂.le) h2b)
  · let F₂ : Finset (ℕ × ℕ) := ((Finset.Icc 1 B₂) ×ˢ (Finset.Icc 1 B₂)).filter
      (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤
        s * ((B₂ : ℝ) / (B₁ : ℝ)) ^ β / (B₂ : ℝ) ^ β)
    have hcard : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (y p.1 - y p.2) ≤ s / (N : ℝ) ^ β)).card ≤
        F₂.card := by
      refine Finset.card_le_card fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.product_subset_product (Finset.Icc_subset_Icc_right hNB₂.le)
          (Finset.Icc_subset_Icc_right hNB₂.le) hp.1, hp.2.1, hp.2.2.trans hthr_hi⟩
    have hmul : ((B₂ : ℝ) ^ (2 - β) / (B₁ : ℝ) ^ (2 - β)) *
        ((F₂.card : ℝ) / (B₂ : ℝ) ^ (2 - β)) = (F₂.card : ℝ) / (B₁ : ℝ) ^ (2 - β) := by
      field_simp [(Real.rpow_pos_of_pos hB₂_pos (2 - β)).ne']
    change _ ≤ ((B₂ : ℝ) / (B₁ : ℝ)) ^ (2 - β) * ((F₂.card : ℝ) / (B₂ : ℝ) ^ (2 - β))
    rw [Real.div_rpow hB₂_pos.le hB₁_pos.le, hmul]
    exact div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard)
      (Real.rpow_pos_of_pos hB₁_pos _) (Real.rpow_le_rpow hB₁_pos.le (by exact_mod_cast hBN₁) h2b)

/-- Weak zero-one law for metric pair correlations: for every strictly increasing sequence
$a : \mathbb{N} \to \mathbb{N}$ and every $0 < \beta < 1$, the dilated sequence
$(a_n x)_{n \in \mathbb{N}}$ has Poissonian $\beta$-pair correlations for Lebesgue-almost every
$x \in [0, 1]$. -/
theorem ae_hasBetaPPC_mul {a : ℕ → ℕ} (ha : StrictMono a) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasBetaPPC (fun n ↦ (a n : ℝ) * x) β := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let ε : ℝ := (1 - β) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let γ : ℕ := Nat.ceil (2 / ε) + 1
  have hγ_pos : 1 ≤ γ := by dsimp [γ]; omega
  have hγε : 2 ≤ (γ : ℝ) * ε := by
    have h1 : 2 / ε ≤ (γ : ℝ) := (Nat.le_ceil _).trans (by dsimp [γ]; push_cast; linarith)
    calc (2 : ℝ) = (2 / ε) * ε := by field_simp [hε.ne']
      _ ≤ (γ : ℝ) * ε := mul_le_mul_of_nonneg_right h1 hε.le
  let B : ℕ → ℕ := fun M ↦ M ^ γ
  have hB_mono : Monotone B := fun _ _ hab ↦ Nat.pow_le_pow_left hab γ
  have hB_pos : ∀ M ≥ 1, 1 ≤ B M := fun M hM ↦ one_le_pow₀ hM
  have hB_top : Filter.Tendsto B Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun M hM ↦
      le_trans (by omega) (Nat.le_self_pow (by omega : γ ≠ 0) M)⟩
  have hB_ratio :
      Filter.Tendsto (fun M ↦ (B (M + 1) : ℝ) / (B M : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_pow_succ_div_pow γ
  have hrat : ∀ r : {r : ℚ // 0 < r}, ∀ᵐ x ∂μ,
      Filter.Tendsto (fun M ↦ pairCorr (fun n ↦ (a n : ℝ) * x) β (r.1 : ℝ) (B M))
        Filter.atTop (nhds (2 * (r.1 : ℝ))) := by
    rintro ⟨r, hr⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    obtain ⟨C, hC_pos, hvar⟩ := integral_pairCorr_sub_mean_sq_le ha hβ0 hβ1 hr_pos
    let Z : ℕ → ℝ → ℝ := fun M x ↦
      (pairCorr (fun n ↦ (a n : ℝ) * x) β (r : ℝ) (B M) -
        2 * ((B M : ℝ) - 1) * (r : ℝ) / (B M : ℝ)) ^ 2
    have hZ_nonneg : ∀ M ≥ 1, ∀ x, 0 ≤ Z M x := fun _ _ _ ↦ sq_nonneg _
    have hZ_int : ∀ M ≥ 1, Integrable (Z M) μ := fun M _ ↦ by
      let bound : ℝ :=
        ((B M : ℝ) ^ 2 / (B M : ℝ) ^ (2 - β) + |2 * ((B M : ℝ) - 1) * (r : ℝ) / (B M : ℝ)|) ^ 2
      refine (MemLp.of_bound (p := 1)
        (((measurable_pairCorr_mul a β (r : ℝ) (B M)).sub measurable_const).pow_const
          2).aestronglyMeasurable bound (Filter.Eventually.of_forall fun x ↦ ?_)).integrable le_rfl
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc |pairCorr (fun n ↦ (a n : ℝ) * x) β (r : ℝ) (B M) -
              2 * ((B M : ℝ) - 1) * (r : ℝ) / (B M : ℝ)|
          ≤ |pairCorr (fun n ↦ (a n : ℝ) * x) β (r : ℝ) (B M)| +
              |2 * ((B M : ℝ) - 1) * (r : ℝ) / (B M : ℝ)| := abs_sub _ _
        _ ≤ _ := by
            gcongr
            rw [abs_of_nonneg (pairCorr_nonneg _ _ _ _)]
            exact pairCorr_le_sq_div _ _ _ _
    have hZ_mean : ∀ M ≥ 1, ∫ x, Z M x ∂μ ≤ C / (M : ℝ) ^ 2 := fun M hM ↦ by
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      have hBM_rpow : (B M : ℝ) ^ (-ε) ≤ 1 / (M : ℝ) ^ 2 := by
        have h1 : (B M : ℝ) ^ (-ε) = (M : ℝ) ^ (-((γ : ℝ) * ε)) := by
          dsimp only [B]; rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) γ,
            ← Real.rpow_mul hM_pos.le, mul_neg]
        rw [h1]
        calc (M : ℝ) ^ (-((γ : ℝ) * ε)) ≤ (M : ℝ) ^ (-(2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
          _ = 1 / (M : ℝ) ^ 2 := by
              rw [Real.rpow_neg hM_pos.le, Real.rpow_two, one_div]
      calc ∫ x, Z M x ∂μ
          = ∫ x in (0 : ℝ)..1, Z M x := by
              dsimp only [μ]; rw [integral_Icc_eq_integral_Ioc,
                ← intervalIntegral.integral_of_le zero_le_one]
        _ ≤ C * (B M : ℝ) ^ (-ε) := hvar (B M) (hB_pos M hM)
        _ ≤ C * (1 / (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hBM_rpow hC_pos.le
        _ = C / (M : ℝ) ^ 2 := by ring
    have hZ_ae := ae_tendsto_zero_of_integral_le_inv_sq hZ_nonneg hZ_int hZ_mean
    have hmean_lim : Filter.Tendsto
        (fun M ↦ 2 * ((B M : ℝ) - 1) * (r : ℝ) / (B M : ℝ)) Filter.atTop (nhds (2 * (r : ℝ))) := by
      have hinv : Filter.Tendsto (fun M ↦ (1 : ℝ) / (B M : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat.comp hB_top
      have h1 : Filter.Tendsto (fun M ↦ 2 * (r : ℝ) * (1 - 1 / (B M : ℝ)))
          Filter.atTop (nhds (2 * (r : ℝ))) := by
        simpa using (tendsto_const_nhds (x := 2 * (r : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
      refine h1.congr' ((Filter.eventually_ge_atTop 1).mono fun M hM ↦ ?_)
      have hBM_pos : (0 : ℝ) < (B M : ℝ) := Nat.cast_pos.mpr (hB_pos M hM)
      field_simp [hBM_pos.ne']
    filter_upwards [hZ_ae] with x hx
    have hdiff : Filter.Tendsto
        (fun M ↦ pairCorr (fun n ↦ (a n : ℝ) * x) β (r : ℝ) (B M) -
          2 * ((B M : ℝ) - 1) * (r : ℝ) / (B M : ℝ))
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at hx ⊢
      intro δ hδ
      obtain ⟨M₀, hM₀⟩ := hx (δ ^ 2) (sq_pos_of_pos hδ)
      refine ⟨M₀, fun M hM ↦ ?_⟩
      have hM' := hM₀ M hM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hM'
      rw [Real.dist_eq, sub_zero]
      have hsq : |pairCorr (fun n ↦ (a n : ℝ) * x) β (r : ℝ) (B M) -
          2 * ((B M : ℝ) - 1) * (r : ℝ) / (B M : ℝ)| ^ 2 < δ ^ 2 := by
        simpa only [sq_abs] using hM'
      nlinarith [abs_nonneg (pairCorr (fun n ↦ (a n : ℝ) * x) β (r : ℝ) (B M) -
        2 * ((B M : ℝ) - 1) * (r : ℝ) / (B M : ℝ))]
    simpa only [zero_add, sub_add_cancel] using hdiff.add hmean_lim
  filter_upwards [ae_all_iff.mpr hrat] with x hx
  rw [hasBetaPPC_of_ne_zero_iff _ hβ0.ne']
  exact tendsto_of_subseq_sandwich (p := 2 - β) (q := β) (c := 2)
    hB_mono hB_pos hB_top hB_ratio
    (fun K _ s₁ s₂ _ hs₁₂ ↦ pairCorr_mono_s _ β hs₁₂ (B K))
    (fun K hK N hBN₁ hNB₂ s hs ↦
      pairCorr_subseq_sandwich _ hβ0 hβ1 (hB_pos K hK) hBN₁ hNB₂ hs)
    zero_le_two (fun r hr ↦ hx ⟨r, hr⟩)

/-- Full-line corollary of `Papers.arxiv_2112_11813.ae_hasBetaPPC_mul`: for every strictly
increasing sequence $a : \mathbb{N} \to \mathbb{N}$ and every $0 < \beta < 1$, the dilated sequence
$(a_n x)_{n \in \mathbb{N}}$ has Poissonian $\beta$-pair correlations for Lebesgue-almost every
$x \in \mathbb{R}$. -/
theorem ae_hasBetaPPC_mul_ae {a : ℕ → ℕ} (ha : StrictMono a) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᵐ x ∂MeasureTheory.volume, HasBetaPPC (fun n ↦ (a n : ℝ) * x) β := by
  let S : Set ℝ := {x : ℝ | ¬ HasBetaPPC (fun n ↦ (a n : ℝ) * x) β}
  have hS_unit : volume (S ∩ Set.Icc (0 : ℝ) 1) = 0 := by
    have h0 : (volume.restrict (Set.Icc (0 : ℝ) 1)) S = 0 :=
      ae_iff.mp (ae_hasBetaPPC_mul ha hβ0 hβ1)
    rwa [Measure.restrict_apply' measurableSet_Icc] at h0
  have hshift_eq : ∀ (k : ℤ) (x : ℝ),
      HasBetaPPC (fun n ↦ (a n : ℝ) * (x + (k : ℝ))) β ↔
        HasBetaPPC (fun n ↦ (a n : ℝ) * x) β := by
    intro k x
    have hpc : ∀ s N,
        pairCorr (fun n ↦ (a n : ℝ) * (x + (k : ℝ))) β s N =
          pairCorr (fun n ↦ (a n : ℝ) * x) β s N := fun s N ↦
      pairCorr_congr_fract (fun n ↦ by
        rw [mul_add, show (a n : ℝ) * (k : ℝ) = (((a n : ℤ) * k : ℤ) : ℝ) by push_cast; ring,
          Int.fract_add_intCast]) β s N
    simp only [hasBetaPPC_of_ne_zero_iff _ hβ0.ne', hpc]
  have hS_int (k : ℤ) : volume (S ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) = 0 := by
    have hpre : (fun y : ℝ ↦ y + (k : ℝ)) ⁻¹' (S ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) =
        S ∩ Set.Icc (0 : ℝ) 1 := by
      ext y
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, S,
        hshift_eq k y]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    rw [← MeasureTheory.measure_preimage_add_right volume (k : ℝ), hpre, hS_unit]
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ k : ℤ, S ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) ?_
    (measure_iUnion_null hS_int)
  intro x hx
  exact Set.mem_iUnion.mpr ⟨⌊x⌋, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩

end Papers.arxiv_2112_11813
