module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian
   stationary random processes", arXiv:2110.01998, https://arxiv.org/abs/2110.01998. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Defs
public import Papers.arxiv_2110_01998.Basic
public import Papers.arxiv_2110_01998.PhaseAlignment

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lacunar and Superlacunar Series Examples and Cosine Covariance Bounds

This file formalizes the concrete lacunar and superlacunar trigonometric series examples from
Section 2 and the deterministic covariance function bounds and divergence regimes from Section 3 of
Formica, Ostrovsky, and Sirota, "Modulus of continuity for superlacunar trigonometric series and
continuity of Gaussian stationary random processes" (`arXiv:2110.01998`).

## Main declarations

* `Papers.arxiv_2110_01998.lacunarExampleFreq`,
  `Papers.arxiv_2110_01998.exampleCoeff`,
  `Papers.arxiv_2110_01998.lacunarSeries`: the lacunar example `g_Δ` with frequencies `± 2^k`
  and coefficients `k^{-2Δ}`, together with strictness, lacunarity, non-superlacunarity,
  continuity, and bilateral `|log δ|^{-2Δ}` / `|log δ|^{1 - 2Δ}` modulus bounds for `Δ > 1 / 2`.
* `Papers.arxiv_2110_01998.superlacunarExampleFreq`,
  `Papers.arxiv_2110_01998.superlacunarSeries`: the superlacunar example `s_Δ` with frequencies
  `± 2^{2^k}`, together with strictness, superlacunarity, continuity, and bilateral
  `(log |log δ|)^{-2Δ}` / `(log |log δ|)^{1 - 2Δ}` modulus bounds for `Δ > 1 / 2`.
* `Papers.arxiv_2110_01998.cosCovFun`, `Papers.arxiv_2110_01998.superlacunarCosCov`:
  real cosine covariance series `2 ∑ k^{-2Δ} cos(n(k) t)`, continuity, periodicity, symmetric
  Fourier representation, bilateral modulus bounds for `superlacunarCosCov` (`Δ > 1 / 2`),
  coefficient lower bounds for general strictly increasing positive frequencies, divergence at `0`,
  and unboundedness of partial sums on every nonempty open interval for `Δ ≤ 1 / 2`.

## Source correspondence

* Section 2, lacunar series (`\label{first fun}`) — `lacunarExampleFreq`, `exampleCoeff`,
  `lacunarSeries`, `exists_lower_modCont_lacunarSeries`,
  `exists_upper_modCont_lacunarSeries`.
* Section 2, superlacunar series (`\label{second fun}`) — `superlacunarExampleFreq`,
  `superlacunarSeries`, `exists_lower_modCont_superlacunarSeries`,
  `exists_upper_modCont_superlacunarSeries`.
* Section 3 (`\label{covar fun}`, `\label{covar fun  very}`) — `cosCovFun`,
  `superlacunarCosCov`, `superlacunarCosCov_eq_real_add`,
  `exists_lower_modCont_superlacunarCosCov`, `exists_upper_modCont_superlacunarCosCov`,
  `not_summable_cosCovFun_at_zero`, `tendsto_superlacunarCovPartialSum_zero_atTop`,
  `exists_rat_mem_Ioo_unbounded_superlacunarCovPartialSum`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace Papers.arxiv_2110_01998

/-! ### Private Helpers -/

private lemma two_pow_eq_exp (m : ℕ) : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]

private lemma tsum_nzInt_of_one_le {F : NzInt → ℂ}
    (hzero : ∀ k : NzInt, k.1 ≤ 0 → F k = 0) :
    ∑' k : NzInt, F k = ∑' k : ℕ+, F ⟨(k : ℤ), Int.natCast_ne_zero.mpr k.ne_zero⟩ := by
  let g : ℕ+ → NzInt := fun k ↦ ⟨(k : ℤ), Int.natCast_ne_zero.mpr k.ne_zero⟩
  have hg_inj : Function.Injective g := fun a b hab ↦
    PNat.coe_injective (Int.ofNat.inj (congrArg Subtype.val hab))
  have hsupp : Function.support F ⊆ Set.range g := by
    intro k hk
    by_contra hnot
    have hk_pos : 0 < k.1 := by
      by_contra hle; exact hk (hzero k (by omega))
    exact hnot ⟨⟨k.1.toNat, by omega⟩, Subtype.ext (by change (k.1.toNat : ℤ) = k.1; omega)⟩
  exact (hg_inj.tsum_eq hsupp).symm

private lemma sigma1_odd_freq_eq {c : ℤ → ℂ} {n : ℤ → ℤ} {f : ℕ → ℕ}
    (hpos : ∀ m : ℕ, 1 ≤ m → n (m : ℤ) = (f m : ℤ))
    (hneg : ∀ m : ℕ, 1 ≤ m → n (-(m : ℤ)) = -(f m : ℤ)) (N : ℕ) :
    sigma1 c n N = 2 * l1NormCoeff c * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * (f m : ℝ) := by
  rw [sigma1_def]
  have hsub : (Finset.Icc (-(N : ℤ)) N).erase 0 =
      Finset.Icc (-(N : ℤ)) (-1) ∪ Finset.Icc (1 : ℤ) N := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) (-1)) (Finset.Icc (1 : ℤ) N) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsub, Finset.sum_union hdisj]
  have hpos_sum : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * (f m : ℝ) =
      ∑ k ∈ Finset.Icc (1 : ℤ) N, |(k : ℝ)| * |(n k : ℝ)| := by
    refine Finset.sum_bij (fun m _ ↦ (m : ℤ))
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun a _ b _ hab ↦ by exact_mod_cast hab)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        exact ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_Icc] at hm; rw [hpos m hm.1]; simp only [Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (Nat.cast_nonneg (f m))]
  have hneg_sum : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * (f m : ℝ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1), |(k : ℝ)| * |(n k : ℝ)| := by
    refine Finset.sum_bij (fun m _ ↦ -(m : ℤ))
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun a _ b _ hab ↦ by omega)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        exact ⟨(-k).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_Icc] at hm; rw [hneg m hm.1]; simp only [Int.cast_neg, Int.cast_natCast, abs_neg]
    rw [abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (Nat.cast_nonneg (f m))]
  rw [← hpos_sum, ← hneg_sum, ← two_mul]; ring

private lemma modCont_fourierSeries_le_step {c : ℤ → ℂ} (hc : IsAbsSummableCoeff c)
    (n : ℤ → ℤ) {N : ℕ} (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) :
    modCont (fourierSeries n c) δ ≤ δ * sigma1 c n N + sigma2 c N := by
  refine (modCont_fourierSeries_le_sigmaBound hc n hδ).trans ?_
  rw [sigmaBound_def]
  have hbdd : BddBelow (Set.range (fun N' : {N' : ℕ // 2 ≤ N'} ↦
      max 0 δ * sigma1 c n N' + sigma2 c N')) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨N', rfl⟩
    have hL : 0 ≤ l1NormCoeff c := tsum_nonneg fun _ ↦ norm_nonneg _
    have h1 : 0 ≤ sigma1 c n N' := by
      rw [sigma1_def]
      exact mul_nonneg hL (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h2 : 0 ≤ sigma2 c N' := by
      rw [sigma2_def]; exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ norm_nonneg _)
    exact add_nonneg (mul_nonneg (le_max_left 0 δ) h1) h2
  calc ⨅ N' : {N' : ℕ // 2 ≤ N'}, (max 0 δ * sigma1 c n N' + sigma2 c N')
      ≤ max 0 δ * sigma1 c n N + sigma2 c N := ciInf_le hbdd ⟨N, hN⟩
    _ = δ * sigma1 c n N + sigma2 c N := by rw [max_eq_right hδ]

private lemma rpow_mul_exp_neg_half_le (p : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    x ^ p * Real.exp (-x / 2) ≤ (2 : ℝ) ^ (Nat.ceil p) * ((Nat.ceil p).factorial : ℝ) := by
  let n : ℕ := Nat.ceil p
  have hx_pow : x ^ p ≤ x ^ n :=
    (Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil p)).trans_eq (Real.rpow_natCast x n)
  have hfact := Real.pow_div_factorial_le_exp (x / 2) (by linarith) n
  rw [div_le_iff₀ (by positivity)] at hfact
  have hxn : x ^ n ≤ (2 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (x / 2) := by
    rw [div_pow] at hfact
    have hx_eq : x ^ n = (2 : ℝ) ^ n * (x ^ n / (2 : ℝ) ^ n) := by
      rw [mul_div_cancel₀ _ (by positivity)]
    calc x ^ n = (2 : ℝ) ^ n * (x ^ n / (2 : ℝ) ^ n) := hx_eq
      _ ≤ (2 : ℝ) ^ n * (Real.exp (x / 2) * (n.factorial : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (x / 2) := by ring
  have hexp_mul : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc x ^ p * Real.exp (-x / 2)
      ≤ x ^ n * Real.exp (-x / 2) := mul_le_mul_of_nonneg_right hx_pow (Real.exp_pos _).le
    _ ≤ ((2 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (x / 2)) * Real.exp (-x / 2) :=
        mul_le_mul_of_nonneg_right hxn (Real.exp_pos _).le
    _ = (2 : ℝ) ^ n * (n.factorial : ℝ) := by rw [mul_assoc, hexp_mul, mul_one]

private lemma rpow_neg_le_const_mul_of_div_le {Δ N z c : ℝ} (hΔ : 1 / 2 < Δ) (hz : 0 < z)
    (hc : 0 < c) (hzc : z / c ≤ N) :
    (2 / (2 * Δ - 1)) * N ^ (1 - 2 * Δ) ≤
      (2 / (2 * Δ - 1)) * c ^ (2 * Δ - 1) * z ^ (1 - 2 * Δ) := by
  have h2Δ : 0 < 2 * Δ - 1 := by linarith
  have hrpow := Real.rpow_le_rpow_of_nonpos (div_pos hz hc) hzc (by linarith : 1 - 2 * Δ ≤ 0)
  have hrew : (z / c) ^ (1 - 2 * Δ) = c ^ (2 * Δ - 1) * z ^ (1 - 2 * Δ) := by
    rw [div_eq_mul_inv, Real.mul_rpow hz.le (inv_pos.mpr hc).le,
      Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
    ring_nf
  rw [hrew] at hrpow
  calc (2 / (2 * Δ - 1)) * N ^ (1 - 2 * Δ)
      ≤ (2 / (2 * Δ - 1)) * (c ^ (2 * Δ - 1) * z ^ (1 - 2 * Δ)) :=
        mul_le_mul_of_nonneg_left hrpow (div_nonneg (by positivity) h2Δ.le)
    _ = (2 / (2 * Δ - 1)) * c ^ (2 * Δ - 1) * z ^ (1 - 2 * Δ) := by ring

private lemma const_le_mul_rpow_neg {Δ A B z : ℝ} (hΔ : 1 / 2 < Δ) (hA : 0 ≤ A) (hz0 : 0 < z)
    (hzB : z ≤ B) : A ≤ A * B ^ (2 * Δ - 1) * z ^ (1 - 2 * Δ) := by
  have h1 := Real.rpow_le_rpow hz0.le hzB (by linarith : 0 ≤ 2 * Δ - 1)
  have hmul : z ^ (2 * Δ - 1) * z ^ (1 - 2 * Δ) = 1 := by
    rw [← Real.rpow_add hz0]; norm_num
  have hle : 1 ≤ B ^ (2 * Δ - 1) * z ^ (1 - 2 * Δ) :=
    hmul.symm.trans_le (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hz0.le _))
  calc A = A * 1 := (mul_one A).symm
    _ ≤ A * (B ^ (2 * Δ - 1) * z ^ (1 - 2 * Δ)) := mul_le_mul_of_nonneg_left hle hA
    _ = A * B ^ (2 * Δ - 1) * z ^ (1 - 2 * Δ) := by ring

/-! ### 1. Lacunar Example (`2^k` Frequencies) -/

/-- Dyadic lacunar frequency sequence `n(k) = 2^k` for `k ≥ 1`, `-2^{-k}` for `k ≤ -1`,
and `0` at `k = 0`. -/
def lacunarExampleFreq (k : ℤ) : ℤ :=
  if 1 ≤ k then 2 ^ k.toNat else if k ≤ -1 then -(2 ^ (-k).toNat) else 0

/-- Definitional expansion for `lacunarExampleFreq`. -/
theorem lacunarExampleFreq_def (k : ℤ) :
    lacunarExampleFreq k =
      if 1 ≤ k then 2 ^ k.toNat else if k ≤ -1 then -(2 ^ (-k).toNat) else 0 :=
  rfl

/-- Evaluation of `lacunarExampleFreq` on positive indices `1 ≤ k`. -/
theorem lacunarExampleFreq_of_one_le {k : ℤ} (hk : 1 ≤ k) :
    lacunarExampleFreq k = 2 ^ k.toNat := by simp [lacunarExampleFreq, hk]

/-- Evaluation of `lacunarExampleFreq` on negative indices `k ≤ -1`. -/
theorem lacunarExampleFreq_of_le_neg_one {k : ℤ} (hk : k ≤ -1) :
    lacunarExampleFreq k = -(2 ^ (-k).toNat) := by
  simp [lacunarExampleFreq, show ¬(1 : ℤ) ≤ k by omega, hk]

/-- Evaluation of `lacunarExampleFreq` at `0`. -/
theorem lacunarExampleFreq_zero : lacunarExampleFreq 0 = 0 := by simp [lacunarExampleFreq]

/-- Evaluation of `lacunarExampleFreq` at a positive integer `k : ℕ+`. -/
@[simp]
theorem lacunarExampleFreq_pnat (k : ℕ+) : lacunarExampleFreq (k : ℤ) = (2 ^ (k : ℕ) : ℤ) := by
  rw [lacunarExampleFreq_of_one_le (by exact_mod_cast k.pos)]; simp

/-- `lacunarExampleFreq` is a strict frequency sequence. -/
theorem isStrictFreqSeq_lacunarExampleFreq : IsStrictFreqSeq lacunarExampleFreq := by
  refine ⟨by norm_num [lacunarExampleFreq], by norm_num [lacunarExampleFreq], ?_, ?_⟩
  · intro k hk
    rw [lacunarExampleFreq_of_one_le hk, lacunarExampleFreq_of_one_le (by omega),
      show (k + 1).toNat = k.toNat + 1 by omega, pow_succ]
    have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ k.toNat := one_le_pow₀ (by decide)
    omega
  · intro k hk
    rw [lacunarExampleFreq_of_le_neg_one (by omega), lacunarExampleFreq_of_le_neg_one (by omega),
      show (-(k - 1)).toNat = (-k).toNat + 1 by omega, pow_succ]
    have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ (-k).toNat := one_le_pow₀ (by decide)
    omega

/-- `lacunarExampleFreq` is a lacunar frequency sequence. -/
theorem isLacunarFreqSeq_lacunarExampleFreq : IsLacunarFreqSeq lacunarExampleFreq := by
  rw [isLacunarFreqSeq_iff]
  refine ⟨isStrictFreqSeq_lacunarExampleFreq.isAdmFreqSeq, ?_, ?_⟩
  · refine ⟨2, one_lt_two, Eventually.of_forall fun k ↦ ?_⟩
    rw [lacunarExampleFreq_of_one_le (by omega), lacunarExampleFreq_of_one_le (by omega),
      show ((k : ℤ) + 2).toNat = k + 2 by omega, show ((k : ℤ) + 1).toNat = k + 1 by omega,
      show k + 2 = (k + 1) + 1 by ring, pow_succ]
    push_cast; rw [mul_div_cancel_left₀ _ (pow_ne_zero (k + 1) two_ne_zero)]
  · refine ⟨2, one_lt_two, Eventually.of_forall fun k ↦ ?_⟩
    rw [show -(k + 2 : ℤ) = -((k : ℤ) + 2) by ring,
      show -(k + 1 : ℤ) = -((k : ℤ) + 1) by ring,
      lacunarExampleFreq_of_le_neg_one (by omega), lacunarExampleFreq_of_le_neg_one (by omega),
      show (-(-((k : ℤ) + 2))).toNat = k + 2 by omega,
      show (-(-((k : ℤ) + 1))).toNat = k + 1 by omega,
      show k + 2 = (k + 1) + 1 by ring, pow_succ]
    push_cast
    rw [abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity),
      mul_div_cancel_left₀ _ (pow_ne_zero (k + 1) two_ne_zero)]

/-- `lacunarExampleFreq` is not superlacunar because consecutive ratios equal `2`. -/
theorem lacunarSeries_not_isSuperlacunarFreqSeq :
    ¬ IsSuperlacunarFreqSeq lacunarExampleFreq := by
  intro h; rw [isSuperlacunarFreqSeq_def] at h
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.1 h.2.1) 3
  have hratio : (lacunarExampleFreq ((N : ℤ) + 2) : ℝ) /
      (lacunarExampleFreq ((N : ℤ) + 1) : ℝ) = 2 := by
    rw [lacunarExampleFreq_of_one_le (by omega), lacunarExampleFreq_of_one_le (by omega),
      show ((N : ℤ) + 2).toNat = N + 2 by omega, show ((N : ℤ) + 1).toNat = N + 1 by omega,
      show N + 2 = (N + 1) + 1 by ring, pow_succ]
    push_cast; exact mul_div_cancel_left₀ _ (pow_ne_zero (N + 1) two_ne_zero)
  have hge := hN N le_rfl; linarith

/-- One-sided power-decay Fourier coefficients `c(k) = k^{-2Δ}` for `k ≥ 1` and `0` for
`k ≤ 0`. -/
def exampleCoeff (Δ : ℝ) (k : ℤ) : ℂ :=
  if 1 ≤ k then (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) else 0

/-- Definitional expansion for `exampleCoeff`. -/
theorem exampleCoeff_def (Δ : ℝ) (k : ℤ) :
    exampleCoeff Δ k = if 1 ≤ k then (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) else 0 := rfl

/-- Evaluation of `exampleCoeff` on positive indices `1 ≤ k`. -/
theorem exampleCoeff_of_one_le (Δ : ℝ) {k : ℤ} (hk : 1 ≤ k) :
    exampleCoeff Δ k = (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) := by simp [exampleCoeff, hk]

/-- Evaluation of `exampleCoeff` on nonpositive indices `k ≤ 0`. -/
theorem exampleCoeff_of_le_zero (Δ : ℝ) {k : ℤ} (hk : k ≤ 0) : exampleCoeff Δ k = 0 := by
  simp [exampleCoeff, show ¬(1 : ℤ) ≤ k by omega]

/-- Evaluation of `exampleCoeff` at a positive integer `k : ℕ+`. -/
@[simp]
theorem exampleCoeff_pnat (Δ : ℝ) (k : ℕ+) :
    exampleCoeff Δ (k : ℤ) = (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) :=
  exampleCoeff_of_one_le Δ (by exact_mod_cast k.pos)

/-- Absolute summability of `exampleCoeff Δ` for `1 / 2 < Δ`. -/
theorem isAbsSummableCoeff_exampleCoeff {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    IsAbsSummableCoeff (exampleCoeff Δ) := by
  have h_int : Summable (fun k : ℤ ↦ |(k : ℝ)| ^ (-(2 * Δ))) :=
    Real.summable_abs_int_rpow (by linarith)
  have h_abs : Summable (fun k : NzInt ↦ |(k.1 : ℝ)| ^ (-2 * Δ)) :=
    (h_int.comp_injective Subtype.coe_injective).congr fun k ↦ by dsimp; rw [neg_mul]
  refine h_abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
  by_cases hk : 1 ≤ k.1
  · rw [exampleCoeff_of_one_le Δ hk, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ k.1)) _),
      abs_of_pos (by exact_mod_cast (by omega : (0 : ℤ) < k.1))]
  · rw [exampleCoeff_of_le_zero Δ (by omega), norm_zero]; exact Real.rpow_nonneg (abs_nonneg _) _

/-- Lacunar trigonometric series `g_Δ(t) = ∑'_{k ≥ 1} k^{-2Δ} exp(2^k i t)`. -/
def lacunarSeries (Δ : ℝ) (t : ℝ) : ℂ := fourierSeries lacunarExampleFreq (exampleCoeff Δ) t

/-- Definitional expansion for `lacunarSeries`. -/
theorem lacunarSeries_def (Δ : ℝ) :
    lacunarSeries Δ = fourierSeries lacunarExampleFreq (exampleCoeff Δ) := rfl

/-- Pointwise evaluation formula for `lacunarSeries`. -/
@[simp, grind =]
theorem lacunarSeries_apply (Δ : ℝ) (t : ℝ) :
    lacunarSeries Δ t = fourierSeries lacunarExampleFreq (exampleCoeff Δ) t := rfl

/-- `lacunarSeries Δ` is `2 * π`-periodic for every `Δ : ℝ`. -/
theorem periodic_lacunarSeries (Δ : ℝ) : Function.Periodic (lacunarSeries Δ) (2 * Real.pi) :=
  periodic_fourierSeries lacunarExampleFreq (exampleCoeff Δ)

/-- `lacunarSeries Δ` is continuous on `ℝ` for `1 / 2 < Δ`. -/
theorem continuous_lacunarSeries {Δ : ℝ} (hΔ : 1 / 2 < Δ) : Continuous (lacunarSeries Δ) :=
  continuous_fourierSeries (isAbsSummableCoeff_exampleCoeff hΔ) lacunarExampleFreq

/-- Representation of `lacunarSeries Δ t` as an infinite sum over positive integers `k : ℕ+`. -/
theorem lacunarSeries_eq_tsum (Δ : ℝ) (t : ℝ) :
    lacunarSeries Δ t =
      ∑' k : ℕ+, (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) * Complex.exp (2 ^ (k : ℕ) * Complex.I * t) := by
  rw [lacunarSeries_apply, fourierSeries_apply,
    tsum_nzInt_of_one_le (fun k hk ↦ by simp [exampleCoeff_of_le_zero Δ hk])]
  refine tsum_congr fun k ↦ ?_
  rw [exampleCoeff_pnat, lacunarExampleFreq_pnat]
  congr 2; push_cast; ring

private lemma rpow_neg_two_mul_le_diff_div {Δ : ℝ} (hΔ : 1 / 2 < Δ) {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) ^ (-2 * Δ) ≤
      (((m - 1 : ℕ) : ℝ) ^ (1 - 2 * Δ) - (m : ℝ) ^ (1 - 2 * Δ)) / (2 * Δ - 1) := by
  let a : ℝ := ((m - 1 : ℕ) : ℝ)
  let b : ℝ := (m : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  have hab : a < b := Nat.cast_lt.mpr (by omega)
  have hba : b - a = 1 := by
    dsimp [a, b]; rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
  let f : ℝ → ℝ := fun x ↦ x ^ (1 - 2 * Δ)
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun x hx ↦
    (Real.continuousAt_rpow_const x (1 - 2 * Δ)
      (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).continuousWithinAt
  have hf_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f ((1 - 2 * Δ) * x ^ (-2 * Δ)) x := fun x hx ↦ by
    simpa [f, show (1 - 2 * Δ) - 1 = -2 * Δ by ring] using
      Real.hasDerivAt_rpow_const (p := 1 - 2 * Δ) (Or.inl (lt_trans ha_pos hx.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hab hf_cont hf_deriv
  have hpow_le : b ^ (-2 * Δ) ≤ c ^ (-2 * Δ) :=
    Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by linarith)
  have hdiff : a ^ (1 - 2 * Δ) - b ^ (1 - 2 * Δ) = (2 * Δ - 1) * c ^ (-2 * Δ) := by
    rw [hba, div_one] at hslope; dsimp [f] at hslope; linarith
  have hden : 0 < 2 * Δ - 1 := by linarith
  rw [le_div_iff₀ hden, mul_comm, hdiff]
  exact mul_le_mul_of_nonneg_left hpow_le hden.le

private lemma sigma2_exampleCoeff_le {Δ : ℝ} (hΔ : 1 / 2 < Δ) {N : ℕ} (hN : 1 ≤ N) :
    sigma2 (exampleCoeff Δ) N ≤ (2 / (2 * Δ - 1)) * (N : ℝ) ^ (1 - 2 * Δ) := by
  rw [sigma2_def]
  let g : ℕ → {k : ℤ // (N : ℤ) < |k|} := fun m ↦ ⟨(N + 1 + m : ℕ), by
    rw [abs_of_nonneg (by positivity)]; omega⟩
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hval : ((N + 1 + a : ℕ) : ℤ) = (N + 1 + b : ℕ) := congrArg Subtype.val hab
    omega
  have hsupp : Function.support (fun k : {k : ℤ // (N : ℤ) < |k|} ↦ ‖exampleCoeff Δ k.1‖) ⊆
      Set.range g := by
    intro k hk
    by_contra hnot
    have hk_le : k.1 ≤ 0 := by
      by_contra hk_pos
      push Not at hk_pos
      have hk_gt : (N : ℤ) < k.1 := by have hk2 := k.2; rwa [abs_of_pos hk_pos] at hk2
      exact hnot ⟨(k.1 - (N + 1 : ℤ)).toNat, Subtype.ext (by dsimp [g]; omega)⟩
    exact hk (by dsimp; rw [exampleCoeff_of_le_zero Δ hk_le, norm_zero])
  rw [← hg_inj.tsum_eq hsupp]
  have hterm : (fun m : ℕ ↦ ‖exampleCoeff Δ (g m).1‖) =
      fun m : ℕ ↦ ((N + 1 + m : ℕ) : ℝ) ^ (-2 * Δ) := by
    ext m
    rw [exampleCoeff_of_one_le Δ (by dsimp [g]; omega), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    rfl
  rw [hterm]
  have hden : 0 < 2 * Δ - 1 := by linarith
  have hsum_le : ∀ K : ℕ, ∑ m ∈ Finset.range K, ((N + 1 + m : ℕ) : ℝ) ^ (-2 * Δ) ≤
      (N : ℝ) ^ (1 - 2 * Δ) / (2 * Δ - 1) := by
    intro K
    have hstep : ∀ m ∈ Finset.range K, ((N + 1 + m : ℕ) : ℝ) ^ (-2 * Δ) ≤
        (((N + m : ℕ) : ℝ) ^ (1 - 2 * Δ) - ((N + (m + 1) : ℕ) : ℝ) ^ (1 - 2 * Δ)) /
          (2 * Δ - 1) := fun m _ ↦ by
      simpa [show N + 1 + m - 1 = N + m by omega, show N + 1 + m = N + (m + 1) by omega] using
        rpow_neg_two_mul_le_diff_div hΔ (by omega : 2 ≤ N + 1 + m)
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.sum_div, Finset.sum_range_sub' (fun m ↦ ((N + m : ℕ) : ℝ) ^ (1 - 2 * Δ)) K]
    simp only [Nat.add_zero]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by positivity) _)) hden.le
  have htsum := Real.tsum_le_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) hsum_le
  calc 2 * ∑' m : ℕ, ((N + 1 + m : ℕ) : ℝ) ^ (-2 * Δ)
      ≤ 2 * ((N : ℝ) ^ (1 - 2 * Δ) / (2 * Δ - 1)) := by linarith
    _ = (2 / (2 * Δ - 1)) * (N : ℝ) ^ (1 - 2 * Δ) := by ring

/-- Lower modulus-of-continuity bound for `lacunarSeries`: for `1 / 2 < Δ`, there exists `C₁ > 0`
such that `C₁ * |log δ|^{-2Δ} ≤ modCont (lacunarSeries Δ) δ` for all `0 < δ < exp (-1)`. -/
theorem exists_lower_modCont_lacunarSeries {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
      C₁ * |Real.log δ| ^ (-2 * Δ) ≤ modCont (lacunarSeries Δ) δ := by
  let A : ℝ := (Real.log Real.pi + 1) / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have hA : 0 < A := by positivity
  refine ⟨2 * A ^ (-2 * Δ), by positivity, fun δ hδ0 hδ1 ↦ ?_⟩
  have hlogδ_lt : Real.log δ < -1 := by simpa [Real.log_exp] using Real.log_lt_log hδ0 hδ1
  have habs_logδ : 1 < |Real.log δ| := by rw [abs_of_neg (by linarith)]; linarith
  have hexp_lt : Real.exp (-1 : ℝ) < Real.pi / 2 := by
    have hpi_div : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by positivity), inv_div]
    linarith [Real.exp_one_gt_two, hpi_div]
  have h2_lt : 2 < Real.pi / δ := (lt_div_iff₀ hδ0).mpr (by linarith [hδ1.trans hexp_lt])
  have hratio_gt : 1 < Real.log (Real.pi / δ) / Real.log 2 :=
    (one_lt_div hlog2).mpr (Real.log_lt_log (by norm_num) h2_lt)
  let k : ℕ := Nat.ceil (Real.log (Real.pi / δ) / Real.log 2)
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (lt_trans zero_lt_one hratio_gt)
  let kp : ℕ+ := ⟨k, hk_pos⟩
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hpow_ge : Real.pi / δ ≤ (2 : ℝ) ^ k := by
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hlog2).mp (Nat.le_ceil _ : _ ≤ (k : ℝ)))
    rwa [Real.exp_log (div_pos Real.pi_pos hδ0), ← two_pow_eq_exp] at hexp
  have hpi_div_le : Real.pi / (2 : ℝ) ^ k ≤ δ := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hδ0).mp hpow_ge
  have hcoeff := norm_coeff_le_half_modCont_of_strict (isAbsSummableCoeff_exampleCoeff hΔ)
    isStrictFreqSeq_lacunarExampleFreq (k := (kp : ℤ)) (Int.natCast_ne_zero.mpr kp.ne_zero)
  have hnorm_c : ‖exampleCoeff Δ (kp : ℤ)‖ = (k : ℝ) ^ (-2 * Δ) := by
    have hkp : ((kp : ℕ) : ℝ) = (k : ℝ) := rfl
    rw [exampleCoeff_pnat, Complex.norm_real, Real.norm_eq_abs, hkp,
      abs_of_nonneg (Real.rpow_nonneg hk_real_pos.le _)]
  have hfreq_abs : |(lacunarExampleFreq (kp : ℤ) : ℝ)| = (2 : ℝ) ^ k := by
    rw [lacunarExampleFreq_pnat]; push_cast; exact abs_of_pos (by positivity)
  rw [hnorm_c, hfreq_abs] at hcoeff
  have hmono := modCont_mono_of_periodic_continuous (periodic_lacunarSeries Δ)
    (continuous_lacunarSeries hΔ) hpi_div_le
  have hmod_ge : 2 * (k : ℝ) ^ (-2 * Δ) ≤ modCont (lacunarSeries Δ) δ := by
    change 2 * (k : ℝ) ^ (-2 * Δ) ≤ modCont (fourierSeries lacunarExampleFreq (exampleCoeff Δ)) δ
    change modCont (fourierSeries lacunarExampleFreq (exampleCoeff Δ)) (Real.pi / (2 : ℝ) ^ k) ≤
      modCont (fourierSeries lacunarExampleFreq (exampleCoeff Δ)) δ at hmono
    linarith
  have hk_lt_add : (k : ℝ) < (Real.log Real.pi + |Real.log δ|) / Real.log 2 + 1 := by
    have hlog_pi_div : Real.log (Real.pi / δ) = Real.log Real.pi + |Real.log δ| := by
      rw [Real.log_div Real.pi_ne_zero hδ0.ne', abs_of_neg (by linarith)]; ring
    have hceil := Nat.ceil_lt_add_one (lt_trans zero_lt_one hratio_gt).le
    change (k : ℝ) < Real.log (Real.pi / δ) / Real.log 2 + 1 at hceil
    rwa [hlog_pi_div] at hceil
  have hk_le_A : (k : ℝ) ≤ A * |Real.log δ| := by
    have h1 : Real.log Real.pi + |Real.log δ| ≤ (Real.log Real.pi + 1) * |Real.log δ| := by
      linarith [le_mul_of_one_le_right hlogpi.le habs_logδ.le]
    have hd : (Real.log Real.pi + |Real.log δ|) / Real.log 2 ≤
        ((Real.log Real.pi + 1) / Real.log 2) * |Real.log δ| := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1 hlog2.le
    have hmul_dist : A * |Real.log δ| =
        ((Real.log Real.pi + 1) / Real.log 2) * |Real.log δ| + |Real.log δ| := by
      dsimp [A]; ring
    linarith
  have hrpow_ge : A ^ (-2 * Δ) * |Real.log δ| ^ (-2 * Δ) ≤ (k : ℝ) ^ (-2 * Δ) := by
    rw [← Real.mul_rpow hA.le (by linarith : 0 ≤ |Real.log δ|)]
    exact Real.rpow_le_rpow_of_nonpos hk_real_pos hk_le_A (by linarith)
  calc 2 * A ^ (-2 * Δ) * |Real.log δ| ^ (-2 * Δ)
      = 2 * (A ^ (-2 * Δ) * |Real.log δ| ^ (-2 * Δ)) := by ring
    _ ≤ 2 * (k : ℝ) ^ (-2 * Δ) := by gcongr
    _ ≤ modCont (lacunarSeries Δ) δ := hmod_ge

private lemma sigma1_lacunarExampleFreq_le (Δ : ℝ) (N : ℕ) :
    sigma1 (exampleCoeff Δ) lacunarExampleFreq N ≤
      4 * l1NormCoeff (exampleCoeff Δ) * (N : ℝ) * (2 : ℝ) ^ N := by
  rw [sigma1_odd_freq_eq (f := fun m ↦ 2 ^ m)
    (fun m hm ↦ by rw [lacunarExampleFreq_of_one_le (by exact_mod_cast hm)]; simp)
    (fun m hm ↦ by rw [lacunarExampleFreq_of_le_neg_one (by omega)]; simp)]
  have hL : 0 ≤ l1NormCoeff (exampleCoeff Δ) := tsum_nonneg fun _ ↦ norm_nonneg _
  have hm_le : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ((2 ^ m : ℕ) : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 N, (N : ℝ) * (2 : ℝ) ^ m := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm; push_cast
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.2) (by positivity)
  have hgeom : ∑ m ∈ Finset.Icc 1 N, (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (N + 1) := by
    have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun m hm ↦ by
      simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    have hsum : ∑ m ∈ Finset.range (N + 1), (2 : ℝ) ^ m = (2 : ℝ) ^ (N + 1) - 1 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
      (by linarith)
  have hsum_le : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ((2 ^ m : ℕ) : ℝ) ≤
      2 * (N : ℝ) * (2 : ℝ) ^ N :=
    hm_le.trans <| (Finset.mul_sum _ _ _).symm.trans_le <|
      (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg N)).trans_eq (by rw [pow_succ']; ring)
  calc 2 * l1NormCoeff (exampleCoeff Δ) * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ((2 ^ m : ℕ) : ℝ)
      ≤ 2 * l1NormCoeff (exampleCoeff Δ) * (2 * (N : ℝ) * (2 : ℝ) ^ N) := by gcongr
    _ = 4 * l1NormCoeff (exampleCoeff Δ) * (N : ℝ) * (2 : ℝ) ^ N := by ring

/-- Upper modulus-of-continuity bound for `lacunarSeries`: for `1 / 2 < Δ`, there exists `C₂ > 0`
such that `modCont (lacunarSeries Δ) δ ≤ C₂ * |log δ|^{1 - 2Δ}` for all `0 < δ < exp (-1)`. -/
theorem exists_upper_modCont_lacunarSeries {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-1) →
      modCont (lacunarSeries Δ) δ ≤ C₂ * |Real.log δ| ^ (1 - 2 * Δ) := by
  let L : ℝ := l1NormCoeff (exampleCoeff Δ)
  have hL : 0 ≤ L := tsum_nonneg fun _ ↦ norm_nonneg _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2Δ : 0 < 2 * Δ - 1 := by linarith
  let n0 : ℕ := Nat.ceil (2 * Δ)
  let K1 : ℝ := (32 * L * Real.exp (-1) + (2 / (2 * Δ - 1)) * (2 : ℝ) ^ (1 - 2 * Δ)) *
    (6 * Real.log 2) ^ (2 * Δ - 1)
  let K2 : ℝ := (4 * L / (2 * Real.log 2)) * ((2 : ℝ) ^ n0 * (n0.factorial : ℝ)) +
    (2 / (2 * Δ - 1)) * (4 * Real.log 2) ^ (2 * Δ - 1)
  let C2 : ℝ := max 1 (max K1 K2)
  refine ⟨C2, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun δ hδ0 hδ1 ↦ ?_⟩
  have hlogδ_lt : Real.log δ < -1 := by simpa [Real.log_exp] using Real.log_lt_log hδ0 hδ1
  let x : ℝ := |Real.log δ|
  have hx1 : 1 < x := by dsimp [x]; rw [abs_of_neg (by linarith)]; linarith
  have hx_eq : Real.log δ = -x := by dsimp [x]; rw [abs_of_neg (by linarith)]; ring
  let Mnat : ℕ := Nat.floor (x / (2 * Real.log 2))
  let N : ℕ := max 2 Mnat
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := le_trans (by decide) hN2
  have hbase_le : modCont (lacunarSeries Δ) δ ≤
      δ * (4 * L * (N : ℝ) * (2 : ℝ) ^ N) + (2 / (2 * Δ - 1)) * (N : ℝ) ^ (1 - 2 * Δ) :=
    (modCont_fourierSeries_le_step (isAbsSummableCoeff_exampleCoeff hΔ) lacunarExampleFreq hN2
      hδ0.le).trans (add_le_add
        (mul_le_mul_of_nonneg_left (sigma1_lacunarExampleFreq_le Δ N) hδ0.le)
        (sigma2_exampleCoeff_le hΔ hN1))
  by_cases hM : Mnat ≤ 2
  · have hN_eq : N = 2 := by dsimp [N]; omega
    have hx_lt : x < 6 * Real.log 2 := by
      have hfl : x / (2 * Real.log 2) < (Mnat : ℝ) + 1 := Nat.lt_floor_add_one _
      have hM_real : (Mnat : ℝ) ≤ 2 := Nat.cast_le.mpr hM
      have h3 : x / (2 * Real.log 2) < 3 := by linarith
      exact ((div_lt_iff₀ (mul_pos zero_lt_two hlog2)).mp h3).trans_eq (by ring)
    have hterm1 : δ * (4 * L * (N : ℝ) * (2 : ℝ) ^ N) ≤ 32 * L * Real.exp (-1) := by
      rw [hN_eq]; norm_num; calc δ * (4 * L * 2 * 4) = 32 * L * δ := by ring
        _ ≤ 32 * L * Real.exp (-1) := by gcongr
    have hterm2 : (2 / (2 * Δ - 1)) * (N : ℝ) ^ (1 - 2 * Δ) =
        (2 / (2 * Δ - 1)) * (2 : ℝ) ^ (1 - 2 * Δ) := by rw [hN_eq]; norm_num
    have hconst_nn : 0 ≤ 32 * L * Real.exp (-1) + (2 / (2 * Δ - 1)) * (2 : ℝ) ^ (1 - 2 * Δ) :=
      add_nonneg (by positivity) (mul_nonneg (div_nonneg (by positivity) h2Δ.le) (by positivity))
    have hK1 := (show δ * (4 * L * (N : ℝ) * (2 : ℝ) ^ N) +
        (2 / (2 * Δ - 1)) * (N : ℝ) ^ (1 - 2 * Δ) ≤
        32 * L * Real.exp (-1) + (2 / (2 * Δ - 1)) * (2 : ℝ) ^ (1 - 2 * Δ) by linarith).trans
      (const_le_mul_rpow_neg hΔ hconst_nn (by linarith : 0 < x) hx_lt.le)
    exact (hbase_le.trans (hK1.trans_eq (by dsimp [K1]))).trans <| mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg (by linarith) _)
  · push Not at hM
    have hN_eq : N = Mnat := by dsimp [N]; omega
    have hN_le_x : (N : ℝ) ≤ x / (2 * Real.log 2) := by
      rw [hN_eq]; exact Nat.floor_le (by positivity)
    have hδ_pow : δ * (2 : ℝ) ^ N ≤ Real.exp (-x / 2) := by
      have hmul := mul_le_mul_of_nonneg_right hN_le_x hlog2.le
      have hcalc : x / (2 * Real.log 2) * Real.log 2 = x / 2 := by field_simp [hlog2.ne']
      rw [show δ = Real.exp (-x) by rw [← hx_eq, Real.exp_log hδ0], two_pow_eq_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hterm1 : δ * (4 * L * (N : ℝ) * (2 : ℝ) ^ N) ≤
        (4 * L / (2 * Real.log 2)) * ((2 : ℝ) ^ n0 * (n0.factorial : ℝ)) * x ^ (1 - 2 * Δ) := by
      have hA : δ * (4 * L * (N : ℝ) * (2 : ℝ) ^ N) ≤
          (4 * L / (2 * Real.log 2)) * (x * Real.exp (-x / 2)) :=
        calc δ * (4 * L * (N : ℝ) * (2 : ℝ) ^ N) = 4 * L * (N : ℝ) * (δ * (2 : ℝ) ^ N) := by ring
          _ ≤ 4 * L * (x / (2 * Real.log 2)) * Real.exp (-x / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hN_le_x (by positivity))
                hδ_pow (by positivity) (by positivity)
          _ = _ := by ring
      have hpow := rpow_mul_exp_neg_half_le (2 * Δ) hx1.le
      have hsplit : x = x ^ (2 * Δ) * x ^ (1 - 2 * Δ) := by
        rw [← Real.rpow_add (by linarith), show 2 * Δ + (1 - 2 * Δ) = 1 by ring, Real.rpow_one]
      have hB : x * Real.exp (-x / 2) ≤ (2 : ℝ) ^ n0 * (n0.factorial : ℝ) * x ^ (1 - 2 * Δ) :=
        calc x * Real.exp (-x / 2)
            = (x ^ (2 * Δ) * x ^ (1 - 2 * Δ)) * Real.exp (-x / 2) := by rw [← hsplit]
          _ = (x ^ (2 * Δ) * Real.exp (-x / 2)) * x ^ (1 - 2 * Δ) := by ring
          _ ≤ ((2 : ℝ) ^ n0 * (n0.factorial : ℝ)) * x ^ (1 - 2 * Δ) :=
              mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by linarith) _)
      calc δ * (4 * L * (N : ℝ) * (2 : ℝ) ^ N)
          ≤ (4 * L / (2 * Real.log 2)) * (x * Real.exp (-x / 2)) := hA
        _ ≤ _ := (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring)
    have hN_ge_x : x / (4 * Real.log 2) ≤ (N : ℝ) := by
      have hfl : x / (2 * Real.log 2) < (N : ℝ) + 1 := by rw [hN_eq]; exact Nat.lt_floor_add_one _
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hdiv : x / (4 * Real.log 2) = (x / (2 * Real.log 2)) / 2 := by ring
      linarith
    have hterm2 := rpow_neg_le_const_mul_of_div_le hΔ (by linarith : 0 < x)
      (by positivity : 0 < 4 * Real.log 2) hN_ge_x
    exact (hbase_le.trans (by dsimp [K2]; linarith)).trans <| mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_max_right _ _)) (Real.rpow_nonneg (by linarith) _)

/-! ### 2. Superlacunar Example (`2^{2^k}` Frequencies) -/

/-- Superlacunar frequency sequence `n(k) = 2^{2^k}` for `k ≥ 1`, `-2^{2^{-k}}` for `k ≤ -1`,
and `0` at `k = 0`. -/
def superlacunarExampleFreq (k : ℤ) : ℤ :=
  if 1 ≤ k then 2 ^ (2 ^ k.toNat) else if k ≤ -1 then -(2 ^ (2 ^ (-k).toNat)) else 0

/-- Definitional expansion for `superlacunarExampleFreq`. -/
theorem superlacunarExampleFreq_def (k : ℤ) :
    superlacunarExampleFreq k =
      if 1 ≤ k then 2 ^ (2 ^ k.toNat) else if k ≤ -1 then -(2 ^ (2 ^ (-k).toNat)) else 0 :=
  rfl

/-- Evaluation of `superlacunarExampleFreq` on positive indices `1 ≤ k`. -/
theorem superlacunarExampleFreq_of_one_le {k : ℤ} (hk : 1 ≤ k) :
    superlacunarExampleFreq k = 2 ^ (2 ^ k.toNat) := by
  simp [superlacunarExampleFreq, hk]

/-- Evaluation of `superlacunarExampleFreq` on negative indices `k ≤ -1`. -/
theorem superlacunarExampleFreq_of_le_neg_one {k : ℤ} (hk : k ≤ -1) :
    superlacunarExampleFreq k = -(2 ^ (2 ^ (-k).toNat)) := by
  have hk1 : ¬(1 : ℤ) ≤ k := by omega
  simp [superlacunarExampleFreq, hk1, hk]

/-- Evaluation of `superlacunarExampleFreq` at `0`. -/
theorem superlacunarExampleFreq_zero : superlacunarExampleFreq 0 = 0 := by
  simp [superlacunarExampleFreq]

/-- Evaluation of `superlacunarExampleFreq` at a positive integer `k : ℕ+`. -/
@[simp]
theorem superlacunarExampleFreq_pnat (k : ℕ+) :
    superlacunarExampleFreq (k : ℤ) = (superlacunarNatFreq k : ℤ) := by
  rw [superlacunarExampleFreq_of_one_le (by exact_mod_cast k.pos), superlacunarNatFreq_def]; simp

/-- `superlacunarExampleFreq` is a strict frequency sequence. -/
theorem isStrictFreqSeq_superlacunarExampleFreq : IsStrictFreqSeq superlacunarExampleFreq := by
  refine ⟨by norm_num [superlacunarExampleFreq], by norm_num [superlacunarExampleFreq], ?_, ?_⟩
  · intro k hk
    rw [superlacunarExampleFreq_of_one_le hk, superlacunarExampleFreq_of_one_le (by omega),
      show (k + 1).toNat = k.toNat + 1 by omega, pow_succ, pow_mul, sq]
    have hnat : 2 ≤ 2 ^ (2 ^ k.toNat) :=
      Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.one_le_two_pow (n := k.toNat))
    have hpow : (2 : ℤ) ≤ (2 : ℤ) ^ (2 ^ k.toNat) := by exact_mod_cast hnat
    nlinarith
  · intro k hk
    rw [superlacunarExampleFreq_of_le_neg_one (by omega),
      superlacunarExampleFreq_of_le_neg_one (by omega),
      show (-(k - 1)).toNat = (-k).toNat + 1 by omega, pow_succ, pow_mul, sq]
    have hnat : 2 ≤ 2 ^ (2 ^ (-k).toNat) :=
      Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.one_le_two_pow (n := (-k).toNat))
    have hpow : (2 : ℤ) ≤ (2 : ℤ) ^ (2 ^ (-k).toNat) := by exact_mod_cast hnat
    nlinarith

/-- `superlacunarExampleFreq` is a superlacunar frequency sequence. -/
theorem isSuperlacunarFreqSeq_superlacunarExampleFreq :
    IsSuperlacunarFreqSeq superlacunarExampleFreq := by
  rw [isSuperlacunarFreqSeq_def]
  have htend : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (2 ^ (k + 1))) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine ⟨N, fun k hk ↦ hN.trans ((Nat.cast_le.mpr hk).trans ?_)⟩
    have h1 : k ≤ 2 ^ (k + 1) := (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast h1.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  refine ⟨isStrictFreqSeq_superlacunarExampleFreq.isAdmFreqSeq, ?_, ?_⟩
  · refine htend.congr fun k ↦ ?_
    rw [superlacunarExampleFreq_of_one_le (by omega), superlacunarExampleFreq_of_one_le (by omega),
      show ((k : ℤ) + 2).toNat = k + 2 by omega, show ((k : ℤ) + 1).toNat = k + 1 by omega]
    have hnum : (2 : ℝ) ^ (2 ^ (k + 2)) = (2 : ℝ) ^ (2 ^ (k + 1)) * (2 : ℝ) ^ (2 ^ (k + 1)) := by
      rw [show k + 2 = (k + 1) + 1 by ring, pow_succ, pow_mul, sq]
    push_cast
    rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero (2 ^ (k + 1)) two_ne_zero)]
  · refine htend.congr fun k ↦ ?_
    rw [show -(k + 2 : ℤ) = -((k : ℤ) + 2) by ring,
      show -(k + 1 : ℤ) = -((k : ℤ) + 1) by ring,
      superlacunarExampleFreq_of_le_neg_one (by omega),
      superlacunarExampleFreq_of_le_neg_one (by omega),
      show (-(-((k : ℤ) + 2))).toNat = k + 2 by omega,
      show (-(-((k : ℤ) + 1))).toNat = k + 1 by omega]
    have hnum : (2 : ℝ) ^ (2 ^ (k + 2)) = (2 : ℝ) ^ (2 ^ (k + 1)) * (2 : ℝ) ^ (2 ^ (k + 1)) := by
      rw [show k + 2 = (k + 1) + 1 by ring, pow_succ, pow_mul, sq]
    push_cast
    rw [abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity), hnum,
      mul_div_cancel_left₀ _ (pow_ne_zero (2 ^ (k + 1)) two_ne_zero)]

/-- `superlacunarExampleFreq` is a lacunar frequency sequence. -/
theorem isLacunarFreqSeq_superlacunarExampleFreq : IsLacunarFreqSeq superlacunarExampleFreq :=
  isSuperlacunarFreqSeq_superlacunarExampleFreq.isLacunarFreqSeq

/-- Superlacunar trigonometric series `s_Δ(t) = ∑'_{k ≥ 1} k^{-2Δ} exp(i 2^{2^k} t)`. -/
def superlacunarSeries (Δ : ℝ) (t : ℝ) : ℂ :=
  fourierSeries superlacunarExampleFreq (exampleCoeff Δ) t

/-- Definitional expansion for `superlacunarSeries`. -/
theorem superlacunarSeries_def (Δ : ℝ) :
    superlacunarSeries Δ = fourierSeries superlacunarExampleFreq (exampleCoeff Δ) :=
  rfl

/-- Pointwise evaluation formula for `superlacunarSeries`. -/
@[simp, grind =]
theorem superlacunarSeries_apply (Δ : ℝ) (t : ℝ) :
    superlacunarSeries Δ t = fourierSeries superlacunarExampleFreq (exampleCoeff Δ) t :=
  rfl

/-- `superlacunarSeries Δ` is `2 * π`-periodic for every `Δ : ℝ`. -/
theorem periodic_superlacunarSeries (Δ : ℝ) :
    Function.Periodic (superlacunarSeries Δ) (2 * Real.pi) :=
  periodic_fourierSeries superlacunarExampleFreq (exampleCoeff Δ)

/-- `superlacunarSeries Δ` is continuous on `ℝ` for `1 / 2 < Δ`. -/
theorem continuous_superlacunarSeries {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    Continuous (superlacunarSeries Δ) :=
  continuous_fourierSeries (isAbsSummableCoeff_exampleCoeff hΔ) superlacunarExampleFreq

/-- Representation of `superlacunarSeries Δ t` as an infinite sum over positive integers
`k : ℕ+`. -/
theorem superlacunarSeries_eq_tsum (Δ : ℝ) (t : ℝ) :
    superlacunarSeries Δ t =
      ∑' k : ℕ+, (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) *
        Complex.exp (2 ^ (2 ^ (k : ℕ)) * Complex.I * t) := by
  rw [superlacunarSeries_apply, fourierSeries_apply,
    tsum_nzInt_of_one_le (fun k hk ↦ by simp [exampleCoeff_of_le_zero Δ hk])]
  refine tsum_congr fun k ↦ ?_
  rw [exampleCoeff_pnat, superlacunarExampleFreq_pnat, superlacunarNatFreq_def]
  congr 2; push_cast; ring

private lemma exists_lower_modCont_superlacunar_of_coeff {Δ : ℝ} (hΔ : 1 / 2 < Δ) {c : ℤ → ℂ}
    (hc : IsAbsSummableCoeff c) (hnorm : ∀ k : ℕ+, ‖c (k : ℤ)‖ = (k : ℝ) ^ (-2 * Δ)) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-Real.exp 1) →
      C₃ * (Real.log |Real.log δ|) ^ (-2 * Δ) ≤
        modCont (fourierSeries superlacunarExampleFreq c) δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have h2_lt_pi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  let B1 : ℝ := Real.log ((Real.log Real.pi + 1) / Real.log 2)
  have hB1 : 0 < B1 := Real.log_pos <| (one_lt_div hlog2).mpr
    (by linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2_lt_pi])
  let B : ℝ := (B1 + 1) / Real.log 2 + 1
  have hB : 0 < B := by positivity
  refine ⟨2 * B ^ (-2 * Δ), by positivity, fun δ hδ0 hδ1 ↦ ?_⟩
  have hlogδ_lt : Real.log δ < -Real.exp 1 := by
    simpa [Real.log_exp] using Real.log_lt_log hδ0 hδ1
  have hx_gt : Real.exp 1 < |Real.log δ| := by
    rw [abs_of_neg (by linarith [Real.exp_pos 1])]; linarith
  have hx1 : 1 < |Real.log δ| := lt_trans (by linarith [Real.exp_one_gt_two]) hx_gt
  have hy_gt : 1 < Real.log |Real.log δ| := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx_gt
  have h4_lt : 4 < Real.pi / δ := by
    have hexp2 : (4 : ℝ) < Real.exp (Real.exp 1) := by
      have h2e : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_two]
      exact h2e.trans (Real.exp_lt_exp.mpr Real.exp_one_gt_two)
    have hδ_inv : δ < 1 / 4 := hδ1.trans <| by
      rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by positivity) (by norm_num; exact hexp2)
    rw [lt_div_iff₀ hδ0]; nlinarith [Real.pi_gt_three, hδ0]
  have hratio1_gt : 2 < Real.log (Real.pi / δ) / Real.log 2 := by
    rw [lt_div_iff₀ hlog2, show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) h4_lt
  have hratio2_gt : 1 < Real.log (Real.log (Real.pi / δ) / Real.log 2) / Real.log 2 :=
    (one_lt_div hlog2).mpr (Real.log_lt_log (by norm_num) hratio1_gt)
  let k : ℕ := Nat.ceil (Real.log (Real.log (Real.pi / δ) / Real.log 2) / Real.log 2)
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (lt_trans zero_lt_one hratio2_gt)
  let kp : ℕ+ := ⟨k, hk_pos⟩
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hpow1_ge : Real.log (Real.pi / δ) / Real.log 2 ≤ (2 : ℝ) ^ k := by
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hlog2).mp (Nat.le_ceil _ : _ ≤ (k : ℝ)))
    rwa [Real.exp_log (by linarith), ← two_pow_eq_exp] at hexp
  have hpow2_ge : Real.pi / δ ≤ (2 : ℝ) ^ (2 ^ k) := by
    have hmul : Real.log (Real.pi / δ) ≤ ((2 ^ k : ℕ) : ℝ) * Real.log 2 := by
      push_cast; exact (div_le_iff₀ hlog2).mp hpow1_ge
    have hexp := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_log (div_pos Real.pi_pos hδ0), ← two_pow_eq_exp] at hexp
  have hpi_div_le : Real.pi / (2 : ℝ) ^ (2 ^ k) ≤ δ := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hδ0).mp hpow2_ge
  have hcoeff := norm_coeff_le_half_modCont_of_strict hc
    isStrictFreqSeq_superlacunarExampleFreq (k := (kp : ℤ)) (Int.natCast_ne_zero.mpr kp.ne_zero)
  have hfreq_abs : |(superlacunarExampleFreq (kp : ℤ) : ℝ)| = (2 : ℝ) ^ (2 ^ k) := by
    rw [superlacunarExampleFreq_pnat, superlacunarNatFreq_def]; push_cast
    exact abs_of_pos (by positivity)
  rw [hnorm kp, hfreq_abs] at hcoeff
  have hmono := modCont_mono_of_periodic_continuous
    (periodic_fourierSeries superlacunarExampleFreq c)
    (continuous_fourierSeries hc superlacunarExampleFreq) hpi_div_le
  have hmod_ge : 2 * (k : ℝ) ^ (-2 * Δ) ≤ modCont (fourierSeries superlacunarExampleFreq c) δ := by
    change 2 * (kp : ℝ) ^ (-2 * Δ) ≤ modCont (fourierSeries superlacunarExampleFreq c) δ at *
    linarith
  have hk_lt_add :
      (k : ℝ) < Real.log (Real.log (Real.pi / δ) / Real.log 2) / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (lt_trans zero_lt_one hratio2_gt).le
  have hlog_pi_div : Real.log (Real.pi / δ) = Real.log Real.pi + |Real.log δ| := by
    rw [Real.log_div Real.pi_ne_zero hδ0.ne', abs_of_neg (by linarith [Real.exp_pos 1])]; ring
  have hratio1_le : Real.log (Real.pi / δ) / Real.log 2 ≤
      ((Real.log Real.pi + 1) / Real.log 2) * |Real.log δ| := by
    rw [hlog_pi_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (by linarith [le_mul_of_one_le_right hlogpi.le hx1.le]) hlog2.le
  have hlog_ratio1_le : Real.log (Real.log (Real.pi / δ) / Real.log 2) ≤
      B1 + Real.log |Real.log δ| := by
    calc Real.log (Real.log (Real.pi / δ) / Real.log 2)
        ≤ Real.log (((Real.log Real.pi + 1) / Real.log 2) * |Real.log δ|) :=
          Real.log_le_log (by linarith) hratio1_le
      _ = B1 + Real.log |Real.log δ| :=
          Real.log_mul (by positivity : ((Real.log Real.pi + 1) / Real.log 2) ≠ 0) (by linarith)
  have hk_le_B : (k : ℝ) ≤ B * Real.log |Real.log δ| := by
    have hnum : B1 + Real.log |Real.log δ| ≤ (B1 + 1) * Real.log |Real.log δ| := by
      linarith [le_mul_of_one_le_right hB1.le hy_gt.le]
    have hd : (B1 + Real.log |Real.log δ|) / Real.log 2 ≤
        ((B1 + 1) / Real.log 2) * Real.log |Real.log δ| := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hnum hlog2.le
    have hstep : Real.log (Real.log (Real.pi / δ) / Real.log 2) / Real.log 2 + 1 ≤
        (B1 + Real.log |Real.log δ|) / Real.log 2 + 1 := by gcongr
    have hmul_dist : B * Real.log |Real.log δ| =
        ((B1 + 1) / Real.log 2) * Real.log |Real.log δ| + Real.log |Real.log δ| := by
      dsimp [B]; ring
    linarith
  have hrpow_ge : B ^ (-2 * Δ) * (Real.log |Real.log δ|) ^ (-2 * Δ) ≤ (k : ℝ) ^ (-2 * Δ) := by
    rw [← Real.mul_rpow hB.le (by linarith : 0 ≤ Real.log |Real.log δ|)]
    exact Real.rpow_le_rpow_of_nonpos hk_real_pos hk_le_B (by linarith)
  calc 2 * B ^ (-2 * Δ) * (Real.log |Real.log δ|) ^ (-2 * Δ)
      = 2 * (B ^ (-2 * Δ) * (Real.log |Real.log δ|) ^ (-2 * Δ)) := by ring
    _ ≤ 2 * (k : ℝ) ^ (-2 * Δ) := by gcongr
    _ ≤ modCont (fourierSeries superlacunarExampleFreq c) δ := hmod_ge

/-- Lower modulus-of-continuity bound for `superlacunarSeries`: for `1 / 2 < Δ`, there exists
`C₃ > 0` such that `C₃ * (log |log δ|)^{-2Δ} ≤ modCont (superlacunarSeries Δ) δ` for all
`0 < δ < exp (-exp 1)`. -/
theorem exists_lower_modCont_superlacunarSeries {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-Real.exp 1) →
      C₃ * (Real.log |Real.log δ|) ^ (-2 * Δ) ≤ modCont (superlacunarSeries Δ) δ := by
  refine exists_lower_modCont_superlacunar_of_coeff hΔ (isAbsSummableCoeff_exampleCoeff hΔ)
    (fun k ↦ ?_)
  rw [exampleCoeff_pnat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

private lemma sigma1_superlacunarExampleFreq_le (Δ : ℝ) (N : ℕ) :
    sigma1 (exampleCoeff Δ) superlacunarExampleFreq N ≤
      2 * l1NormCoeff (exampleCoeff Δ) * (N : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ N) := by
  rw [sigma1_odd_freq_eq (f := fun m ↦ 2 ^ (2 ^ m))
    (fun m hm ↦ by rw [superlacunarExampleFreq_of_one_le (by exact_mod_cast hm)]; simp)
    (fun m hm ↦ by rw [superlacunarExampleFreq_of_le_neg_one (by omega)]; simp)]
  have hL : 0 ≤ l1NormCoeff (exampleCoeff Δ) := tsum_nonneg fun _ ↦ norm_nonneg _
  have hterm_le : ∀ m ∈ Finset.Icc 1 N,
      (m : ℝ) * ((2 ^ (2 ^ m) : ℕ) : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (2 ^ N) := by
    intro m hm
    rw [Finset.mem_Icc] at hm; push_cast
    have hpow : (2 : ℝ) ^ (2 ^ m) ≤ (2 : ℝ) ^ (2 ^ N) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2)
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) hm.2)
    exact mul_le_mul (Nat.cast_le.mpr hm.2) hpow (by positivity) (Nat.cast_nonneg N)
  have hsum_le : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ((2 ^ (2 ^ m) : ℕ) : ℝ) ≤
      (N : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ N) := by
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp only [Nat.add_sub_cancel]; ring_nf; rfl
  calc 2 * l1NormCoeff (exampleCoeff Δ) *
        ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * ((2 ^ (2 ^ m) : ℕ) : ℝ)
      ≤ 2 * l1NormCoeff (exampleCoeff Δ) * ((N : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ N)) := by gcongr
    _ = 2 * l1NormCoeff (exampleCoeff Δ) * (N : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ N) := by ring

/-- Upper modulus-of-continuity bound for `superlacunarSeries`: for `1 / 2 < Δ`, there exists
`C₄ > 0` such that `modCont (superlacunarSeries Δ) δ ≤ C₄ * (log |log δ|)^{1 - 2Δ}` for all
`0 < δ < exp (-exp 1)`. -/
theorem exists_upper_modCont_superlacunarSeries {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-Real.exp 1) →
      modCont (superlacunarSeries Δ) δ ≤ C₄ * (Real.log |Real.log δ|) ^ (1 - 2 * Δ) := by
  let L : ℝ := l1NormCoeff (exampleCoeff Δ)
  have hL : 0 ≤ L := tsum_nonneg fun _ ↦ norm_nonneg _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2log2_pos : 0 < 2 * Real.log 2 := mul_pos zero_lt_two hlog2
  have hlog2_lt1 : Real.log 2 < 1 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
  have h2log2_gt1 : 1 < 2 * Real.log 2 := by
    have hlog := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three] :
      Real.exp 1 < (2 : ℝ) ^ (2 : ℕ))
    rw [Real.log_exp, Real.log_pow] at hlog; simpa using hlog
  have hlog_2log2_lt1 : Real.log (2 * Real.log 2) < 1 := by
    simpa [Real.log_exp] using Real.log_lt_log h2log2_pos
      (by linarith [Real.exp_one_gt_two] : 2 * Real.log 2 < Real.exp 1)
  have h2Δ : 0 < 2 * Δ - 1 := by linarith
  let n0 : ℕ := Nat.ceil (2 * Δ + 1)
  let K1 : ℝ := (128 * L * Real.exp (-Real.exp 1) + (2 / (2 * Δ - 1)) * (2 : ℝ) ^ (1 - 2 * Δ)) *
    (Real.log (16 * Real.log 2)) ^ (2 * Δ - 1)
  let K2 : ℝ := (2 * L / (2 * Real.log 2) ^ 2) * ((2 : ℝ) ^ n0 * (n0.factorial : ℝ)) +
    (2 / (2 * Δ - 1)) * (8 * Real.log 2) ^ (2 * Δ - 1)
  let C4 : ℝ := max 1 (max K1 K2)
  refine ⟨C4, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun δ hδ0 hδ1 ↦ ?_⟩
  have hlogδ_lt : Real.log δ < -Real.exp 1 := by
    simpa [Real.log_exp] using Real.log_lt_log hδ0 hδ1
  let x : ℝ := |Real.log δ|
  have hx_gt : Real.exp 1 < x := by
    dsimp [x]; rw [abs_of_neg (by linarith [Real.exp_pos 1])]; linarith
  have hx1 : 1 < x := lt_trans (by linarith [Real.exp_one_gt_two]) hx_gt
  have hx_eq : Real.log δ = -x := by
    dsimp [x]; rw [abs_of_neg (by linarith [Real.exp_pos 1])]; ring
  let y : ℝ := Real.log x
  have hy_gt : 1 < y := by
    dsimp [y]; simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx_gt
  have hy_le_x : y ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog_div_pos : 0 < Real.log (x / (2 * Real.log 2)) / Real.log 2 :=
    div_pos (Real.log_pos ((one_lt_div h2log2_pos).mpr
      (by linarith [Real.exp_one_gt_two, hlog2_lt1]))) hlog2
  let Mnat : ℕ := Nat.floor (Real.log (x / (2 * Real.log 2)) / Real.log 2)
  let N : ℕ := max 2 Mnat
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := le_trans (by decide) hN2
  have hbase_le : modCont (superlacunarSeries Δ) δ ≤
      δ * (2 * L * (N : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ N)) +
        (2 / (2 * Δ - 1)) * (N : ℝ) ^ (1 - 2 * Δ) :=
    (modCont_fourierSeries_le_step (isAbsSummableCoeff_exampleCoeff hΔ) superlacunarExampleFreq hN2
      hδ0.le).trans (add_le_add
        (mul_le_mul_of_nonneg_left (sigma1_superlacunarExampleFreq_le Δ N) hδ0.le)
        (sigma2_exampleCoeff_le hΔ hN1))
  by_cases hM : Mnat ≤ 2
  · have hN_eq : N = 2 := by dsimp [N]; omega
    have hy_lt : y < Real.log (16 * Real.log 2) := by
      have hfl : Real.log (x / (2 * Real.log 2)) / Real.log 2 < (Mnat : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hM_real : (Mnat : ℝ) ≤ 2 := by exact_mod_cast hM
      have h3 : Real.log (x / (2 * Real.log 2)) / Real.log 2 < 3 := by linarith
      have hdiv_lt : Real.log (x / (2 * Real.log 2)) < ((3 : ℕ) : ℝ) * Real.log 2 := by
        simpa using (div_lt_iff₀ hlog2).mp h3
      have hexp := Real.exp_lt_exp.mpr hdiv_lt
      rw [Real.exp_log (div_pos (by linarith) h2log2_pos), ← two_pow_eq_exp] at hexp
      exact Real.log_lt_log (by linarith)
        (((div_lt_iff₀ h2log2_pos).mp hexp).trans_eq (by norm_num; ring))
    have hterm1 : δ * (2 * L * (N : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ N)) ≤
        128 * L * Real.exp (-Real.exp 1) := by
      rw [hN_eq]; norm_num; calc δ * (2 * L * 4 * 16) = 128 * L * δ := by ring
        _ ≤ 128 * L * Real.exp (-Real.exp 1) := by gcongr
    have hterm2 : (2 / (2 * Δ - 1)) * (N : ℝ) ^ (1 - 2 * Δ) =
        (2 / (2 * Δ - 1)) * (2 : ℝ) ^ (1 - 2 * Δ) := by rw [hN_eq]; norm_num
    have hconst_nn : 0 ≤ 128 * L * Real.exp (-Real.exp 1) +
        (2 / (2 * Δ - 1)) * (2 : ℝ) ^ (1 - 2 * Δ) :=
      add_nonneg (by positivity) (mul_nonneg (div_nonneg (by positivity) h2Δ.le) (by positivity))
    have hK1 := (show δ * (2 * L * (N : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ N)) +
          (2 / (2 * Δ - 1)) * (N : ℝ) ^ (1 - 2 * Δ) ≤
          128 * L * Real.exp (-Real.exp 1) + (2 / (2 * Δ - 1)) * (2 : ℝ) ^ (1 - 2 * Δ) by
        linarith).trans
      (const_le_mul_rpow_neg hΔ hconst_nn (by linarith : 0 < y) hy_lt.le)
    exact (hbase_le.trans (hK1.trans_eq (by dsimp [K1]))).trans <| mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg (by linarith) _)
  · push Not at hM
    have hN_eq : N = Mnat := by dsimp [N]; omega
    have hN_le_ratio : (N : ℝ) ≤ Real.log (x / (2 * Real.log 2)) / Real.log 2 := by
      rw [hN_eq]; exact Nat.floor_le hlog_div_pos.le
    have h2N_le : (2 : ℝ) ^ N ≤ x / (2 * Real.log 2) := by
      have hexp := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hN_le_ratio)
      rwa [Real.exp_log (div_pos (by linarith) h2log2_pos), ← two_pow_eq_exp] at hexp
    have hN_le_x : (N : ℝ) ≤ x / (2 * Real.log 2) :=
      (by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le : (N : ℝ) ≤ (2 : ℝ) ^ N).trans
        h2N_le
    have hδ_pow : δ * (2 : ℝ) ^ (2 ^ N) ≤ Real.exp (-x / 2) := by
      have hmul : ((2 ^ N : ℕ) : ℝ) * Real.log 2 ≤ x / 2 := by
        have h1 := mul_le_mul_of_nonneg_right h2N_le hlog2.le
        have hcalc : x / (2 * Real.log 2) * Real.log 2 = x / 2 := by field_simp [hlog2.ne']
        push_cast; linarith
      rw [show δ = Real.exp (-x) by rw [← hx_eq, Real.exp_log hδ0], two_pow_eq_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hterm1 : δ * (2 * L * (N : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ N)) ≤
        (2 * L / (2 * Real.log 2) ^ 2) * ((2 : ℝ) ^ n0 * (n0.factorial : ℝ)) * y ^ (1 - 2 * Δ) := by
      have hA : δ * (2 * L * (N : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ N)) ≤
          (2 * L / (2 * Real.log 2) ^ 2) * (x ^ 2 * Real.exp (-x / 2)) := by
        have hNsq := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_x 2
        calc δ * (2 * L * (N : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ N))
            = 2 * L * (N : ℝ) ^ 2 * (δ * (2 : ℝ) ^ (2 ^ N)) := by ring
          _ ≤ 2 * L * (x / (2 * Real.log 2)) ^ 2 * Real.exp (-x / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hNsq (by positivity))
                hδ_pow (by positivity) (by positivity)
          _ = _ := by ring
      have hpow := rpow_mul_exp_neg_half_le (2 * Δ + 1) hx1.le
      have hy_le := Real.rpow_le_rpow (by linarith) hy_le_x h2Δ.le
      have hx_split : x ^ (2 * Δ + 1) = x ^ (2 : ℝ) * x ^ (2 * Δ - 1) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      have hy_cancel : y ^ (2 * Δ - 1) * y ^ (1 - 2 * Δ) = 1 := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hy_pos : 0 ≤ y ^ (1 - 2 * Δ) := Real.rpow_nonneg (by linarith) _
      have hB : x ^ 2 * Real.exp (-x / 2) ≤
          (2 : ℝ) ^ n0 * (n0.factorial : ℝ) * y ^ (1 - 2 * Δ) := by
        calc x ^ 2 * Real.exp (-x / 2)
            = (x ^ (2 : ℝ) * Real.exp (-x / 2)) * (y ^ (2 * Δ - 1) * y ^ (1 - 2 * Δ)) := by
              rw [Real.rpow_two, hy_cancel, mul_one]
          _ ≤ (x ^ (2 : ℝ) * Real.exp (-x / 2)) * (x ^ (2 * Δ - 1) * y ^ (1 - 2 * Δ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy_le hy_pos) (by positivity)
          _ = (x ^ (2 * Δ + 1) * Real.exp (-x / 2)) * y ^ (1 - 2 * Δ) := by rw [hx_split]; ring
          _ ≤ ((2 : ℝ) ^ n0 * (n0.factorial : ℝ)) * y ^ (1 - 2 * Δ) :=
              mul_le_mul_of_nonneg_right hpow hy_pos
      calc δ * (2 * L * (N : ℝ) ^ 2 * (2 : ℝ) ^ (2 ^ N))
          ≤ (2 * L / (2 * Real.log 2) ^ 2) * (x ^ 2 * Real.exp (-x / 2)) := hA
        _ ≤ _ := (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring)
    have hN_ge_y : y / (8 * Real.log 2) ≤ (N : ℝ) := by
      have hlog_sub : Real.log (x / (2 * Real.log 2)) = y - Real.log (2 * Real.log 2) :=
        Real.log_div (by linarith) h2log2_pos.ne'
      have h2N_le_diff : 2 * Real.log 2 ≤ y - Real.log (2 * Real.log 2) := by
        rw [← hlog_sub]
        exact (le_div_iff₀ hlog2).mp ((by exact_mod_cast hN2 : (2 : ℝ) ≤ N).trans hN_le_ratio)
      have hy_lt_twice : y < 2 * (y - Real.log (2 * Real.log 2)) := by linarith
      have hfl : Real.log (x / (2 * Real.log 2)) / Real.log 2 < (N : ℝ) + 1 := by
        rw [hN_eq]; exact Nat.lt_floor_add_one _
      have hN_double : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        linarith [(by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]
      rw [hlog_sub] at hfl
      have hy_div : y / Real.log 2 < 2 * ((y - Real.log (2 * Real.log 2)) / Real.log 2) := by
        rw [mul_div_assoc']; exact div_lt_div_of_pos_right hy_lt_twice hlog2
      have hfinal : y / Real.log 2 < 4 * (N : ℝ) := by linarith
      linarith [show y / (8 * Real.log 2) = (y / Real.log 2) / 8 by ring]
    have hterm2 := rpow_neg_le_const_mul_of_div_le hΔ (by linarith : 0 < y)
      (by positivity : 0 < 8 * Real.log 2) hN_ge_y
    exact (hbase_le.trans (by dsimp [K2]; linarith)).trans <| mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_max_right _ _)) (Real.rpow_nonneg (by linarith) _)

/-! ### 3. Real Cosine Covariance Functions and Divergence Regimes -/

/-- General cosine covariance series `2 * ∑'_{k ≥ 1} k^{-2Δ} cos(n(k) t)`. -/
def cosCovFun (n : ℕ+ → ℤ) (Δ : ℝ) (t : ℝ) : ℝ :=
  2 * ∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * Real.cos ((n k : ℝ) * t)

/-- Definitional expansion for `cosCovFun`. -/
theorem cosCovFun_def (n : ℕ+ → ℤ) (Δ : ℝ) :
    cosCovFun n Δ = fun t ↦ 2 * ∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * Real.cos ((n k : ℝ) * t) :=
  rfl

/-- Pointwise evaluation formula for `cosCovFun`. -/
@[simp, grind =]
theorem cosCovFun_apply (n : ℕ+ → ℤ) (Δ : ℝ) (t : ℝ) :
    cosCovFun n Δ t = 2 * ∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * Real.cos ((n k : ℝ) * t) :=
  rfl

/-- Superlacunar cosine covariance series `2 * ∑'_{k ≥ 1} k^{-2Δ} cos(2^{2^k} t)`. -/
def superlacunarCosCov (Δ : ℝ) (t : ℝ) : ℝ :=
  cosCovFun (fun k ↦ (superlacunarNatFreq k : ℤ)) Δ t

/-- Definitional expansion for `superlacunarCosCov`. -/
theorem superlacunarCosCov_def (Δ : ℝ) :
    superlacunarCosCov Δ = cosCovFun (fun k ↦ (superlacunarNatFreq k : ℤ)) Δ :=
  rfl

/-- Pointwise evaluation formula for `superlacunarCosCov`. -/
@[simp, grind =]
theorem superlacunarCosCov_apply (Δ : ℝ) (t : ℝ) :
    superlacunarCosCov Δ t =
      2 * ∑' k : ℕ+, (k : ℝ) ^ (-2 * Δ) * Real.cos (superlacunarFreqReal k * t) :=
  rfl

private lemma summable_pnat_rpow_neg_two_mul_ex {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-2 * Δ)) := by
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 * Δ)) := by
    rw [Real.summable_nat_rpow]; linarith
  exact hnat.subtype (fun n : ℕ ↦ 0 < n)

/-- Continuity of `cosCovFun n Δ` on `ℝ` for `1 / 2 < Δ`. -/
theorem continuous_cosCovFun (n : ℕ+ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    Continuous (cosCovFun n Δ) := by
  rw [cosCovFun_def]
  refine continuous_const.mul <|
    continuous_tsum (fun k ↦ continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
      continuous_id))) (summable_pnat_rpow_neg_two_mul_ex hΔ) (fun k t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.abs_cos_le_one _)

/-- `2 * π`-periodicity of `cosCovFun n Δ` for all `n` and `Δ`. -/
theorem periodic_cosCovFun (n : ℕ+ → ℤ) (Δ : ℝ) :
    Function.Periodic (cosCovFun n Δ) (2 * Real.pi) := by
  intro t
  simp only [cosCovFun_apply]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [mul_add, Real.cos_add_int_mul_two_pi]

/-- Continuity of `superlacunarCosCov Δ` on `ℝ` for `1 / 2 < Δ`. -/
theorem continuous_superlacunarCosCov {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    Continuous (superlacunarCosCov Δ) :=
  continuous_cosCovFun (fun k ↦ (superlacunarNatFreq k : ℤ)) hΔ

/-- `2 * π`-periodicity of `superlacunarCosCov Δ` for all `Δ : ℝ`. -/
theorem periodic_superlacunarCosCov (Δ : ℝ) :
    Function.Periodic (superlacunarCosCov Δ) (2 * Real.pi) :=
  periodic_cosCovFun (fun k ↦ (superlacunarNatFreq k : ℤ)) Δ

/-- Symmetric power-decay Fourier coefficients `c(k) = |k|^{-2Δ}` for `k ≠ 0` and `0` at `0`. -/
def symExampleCoeff (Δ : ℝ) (k : ℤ) : ℂ :=
  if k = 0 then 0 else (((|(k : ℝ)|) ^ (-2 * Δ) : ℝ) : ℂ)

/-- Definitional expansion for `symExampleCoeff`. -/
theorem symExampleCoeff_def (Δ : ℝ) (k : ℤ) :
    symExampleCoeff Δ k = if k = 0 then 0 else (((|(k : ℝ)|) ^ (-2 * Δ) : ℝ) : ℂ) :=
  rfl

/-- Evaluation of `symExampleCoeff` at a nonzero index. -/
theorem symExampleCoeff_of_ne_zero (Δ : ℝ) {k : ℤ} (hk : k ≠ 0) :
    symExampleCoeff Δ k = (((|(k : ℝ)|) ^ (-2 * Δ) : ℝ) : ℂ) := by
  simp [symExampleCoeff, hk]

/-- Evaluation of `symExampleCoeff` at a positive integer `k : ℕ+`. -/
@[simp]
theorem symExampleCoeff_pnat (Δ : ℝ) (k : ℕ+) :
    symExampleCoeff Δ (k : ℤ) = (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) := by
  rw [symExampleCoeff_of_ne_zero Δ (Int.natCast_ne_zero.mpr k.ne_zero)]
  simp only [Int.cast_natCast, abs_of_pos (Nat.cast_pos.mpr k.pos : 0 < (k : ℝ))]

/-- Evaluation of `symExampleCoeff` at `-k` for `k : ℕ+`. -/
@[simp]
theorem symExampleCoeff_neg_pnat (Δ : ℝ) (k : ℕ+) :
    symExampleCoeff Δ (-(k : ℤ)) = (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) := by
  rw [symExampleCoeff_of_ne_zero Δ (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr k.ne_zero))]
  simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
    abs_of_pos (Nat.cast_pos.mpr k.pos : 0 < (k : ℝ))]

/-- Absolute summability of `symExampleCoeff Δ` for `1 / 2 < Δ`. -/
theorem isAbsSummableCoeff_symExampleCoeff {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    IsAbsSummableCoeff (symExampleCoeff Δ) := by
  have h_int : Summable (fun k : ℤ ↦ |(k : ℝ)| ^ (-(2 * Δ))) :=
    Real.summable_abs_int_rpow (by linarith)
  have h_abs : Summable (fun k : NzInt ↦ |(k.1 : ℝ)| ^ (-2 * Δ)) :=
    (h_int.comp_injective Subtype.coe_injective).congr fun k ↦ by dsimp; rw [neg_mul]
  refine h_abs.congr fun k ↦ ?_
  rw [symExampleCoeff_of_ne_zero Δ k.2, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

/-- Odd symmetric extension of a positive-index frequency sequence `n : ℕ+ → ℤ` to `ℤ`. -/
def symFreq (n : ℕ+ → ℤ) (k : ℤ) : ℤ :=
  if hk : 1 ≤ k then n ⟨k.toNat, by omega⟩
  else if hk' : k ≤ -1 then -(n ⟨(-k).toNat, by omega⟩)
  else 0

/-- Evaluation of `symFreq n` at `k : ℕ+`. -/
@[simp]
theorem symFreq_pnat (n : ℕ+ → ℤ) (k : ℕ+) : symFreq n (k : ℤ) = n k := by
  have hk : (1 : ℤ) ≤ k := by exact_mod_cast k.pos
  rw [symFreq, dite_eq_left hk]
  exact congrArg n (PNat.coe_injective (Int.toNat_natCast k))

/-- Evaluation of `symFreq n` at `-k` for `k : ℕ+`. -/
@[simp]
theorem symFreq_neg_pnat (n : ℕ+ → ℤ) (k : ℕ+) : symFreq n (-(k : ℤ)) = -(n k) := by
  have hk0 : (1 : ℤ) ≤ k := by exact_mod_cast k.pos
  have hk : ¬ (1 : ℤ) ≤ -(k : ℤ) := by omega
  have hk' : -(k : ℤ) ≤ -1 := by omega
  rw [symFreq, dite_eq_right hk, dite_eq_left hk']
  refine congrArg (fun x ↦ -(n x)) (PNat.coe_injective ?_)
  change (-(-(k : ℤ))).toNat = (k : ℕ)
  rw [neg_neg, Int.toNat_natCast]

/-- `symFreq n` is a strict frequency sequence whenever `n : ℕ+ → ℤ` is positive and strictly
increasing. -/
theorem isStrictFreqSeq_symFreq {n : ℕ+ → ℤ} (hpos : ∀ k : ℕ+, 0 < n k) (hmono : StrictMono n) :
    IsStrictFreqSeq (symFreq n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : symFreq n 1 = n 1 := by simpa using symFreq_pnat n 1
    have hp := hpos 1; omega
  · have h1 : symFreq n (-1) = -(n 1) := by simpa using symFreq_neg_pnat n 1
    have hp := hpos 1; omega
  · intro k hk
    let a : ℕ+ := ⟨k.toNat, by omega⟩
    let b : ℕ+ := ⟨(k + 1).toNat, by omega⟩
    have ha : symFreq n k = n a := by
      rw [show k = (a : ℤ) by dsimp [a]; omega, symFreq_pnat]
    have hb : symFreq n (k + 1) = n b := by
      rw [show k + 1 = (b : ℤ) by dsimp [b]; omega, symFreq_pnat]
    rw [ha, hb]
    exact hmono (by change a.1 < b.1; dsimp [a, b]; omega)
  · intro k hk
    let a : ℕ+ := ⟨(-k).toNat, by omega⟩
    let b : ℕ+ := ⟨(-(k - 1)).toNat, by omega⟩
    have ha : symFreq n k = -(n a) := by
      rw [show k = -(a : ℤ) by dsimp [a]; omega, symFreq_neg_pnat]
    have hb : symFreq n (k - 1) = -(n b) := by
      rw [show k - 1 = -(b : ℤ) by dsimp [b]; omega, symFreq_neg_pnat]
    have hlt := hmono (by change a.1 < b.1; dsimp [a, b]; omega)
    rw [ha, hb]; omega

private lemma symFreq_superlacunarNatFreq :
    symFreq (fun k ↦ (superlacunarNatFreq k : ℤ)) = superlacunarExampleFreq := by
  ext k
  by_cases hk : 1 ≤ k
  · rw [symFreq, dite_eq_left hk, superlacunarExampleFreq_of_one_le hk, superlacunarNatFreq_def]
    simp
  · by_cases hk' : k ≤ -1
    · rw [symFreq, dite_eq_right hk, dite_eq_left hk',
        superlacunarExampleFreq_of_le_neg_one hk', superlacunarNatFreq_def]
      simp
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [symFreq, superlacunarExampleFreq_zero]

private def pnatBoolToNzInt : ℕ+ × Bool ≃ NzInt where
  toFun p := if p.2 then ⟨(p.1 : ℤ), Int.natCast_ne_zero.mpr p.1.ne_zero⟩
    else ⟨-(p.1 : ℤ), neg_ne_zero.mpr (Int.natCast_ne_zero.mpr p.1.ne_zero)⟩
  invFun k := (⟨k.1.natAbs, Int.natAbs_pos.mpr k.2⟩, 0 < k.1)
  left_inv p := by
    rcases p with ⟨k, b⟩
    cases b
    · have hk : ¬ (0 : ℤ) < -(k : ℤ) := by have := Int.natCast_pos.mpr k.pos; omega
      refine Prod.ext (PNat.coe_injective ?_) (decide_eq_false hk)
      change (-(k : ℤ)).natAbs = (k : ℕ)
      rw [Int.natAbs_neg, Int.natAbs_natCast]
    · have hk : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr k.pos
      refine Prod.ext (PNat.coe_injective ?_) (decide_eq_true hk)
      change ((k : ℤ)).natAbs = k.1
      exact Int.natAbs_natCast k.1
  right_inv k := by
    rcases k with ⟨k, hk⟩
    by_cases hpos : 0 < k
    · exact Subtype.ext (by simp [hpos, Int.natAbs_of_nonneg hpos.le])
    · exact Subtype.ext (by simp [hpos, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hk)])

/-- Identity between `cosCovFun n Δ` and the symmetric complex Fourier series
`fourierSeries (symFreq n) (symExampleCoeff Δ)` for `1 / 2 < Δ`. -/
theorem cosCovFun_eq_fourierSeries (n : ℕ+ → ℤ) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    (cosCovFun n Δ t : ℂ) = fourierSeries (symFreq n) (symExampleCoeff Δ) t := by
  let F : NzInt → ℂ := fun k ↦
    symExampleCoeff Δ k.1 * Complex.exp (Complex.I * t * symFreq n k.1)
  have hF_sum : Summable F := by
    refine Summable.of_norm_bounded (isAbsSummableCoeff_symExampleCoeff hΔ) (fun k ↦ ?_)
    dsimp only [F]
    rw [norm_mul, show Complex.I * (t : ℂ) * (symFreq n k.1 : ℂ) =
      Complex.I * ((t * symFreq n k.1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hFp_sum : Summable (fun p : ℕ+ × Bool ↦ F (pnatBoolToNzInt p)) :=
    (pnatBoolToNzInt.summable_iff).mpr hF_sum
  rw [fourierSeries_apply]
  change (cosCovFun n Δ t : ℂ) = ∑' k : NzInt, F k
  rw [← pnatBoolToNzInt.tsum_eq F, hFp_sum.tsum_prod' (fun _ ↦ Summable.of_finite)]
  have hpair : (fun k : ℕ+ ↦ ∑' b : Bool, F (pnatBoolToNzInt (k, b))) =
      fun k : ℕ+ ↦ (((2 : ℝ) * ((k : ℝ) ^ (-2 * Δ) * Real.cos ((n k : ℝ) * t)) : ℝ) : ℂ) := by
    ext k
    have hfalse : pnatBoolToNzInt (k, false) =
        ⟨-(k : ℤ), neg_ne_zero.mpr (Int.natCast_ne_zero.mpr k.ne_zero)⟩ := rfl
    have htrue : pnatBoolToNzInt (k, true) =
        ⟨(k : ℤ), Int.natCast_ne_zero.mpr k.ne_zero⟩ := rfl
    rw [tsum_bool, hfalse, htrue]
    dsimp only [F]
    change symExampleCoeff Δ (-(k : ℤ)) *
        Complex.exp (Complex.I * t * symFreq n (-(k : ℤ))) +
      symExampleCoeff Δ (k : ℤ) * Complex.exp (Complex.I * t * symFreq n (k : ℤ)) = _
    rw [symExampleCoeff_neg_pnat, symFreq_neg_pnat, symExampleCoeff_pnat, symFreq_pnat]
    have hcos :
        Complex.exp (Complex.I * t * (-n k : ℤ)) + Complex.exp (Complex.I * t * (n k : ℤ)) =
          2 * (Real.cos ((n k : ℝ) * t) : ℂ) := by
      have harg1 : Complex.I * (t : ℂ) * ((-n k : ℤ) : ℂ) =
          -(↑((n k : ℝ) * t) : ℂ) * Complex.I := by push_cast; ring
      have harg2 : Complex.I * (t : ℂ) * ((n k : ℤ) : ℂ) =
          (↑((n k : ℝ) * t) : ℂ) * Complex.I := by push_cast; ring
      rw [harg1, harg2, Complex.ofReal_cos, Complex.cos]; ring
    calc (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * t * (-n k : ℤ)) +
            (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) * Complex.exp (Complex.I * t * (n k : ℤ))
        = (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * t * (-n k : ℤ)) + Complex.exp (Complex.I * t * (n k : ℤ))) :=
          by ring
      _ = (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) * (2 * (Real.cos ((n k : ℝ) * t) : ℂ)) := by rw [hcos]
      _ = (((2 : ℝ) * ((k : ℝ) ^ (-2 * Δ) * Real.cos ((n k : ℝ) * t)) : ℝ) : ℂ) := by
          push_cast; ring
  rw [hpair, cosCovFun_apply, Complex.ofReal_mul, Complex.ofReal_tsum]
  push_cast
  rw [tsum_mul_left]

/-- Coefficient lower bound on the modulus of continuity of `cosCovFun n Δ` for any positive
strictly increasing frequency sequence `n : ℕ+ → ℤ` and `1 / 2 < Δ`. -/
theorem norm_coeff_le_half_modCont_cosCovFun {n : ℕ+ → ℤ} (hpos : ∀ k : ℕ+, 0 < n k)
    (hmono : StrictMono n) {Δ : ℝ} (hΔ : 1 / 2 < Δ) (k : ℕ+) :
    (k : ℝ) ^ (-2 * Δ) ≤
      (1 / 2 : ℝ) * modCont (fun t ↦ (cosCovFun n Δ t : ℂ)) (Real.pi / (n k : ℝ)) := by
  have hfun : (fun t ↦ (cosCovFun n Δ t : ℂ)) =
      fourierSeries (symFreq n) (symExampleCoeff Δ) := by
    ext t; exact cosCovFun_eq_fourierSeries n hΔ t
  rw [hfun]
  have hbound := norm_coeff_le_half_modCont_of_strict (isAbsSummableCoeff_symExampleCoeff hΔ)
    (isStrictFreqSeq_symFreq hpos hmono) (k := (k : ℤ)) (Int.natCast_ne_zero.mpr k.ne_zero)
  have hnorm : ‖symExampleCoeff Δ (k : ℤ)‖ = (k : ℝ) ^ (-2 * Δ) := by
    rw [symExampleCoeff_pnat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hfreq : |(symFreq n (k : ℤ) : ℝ)| = (n k : ℝ) := by
    rw [symFreq_pnat]; exact abs_of_pos (by exact_mod_cast hpos k)
  rw [hnorm, hfreq] at hbound
  exact hbound

/-- Representation of `superlacunarCosCov Δ t` as the symmetric complex Fourier series
`fourierSeries superlacunarExampleFreq (symExampleCoeff Δ) t` for `1 / 2 < Δ`. -/
theorem superlacunarCosCov_eq_fourierSeries {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    (superlacunarCosCov Δ t : ℂ) =
      fourierSeries superlacunarExampleFreq (symExampleCoeff Δ) t := by
  rw [superlacunarCosCov_def, cosCovFun_eq_fourierSeries _ hΔ t, symFreq_superlacunarNatFreq]

private lemma summable_superlacunarSeries_pnat {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    Summable (fun k : ℕ+ ↦
      (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) * Complex.exp (2 ^ (2 ^ (k : ℕ)) * Complex.I * t)) := by
  refine Summable.of_norm_bounded (summable_pnat_rpow_neg_two_mul_ex hΔ) (fun k ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    show (2 : ℂ) ^ (2 ^ (k : ℕ)) * Complex.I * (t : ℂ) =
      Complex.I * (((2 ^ (2 ^ (k : ℕ)) : ℕ) : ℝ) * t : ℝ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Identification of `superlacunarCosCov Δ t` with `2 * (superlacunarSeries Δ t).re` for
`1 / 2 < Δ`. -/
theorem superlacunarCosCov_eq_two_re {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    superlacunarCosCov Δ t = 2 * (superlacunarSeries Δ t).re := by
  rw [superlacunarCosCov_apply, superlacunarSeries_eq_tsum,
    Complex.re_tsum (summable_superlacunarSeries_pnat hΔ t)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [Complex.re_ofReal_mul,
    show (2 : ℂ) ^ (2 ^ (k : ℕ)) * Complex.I * (t : ℂ) =
      ((superlacunarFreqReal k * t : ℝ) : ℂ) * Complex.I by
        rw [superlacunarFreqReal_def]; push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Real-part conjugate-sum identity `(superlacunarCosCov Δ t : ℂ) = superlacunarSeries Δ t +
superlacunarSeries Δ (-t)` for `1 / 2 < Δ`. -/
theorem superlacunarCosCov_eq_real_add {Δ : ℝ} (hΔ : 1 / 2 < Δ) (t : ℝ) :
    (superlacunarCosCov Δ t : ℂ) = superlacunarSeries Δ t + superlacunarSeries Δ (-t) := by
  have hconj : superlacunarSeries Δ (-t) = starRingEnd ℂ (superlacunarSeries Δ t) := by
    rw [superlacunarSeries_eq_tsum, superlacunarSeries_eq_tsum, Complex.conj_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    rw [map_mul, map_mul, map_pow, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  rw [hconj, Complex.add_conj, superlacunarCosCov_eq_two_re hΔ t]

/-- Lower modulus-of-continuity bound for `superlacunarCosCov`: for `1 / 2 < Δ`, there exists
`C₃ > 0` such that `C₃ * (log |log δ|)^{-2Δ} ≤ modCont (fun t ↦ (superlacunarCosCov Δ t : ℂ)) δ`
for all `0 < δ < exp (-exp 1)`. -/
theorem exists_lower_modCont_superlacunarCosCov {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-Real.exp 1) →
      C₃ * (Real.log |Real.log δ|) ^ (-2 * Δ) ≤
        modCont (fun t ↦ (superlacunarCosCov Δ t : ℂ)) δ := by
  have hfun : (fun t ↦ (superlacunarCosCov Δ t : ℂ)) =
      fourierSeries superlacunarExampleFreq (symExampleCoeff Δ) := by
    ext t; exact superlacunarCosCov_eq_fourierSeries hΔ t
  rw [hfun]
  refine exists_lower_modCont_superlacunar_of_coeff hΔ (isAbsSummableCoeff_symExampleCoeff hΔ)
    (fun k ↦ ?_)
  rw [symExampleCoeff_pnat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- Upper modulus-of-continuity bound for `superlacunarCosCov`: for `1 / 2 < Δ`, there exists
`C₄ > 0` such that `modCont (fun t ↦ (superlacunarCosCov Δ t : ℂ)) δ ≤ C₄ * (log |log δ|)^{1 - 2Δ}`
for all `0 < δ < exp (-exp 1)`. -/
theorem exists_upper_modCont_superlacunarCosCov {Δ : ℝ} (hΔ : 1 / 2 < Δ) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ δ : ℝ, 0 < δ → δ < Real.exp (-Real.exp 1) →
      modCont (fun t ↦ (superlacunarCosCov Δ t : ℂ)) δ ≤
        C₄ * (Real.log |Real.log δ|) ^ (1 - 2 * Δ) := by
  obtain ⟨C₄, hC₄, hbound⟩ := exists_upper_modCont_superlacunarSeries hΔ
  refine ⟨2 * C₄, by positivity, fun δ hδ0 hδ1 ↦ ?_⟩
  have hmod_le :
      modCont (fun t ↦ (superlacunarCosCov Δ t : ℂ)) δ ≤
        2 * modCont (superlacunarSeries Δ) δ := by
    refine modCont_le_of_bdd hδ0.le fun t h hh ↦ ?_
    rw [superlacunarCosCov_eq_two_re hΔ (t + h), superlacunarCosCov_eq_two_re hΔ t]
    have hdiff :
        ‖((2 * (superlacunarSeries Δ (t + h)).re : ℝ) : ℂ) -
            ((2 * (superlacunarSeries Δ t).re : ℝ) : ℂ)‖ =
          2 * |(superlacunarSeries Δ (t + h) - superlacunarSeries Δ t).re| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.sub_re]
    have hre_le := Complex.abs_re_le_norm (superlacunarSeries Δ (t + h) - superlacunarSeries Δ t)
    have hbdd : Bornology.IsBounded (Set.range (superlacunarSeries Δ)) :=
      isBounded_range_of_periodic_continuous (periodic_superlacunarSeries Δ)
        (continuous_superlacunarSeries hΔ)
    have hsub_le := norm_sub_le_modCont hbdd hδ0.le (t := t) hh
    linarith
  have hdelta_bound := hbound δ hδ0 hδ1
  calc modCont (fun t ↦ (superlacunarCosCov Δ t : ℂ)) δ
      ≤ 2 * modCont (superlacunarSeries Δ) δ := hmod_le
    _ ≤ 2 * (C₄ * (Real.log |Real.log δ|) ^ (1 - 2 * Δ)) := by gcongr
    _ = 2 * C₄ * (Real.log |Real.log δ|) ^ (1 - 2 * Δ) := by ring

/-- Partial sums `2 * ∑_{k=1}^N k^{-2Δ} cos(2^{2^k} t)` of `superlacunarCosCov`. -/
def superlacunarCovPartialSum (Δ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ) * Real.cos (superlacunarFreqReal k * t)

/-- Definitional expansion for `superlacunarCovPartialSum`. -/
theorem superlacunarCovPartialSum_def (Δ : ℝ) (N : ℕ) (t : ℝ) :
    superlacunarCovPartialSum Δ N t =
      2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ) * Real.cos (superlacunarFreqReal k * t) :=
  rfl

/-- Divergence at `t = 0` of `cosCovFun` for `Δ ≤ 1 / 2`. -/
theorem not_summable_cosCovFun_at_zero (n : ℕ+ → ℤ) {Δ : ℝ} (hΔ : Δ ≤ 1 / 2) :
    ¬ Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-2 * Δ) * Real.cos ((n k : ℝ) * 0)) := by
  intro hs
  have hns : ¬ Summable (fun m : ℕ ↦ (m : ℝ) ^ (-2 * Δ)) := by
    rw [Real.summable_nat_rpow]; linarith
  have hs' : Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (-2 * Δ)) := by
    simpa [mul_zero, Real.cos_zero, mul_one] using hs
  let g : ℕ → ℕ+ := fun m ↦ ⟨m + 1, Nat.succ_pos m⟩
  have hg : Function.Injective g := fun a b hab ↦ Nat.succ.inj (congrArg PNat.val hab)
  have hs1 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-2 * Δ)) :=
    (hs'.comp_injective hg).congr (fun m ↦ by dsimp [g]; norm_cast)
  exact hns ((summable_nat_add_iff 1).mp hs1)

private lemma sum_Icc_one_eq_sum_range_ex {α : Type*} [AddCommMonoid α] (g : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, g k = ∑ k ∈ Finset.range N, g (k + 1) := by
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
    (fun a ha b hb hab ↦ by rw [Finset.mem_Icc] at ha hb; omega)
    (fun k hk ↦ by
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1])

/-- At `t = 0`, the partial sums of `superlacunarCov` diverge to `+∞` whenever `Δ ≤ 1 / 2`. -/
theorem tendsto_superlacunarCovPartialSum_zero_atTop {Δ : ℝ} (hΔ : Δ ≤ 1 / 2) :
    Filter.Tendsto
      (fun N : ℕ ↦ 2 * ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) ^ (-2 * Δ) * Real.cos (superlacunarFreqReal k * 0))
      Filter.atTop Filter.atTop := by
  have hns : ¬ Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 * Δ)) := by
    rw [Real.summable_nat_rpow]; linarith
  have hns1 : ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-2 * Δ)) := by
    rwa [summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-2 * Δ)) 1]
  have h_tend := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k : ℕ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mp hns1
  have h_eq : (fun N : ℕ ↦ 2 * ∑ k ∈ Finset.Icc 1 N,
      (k : ℝ) ^ (-2 * Δ) * Real.cos (superlacunarFreqReal k * 0)) =
      fun N : ℕ ↦ 2 * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-2 * Δ) := by
    ext N; congr 1; simp_rw [mul_zero, Real.cos_zero, mul_one]
    exact sum_Icc_one_eq_sum_range_ex (fun k : ℕ ↦ (k : ℝ) ^ (-2 * Δ)) N
  rw [h_eq]
  exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) h_tend

/-- For `Δ ≤ 1 / 2`, the partial sums `superlacunarCovPartialSum Δ N` are unbounded above at
rational points inside every nonempty open interval `(a, b)`. -/
theorem exists_rat_mem_Ioo_unbounded_superlacunarCovPartialSum {Δ : ℝ} (hΔ : Δ ≤ 1 / 2)
    {a b : ℝ} (hab : a < b) (M : ℝ) :
    ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ ∃ N : ℕ, M < superlacunarCovPartialSum Δ N (q : ℝ) := by
  obtain ⟨k₀, _hk₀, halign⟩ := exists_rat_mem_Ioo_forall_cos_ge_half hab
  let H : ℝ := 2 * ∑ k ∈ Finset.Icc 1 (k₀ - 1), (k : ℝ) ^ (-2 * Δ)
  have h_tail_tend : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ)) Filter.atTop Filter.atTop := by
    have hdiv : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ)) =
        fun N : ℕ ↦ (1 / 2 : ℝ) * (2 * ∑ k ∈ Finset.Icc 1 N,
          (k : ℝ) ^ (-2 * Δ) * Real.cos (superlacunarFreqReal k * 0)) := by
      ext N; simp_rw [mul_zero, Real.cos_zero, mul_one]; ring
    rw [hdiv]
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (tendsto_superlacunarCovPartialSum_zero_atTop hΔ)
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.1 h_tail_tend) (M + 2 * H + 1)
  let N : ℕ := max k₀ N₀
  obtain ⟨q, hqa, hqb, hcos⟩ := halign N (le_max_left _ _) (fun _ ↦ true)
  refine ⟨q, hqa, hqb, N, ?_⟩
  rw [superlacunarCovPartialSum_def]
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 (k₀ - 1) ∪ Finset.Icc k₀ N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (k₀ - 1)) (Finset.Icc k₀ N) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  have hhead_ge : -H ≤ 2 * ∑ k ∈ Finset.Icc 1 (k₀ - 1),
      (k : ℝ) ^ (-2 * Δ) * Real.cos (superlacunarFreqReal k * (q : ℝ)) := by
    have hsum : -∑ k ∈ Finset.Icc 1 (k₀ - 1), (k : ℝ) ^ (-2 * Δ) ≤
        ∑ k ∈ Finset.Icc 1 (k₀ - 1),
          (k : ℝ) ^ (-2 * Δ) * Real.cos (superlacunarFreqReal k * (q : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hpow : 0 ≤ (k : ℝ) ^ (-2 * Δ) := by positivity
      nlinarith [Real.neg_one_le_cos (superlacunarFreqReal k * (q : ℝ))]
    dsimp [H]; linarith
  have htail_ge : ∑ k ∈ Finset.Icc k₀ N, (k : ℝ) ^ (-2 * Δ) ≤
      2 * ∑ k ∈ Finset.Icc k₀ N,
        (k : ℝ) ^ (-2 * Δ) * Real.cos (superlacunarFreqReal k * (q : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hcos_k := hcos k hk
    simp only [↓reduceIte, one_mul] at hcos_k
    have hpow : 0 ≤ (k : ℝ) ^ (-2 * Δ) := by positivity
    nlinarith
  have hsum_all := hN₀ N (le_max_right _ _)
  have hsplit_all : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ) =
      ∑ k ∈ Finset.Icc 1 (k₀ - 1), (k : ℝ) ^ (-2 * Δ) +
        ∑ k ∈ Finset.Icc k₀ N, (k : ℝ) ^ (-2 * Δ) := by
    rw [hsplit, Finset.sum_union hdisj]
  have hH_nonneg : 0 ≤ H := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  dsimp [H] at hH_nonneg ⊢
  linarith

end Papers.arxiv_2110_01998
