module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom (with an appendix co-written
   by Bhavik Mehta), "On a density conjecture about unit fractions", arXiv:2112.03726 (v2),
   https://arxiv.org/abs/2112.03726. Original paper copyright (c) 2021 Thomas F. Bloom, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2112_03726.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Fourier Analytic Criterion for Unit Fractions of Fixed Reciprocal Sum

This module formalizes the circle-method proposition under standard Lean axioms showing that
under suitable smoothness, reciprocal-sum, divisibility, and short-interval distribution hypotheses,
a set $A \subseteq [M, N]$ contains at least $2^{\Omega(|A|)}$ subsets $S \subseteq A$ with
$R(S) = 1 / k$.

## Main declarations

- `Papers.arxiv_2112_03726.exists_card_subset_recSum_eq_one_div_of_fourier`: existence and
  $2^{\Omega(|A|)}$ multiplicity of subsets $S \subseteq A$ with $R(S) = 1 / k$ via Fourier
  orthogonality and major/minor-arc decomposition.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.03726v2`):
- Lines 289–395: `exists_card_subset_recSum_eq_one_div_of_fourier` and its
  complete proof via orthogonality on $(-[\mathcal{Q}_A]/2, [\mathcal{Q}_A]/2]$, major arcs
  $\mathfrak{M}(t)$, and minor arcs $\mathfrak{m} = \mathfrak{m}_1 \sqcup \mathfrak{m}_2$.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped ArithmeticFunction

namespace Papers.arxiv_2112_03726

/-! ### Part 1: Additive Character, Cosine-Exponential, and Prime-Factor Bounds -/

section AuxiliaryBounds

private noncomputable def fourierChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

private lemma fourierChar_zero : fourierChar 0 = 1 := by simp [fourierChar]

private lemma fourierChar_add (x y : ℝ) : fourierChar (x + y) = fourierChar x * fourierChar y := by
  simp only [fourierChar, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma fourierChar_pow (x : ℝ) (n : ℕ) :
    (fourierChar x) ^ n = fourierChar ((n : ℝ) * x) := by
  simp only [fourierChar, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma fourierChar_int (m : ℤ) : fourierChar (m : ℝ) = 1 := by
  rw [fourierChar, show (2 * Real.pi * Complex.I * ((m : ℝ) : ℂ)) =
    (m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma fourierChar_re (x : ℝ) : (fourierChar x).re = Real.cos (2 * Real.pi * x) := by
  rw [fourierChar, show (2 * Real.pi * Complex.I * (x : ℂ)) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re (2 * Real.pi * x)

private lemma norm_fourierChar (x : ℝ) : ‖fourierChar x‖ = 1 := by
  rw [fourierChar, show (2 * Real.pi * Complex.I * (x : ℂ)) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma fourierChar_eq_one_iff (x : ℝ) : fourierChar x = 1 ↔ ∃ m : ℤ, x = (m : ℝ) := by
  rw [fourierChar, Complex.exp_eq_one_iff]; constructor
  · rintro ⟨m, hm⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    exact ⟨m, Complex.ofReal_inj.mp (mul_left_cancel₀ h2piI
      (hm.trans (by push_cast; ring)))⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩

private lemma fourierChar_half_nat (m : ℕ) :
    fourierChar ((m : ℝ) / 2) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
  rw [fourierChar, show (2 * Real.pi * Complex.I * (((m : ℝ) / 2 : ℝ) : ℂ)) =
    (m : ℕ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  push_cast; rfl

private lemma one_add_fourierChar_eq (θ : ℝ) :
    1 + fourierChar θ = 2 * ((Real.cos (Real.pi * θ) : ℝ) : ℂ) * fourierChar (θ / 2) := by
  have h1 : fourierChar (θ / 2) = (Real.cos (Real.pi * θ) : ℂ) +
      (Real.sin (Real.pi * θ) : ℂ) * Complex.I := by
    rw [fourierChar, show (2 * Real.pi * Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      ((Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : fourierChar (-(θ / 2)) = (Real.cos (Real.pi * θ) : ℂ) -
      (Real.sin (Real.pi * θ) : ℂ) * Complex.I := by
    rw [fourierChar, show (2 * Real.pi * Complex.I * ((-(θ / 2) : ℝ) : ℂ)) =
      ((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]; ring
  calc 1 + fourierChar θ
      = fourierChar (θ / 2) * (fourierChar (θ / 2) + fourierChar (-(θ / 2))) := by
        rw [mul_add, ← fourierChar_add, ← fourierChar_add, add_neg_cancel, fourierChar_zero]
        ring_nf
    _ = 2 * ((Real.cos (Real.pi * θ) : ℝ) : ℂ) * fourierChar (θ / 2) := by rw [h1, h2]; ring

private lemma norm_one_add_fourierChar (θ : ℝ) :
    ‖1 + fourierChar θ‖ = 2 * |Real.cos (Real.pi * θ)| := by
  rw [one_add_fourierChar_eq, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, norm_fourierChar, mul_one]

private lemma fourierChar_prod_exp {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, fourierChar (f i)) = fourierChar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourierChar_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, fourierChar_add]

private lemma prod_le_prod_nonneg {ι α : Type*} [CommMonoid α] [Preorder α] [Zero α]
    [MulLeftMono α] [MulRightMono α] (s : Finset ι) (f g : ι → α)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul' (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  (prod_le_prod_real s f (fun _ ↦ 1) hf0 hf1).trans_eq (by simp)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma cos_pi_mul_le_exp_neg_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.cos (Real.pi * x) ≤ Real.exp (-(x ^ 2)) := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq
    (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos] : |Real.pi * x| ≤ Real.pi)
  have h2 : 1 - 2 / Real.pi ^ 2 * (Real.pi * x) ^ 2 = 1 - 2 * x ^ 2 := by
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
  have h4 : 1 - x ^ 2 ≤ Real.exp (-(x ^ 2)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(x ^ 2))
  nlinarith [sq_nonneg x]

private lemma two_pow_cardDistinctFactors_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ ArithmeticFunction.cardDistinctFactors n ≤ n := by
  have hn0 : n ≠ 0 := by omega
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        prod_le_prod_nonneg _ _ _ (fun _ _ ↦ by positivity) fun p hp ↦ by
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          have hfac := hp_prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
          exact hp_prime.two_le.trans (Nat.le_self_pow (by omega) p)
    _ = n := (Nat.prod_primeFactors_pow_factorization hn0).symm

private lemma cardDistinctFactors_le_two_mul_log {n : ℕ} {N : ℝ}
    (hn : 1 ≤ n) (hnN : (n : ℝ) ≤ N) :
    (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤ 2 * Real.log N := by
  have hpow : (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors n ≤ N :=
    (by exact_mod_cast two_pow_cardDistinctFactors_le hn :
      (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors n ≤ n).trans hnN
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [show (0 : ℝ) ≤ ArithmeticFunction.cardDistinctFactors n from Nat.cast_nonneg _]

end AuxiliaryBounds

/-! ### Part 2: Symmetric Discrete Interval, Orthogonality, and Arc Decomposition -/

section OrthogonalityAndArcs

private def symmInterval (Q : ℕ) : Finset ℤ :=
  Finset.Icc (-(((Q - 1) / 2 : ℕ) : ℤ)) ((Q / 2 : ℕ) : ℤ)

private lemma mem_symmInterval_iff {Q : ℕ} (hQ : 0 < Q) (h : ℤ) :
    h ∈ symmInterval Q ↔ -(Q : ℝ) / 2 < (h : ℝ) ∧ (h : ℝ) ≤ (Q : ℝ) / 2 := by
  simp only [symmInterval, Finset.mem_Icc]; constructor
  · rintro ⟨h1, h2⟩
    have h1R : -((Q : ℝ)) < 2 * (h : ℝ) := by exact_mod_cast (by omega : -((Q : ℤ)) < 2 * h)
    have h2R : 2 * (h : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 2 * h ≤ (Q : ℤ))
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have h1' : -((Q : ℤ)) < 2 * h := by exact_mod_cast (by linarith : -((Q : ℝ)) < 2 * (h : ℝ))
    have h2' : 2 * h ≤ (Q : ℤ) := by exact_mod_cast (by linarith : 2 * (h : ℝ) ≤ (Q : ℝ))
    omega

private lemma zero_mem_symmInterval {Q : ℕ} (hQ : 0 < Q) : (0 : ℤ) ∈ symmInterval Q := by
  rw [mem_symmInterval_iff hQ]
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  constructor <;> linarith

private lemma card_symmInterval {Q : ℕ} (hQ : 0 < Q) : (symmInterval Q).card = Q := by
  rw [symmInterval, Int.card_Icc,
    show ((Q / 2 : ℕ) : ℤ) + 1 - (-(((Q - 1) / 2 : ℕ) : ℤ)) = (Q : ℤ) by omega, Int.toNat_natCast]

private lemma symmInterval_eq_image_range {Q : ℕ} (hQ : 0 < Q) :
    symmInterval Q = (Finset.range Q).image
      (fun i : ℕ ↦ -(((Q - 1) / 2 : ℕ) : ℤ) + (i : ℤ)) := by
  ext h; simp only [symmInterval, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨(h + (((Q - 1) / 2 : ℕ) : ℤ)).toNat, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩; omega

private lemma sum_symmInterval_fourierChar_div {Q : ℕ} (hQ : 0 < Q) (m : ℤ) :
    (∑ h ∈ symmInterval Q, fourierChar (((h : ℝ) * (m : ℝ)) / (Q : ℝ))) =
      if (Q : ℤ) ∣ m then (Q : ℂ) else 0 := by
  let a₀ : ℤ := -(((Q - 1) / 2 : ℕ) : ℤ)
  have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  rw [symmInterval_eq_image_range hQ, Finset.sum_image fun _ _ _ _ h ↦ by omega]
  have hterm : ∀ i ∈ Finset.range Q,
      fourierChar ((((-(((Q - 1) / 2 : ℕ) : ℤ) + (i : ℤ) : ℤ) : ℝ) * (m : ℝ)) / (Q : ℝ)) =
      fourierChar ((a₀ : ℝ) * (m : ℝ) / (Q : ℝ)) *
        (fourierChar ((m : ℝ) / (Q : ℝ))) ^ i := fun i _ ↦ by
    rw [fourierChar_pow, ← fourierChar_add]; congr 1; push_cast [a₀]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  by_cases hdvd : (Q : ℤ) ∣ m
  · rcases hdvd with ⟨t, rfl⟩
    have h1 : fourierChar ((a₀ : ℝ) * (((Q : ℤ) * t : ℤ) : ℝ) / (Q : ℝ)) = 1 := by
      rw [show (a₀ : ℝ) * (((Q : ℤ) * t : ℤ) : ℝ) / (Q : ℝ) = ((a₀ * t : ℤ) : ℝ) by
        push_cast; field_simp [hQne]]; exact fourierChar_int (a₀ * t)
    have h2 : fourierChar ((((Q : ℤ) * t : ℤ) : ℝ) / (Q : ℝ)) = 1 := by
      rw [show (((Q : ℤ) * t : ℤ) : ℝ) / (Q : ℝ) = (t : ℝ) by push_cast; field_simp [hQne]]
      exact fourierChar_int t
    have h2_pow : ∀ i ∈ Finset.range Q,
        (fourierChar ((((Q : ℤ) * t : ℤ) : ℝ) / (Q : ℝ))) ^ i = 1 := fun i _ ↦ by rw [h2, one_pow]
    rw [show (if (Q : ℤ) ∣ ((Q : ℤ) * t) then (Q : ℂ) else 0) = (Q : ℂ) by
        split_ifs with h <;> [rfl; exact absurd ⟨t, rfl⟩ h],
      h1, one_mul, Finset.sum_congr rfl h2_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  · rw [show (if (Q : ℤ) ∣ m then (Q : ℂ) else 0) = 0 by split_ifs; rfl]
    have hne1 : fourierChar ((m : ℝ) / (Q : ℝ)) ≠ 1 := fun h1 ↦ by
      rcases (fourierChar_eq_one_iff _).mp h1 with ⟨t, ht⟩
      exact hdvd ⟨t, by exact_mod_cast ((div_eq_iff hQne).mp ht).trans (mul_comm _ _)⟩
    rw [geom_sum_eq hne1, fourierChar_pow,
      show (Q : ℝ) * ((m : ℝ) / (Q : ℝ)) = (m : ℝ) by field_simp [hQne],
      fourierChar_int m, sub_self, zero_div, mul_zero]

private def openSymmPunctured (Q : ℕ) : Finset ℤ :=
  (symmInterval Q).filter (fun h ↦ h ≠ 0 ∧ 2 * h < (Q : ℤ))

private lemma mem_openSymmPunctured_iff {Q : ℕ} (hQ : 0 < Q) (h : ℤ) :
    h ∈ openSymmPunctured Q ↔ h ≠ 0 ∧ -(Q : ℝ) / 2 < (h : ℝ) ∧ (h : ℝ) < (Q : ℝ) / 2 := by
  simp only [openSymmPunctured, Finset.mem_filter, mem_symmInterval_iff hQ]
  constructor
  · rintro ⟨⟨h1, _⟩, hne, hlt⟩
    have hltR : 2 * (h : ℝ) < (Q : ℝ) := by exact_mod_cast hlt
    exact ⟨hne, h1, by linarith⟩
  · rintro ⟨hne, h1, h2⟩
    exact ⟨⟨h1, h2.le⟩, hne, by exact_mod_cast (by linarith : 2 * (h : ℝ) < (Q : ℝ))⟩

private lemma neg_mem_openSymmPunctured_iff {Q : ℕ} (hQ : 0 < Q) (h : ℤ) :
    -h ∈ openSymmPunctured Q ↔ h ∈ openSymmPunctured Q := by
  simp only [mem_openSymmPunctured_iff hQ, Int.cast_neg, neg_ne_zero]
  constructor <;> rintro ⟨hne, h1, h2⟩ <;> exact ⟨hne, by linarith, by linarith⟩

private lemma symmInterval_split_ge {Q : ℕ} (hQ : 2 ≤ Q) (A : Finset ℕ) (k : ℕ)
    (hA_dvd : ∀ n ∈ A, n ∣ Q ∧ 0 < n) :
    (∑ h ∈ symmInterval Q, ∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)))).re ≥
      ((2 : ℝ) ^ A.card) +
        (∑ h ∈ openSymmPunctured Q,
          ∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)))).re := by
  let f : ℤ → ℂ := fun h ↦ ∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)))
  have hQ_pos : 0 < Q := by omega
  have h0_mem : (0 : ℤ) ∈ symmInterval Q := zero_mem_symmInterval hQ_pos
  have h0_notMem : (0 : ℤ) ∉ openSymmPunctured Q := by simp [mem_openSymmPunctured_iff hQ_pos]
  have hf0 : (f 0).re = (2 : ℝ) ^ A.card := by
    simp only [f, Int.cast_zero, mul_zero, zero_div, fourierChar_zero, Finset.prod_const]
    norm_num; rw [show (2 : ℂ) ^ A.card = (((2 : ℝ) ^ A.card : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  by_cases heven : 2 ∣ Q
  · set b₀ : ℤ := ((Q / 2 : ℕ) : ℤ)
    have hb0_ne : b₀ ≠ 0 := by dsimp [b₀]; omega
    have hb0_mem : b₀ ∈ symmInterval Q := by
      rw [mem_symmInterval_iff hQ_pos]
      have hQ2 : (Q : ℝ) = 2 * (b₀ : ℝ) := by
        rcases heven with ⟨m, rfl⟩
        simp only [b₀, Nat.mul_div_right _ (by decide : 0 < 2)]; push_cast; ring
      have hQposR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
      constructor <;> linarith
    have hb0_notMem : b₀ ∉ openSymmPunctured Q := by
      simp only [openSymmPunctured, Finset.mem_filter, not_and]; intro _ _; dsimp [b₀]; omega
    have hsplit : symmInterval Q = insert 0 (insert b₀ (openSymmPunctured Q)) := by
      ext h; simp only [Finset.mem_insert, symmInterval, Finset.mem_Icc, openSymmPunctured,
        Finset.mem_filter]
      constructor
      · intro hh; by_cases h0 : h = 0
        · exact Or.inl h0
        · right; by_cases hb : 2 * h = (Q : ℤ)
          · exact Or.inl (by dsimp [b₀]; omega)
          · exact Or.inr ⟨hh, h0, by omega⟩
      · rintro (rfl | rfl | ⟨hh, _⟩)
        · simpa [symmInterval] using h0_mem
        · simpa [symmInterval] using hb0_mem
        · exact hh
    have hfb0 : 0 ≤ (f b₀).re := by
      have hprod : f b₀ = ((∏ n ∈ A, (1 + (-1 : ℝ) ^ (k * (Q / n))) : ℝ) : ℂ) := by
        simp only [f]; push_cast; refine Finset.prod_congr rfl fun n hn ↦ ?_
        obtain ⟨hnQ, hn0⟩ := hA_dvd n hn
        have hangle : ((k : ℝ) * (b₀ : ℝ)) / (n : ℝ) = ((k * (Q / n) : ℕ) : ℝ) / 2 := by
          have h2b : 2 * (Q / 2) = Q := by rcases heven with ⟨m, rfl⟩; simp
          have hmul : 2 * (k * (Q / 2)) = k * (Q / n) * n := by
            calc 2 * (k * (Q / 2)) = k * (2 * (Q / 2)) := by ring
              _ = k * (Q / n * n) := by rw [h2b, Nat.div_mul_cancel hnQ]
              _ = k * (Q / n) * n := by ring
          have hb : (b₀ : ℝ) = ((Q / 2 : ℕ) : ℝ) := by dsimp [b₀]; norm_cast
          have hmulR : 2 * ((k : ℝ) * (b₀ : ℝ)) = ((k * (Q / n) : ℕ) : ℝ) * (n : ℝ) := by
            rw [hb]; exact_mod_cast hmul
          have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
          field_simp [hnR]; linarith
        rw [hangle, fourierChar_half_nat]; push_cast; rfl
      rw [hprod, Complex.ofReal_re]
      exact Finset.prod_nonneg fun n _ ↦ by
        have habs : |(-1 : ℝ) ^ (k * (Q / n))| = 1 := by simp
        linarith [(abs_le.mp habs.le).1]
    change (∑ h ∈ symmInterval Q, f h).re ≥ 2 ^ A.card + (∑ h ∈ openSymmPunctured Q, f h).re
    rw [hsplit, Finset.sum_insert (by simp [hb0_ne.symm, h0_notMem]),
      Finset.sum_insert hb0_notMem, Complex.add_re, Complex.add_re]
    linarith [hf0, hfb0]
  · have hsplit : symmInterval Q = insert 0 (openSymmPunctured Q) := by
      ext h; simp only [Finset.mem_insert, symmInterval, Finset.mem_Icc, openSymmPunctured,
        Finset.mem_filter]
      constructor
      · intro hh; by_cases h0 : h = 0
        · exact Or.inl h0
        · right; exact ⟨hh, h0, by
            have hne : 2 * h ≠ (Q : ℤ) := fun heq ↦ heven ⟨h.natAbs, by omega⟩; omega⟩
      · rintro (rfl | ⟨hh, _⟩)
        · simpa [symmInterval] using h0_mem
        · exact hh
    change (∑ h ∈ symmInterval Q, f h).re ≥ 2 ^ A.card + (∑ h ∈ openSymmPunctured Q, f h).re
    rw [hsplit, Finset.sum_insert h0_notMem, Complex.add_re, hf0]

private noncomputable def majorArc (Q k : ℕ) (K : ℝ) (t : ℤ) : Finset ℤ :=
  (openSymmPunctured Q).filter (fun h ↦
    |(h : ℝ) - (t : ℝ) * (Q : ℝ) / (k : ℝ)| ≤ K / (2 * (k : ℝ)))

private noncomputable def majorArcs (Q k : ℕ) (K : ℝ) : Finset ℤ :=
  (Finset.Icc (-(k : ℤ)) (k : ℤ)).biUnion (majorArc Q k K)

private noncomputable def minorArcs (Q k : ℕ) (K : ℝ) : Finset ℤ :=
  openSymmPunctured Q \ majorArcs Q k K

private lemma mem_majorArc_abs_le {Q k : ℕ} {K : ℝ} (hQ : 0 < Q) (hk : 1 ≤ k)
    (hKM : K ≤ Q) {t h : ℤ} (hh : h ∈ openSymmPunctured Q)
    (ht : |(h : ℝ) - (t : ℝ) * (Q : ℝ) / (k : ℝ)| ≤ K / (2 * (k : ℝ))) :
    -(k : ℤ) ≤ t ∧ t ≤ (k : ℤ) := by
  have hh_lt : |(h : ℝ)| < (Q : ℝ) / 2 := by
    have := (mem_openSymmPunctured_iff hQ h).mp hh; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK_div : K / (2 * (k : ℝ)) ≤ (Q : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [abs_nonneg ((h : ℝ) - (t : ℝ) * Q / k)]
  have htri : |(t : ℝ)| * ((Q : ℝ) / (k : ℝ)) < (Q : ℝ) := by
    calc |(t : ℝ)| * ((Q : ℝ) / (k : ℝ)) = |(t : ℝ) * (Q : ℝ) / (k : ℝ)| := by
          rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos hQpos hkpos)]
      _ = |(h : ℝ) - ((h : ℝ) - (t : ℝ) * (Q : ℝ) / (k : ℝ))| := by ring_nf
      _ ≤ |(h : ℝ)| + |(h : ℝ) - (t : ℝ) * (Q : ℝ) / (k : ℝ)| := abs_sub _ _
      _ < (Q : ℝ) := by linarith
  have hmul : |(t : ℝ)| * (Q : ℝ) < (k : ℝ) * (Q : ℝ) := by
    have := mul_lt_mul_of_pos_right htri hkpos
    rw [mul_assoc, div_mul_cancel₀ _ hkpos.ne'] at this; linarith
  rcases abs_lt.mp (by exact_mod_cast lt_of_mul_lt_mul_right hmul hQpos.le : |t| < (k : ℤ))
    with ⟨h1, h2⟩
  omega

private lemma pairwiseDisjoint_majorArc {Q k : ℕ} {K : ℝ} (hk : 1 ≤ k) (hKQ : K < Q) :
    ((Finset.Icc (-(k : ℤ)) (k : ℤ) : Set ℤ)).PairwiseDisjoint (majorArc Q k K) := by
  intro t₁ _ t₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro h h₁ h₂
  rw [majorArc, Finset.mem_filter] at h₁ h₂
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hadd : K / (2 * (k : ℝ)) + K / (2 * (k : ℝ)) = K / (k : ℝ) := by ring
  have hdiff : |((t₁ - t₂ : ℤ) : ℝ) * ((Q : ℝ) / (k : ℝ))| ≤ K / (k : ℝ) := by
    calc |((t₁ - t₂ : ℤ) : ℝ) * ((Q : ℝ) / (k : ℝ))|
        = |((h : ℝ) - (t₂ : ℝ) * (Q : ℝ) / (k : ℝ)) -
            ((h : ℝ) - (t₁ : ℝ) * (Q : ℝ) / (k : ℝ))| := by push_cast; ring_nf
      _ ≤ |(h : ℝ) - (t₂ : ℝ) * (Q : ℝ) / (k : ℝ)| +
            |(h : ℝ) - (t₁ : ℝ) * (Q : ℝ) / (k : ℝ)| := abs_sub _ _
      _ ≤ K / (k : ℝ) := by linarith [h₁.2, h₂.2, hadd]
  have h1 : (1 : ℝ) ≤ |((t₁ - t₂ : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  have hQ_le : (Q : ℝ) / (k : ℝ) ≤ K / (k : ℝ) :=
    (le_mul_of_one_le_left (by positivity) h1).trans
      (by rwa [← abs_of_nonneg (by positivity : 0 ≤ (Q : ℝ) / (k : ℝ)), ← abs_mul])
  linarith [le_of_mul_le_mul_right (by simpa [div_eq_mul_inv] using hQ_le) (inv_pos.mpr hkpos)]

private lemma neg_mem_minorArcs_iff {Q k : ℕ} {K : ℝ} (hQ : 0 < Q) (h : ℤ) :
    -h ∈ minorArcs Q k K ↔ h ∈ minorArcs Q k K := by
  have habs : ∀ a b : ℤ, |(-a : ℝ) - (-b : ℝ) * (Q : ℝ) / (k : ℝ)| =
      |(a : ℝ) - (b : ℝ) * (Q : ℝ) / (k : ℝ)| := fun a b ↦ by
    rw [show (-a : ℝ) - (-b : ℝ) * (Q : ℝ) / (k : ℝ) =
      -((a : ℝ) - (b : ℝ) * (Q : ℝ) / (k : ℝ)) by ring, abs_neg]
  simp only [minorArcs, majorArcs, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_Icc,
    majorArc, Finset.mem_filter, neg_mem_openSymmPunctured_iff hQ]
  refine and_congr_right fun hhJ ↦ not_congr ?_
  constructor
  · rintro ⟨t, _, _, hbd⟩; refine ⟨-t, ⟨by omega, by omega⟩, hhJ, ?_⟩
    simpa [Int.cast_neg] using
      (habs h (-t)).symm.trans_le (by simpa [Int.cast_neg, neg_neg] using hbd)
  · rintro ⟨t, _, _, hbd⟩; refine ⟨-t, ⟨by omega, by omega⟩, hhJ, ?_⟩
    simpa [Int.cast_neg] using (habs h t).trans_le hbd

private lemma majorArcs_sum_re_nonneg {Q k : ℕ} {M K : ℝ} {A : Finset ℕ}
    (hQ : 0 < Q) (hk : 1 ≤ k) (hkM : (k : ℝ) ≤ M) (hk_dvd : k ∣ Q) (hK_pos : 0 < K)
    (hKM : K ≤ M / 2) (hAM : ∀ n ∈ A, M ≤ (n : ℝ)) (hA_dvd : ∀ n ∈ A, n ∣ Q ∧ 0 < n)
    (hRA_lo : 2 / (k : ℝ) - 1 / M ≤ (recSum A : ℝ))
    (hRA_hi : (recSum A : ℝ) < 2 / (k : ℝ)) :
    0 ≤ (∑ h ∈ majorArcs Q k K,
      ∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)))).re := by
  have hM_pos : 0 < M := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hKQ : K < Q := by
    by_cases hAne : A.Nonempty
    · obtain ⟨n₀, hn₀⟩ := hAne
      have hnQ : (n₀ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.le_of_dvd hQ (hA_dvd n₀ hn₀).1
      linarith [hAM n₀ hn₀]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, recSum_empty, Rat.cast_zero] at hRA_lo
      exfalso; have hmul := mul_le_mul_of_nonneg_right (by linarith : 2 / (k : ℝ) ≤ 1 / M)
        (mul_pos hkpos hM_pos).le
      field_simp [hkpos.ne', hM_pos.ne'] at hmul; linarith
  rw [majorArcs, Finset.sum_biUnion (pairwiseDisjoint_majorArc hk hKQ)]
  set q₀ : ℕ := Q / k
  have hkq0 : k * q₀ = Q := Nat.mul_div_cancel' hk_dvd
  set R : ℤ := ⌊K / (2 * (k : ℝ))⌋
  have hq_eq : ∀ t : ℤ, ((t : ℝ) * (Q : ℝ) / (k : ℝ)) = ((t * (q₀ : ℤ) : ℤ) : ℝ) := fun t ↦ by
    have hkqR : (k : ℝ) * (q₀ : ℝ) = (Q : ℝ) := by exact_mod_cast hkq0
    push_cast; field_simp [hkpos.ne']; rw [← hkqR]; ring
  have hterm : ∀ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
      (∑ h ∈ majorArc Q k K t, ∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)))) =
      ∑ r ∈ Finset.Icc (-R) R,
        (if r + t * (q₀ : ℤ) ∈ openSymmPunctured Q then (1 : ℂ) else 0) *
          ((2 : ℂ) ^ A.card *
            ((∏ n ∈ A, Real.cos (Real.pi * (k : ℝ) * (r : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
            fourierChar (((k : ℝ) * (r : ℝ) / 2) * (recSum A : ℝ))) := fun t _ ↦ by
    have himg : majorArc Q k K t = ((Finset.Icc (-R) R).filter
        (fun r ↦ r + t * (q₀ : ℤ) ∈ openSymmPunctured Q)).image (fun r ↦ r + t * (q₀ : ℤ)) := by
      ext h; simp only [majorArc, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨hh, hbd⟩
        refine ⟨h - t * (q₀ : ℤ), ⟨?_, by simpa [sub_add_cancel] using hh⟩, by omega⟩
        have hr_le : |((h - t * (q₀ : ℤ) : ℤ) : ℝ)| ≤ K / (2 * (k : ℝ)) := by
          rw [Int.cast_sub, ← hq_eq t]; exact hbd
        rcases abs_le.mp hr_le with ⟨hl, hu⟩
        have huZ : h - t * (q₀ : ℤ) ≤ R := Int.le_floor.mpr hu
        have hlZ : -(h - t * (q₀ : ℤ)) ≤ R := Int.le_floor.mpr (by push_cast at hl ⊢; linarith)
        omega
      · rintro ⟨r, ⟨⟨hl, hu⟩, hrJ⟩, rfl⟩; refine ⟨hrJ, ?_⟩
        have huR : (r : ℝ) ≤ K / (2 * (k : ℝ)) :=
          ((by exact_mod_cast hu : (r : ℝ) ≤ (R : ℝ))).trans (Int.floor_le _)
        have hlR : -(K / (2 * (k : ℝ))) ≤ (r : ℝ) := by
          have : (-r : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : -r ≤ R)
          linarith [Int.floor_le (K / (2 * (k : ℝ)))]
        rw [Int.cast_add, hq_eq t, add_sub_cancel_right]; exact abs_le.mpr ⟨hlR, huR⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hrJ
    · rw [one_mul]
      have heq : ∀ n ∈ A, 1 + fourierChar (((k : ℝ) * ((r + t * (q₀ : ℤ) : ℤ) : ℝ)) /
          (n : ℝ)) = 2 * ((Real.cos (Real.pi * (k : ℝ) * (r : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
            fourierChar (((k : ℝ) * (r : ℝ) / 2) * (1 / (n : ℝ))) := fun n hn ↦ by
        obtain ⟨hnQ, hn0⟩ := hA_dvd n hn
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        have hshift : fourierChar (((k : ℝ) * ((r + t * (q₀ : ℤ) : ℤ) : ℝ)) / (n : ℝ)) =
            fourierChar (((k : ℝ) * (r : ℝ)) / (n : ℝ)) := by
          have hmul : (k : ℤ) * (t * (q₀ : ℤ)) = (t * ((Q / n : ℕ) : ℤ)) * (n : ℤ) := by
            have hQ1 : (k : ℤ) * (q₀ : ℤ) = (Q : ℤ) := by exact_mod_cast hkq0
            have hQ2 : ((Q / n : ℕ) : ℤ) * (n : ℤ) = (Q : ℤ) := by
              exact_mod_cast Nat.div_mul_cancel hnQ
            calc (k : ℤ) * (t * (q₀ : ℤ)) = t * ((k : ℤ) * (q₀ : ℤ)) := by ring
              _ = (t * ((Q / n : ℕ) : ℤ)) * (n : ℤ) := by rw [hQ1, ← hQ2]; ring
          have hmulR : (k : ℝ) * ((t * (q₀ : ℤ) : ℤ) : ℝ) =
              ((t * ((Q / n : ℕ) : ℤ) : ℤ) : ℝ) * (n : ℝ) := by exact_mod_cast hmul
          have hdvd_int : ((k : ℝ) * ((r + t * (q₀ : ℤ) : ℤ) : ℝ)) / (n : ℝ) =
              ((k : ℝ) * (r : ℝ)) / (n : ℝ) + ((t * ((Q / n : ℕ) : ℤ) : ℤ) : ℝ) := by
            push_cast at hmulR ⊢; field_simp [hnR]; linarith
          rw [hdvd_int, fourierChar_add, fourierChar_int, mul_one]
        rw [hshift, one_add_fourierChar_eq]; congr 2 <;> [congr 2; congr 1] <;> ring
      rw [Finset.prod_congr rfl heq, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, fourierChar_prod_exp, ← Finset.mul_sum, cast_recSum]; push_cast; rfl
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; simp_rw [← Finset.sum_mul]; rw [Complex.re_sum]
  refine Finset.sum_nonneg fun r hr ↦ ?_
  have hr_abs : |(r : ℝ)| ≤ K / (2 * (k : ℝ)) := by
    rw [Finset.mem_Icc] at hr
    have h1 : (r : ℝ) ≤ K / (2 * (k : ℝ)) :=
      ((by exact_mod_cast hr.2 : (r : ℝ) ≤ (R : ℝ))).trans (Int.floor_le _)
    have hnegR : (-r : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : -r ≤ R)
    exact abs_le.mpr ⟨by linarith [Int.floor_le (K / (2 * (k : ℝ)))], h1⟩
  let w : ℝ := ∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
    if r + t * (q₀ : ℤ) ∈ openSymmPunctured Q then (1 : ℝ) else 0
  have hw_eq : (∑ t ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
      if r + t * (q₀ : ℤ) ∈ openSymmPunctured Q then (1 : ℂ) else 0) = (w : ℂ) := by
    simp only [w, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hreal_cast : ((w : ℂ) * ((2 : ℂ) ^ A.card *
      ((∏ n ∈ A, Real.cos (Real.pi * (k : ℝ) * (r : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
      fourierChar (((k : ℝ) * (r : ℝ) / 2) * (recSum A : ℝ)))) =
      ((w * ((2 : ℝ) ^ A.card *
        (∏ n ∈ A, Real.cos (Real.pi * (k : ℝ) * (r : ℝ) / (n : ℝ)))) : ℝ) : ℂ) *
      fourierChar (((k : ℝ) * (r : ℝ) / 2) * (recSum A : ℝ)) := by push_cast; ring
  rw [hw_eq, hreal_cast, Complex.re_ofReal_mul, fourierChar_re]
  have hw_nn : 0 ≤ w := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hcosA_nn : 0 ≤ ∏ n ∈ A, Real.cos (Real.pi * (k : ℝ) * (r : ℝ) / (n : ℝ)) :=
    Finset.prod_nonneg fun n hn ↦ by
      have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM_pos (hAM n hn)
      have hnum : |(k : ℝ) * (r : ℝ)| ≤ K / 2 := by
        rw [abs_mul, abs_of_pos hkpos]
        exact (mul_le_mul_of_nonneg_left hr_abs hkpos.le).trans_eq (by field_simp [hkpos.ne'])
      have harg : |Real.pi * (k : ℝ) * (r : ℝ) / (n : ℝ)| ≤ Real.pi / 2 := by
        rw [mul_assoc, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
        calc Real.pi * |(k : ℝ) * (r : ℝ)| / (n : ℝ)
            ≤ Real.pi * ((M / 2 / 2) / M) := by
              rw [mul_div_assoc]; gcongr
              · linarith
              · exact hAM n hn
          _ ≤ Real.pi / 2 := by field_simp [hM_pos.ne']; linarith [Real.pi_pos]
      exact Real.cos_nonneg_of_mem_Icc (abs_le.mp harg)
  have hcosR_nn : 0 ≤ Real.cos (2 * Real.pi * (((k : ℝ) * (r : ℝ) / 2) * (recSum A : ℝ))) := by
    set eps : ℝ := 2 - (k : ℝ) * (recSum A : ℝ)
    have heps_pos : 0 < eps := by
      have h1 := mul_lt_mul_of_pos_left hRA_hi hkpos
      rw [mul_div_cancel₀ _ hkpos.ne'] at h1; linarith
    have heps_le : eps ≤ (k : ℝ) / M := by
      have h1 := mul_le_mul_of_nonneg_left hRA_lo hkpos.le
      rw [mul_sub, mul_div_cancel₀ _ hkpos.ne', mul_one_div] at h1; linarith
    have hangle : 2 * Real.pi * (((k : ℝ) * (r : ℝ) / 2) * (recSum A : ℝ)) =
        (r : ℝ) * (2 * Real.pi) - Real.pi * (r : ℝ) * eps := by
      have hrec : (k : ℝ) * (recSum A : ℝ) = 2 - eps := by dsimp [eps]; ring
      rw [show 2 * Real.pi * (((k : ℝ) * (r : ℝ) / 2) * (recSum A : ℝ)) =
        Real.pi * (r : ℝ) * ((k : ℝ) * (recSum A : ℝ)) by ring, hrec]; ring
    rw [hangle, Real.cos_int_mul_two_pi_sub]
    have harg : |Real.pi * (r : ℝ) * eps| ≤ Real.pi / 2 := by
      calc |Real.pi * (r : ℝ) * eps| = Real.pi * |(r : ℝ)| * eps := by
            rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos heps_pos]
        _ ≤ Real.pi * (K / (2 * (k : ℝ))) * ((k : ℝ) / M) := by gcongr
        _ ≤ Real.pi * (M / 2) / (2 * M) := by
            field_simp [hkpos.ne', hM_pos.ne']; nlinarith [Real.pi_pos]
        _ ≤ Real.pi / 2 := by field_simp [hM_pos.ne']; linarith [Real.pi_pos]
    exact Real.cos_nonneg_of_mem_Icc (abs_le.mp harg)
  exact mul_nonneg (mul_nonneg hw_nn (mul_nonneg (by positivity) hcosA_nn)) hcosR_nn

private lemma fourier_sol_count_lower_bound {Q k : ℕ} {M K : ℝ} {A : Finset ℕ}
    (hQ2 : 2 ≤ Q) (hk : 1 ≤ k) (hkM : (k : ℝ) ≤ M) (hk_dvd : k ∣ Q) (hK_pos : 0 < K)
    (hKM : K ≤ M / 2) (hAM : ∀ n ∈ A, M ≤ (n : ℝ)) (hA_dvd : ∀ n ∈ A, n ∣ Q ∧ 0 < n)
    (hRA_lo : 2 / (k : ℝ) - 1 / M ≤ (recSum A : ℝ))
    (hRA_hi : (recSum A : ℝ) < 2 / (k : ℝ)) :
    (2 : ℝ) ^ A.card *
        (1 - 2 * ∑ h ∈ (minorArcs Q k K).filter (0 < ·),
          ∏ n ∈ A, |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))|) ≤
      (Q : ℝ) * ((A.powerset.filter (fun S ↦ recSum S = 1 / (k : ℚ))).card + 1 : ℕ) := by
  classical
  have hQ_pos : 0 < Q := by omega
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ_ne : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
  let F : Finset (Finset ℕ) := A.powerset.filter (fun S ↦ ∃ m : ℤ, (k : ℚ) * recSum S = (m : ℚ))
  have hF_card : F.card = (A.powerset.filter (fun S ↦ recSum S = 1 / (k : ℚ))).card + 1 := by
    have h0_mem : ∅ ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset A), 0, by simp⟩
    have hF_erase : F.erase ∅ = A.powerset.filter (fun S ↦ recSum S = 1 / (k : ℚ)) := by
      ext S; simp only [F, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hSne, hSA, m, hm⟩; refine ⟨hSA, ?_⟩
        have hS_pos : 0 < recSum S := (recSum_pos_iff_nonempty
          (fun n hn ↦ (hA_dvd n (hSA hn)).2)).mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
        have hS_lt : recSum S < 2 / (k : ℚ) := (Rat.cast_lt (K := ℝ)).mp
          (by simpa using ((Rat.cast_le (K := ℝ)).mpr (recSum_mono hSA)).trans_lt hRA_hi)
        have hm_posZ : 0 < m := by exact_mod_cast (by rw [← hm]; positivity : 0 < (m : ℚ))
        have hm_ltZ : m < 2 := by
          exact_mod_cast (by
            rw [← hm]; have := mul_lt_mul_of_pos_left hS_lt (by positivity : (0 : ℚ) < k)
            rwa [mul_div_cancel₀ _ hk_ne] at this : (m : ℚ) < 2)
        have hm1 : m = 1 := by omega
        rw [hm1, Int.cast_one] at hm; exact eq_one_div_of_mul_eq_one_right hm
      · rintro ⟨hSA, hSk⟩
        have hSne : S ≠ ∅ := by
          rintro rfl; rw [recSum_empty] at hSk
          exact absurd hSk (by positivity : (0 : ℚ) < 1 / (k : ℚ)).ne
        exact ⟨hSne, hSA, 1, by rw [hSk, mul_one_div_cancel hk_ne, Int.cast_one]⟩
    rw [← hF_erase, Finset.card_erase_add_one h0_mem]
  rw [← hF_card]
  have hortho : ((Q : ℂ) * (F.card : ℂ)) =
      ∑ h ∈ symmInterval Q, ∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ))) := by
    have hQC : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    have hsum_F : (F.card : ℂ) = ∑ S ∈ A.powerset,
        (1 / (Q : ℂ)) * ∑ h ∈ symmInterval Q,
          ∏ n ∈ S, fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)) := by
      have hcard_eq : (F.card : ℂ) = ∑ S ∈ A.powerset, if S ∈ F then (1 : ℂ) else 0 := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_eq]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSA : S ⊆ A := Finset.mem_powerset.mp hS
      let mS : ℤ := (k : ℤ) * ∑ n ∈ S, ((Q / n : ℕ) : ℤ)
      have hmS_rat : (k : ℚ) * recSum S = (mS : ℚ) / (Q : ℚ) := by
        rw [recSum_def, Finset.mul_sum, eq_div_iff hQ_ne, Finset.sum_mul]
        simp only [mS, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        obtain ⟨hnQ, hn0⟩ := hA_dvd n (hSA hn)
        have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        have hQn : ((Q / n : ℕ) : ℚ) * (n : ℚ) = (Q : ℚ) := by exact_mod_cast Nat.div_mul_cancel hnQ
        rw [show (k : ℚ) * (1 / (n : ℚ)) * (Q : ℚ) =
          (k : ℚ) * (((Q / n : ℕ) : ℚ) * (n : ℚ) / (n : ℚ)) by rw [hQn]; ring,
          mul_div_cancel_right₀ _ hn_ne]
      have hmS_iff : S ∈ F ↔ (Q : ℤ) ∣ mS := by
        simp only [F, Finset.mem_filter, hS, true_and]; constructor
        · rintro ⟨z, hz⟩; rw [hmS_rat, div_eq_iff hQ_ne] at hz
          exact ⟨z, Int.cast_inj.mp
            (by exact_mod_cast (by linarith : (mS : ℚ) = (Q : ℚ) * (z : ℚ)))⟩
        · rintro ⟨z, hz⟩; refine ⟨z, ?_⟩; rw [hmS_rat, div_eq_iff hQ_ne]
          exact_mod_cast (by linarith : (mS : ℤ) = z * (Q : ℤ))
      have hprod_S : ∀ h : ℤ, (∏ n ∈ S, fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ))) =
          fourierChar (((h : ℝ) * (mS : ℝ)) / (Q : ℝ)) := fun h ↦ by
        rw [fourierChar_prod_exp]; congr 1
        have heq : (∑ n ∈ S, (k : ℝ) * (h : ℝ) / (n : ℝ)) =
            (h : ℝ) * ((k : ℝ) * ((recSum S : ℚ) : ℝ)) := by
          rw [cast_recSum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
        rw [heq, show ((k : ℝ) * ((recSum S : ℚ) : ℝ)) = (mS : ℝ) / (Q : ℝ) by
          exact_mod_cast hmS_rat]; ring
      simp_rw [hprod_S, sum_symmInterval_fourierChar_div hQ_pos mS]
      split_ifs with hmem hdvd hdvd
      · simp [hQC]
      · exact absurd (hmS_iff.mp hmem) hdvd
      · exact absurd (hmS_iff.mpr hdvd) hmem
      · simp
    rw [hsum_F, Finset.mul_sum]; simp_rw [← mul_assoc, mul_one_div_cancel hQC, one_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_one_add A).symm
  have hortho_re : (Q : ℝ) * (F.card : ℝ) =
      (∑ h ∈ symmInterval Q, ∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)))).re := by
    simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      using congrArg Complex.re hortho
  have hsplit_J : openSymmPunctured Q = majorArcs Q k K ∪ minorArcs Q k K := by
    ext h; simp only [minorArcs, majorArcs, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
      majorArc, Finset.mem_filter]; tauto
  have hsum_ge := symmInterval_split_ge hQ2 A k hA_dvd
  rw [← hortho_re, hsplit_J, Finset.sum_union disjoint_sdiff_self_right, Complex.add_re] at hsum_ge
  have hmaj_nn := majorArcs_sum_re_nonneg hQ_pos hk hkM hk_dvd hK_pos hKM hAM hA_dvd hRA_lo hRA_hi
  have hmin_ge : -((2 : ℝ) ^ A.card * ∑ h ∈ minorArcs Q k K,
        ∏ n ∈ A, |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))|) ≤
      (∑ h ∈ minorArcs Q k K, ∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)))).re := by
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    have h1 : ‖∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)))‖ =
        (2 : ℝ) ^ A.card * ∏ n ∈ A, |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))| := by
      rw [norm_prod]; simp_rw [norm_one_add_fourierChar, Finset.prod_mul_distrib, Finset.prod_const]
      congr 2; ext n; congr 2; ring
    have h2 := neg_abs_le (∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)))).re
    have h3 : |(∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)))).re| ≤
        ‖∏ n ∈ A, (1 + fourierChar (((k : ℝ) * (h : ℝ)) / (n : ℝ)))‖ := Complex.abs_re_le_norm _
    linarith
  have hsym_min : (∑ h ∈ minorArcs Q k K,
      ∏ n ∈ A, |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))|) =
      2 * ∑ h ∈ (minorArcs Q k K).filter (0 < ·),
        ∏ n ∈ A, |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))| := by
    let mPos := (minorArcs Q k K).filter (0 < ·)
    let mNeg := (minorArcs Q k K).filter (· < 0)
    have h0_not : (0 : ℤ) ∉ minorArcs Q k K := fun h0 ↦ by
      have := Finset.sdiff_subset h0; simp [mem_openSymmPunctured_iff hQ_pos] at this
    have hunion : minorArcs Q k K = mPos ∪ mNeg := by
      ext h; simp only [mPos, mNeg, Finset.mem_union, Finset.mem_filter]; constructor
      · intro hh; rcases lt_or_gt_of_ne (fun h0 : h = 0 ↦ h0_not (h0 ▸ hh)) with hlt | hgt
        · exact Or.inr ⟨hh, hlt⟩
        · exact Or.inl ⟨hh, hgt⟩
      · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
    have hmNeg_eq : mNeg = mPos.image (- ·) := by
      ext h; simp only [mPos, mNeg, Finset.mem_image, Finset.mem_filter]; constructor
      · rintro ⟨hh, hlt⟩; exact ⟨-h, ⟨(neg_mem_minorArcs_iff hQ_pos h).mpr hh, by omega⟩, by omega⟩
      · rintro ⟨x, ⟨hx, _⟩, rfl⟩; exact ⟨(neg_mem_minorArcs_iff hQ_pos x).mpr hx, by omega⟩
    have heven : ∑ h ∈ mNeg, ∏ n ∈ A, |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))| =
        ∑ h ∈ mPos, ∏ n ∈ A, |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))| := by
      rw [hmNeg_eq, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.prod_congr rfl fun n _ ↦ ?_
      rw [Int.cast_neg, mul_neg, neg_div, Real.cos_neg]
    conv_lhs => rw [hunion, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    rw [heven, ← two_mul]
  rw [hsym_min] at hmin_ge; nlinarith

end OrthogonalityAndArcs

/-! ### Part 3: Minor-Arc Exponential Bounds and LCM Estimate -/

section MinorArcs

private def nearestResidue (kh : ℤ) (n : ℕ) : ℤ :=
  (kh + (n : ℤ) / 2) % (n : ℤ) - (n : ℤ) / 2

private lemma nearestResidue_dvd_sub {kh : ℤ} {n : ℕ} :
    (n : ℤ) ∣ kh - nearestResidue kh n := by
  dsimp only [nearestResidue]; refine ⟨(kh + (n : ℤ) / 2) / (n : ℤ), ?_⟩
  have hmod := Int.mul_ediv_add_emod (kh + (n : ℤ) / 2) (n : ℤ); linarith

private lemma abs_nearestResidue_le {kh : ℤ} {n : ℕ} (hn : 1 ≤ n) :
    |(nearestResidue kh n : ℝ)| ≤ (n : ℝ) / 2 := by
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hlo : 0 ≤ (kh + (n : ℤ) / 2) % (n : ℤ) := Int.emod_nonneg _ hnZ.ne'
  have hhi : (kh + (n : ℤ) / 2) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hnZ
  have hbound : -(n : ℤ) ≤ 2 * nearestResidue kh n ∧ 2 * nearestResidue kh n ≤ (n : ℤ) := by
    dsimp only [nearestResidue]; omega
  have h1 : -(n : ℝ) ≤ 2 * (nearestResidue kh n : ℝ) := by exact_mod_cast hbound.1
  have h2 : 2 * (nearestResidue kh n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbound.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma not_dvd_interval_iff_half_K_lt_abs_nearestResidue
    {kh : ℤ} {n : ℕ} {K : ℝ} (hK : 0 < K) (hKn : K ≤ (n : ℝ) / 2) :
    (∀ x : ℤ, (kh : ℝ) - K / 2 ≤ (x : ℝ) → (x : ℝ) ≤ (kh : ℝ) + K / 2 → ¬ (n : ℤ) ∣ x) ↔
      K / 2 < |(nearestResidue kh n : ℝ)| := by
  have hn1 : 1 ≤ n := by
    by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; subst h0; linarith
  rcases nearestResidue_dvd_sub (kh := kh) (n := n) with ⟨m, hm⟩
  constructor
  · intro hforall; by_contra hle
    have hle' : |(nearestResidue kh n : ℝ)| ≤ K / 2 := le_of_not_gt hle
    have hx_sub : |((m * (n : ℤ) : ℤ) : ℝ) - (kh : ℝ)| ≤ K / 2 := by
      have heq : ((m * (n : ℤ) : ℤ) : ℝ) - (kh : ℝ) = -(nearestResidue kh n : ℝ) := by
        exact_mod_cast (by linarith : m * (n : ℤ) - kh = -nearestResidue kh n)
      rwa [heq, abs_neg]
    rcases abs_le.mp hx_sub with ⟨hl, hu⟩
    exact hforall (m * (n : ℤ)) (by linarith) (by linarith) ⟨m, by ring⟩
  · intro hlt x hx1 hx2 ⟨m', hm'⟩
    have hsub : |(x : ℝ) - (kh : ℝ)| ≤ K / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases heq : m' = m
    · subst heq
      have hdiff : (x : ℝ) - (kh : ℝ) = -(nearestResidue kh n : ℝ) := by
        exact_mod_cast (by linarith : x - kh = -nearestResidue kh n)
      rw [hdiff, abs_neg] at hsub; linarith
    · have hm_ge : (1 : ℝ) ≤ |((m' - m : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr heq)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hbig : (n : ℝ) ≤ |((m' - m : ℤ) : ℝ) * (n : ℝ)| := by
        rw [abs_mul, abs_of_pos hn_pos]; exact le_mul_of_one_le_left hn_pos.le hm_ge
      have htri : |((m' - m : ℤ) : ℝ) * (n : ℝ)| ≤
          |(x : ℝ) - (kh : ℝ)| + |(nearestResidue kh n : ℝ)| := by
        have hid : ((m' - m : ℤ) : ℝ) * (n : ℝ) =
            ((x : ℝ) - (kh : ℝ)) + (nearestResidue kh n : ℝ) := by
          exact_mod_cast (by
            calc (m' - m) * (n : ℤ) = (n : ℤ) * m' - (n : ℤ) * m := by ring
              _ = x - (kh - nearestResidue kh n) := by rw [← hm', ← hm]
              _ = (x - kh) + nearestResidue kh n := by ring)
        rw [hid]; exact abs_add_le _ _
      linarith [abs_nearestResidue_le (kh := kh) hn1]

private noncomputable def prodCos (B : Finset ℕ) (k : ℕ) (h : ℤ) : ℝ :=
  ∏ n ∈ B, |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))|

private lemma prodCos_nonneg (B : Finset ℕ) (k : ℕ) (h : ℤ) : 0 ≤ prodCos B k h :=
  Finset.prod_nonneg fun _ _ ↦ abs_nonneg _

private lemma prodCos_le_one (B : Finset ℕ) (k : ℕ) (h : ℤ) : prodCos B k h ≤ 1 :=
  prod_le_one_real B _ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ Real.abs_cos_le_one _

private lemma prodCos_antitone {B₁ B₂ : Finset ℕ} (hsub : B₁ ⊆ B₂) (k : ℕ) (h : ℤ) :
    prodCos B₂ k h ≤ prodCos B₁ k h := by
  rw [prodCos, ← Finset.union_sdiff_of_subset hsub, Finset.prod_union disjoint_sdiff_self_right]
  exact mul_le_of_le_one_right (prodCos_nonneg B₁ k h) (prodCos_le_one (B₂ \ B₁) k h)

private lemma abs_cos_le_exp_neg_nearestResidue {k : ℕ} {h : ℤ} {n : ℕ} (hn : 1 ≤ n) :
    |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))| ≤
      Real.exp (-(((nearestResidue ((k : ℤ) * h) n : ℝ) / (n : ℝ)) ^ 2)) := by
  rcases nearestResidue_dvd_sub (kh := (k : ℤ) * h) (n := n) with ⟨m, hm⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkh_R : (k : ℝ) * (h : ℝ) = (m : ℝ) * (n : ℝ) +
      (nearestResidue ((k : ℤ) * h) n : ℝ) := by
    exact_mod_cast (by linarith : (k : ℤ) * h = m * (n : ℤ) + nearestResidue ((k : ℤ) * h) n)
  have harg : Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ) =
      Real.pi * ((nearestResidue ((k : ℤ) * h) n : ℝ) / (n : ℝ)) + (m : ℝ) * Real.pi := by
    rw [mul_assoc, hkh_R]; field_simp [hn_pos.ne']; ring
  rw [harg, Real.cos_add_int_mul_pi, abs_mul,
    show |((-1 : ℝ) ^ m)| = 1 by rw [abs_zpow, abs_neg, abs_one, one_zpow], one_mul]
  have hhalf : |(nearestResidue ((k : ℤ) * h) n : ℝ) / (n : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    simpa [div_eq_mul_inv, mul_comm] using abs_nearestResidue_le (kh := (k : ℤ) * h) hn
  have hcos_nn : 0 ≤ Real.cos (Real.pi * ((nearestResidue ((k : ℤ) * h) n : ℝ) / (n : ℝ))) :=
    Real.cos_nonneg_of_mem_Icc (abs_le.mp (by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]))
  rw [abs_of_nonneg hcos_nn]; exact cos_pi_mul_le_exp_neg_sq hhalf

private lemma prodCos_le_exp_neg_of_not_dvd {A B : Finset ℕ} {k : ℕ} {h : ℤ} {M N K : ℝ}
    (hBA : B ⊆ A) (hM_ge_one : 1 ≤ M) (hK_pos : 0 < K) (hKM : K ≤ M / 2)
    (hAMN : ∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
    (hB_not_dvd : ∀ n ∈ B, ∀ x : ℤ,
      (k : ℝ) * (h : ℝ) - K / 2 ≤ (x : ℝ) → (x : ℝ) ≤ (k : ℝ) * (h : ℝ) + K / 2 →
        ¬ (n : ℤ) ∣ x) :
    prodCos A k h ≤ Real.exp (-((B.card : ℝ) * K ^ 2 / (4 * N ^ 2))) := by
  have hM_pos : 0 < M := by linarith
  have hB_pos : ∀ n ∈ B, 1 ≤ n := fun n hn ↦ by exact_mod_cast hM_ge_one.trans (hAMN n (hBA hn)).1
  have hterm : ∀ n ∈ B, K ^ 2 / (4 * N ^ 2) ≤
      ((nearestResidue ((k : ℤ) * h) n : ℝ) / (n : ℝ)) ^ 2 := fun n hn ↦ by
    have hnA := hBA hn; have hnM := (hAMN n hnA).1; have hnN := (hAMN n hnA).2
    have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hM_pos hnM
    have hnr_gt : K / 2 < |(nearestResidue ((k : ℤ) * h) n : ℝ)| :=
      (not_dvd_interval_iff_half_K_lt_abs_nearestResidue hK_pos (by linarith)).mp
        fun x hx1 hx2 ↦ hB_not_dvd n hn x (by simpa using hx1) (by simpa using hx2)
    have hsq : (K / 2) ^ 2 ≤ (nearestResidue ((k : ℤ) * h) n : ℝ) ^ 2 := by
      rw [← sq_abs (nearestResidue ((k : ℤ) * h) n : ℝ)]
      exact pow_le_pow_left₀ (by positivity) hnr_gt.le 2
    calc K ^ 2 / (4 * N ^ 2) = (K / 2) ^ 2 / N ^ 2 := by ring
      _ ≤ (nearestResidue ((k : ℤ) * h) n : ℝ) ^ 2 / (n : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hsq (sq_pos_of_pos hn_pos) (pow_le_pow_left₀ hn_pos.le hnN 2)
      _ = ((nearestResidue ((k : ℤ) * h) n : ℝ) / (n : ℝ)) ^ 2 := by ring
  have hsum : (B.card : ℝ) * K ^ 2 / (4 * N ^ 2) ≤
      ∑ n ∈ B, ((nearestResidue ((k : ℤ) * h) n : ℝ) / (n : ℝ)) ^ 2 :=
    (by rw [Finset.sum_const, nsmul_eq_mul]; ring :
      (B.card : ℝ) * K ^ 2 / (4 * N ^ 2) = ∑ _n ∈ B, (K ^ 2 / (4 * N ^ 2))).trans_le
      (Finset.sum_le_sum hterm)
  calc prodCos A k h ≤ prodCos B k h := prodCos_antitone hBA k h
    _ ≤ ∏ n ∈ B, Real.exp (-(((nearestResidue ((k : ℤ) * h) n : ℝ) / (n : ℝ)) ^ 2)) :=
        prod_le_prod_real B _ _ (fun _ _ ↦ abs_nonneg _)
          fun n hn ↦ abs_cos_le_exp_neg_nearestResidue (hB_pos n hn)
    _ = Real.exp (-∑ n ∈ B, ((nearestResidue ((k : ℤ) * h) n : ℝ) / (n : ℝ)) ^ 2) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ Real.exp (-((B.card : ℝ) * K ^ 2 / (4 * N ^ 2))) := Real.exp_le_exp.mpr (neg_le_neg hsum)

private lemma lcm_primePowersIn_le_exp {A : Finset ℕ} {X : ℝ} (hX : 0 ≤ X)
    (hq : ∀ q ∈ primePowersIn A, (q : ℝ) ≤ X) :
    (((primePowersIn A).lcm id : ℕ) : ℝ) ≤ Real.exp (6 * X) := by
  have hdvd : (primePowersIn A).lcm (id : ℕ → ℕ) ∣ Nat.lcmUpto ⌊X⌋₊ :=
    Finset.lcm_dvd fun q hqA ↦ Finset.dvd_lcm
      (Finset.mem_Icc.mpr ⟨pos_of_mem_primePowersIn hqA, Nat.le_floor (hq q hqA)⟩)
  have hlog_le : Real.log ((Nat.lcmUpto ⌊X⌋₊ : ℕ) : ℝ) ≤ 6 * X := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    have hpsi := Chebyshev.psi_le_const_mul_self (x := (⌊X⌋₊ : ℝ)) (Nat.cast_nonneg _)
    have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith)
    exact hpsi.trans (mul_le_mul (by linarith) (Nat.floor_le hX) (Nat.cast_nonneg _) (by norm_num))
  calc (((primePowersIn A).lcm id : ℕ) : ℝ)
      ≤ (Nat.lcmUpto ⌊X⌋₊ : ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos _) hdvd
    _ = Real.exp (Real.log (Nat.lcmUpto ⌊X⌋₊ : ℝ)) :=
        (Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos _)).symm
    _ ≤ Real.exp (6 * X) := Real.exp_le_exp.mpr hlog_le

private lemma prod_one_add_eq_sum_powerset {ι : Type*} (s : Finset ι) (x : ℝ) :
    (1 + x) ^ s.card = ∑ t ∈ s.powerset, x ^ t.card := by
  calc (1 + x) ^ s.card = ∏ _i ∈ s, (1 + x) := by simp
    _ = ∑ t ∈ s.powerset, ∏ _i ∈ t, x := Finset.prod_one_add s
    _ = ∑ t ∈ s.powerset, x ^ t.card := Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma minorArcsOne_sum_le {N M K η : ℝ} {k Q : ℕ} {A : Finset ℕ} {m₁ : Finset ℤ}
    (hN_big : (10 : ℝ) ^ 24 ≤ N) (hM_lo : N ^ ((3 : ℝ) / 4) ≤ M) (hM_ge_one : 1 ≤ M)
    (hK_lo : N ^ ((3 : ℝ) / 4) ≤ K) (hKM : K ≤ M / 2) (hη_le : η ≤ 1) (hQ_pos : 0 < Q)
    (hAMN : ∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ N) (hm₁_sub : m₁ ⊆ symmInterval Q)
    (hm₁_pred : ∀ h ∈ m₁, M / Real.log N ≤
      ((@Finset.filter ℕ (fun n : ℕ ↦ ∀ x : ℤ,
        (k : ℝ) * (h : ℝ) - K / 2 ≤ (x : ℝ) → (x : ℝ) ≤ (k : ℝ) * (h : ℝ) + K / 2 →
          ¬ (n : ℤ) ∣ x) (Classical.decPred _) A).card : ℝ))
    (hQ_exp : (Q : ℝ) ≤ Real.exp (6 * ((1 / (10 : ℝ) ^ 24) *
      min (M / (k : ℝ)) (η * M * K ^ 2 / (N ^ 2 * (Real.log N) ^ 2))))) :
    (∑ h ∈ m₁, prodCos A k h) ≤ 1 / 16 := by
  classical
  set c : ℝ := 1 / (10 : ℝ) ^ 24
  set X : ℝ := c * min (M / (k : ℝ)) (η * M * K ^ 2 / (N ^ 2 * (Real.log N) ^ 2))
  have hN_pos : 0 < N := by linarith
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hK_lo
  have hlogN_ge : 4 ≤ Real.log N := (Real.le_log_iff_exp_le hN_pos).mpr ((by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    linarith [pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide : 4 ≠ 0),
      show (3 : ℝ) ^ 4 < (10 : ℝ) ^ 24 by norm_num] : Real.exp 4 < (10 : ℝ) ^ 24).le.trans hN_big)
  have hlogN_pos : 0 < Real.log N := by linarith
  have hm1_card : (m₁.card : ℝ) ≤ (Q : ℝ) := by
    have hcard := Finset.card_le_card hm₁_sub
    rw [card_symmInterval hQ_pos] at hcard; exact_mod_cast hcard
  have hterm_m1 : ∀ h ∈ m₁,
      prodCos A k h ≤ Real.exp (-(K ^ 2 * M / (4 * N ^ 2 * Real.log N))) := fun h hh ↦ by
    set B₁ := @Finset.filter ℕ (fun n : ℕ ↦ ∀ x : ℤ,
      (k : ℝ) * (h : ℝ) - K / 2 ≤ (x : ℝ) → (x : ℝ) ≤ (k : ℝ) * (h : ℝ) + K / 2 →
        ¬ (n : ℤ) ∣ x) (Classical.decPred _) A
    have hle := prodCos_le_exp_neg_of_not_dvd (B := B₁)
      (@Finset.filter_subset _ _ (Classical.decPred _) A) hM_ge_one hK_pos hKM hAMN
      fun n hn x hx1 hx2 ↦ (Finset.mem_filter.mp hn).2 x hx1 hx2
    refine hle.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hpred := hm₁_pred h hh
    calc K ^ 2 * M / (4 * N ^ 2 * Real.log N) = (M / Real.log N) * K ^ 2 / (4 * N ^ 2) := by ring
      _ ≤ (B₁.card : ℝ) * K ^ 2 / (4 * N ^ 2) := by gcongr
  have hX_km : X ≤ c * (M * K ^ 2 / (N ^ 2 * Real.log N)) := by
    refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity)
    have hlog_sq : Real.log N ≤ (Real.log N) ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_le
      (by positivity)) (sq_nonneg K)) (by positivity)).trans (by rw [one_mul]; gcongr)
  have hKM_ratio : 125 ≤ K ^ 2 * M / (N ^ 2 * Real.log N) := by
    have hMK_rpow : N ^ ((9 : ℝ) / 4) ≤ K ^ 2 * M := by
      have h34 : (N ^ ((3 : ℝ) / 4)) ^ 2 * N ^ ((3 : ℝ) / 4) = N ^ ((9 : ℝ) / 4) := by
        rw [sq, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
      exact h34.symm.trans_le (mul_le_mul (pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hK_lo 2)
        hM_lo (Real.rpow_nonneg hN_pos.le _) (by positivity))
    have hlog_ub : Real.log N ≤ 8 * N ^ ((1 : ℝ) / 8) := by
      have hpow : (N ^ ((1 : ℝ) / 8)) ^ (8 : ℝ) = N := by rw [← Real.rpow_mul hN_pos.le]; norm_num
      have hlog_eq : Real.log N = 8 * Real.log (N ^ ((1 : ℝ) / 8)) := by
        conv_lhs => rw [← hpow, Real.log_rpow (Real.rpow_pos_of_pos hN_pos _)]
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos ((1 : ℝ) / 8))]
    have hN18 : 1000 ≤ N ^ ((1 : ℝ) / 8) := by
      rw [show (1000 : ℝ) = ((10 : ℝ) ^ 24) ^ ((1 : ℝ) / 8) by
        rw [show (10 : ℝ) ^ 24 = (1000 : ℝ) ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by positivity) hN_big (by norm_num)
    have hnum : N ^ 2 * N ^ ((1 : ℝ) / 4) = N ^ ((9 : ℝ) / 4) := by
      rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN_pos]; norm_num
    have h14 : N ^ ((1 : ℝ) / 8) * N ^ ((1 : ℝ) / 8) = N ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hN18_ne : N ^ ((1 : ℝ) / 8) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    have hN2_ne : N ^ 2 ≠ 0 := (pow_pos hN_pos 2).ne'
    calc 125 ≤ N ^ ((1 : ℝ) / 8) / 8 := by linarith
      _ = (N ^ 2 * N ^ ((1 : ℝ) / 4)) / (N ^ 2 * (8 * N ^ ((1 : ℝ) / 8))) := by
          rw [← h14]; field_simp [hN18_ne, hN2_ne]
      _ ≤ K ^ 2 * M / (N ^ 2 * Real.log N) := by
          rw [hnum]
          exact div_le_div₀ (by positivity) hMK_rpow (mul_pos (pow_pos hN_pos 2) hlogN_pos)
            (mul_le_mul_of_nonneg_left hlog_ub (by positivity))
  have hexp_15 : Real.exp (6 * X - K ^ 2 * M / (4 * N ^ 2 * Real.log N)) ≤ 1 / 16 := by
    have hsub : 6 * X - K ^ 2 * M / (4 * N ^ 2 * Real.log N) ≤ -15 := by
      have h6X : 6 * X ≤ (1 / 8 : ℝ) * (K ^ 2 * M / (N ^ 2 * Real.log N)) :=
        (mul_le_mul_of_nonneg_left hX_km (by norm_num)).trans
          (by rw [show 6 * (c * (M * K ^ 2 / (N ^ 2 * Real.log N))) =
              (6 * c) * (K ^ 2 * M / (N ^ 2 * Real.log N)) by ring]
              exact mul_le_mul_of_nonneg_right (by norm_num [c]) (by positivity))
      have hkm : K ^ 2 * M / (4 * N ^ 2 * Real.log N) =
          (1 / 4 : ℝ) * (K ^ 2 * M / (N ^ 2 * Real.log N)) := by ring
      linarith
    have hexp15_ge : (16 : ℝ) ≤ Real.exp 15 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      linarith [pow_le_pow_left₀ (by norm_num) he1 15, show (16 : ℝ) ≤ (2 : ℝ) ^ 15 by norm_num]
    exact (Real.exp_le_exp.mpr hsub).trans (by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp15_ge)
  calc (∑ h ∈ m₁, prodCos A k h) ≤ ∑ _h ∈ m₁, Real.exp (-(K ^ 2 * M / (4 * N ^ 2 * Real.log N))) :=
        Finset.sum_le_sum hterm_m1
    _ ≤ (Q : ℝ) * Real.exp (-(K ^ 2 * M / (4 * N ^ 2 * Real.log N))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hm1_card (Real.exp_pos _).le
    _ ≤ Real.exp (6 * X - K ^ 2 * M / (4 * N ^ 2 * Real.log N)) :=
        (mul_le_mul_of_nonneg_right hQ_exp (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add, sub_eq_add_neg])
    _ ≤ 1 / 16 := hexp_15

private lemma minorArcsTwo_prodCos_le {N M K η : ℝ} {k : ℕ} {A D : Finset ℕ} {h : ℤ}
    (hN_ge_one : 1 ≤ N) (hlogN_pos : 0 < Real.log N) (hM_ge_one : 1 ≤ M) (hK_pos : 0 < K)
    (hKM : K ≤ M / 2) (hA_pos : ∀ n ∈ A, 0 < n) (hAMN : ∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
    (hq_hi : ∀ q ∈ primePowersIn A, (q : ℝ) ≤
      (1 / (10 : ℝ) ^ 24) * min (M / (k : ℝ)) (η * M * K ^ 2 / (N ^ 2 * (Real.log N) ^ 2)))
    (hD_sub : D ⊆ primePowersIn A)
    (h_notD : ∀ q ∈ primePowersIn A \ D, η * M / (q : ℝ) ≤
      ((@Finset.filter ℕ (fun n : ℕ ↦ ∀ y : ℤ,
        (k : ℝ) * (h : ℝ) - K / 2 ≤ (y : ℝ) → (y : ℝ) ≤ (k : ℝ) * (h : ℝ) + K / 2 →
          ¬ (n : ℤ) ∣ y) (Classical.decPred _) (exactDivSub A q)).card : ℝ)) :
    prodCos A k h ≤ N ^ (-4 * ((primePowersIn A \ D).card : ℝ)) := by
  classical
  set c : ℝ := 1 / (10 : ℝ) ^ 24
  have hc_pos : 0 < c := by positivity
  have hN_pos : 0 < N := by linarith
  set L : ℝ := 2 * Real.log N
  have hL_pos : 0 < L := by linarith
  have hcos_nn : ∀ n ∈ A, 0 ≤ |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))| :=
    fun _ _ ↦ abs_nonneg _
  have hpow_L : (prodCos A k h) ^ L ≤ ∏ q ∈ primePowersIn A \ D, prodCos (exactDivSub A q) k h := by
    have hstep1 : ∀ n ∈ A, |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))| ^ L ≤
        ∏ _q ∈ (primePowersIn A).filter (fun q ↦ n ∈ exactDivSub A q),
          |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))| := fun n hn ↦ by
      rw [Finset.prod_const, card_filter_mem_exactDivSub_eq_omega hn (hA_pos n hn).ne',
        ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' (hcos_nn n hn) (Real.abs_cos_le_one _)
        (Nat.cast_nonneg _) (cardDistinctFactors_le_two_mul_log (hA_pos n hn) (hAMN n hn).2)
    have hswap : (∏ n ∈ A, ∏ _q ∈ (primePowersIn A).filter (fun q ↦ n ∈ exactDivSub A q),
        |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))|) =
        ∏ q ∈ primePowersIn A, prodCos (exactDivSub A q) k h := by
      simp_rw [Finset.prod_filter]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [← Finset.prod_filter, prodCos]; congr 1; ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, hnq⟩ ↦ hnq, fun hnq ↦ ⟨exactDivSub_subset A q hnq, hnq⟩⟩
    have hdrop : (∏ q ∈ primePowersIn A, prodCos (exactDivSub A q) k h) ≤
        ∏ q ∈ primePowersIn A \ D, prodCos (exactDivSub A q) k h := by
      conv_lhs =>
        rw [← Finset.sdiff_union_of_subset hD_sub, Finset.prod_union disjoint_sdiff_self_left]
      exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ prodCos_nonneg _ _ _)
        (prod_le_one_real D _ (fun _ _ ↦ prodCos_nonneg _ _ _) fun _ _ ↦ prodCos_le_one _ _ _)
    calc (prodCos A k h) ^ L = ∏ n ∈ A, |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))| ^ L :=
          finset_prod_rpow A _ L hcos_nn
      _ ≤ ∏ n ∈ A, ∏ _q ∈ (primePowersIn A).filter (fun q ↦ n ∈ exactDivSub A q),
          |Real.cos (Real.pi * (k : ℝ) * (h : ℝ) / (n : ℝ))| :=
          prod_le_prod_real A _ _ (fun n hn ↦ Real.rpow_nonneg (hcos_nn n hn) _) hstep1
      _ = ∏ q ∈ primePowersIn A, prodCos (exactDivSub A q) k h := hswap
      _ ≤ ∏ q ∈ primePowersIn A \ D, prodCos (exactDivSub A q) k h := hdrop
  have hq_exp : ∀ q ∈ primePowersIn A \ D,
      (prodCos (exactDivSub A q) k h) ^ (1 / L) ≤ N ^ (-4 : ℝ) := fun q hq ↦ by
    have hq_mem : q ∈ primePowersIn A := (Finset.mem_sdiff.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast pos_of_mem_primePowersIn hq_mem
    set Bq := @Finset.filter ℕ (fun n : ℕ ↦ ∀ y : ℤ,
      (k : ℝ) * (h : ℝ) - K / 2 ≤ (y : ℝ) → (y : ℝ) ≤ (k : ℝ) * (h : ℝ) + K / 2 →
        ¬ (n : ℤ) ∣ y) (Classical.decPred _) (exactDivSub A q)
    have hC_q_le : prodCos (exactDivSub A q) k h ≤
        Real.exp (-(η * M * K ^ 2 / (4 * N ^ 2 * (q : ℝ)))) := by
      have hle := prodCos_le_exp_neg_of_not_dvd (A := exactDivSub A q) (B := Bq)
        (@Finset.filter_subset _ _ (Classical.decPred _) _) hM_ge_one hK_pos hKM
        (fun n hn ↦ hAMN n (exactDivSub_subset A q hn))
        fun n hn y hy1 hy2 ↦ (Finset.mem_filter.mp hn).2 y hy1 hy2
      refine hle.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
      have hcard_q := h_notD q hq
      calc η * M * K ^ 2 / (4 * N ^ 2 * (q : ℝ)) = (η * M / (q : ℝ)) * K ^ 2 / (4 * N ^ 2) := by
            ring
        _ ≤ (Bq.card : ℝ) * K ^ 2 / (4 * N ^ 2) := by gcongr
    have hq_le_c := (hq_hi q hq_mem).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc_pos.le)
    have hexp_ge : 8 * Real.log N ≤ η * M * K ^ 2 / (4 * N ^ 2 * (q : ℝ)) / Real.log N := by
      have h1 : (Real.log N) ^ 2 / (4 * c) ≤ η * M * K ^ 2 / (4 * N ^ 2 * (q : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hq_le_c
          (mul_nonneg (pow_nonneg hN_pos.le 2) (sq_nonneg (Real.log N)))
        rw [mul_assoc c, div_mul_cancel₀ _
          (mul_pos (pow_pos hN_pos 2) (sq_pos_of_pos hlogN_pos)).ne'] at hmul
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hc_pos)
          (mul_pos (mul_pos (by norm_num) (pow_pos hN_pos 2)) hq_pos)]
        nlinarith
      calc 8 * Real.log N ≤ (Real.log N) / (4 * c) := by
            simpa [div_eq_mul_inv, mul_comm] using
              mul_le_mul_of_nonneg_right (by norm_num [c] : (8 : ℝ) ≤ 1 / (4 * c)) hlogN_pos.le
        _ = ((Real.log N) ^ 2 / (4 * c)) / Real.log N := by field_simp [hlogN_pos.ne']
        _ ≤ (η * M * K ^ 2 / (4 * N ^ 2 * (q : ℝ))) / Real.log N :=
            div_le_div_of_nonneg_right h1 hlogN_pos.le
    calc (prodCos (exactDivSub A q) k h) ^ (1 / L)
        ≤ (Real.exp (-(η * M * K ^ 2 / (4 * N ^ 2 * (q : ℝ))))) ^ (1 / L) :=
          Real.rpow_le_rpow (prodCos_nonneg _ _ _) hC_q_le (by positivity)
      _ = Real.exp (-(η * M * K ^ 2 / (4 * N ^ 2 * (q : ℝ)) / (2 * Real.log N))) := by
          rw [← Real.exp_mul]; congr 1; dsimp [L]; ring
      _ ≤ Real.exp (-4 * Real.log N) := Real.exp_le_exp.mpr (by
          have hdiv2 : η * M * K ^ 2 / (4 * N ^ 2 * (q : ℝ)) / (2 * Real.log N) =
              (η * M * K ^ 2 / (4 * N ^ 2 * (q : ℝ)) / Real.log N) / 2 := by ring
          linarith)
      _ = N ^ (-4 : ℝ) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm (-4 : ℝ)]
  calc prodCos A k h = ((prodCos A k h) ^ L) ^ (1 / L) := by
        rw [← Real.rpow_mul (prodCos_nonneg _ _ _), mul_one_div_cancel hL_pos.ne', Real.rpow_one]
    _ ≤ (∏ q ∈ primePowersIn A \ D, prodCos (exactDivSub A q) k h) ^ (1 / L) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (prodCos_nonneg _ _ _) _) hpow_L (by positivity)
    _ = ∏ q ∈ primePowersIn A \ D, (prodCos (exactDivSub A q) k h) ^ (1 / L) :=
        finset_prod_rpow (primePowersIn A \ D) _ (1 / L) fun _ _ ↦ prodCos_nonneg _ _ _
    _ ≤ ∏ _q ∈ primePowersIn A \ D, N ^ (-4 : ℝ) :=
        prod_le_prod_real (primePowersIn A \ D) _ _
          (fun _ _ ↦ Real.rpow_nonneg (prodCos_nonneg _ _ _) _) hq_exp
    _ = N ^ (-4 * ((primePowersIn A \ D).card : ℝ)) := by
        rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]

private lemma minorArcsTwo_card_SD_le {N M K : ℝ} {k Q : ℕ} {A D : Finset ℕ} {SD : Finset ℤ}
    (hMN : M ≤ N) (hM_ge_2 : 2 ≤ M) (hk_lo : 1 ≤ k) (hK_pos : 0 < K) (hKM : K ≤ M / 2)
    (hQ_pos : 0 < Q) (hQ_eq : Q = (primePowersIn A).lcm id)
    (hA_pos : ∀ n ∈ A, 0 < n) (hAMN : ∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
    (hD_sub : D ⊆ primePowersIn A)
    (hSD_witness : ∀ h ∈ SD, 0 < h ∧ h ∈ openSymmPunctured Q ∧ h ∉ majorArc Q k K 0 ∧
      ∃ x : ℤ, (k : ℝ) * (h : ℝ) - K / 2 ≤ (x : ℝ) ∧ (x : ℝ) ≤ (k : ℝ) * (h : ℝ) + K / 2 ∧
        ∀ q ∈ D, (q : ℤ) ∣ x) :
    (SD.card : ℝ) ≤ (k : ℝ) * N ^ (((primePowersIn A \ D).card : ℝ) + 1) := by
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk_lo
  set LD : ℕ := D.lcm id
  have hLD_pos : 0 < LD := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun q hq ↦
    (pos_of_mem_primePowersIn (hD_sub hq)).ne')
  set MultD := (Finset.Icc 1 (k * Q)).filter (fun x : ℕ ↦ LD ∣ x)
  have hMultD_card : (MultD.card : ℝ) ≤ (k : ℝ) * (Q : ℝ) / (LD : ℝ) := by
    have hsub : MultD ⊆ (Finset.Icc 1 (k * Q / LD)).image (fun m : ℕ ↦ m * LD) := by
      intro x hx; rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx with ⟨⟨hx1, hxkQ⟩, m, rfl⟩
      refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, mul_comm m LD⟩
      · by_contra hm0
        have hmz : m = 0 := by omega
        subst hmz; simp at hx1
      · rw [Nat.le_div_iff_mul_le hLD_pos]; linarith
    have hcard : MultD.card ≤ k * Q / LD :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    exact (Nat.cast_le (α := ℝ)).mpr hcard |>.trans (Nat.cast_div_le.trans_eq (by push_cast; rfl))
  have hSD_cover : SD ⊆ MultD.biUnion (fun x : ℕ ↦
      Finset.Icc ⌈((x : ℝ) - K / 2) / (k : ℝ)⌉ ⌊((x : ℝ) + K / 2) / (k : ℝ)⌋) := by
    intro h hh; rcases hSD_witness h hh with ⟨hh_hpos, hh_J, hh_notM0, x, hx1, hx2, hx_dvd⟩
    have hkh_gt : K / 2 < (k : ℝ) * (h : ℝ) := by
      simp only [majorArc, Finset.mem_filter, hh_J, true_and, Int.cast_zero, zero_mul,
        zero_div, sub_zero, not_le] at hh_notM0
      rw [abs_of_pos (by exact_mod_cast hh_hpos)] at hh_notM0
      have hmul := mul_lt_mul_of_pos_left hh_notM0 hk_pos
      have hkeq : (k : ℝ) * (K / (2 * (k : ℝ))) = K / 2 := by field_simp [hk_pos.ne']
      linarith
    have hx_pos : 0 < x := by exact_mod_cast (by linarith : (0 : ℝ) < (x : ℝ))
    have hx_le_kQ : x ≤ ((k * Q : ℕ) : ℤ) := by
      have hh_hlt := ((mem_openSymmPunctured_iff hQ_pos h).mp hh_J).2.2
      have hkhQ := mul_lt_mul_of_pos_left hh_hlt hk_pos
      have hK_le : K / 2 ≤ (k : ℝ) * ((Q : ℝ) / 2) := by
        nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk_lo, show (0 : ℝ) ≤ Q by positivity]
      exact_mod_cast (by push_cast; linarith : (x : ℝ) ≤ ((k * Q : ℕ) : ℝ))
    have hLD_dvd : LD ∣ x.toNat := Finset.lcm_dvd fun q hq ↦ by
      have hqd := Int.natCast_dvd.mp (hx_dvd q hq)
      have hnat : x.natAbs = x.toNat := by omega
      change q ∣ x.toNat; rwa [← hnat]
    have hx_cast : (x.toNat : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx_pos.le
    rw [Finset.mem_biUnion]
    refine ⟨x.toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hLD_dvd⟩,
      Finset.mem_Icc.mpr ⟨by rw [Int.ceil_le, div_le_iff₀ hk_pos]; linarith,
        by rw [Int.le_floor, le_div_iff₀ hk_pos]; linarith⟩⟩
  have hIcc_le_M : ∀ x : ℕ, ((Finset.Icc ⌈((x : ℝ) - K / 2) / (k : ℝ)⌉
        ⌊((x : ℝ) + K / 2) / (k : ℝ)⌋).card : ℝ) ≤ M := fun x ↦ by
    rw [Int.card_Icc]
    have hR : ((⌊((x : ℝ) + K / 2) / (k : ℝ)⌋ + 1 -
        ⌈((x : ℝ) - K / 2) / (k : ℝ)⌉ : ℤ) : ℝ) ≤ M := by
      have hfl := Int.floor_le (((x : ℝ) + K / 2) / (k : ℝ))
      have hce := Int.le_ceil (((x : ℝ) - K / 2) / (k : ℝ))
      have hdiv_le : K / (k : ℝ) ≤ K := div_le_self hK_pos.le (by exact_mod_cast hk_lo)
      have hdiff_eq : ((x : ℝ) + K / 2) / (k : ℝ) - ((x : ℝ) - K / 2) / (k : ℝ) = K / (k : ℝ) := by
        ring
      push_cast; linarith
    by_cases hneg : ⌊((x : ℝ) + K / 2) / (k : ℝ)⌋ + 1 - ⌈((x : ℝ) - K / 2) / (k : ℝ)⌉ ≤ 0
    · rw [Int.toNat_of_nonpos hneg]; exact_mod_cast hM_pos.le
    · push Not at hneg
      rwa [show ((_ : ℤ).toNat : ℝ) = ((_ : ℤ) : ℝ) from
        by exact_mod_cast Int.toNat_of_nonneg hneg.le]
  have hSD_le_mul : (SD.card : ℝ) ≤ (MultD.card : ℝ) * M := by
    have h2 : (SD.card : ℝ) ≤ ∑ x ∈ MultD, ((Finset.Icc ⌈((x : ℝ) - K / 2) / (k : ℝ)⌉
        ⌊((x : ℝ) + K / 2) / (k : ℝ)⌋).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hSD_cover).trans Finset.card_biUnion_le
    exact h2.trans ((Finset.sum_le_sum fun x _ ↦ hIcc_le_M x).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hQ_div_LD : (Q : ℝ) / (LD : ℝ) ≤ ∏ q ∈ primePowersIn A \ D, (q : ℝ) := by
    have hQ_dvd_prod : Q ∣ LD * ∏ q ∈ primePowersIn A \ D, q := by
      rw [hQ_eq]; refine Finset.lcm_dvd fun q hq ↦ ?_
      by_cases hqD : q ∈ D
      · exact dvd_mul_of_dvd_left (Finset.dvd_lcm (f := id) hqD) _
      · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (Finset.mem_sdiff.mpr ⟨hq, hqD⟩)) _
    have hprod_pos : 0 < ∏ q ∈ primePowersIn A \ D, q :=
      Finset.prod_pos fun q hq ↦ pos_of_mem_primePowersIn (Finset.mem_sdiff.mp hq).1
    have hQ_le_R : (Q : ℝ) ≤ (LD : ℝ) * ∏ q ∈ primePowersIn A \ D, (q : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr
        (Nat.le_of_dvd (mul_pos hLD_pos hprod_pos) hQ_dvd_prod)
    exact (div_le_iff₀' (by exact_mod_cast hLD_pos)).mpr hQ_le_R
  have hprod_le_N : (∏ q ∈ primePowersIn A \ D, (q : ℝ)) ≤
      N ^ ((primePowersIn A \ D).card : ℝ) := by
    have hq_le_N : ∀ q ∈ primePowersIn A \ D, (q : ℝ) ≤ N := fun q hq ↦ by
      obtain ⟨n, hn⟩ := nonempty_exactDivSub_of_mem_primePowersIn (Finset.mem_sdiff.mp hq).1
      rcases mem_exactDivSub.mp hn with ⟨hnA, hdvd, _⟩
      exact ((Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd (hA_pos n hnA) hdvd)).trans (hAMN n hnA).2
    exact (prod_le_prod_real (primePowersIn A \ D) _ _ (fun q _ ↦ Nat.cast_nonneg q)
      hq_le_N).trans_eq (by rw [Finset.prod_const, ← Real.rpow_natCast])
  calc (SD.card : ℝ) ≤ (MultD.card : ℝ) * M := hSD_le_mul
    _ ≤ ((k : ℝ) * (Q : ℝ) / (LD : ℝ)) * M := mul_le_mul_of_nonneg_right hMultD_card hM_pos.le
    _ = (k : ℝ) * M * ((Q : ℝ) / (LD : ℝ)) := by ring
    _ ≤ (k : ℝ) * N * N ^ ((primePowersIn A \ D).card : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMN hk_pos.le) (hQ_div_LD.trans hprod_le_N)
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    _ = (k : ℝ) * N ^ (((primePowersIn A \ D).card : ℝ) + 1) := by
        rw [mul_assoc, mul_comm N, Real.rpow_add hN_pos, Real.rpow_one]

private lemma minorArcsTwo_sum_le {N M K η : ℝ} {k Q : ℕ} {A : Finset ℕ} {m₂ : Finset ℤ}
    (hMN : M ≤ N) (hM_ge_2 : 2 ≤ M) (hk_lo : 1 ≤ k) (hk_hi : (k : ℝ) ≤ (1 / (10 : ℝ) ^ 24) * M)
    (hK_pos : 0 < K) (hKM : K ≤ M / 2) (hlogN_pos : 0 < Real.log N)
    (hQ_pos : 0 < Q) (hQ_ge_M : M ≤ (Q : ℝ)) (hQ_eq : Q = (primePowersIn A).lcm id)
    (hA_pos : ∀ n ∈ A, 0 < n) (hAMN : ∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ N)
    (hq_hi : ∀ q ∈ primePowersIn A, (q : ℝ) ≤
      (1 / (10 : ℝ) ^ 24) * min (M / (k : ℝ)) (η * M * K ^ 2 / (N ^ 2 * (Real.log N) ^ 2)))
    (hm₂_sub : ∀ h ∈ m₂, 0 < h ∧ h ∈ openSymmPunctured Q ∧ h ∉ majorArcs Q k K)
    (hm₂_branch : ∀ h ∈ m₂, ∃ x : ℤ,
      (k : ℝ) * (h : ℝ) - K / 2 ≤ (x : ℝ) ∧ (x : ℝ) ≤ (k : ℝ) * (h : ℝ) + K / 2 ∧
        ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
          ((@Finset.filter ℕ (fun n : ℕ ↦ ∀ y : ℤ,
            (k : ℝ) * (h : ℝ) - K / 2 ≤ (y : ℝ) → (y : ℝ) ≤ (k : ℝ) * (h : ℝ) + K / 2 →
              ¬ (n : ℤ) ∣ y) (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
            η * M / (q : ℝ)) (Classical.decPred _) (primePowersIn A), (q : ℤ) ∣ x) :
    (∑ h ∈ m₂, prodCos A k h) ≤ 1 / 16 := by
  classical
  set c : ℝ := 1 / (10 : ℝ) ^ 24
  have hc_pos : 0 < c := by positivity
  have hM_ge_one : 1 ≤ M := by linarith
  have hN_pos : 0 < N := by linarith
  have hN_ge_one : 1 ≤ N := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk_lo
  let D_h : ℤ → Finset ℕ := fun h ↦ @Finset.filter ℕ (fun q : ℕ ↦
    ((@Finset.filter ℕ (fun n : ℕ ↦ ∀ y : ℤ,
      (k : ℝ) * (h : ℝ) - K / 2 ≤ (y : ℝ) → (y : ℝ) ≤ (k : ℝ) * (h : ℝ) + K / 2 →
        ¬ (n : ℤ) ∣ y) (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
      η * M / (q : ℝ)) (Classical.decPred _) (primePowersIn A)
  have hD_maps : ∀ h ∈ m₂, D_h h ∈ (primePowersIn A).powerset.erase (primePowersIn A) := by
    intro h hh; rw [Finset.mem_erase, Finset.mem_powerset]; refine ⟨?_, Finset.filter_subset _ _⟩
    intro hDeq; rcases hm₂_sub h hh with ⟨_, hh_J, hh_notMaj⟩
    rcases hm₂_branch h hh with ⟨x, hx1, hx2, hx_dvd⟩
    have hQ_dvd : (Q : ℤ) ∣ x := Int.natCast_dvd.mpr
      (hQ_eq ▸ Finset.lcm_dvd fun q hq ↦ Int.natCast_dvd.mp
        (hx_dvd q (by rw [← hDeq] at hq; exact hq)))
    rcases hQ_dvd with ⟨z, hz⟩
    have hbd : |(h : ℝ) - (z : ℝ) * (Q : ℝ) / (k : ℝ)| ≤ K / (2 * (k : ℝ)) := by
      have hx_bd : |(x : ℝ) - (k : ℝ) * (h : ℝ)| ≤ K / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have heq : (h : ℝ) - (z : ℝ) * (Q : ℝ) / (k : ℝ) =
          -((x : ℝ) - (k : ℝ) * (h : ℝ)) / (k : ℝ) := by
        have hzR : (x : ℝ) = (Q : ℝ) * (z : ℝ) := by exact_mod_cast hz
        rw [hzR]; field_simp [hk_pos.ne']; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hk_pos]
      exact (div_le_div_of_nonneg_right hx_bd hk_pos.le).trans_eq (by ring)
    have hz_range := mem_majorArc_abs_le hQ_pos hk_lo (by linarith) hh_J hbd
    exact hh_notMaj (Finset.mem_biUnion.mpr
      ⟨z, Finset.mem_Icc.mpr hz_range, Finset.mem_filter.mpr ⟨hh_J, hbd⟩⟩)
  rw [← Finset.sum_fiberwise_of_maps_to hD_maps (fun h ↦ prodCos A k h)]
  have hD_term : ∀ D ∈ (primePowersIn A).powerset.erase (primePowersIn A),
      (∑ h ∈ m₂ with D_h h = D, prodCos A k h) ≤
        (k : ℝ) * N ^ (1 - 3 * ((primePowersIn A \ D).card : ℝ)) := fun D hD ↦ by
    have hD_sub : D ⊆ primePowersIn A := Finset.mem_powerset.mp (Finset.mem_erase.mp hD).2
    have hC_ub : ∀ h ∈ m₂.filter (fun h ↦ D_h h = D),
        prodCos A k h ≤ N ^ (-4 * ((primePowersIn A \ D).card : ℝ)) := fun h hh ↦ by
      have hDh_eq : D_h h = D := (Finset.mem_filter.mp hh).2
      refine minorArcsTwo_prodCos_le hN_ge_one hlogN_pos hM_ge_one hK_pos hKM hA_pos hAMN hq_hi
        hD_sub fun q hq ↦ ?_
      have hq_mem : q ∈ primePowersIn A := (Finset.mem_sdiff.mp hq).1
      have hq_notDh : q ∉ D_h h := hDh_eq ▸ (Finset.mem_sdiff.mp hq).2
      simpa only [D_h, Finset.mem_filter, hq_mem, true_and, not_lt] using hq_notDh
    have hcard_SD : ((m₂.filter (fun h ↦ D_h h = D)).card : ℝ) ≤
        (k : ℝ) * N ^ (((primePowersIn A \ D).card : ℝ) + 1) := by
      refine minorArcsTwo_card_SD_le hMN hM_ge_2 hk_lo hK_pos hKM hQ_pos hQ_eq hA_pos hAMN
        hD_sub fun h hh ↦ ?_
      rcases Finset.mem_filter.mp hh with ⟨hh_m2, hh_Dh⟩
      rcases hm₂_sub h hh_m2 with ⟨hh_hpos, hh_J, hh_notMaj⟩
      have hh_notM0 : h ∉ majorArc Q k K 0 := fun hM0 ↦ hh_notMaj
        (Finset.mem_biUnion.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hM0⟩)
      rcases hm₂_branch h hh_m2 with ⟨x, hx1, hx2, hx_dvd⟩
      exact ⟨hh_hpos, hh_J, hh_notM0, x, hx1, hx2,
        fun q hq ↦ hx_dvd q (by change q ∈ D_h h; rw [hh_Dh]; exact hq)⟩
    have hsum_SD : (∑ h ∈ m₂ with D_h h = D, prodCos A k h) ≤
        (m₂.filter (fun h ↦ D_h h = D)).card * N ^ (-4 * ((primePowersIn A \ D).card : ℝ)) :=
      (Finset.sum_le_sum hC_ub).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    calc (∑ h ∈ m₂ with D_h h = D, prodCos A k h)
        ≤ (k : ℝ) * N ^ (((primePowersIn A \ D).card : ℝ) + 1) *
            N ^ (-4 * ((primePowersIn A \ D).card : ℝ)) :=
          hsum_SD.trans (mul_le_mul_of_nonneg_right hcard_SD (Real.rpow_nonneg hN_pos.le _))
      _ = (k : ℝ) * N ^ (1 - 3 * ((primePowersIn A \ D).card : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
  have hD_sum : (∑ D ∈ (primePowersIn A).powerset.erase (primePowersIn A),
        (k : ℝ) * N ^ (1 - 3 * ((primePowersIn A \ D).card : ℝ))) ≤
      (k : ℝ) * (1 / N) * ∑ T ∈ (primePowersIn A).powerset, (1 / N) ^ T.card := by
    have hle_exp : ∀ D ∈ (primePowersIn A).powerset.erase (primePowersIn A),
        (k : ℝ) * N ^ (1 - 3 * ((primePowersIn A \ D).card : ℝ)) ≤
          (k : ℝ) * (1 / N) * (1 / N) ^ (primePowersIn A \ D).card := fun D hD ↦ by
      rcases Finset.mem_erase.mp hD with ⟨hDne, hDpow⟩
      have hDsub := Finset.mem_powerset.mp hDpow
      have hsdiff_ne : (primePowersIn A \ D).Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset]
          at hempty; exact hDne (Finset.Subset.antisymm hDsub hempty)
      have hd_ge : (1 : ℝ) ≤ ((primePowersIn A \ D).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hsdiff_ne
      have hrpow := Real.rpow_le_rpow_of_exponent_le hN_ge_one (by linarith :
        1 - 3 * ((primePowersIn A \ D).card : ℝ) ≤ -1 - ((primePowersIn A \ D).card : ℝ))
      have hrpow_eq : N ^ (-1 - ((primePowersIn A \ D).card : ℝ)) =
          (1 / N) * (1 / N) ^ (primePowersIn A \ D).card := by
        rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_neg hN_pos.le,
          Real.rpow_one, Real.rpow_neg hN_pos.le, Real.rpow_natCast, one_div, inv_pow]
      linarith [mul_le_mul_of_nonneg_left (hrpow.trans_eq hrpow_eq) hk_pos.le]
    have hinj : ∀ D₁ ∈ (primePowersIn A).powerset.erase (primePowersIn A),
        ∀ D₂ ∈ (primePowersIn A).powerset.erase (primePowersIn A),
        primePowersIn A \ D₁ = primePowersIn A \ D₂ → D₁ = D₂ := fun D₁ h₁ D₂ h₂ heq ↦ by
      have hs₁ := Finset.mem_powerset.mp (Finset.mem_erase.mp h₁).2
      have hs₂ := Finset.mem_powerset.mp (Finset.mem_erase.mp h₂).2
      simpa only [Finset.sdiff_sdiff_eq_self hs₁, Finset.sdiff_sdiff_eq_self hs₂] using
        congrArg (fun T ↦ primePowersIn A \ T) heq
    have hsub_img : ((primePowersIn A).powerset.erase (primePowersIn A)).image
        (fun D ↦ primePowersIn A \ D) ⊆ (primePowersIn A).powerset := fun T hT ↦ by
      rcases Finset.mem_image.mp hT with ⟨D, _, rfl⟩
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    calc (∑ D ∈ (primePowersIn A).powerset.erase (primePowersIn A),
            (k : ℝ) * N ^ (1 - 3 * ((primePowersIn A \ D).card : ℝ)))
        ≤ ∑ D ∈ (primePowersIn A).powerset.erase (primePowersIn A),
            (k : ℝ) * (1 / N) * (1 / N) ^ (primePowersIn A \ D).card := Finset.sum_le_sum hle_exp
      _ = ∑ T ∈ ((primePowersIn A).powerset.erase (primePowersIn A)).image
            (fun D ↦ primePowersIn A \ D), (k : ℝ) * (1 / N) * (1 / N) ^ T.card :=
          (Finset.sum_image (f := fun T : Finset ℕ ↦ (k : ℝ) * (1 / N) * (1 / N) ^ T.card)
            hinj).symm
      _ ≤ ∑ T ∈ (primePowersIn A).powerset, (k : ℝ) * (1 / N) * (1 / N) ^ T.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity
      _ = (k : ℝ) * (1 / N) * ∑ T ∈ (primePowersIn A).powerset, (1 / N) ^ T.card := by
          rw [Finset.mul_sum]
  have hQA_card_le : ((primePowersIn A).card : ℝ) ≤ N := by
    have hsub : primePowersIn A ⊆ Finset.Icc 1 ⌊N⌋₊ := fun q hq ↦ by
      obtain ⟨n, hn⟩ := nonempty_exactDivSub_of_mem_primePowersIn hq
      rcases mem_exactDivSub.mp hn with ⟨hnA, hdvd, _⟩
      exact Finset.mem_Icc.mpr ⟨pos_of_mem_primePowersIn hq,
        Nat.le_floor (((Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd (hA_pos n hnA) hdvd)).trans
          (hAMN n hnA).2)⟩
    have hcard : (primePowersIn A).card ≤ ⌊N⌋₊ := by
      have h1 := Finset.card_le_card hsub; simp only [Nat.card_Icc, add_tsub_cancel_right] at h1
      exact h1
    exact ((Nat.cast_le (α := ℝ)).mpr hcard).trans (Nat.floor_le hN_pos.le)
  have hpow_le_3 : (1 + 1 / N) ^ (primePowersIn A).card ≤ 3 := by
    have h1 : 1 + 1 / N ≤ Real.exp (1 / N) := by
      simpa [add_comm] using Real.add_one_le_exp (1 / N)
    have h2 := pow_le_pow_left₀ (by positivity) h1 (primePowersIn A).card
    have h3 : (Real.exp (1 / N)) ^ (primePowersIn A).card ≤ Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hQA_card_le (by positivity)).trans_eq
        (mul_one_div_cancel hN_pos.ne'))
    exact h2.trans (h3.trans (by linarith [Real.exp_one_lt_d9]))
  have hkN : (k : ℝ) ≤ c * N := hk_hi.trans (mul_le_mul_of_nonneg_left hMN hc_pos.le)
  calc (∑ D ∈ (primePowersIn A).powerset.erase (primePowersIn A),
          ∑ h ∈ m₂ with D_h h = D, prodCos A k h)
      ≤ ∑ D ∈ (primePowersIn A).powerset.erase (primePowersIn A),
          (k : ℝ) * N ^ (1 - 3 * ((primePowersIn A \ D).card : ℝ)) := Finset.sum_le_sum hD_term
    _ ≤ (k : ℝ) * (1 / N) * (1 + 1 / N) ^ (primePowersIn A).card :=
        hD_sum.trans_eq (by rw [prod_one_add_eq_sum_powerset])
    _ ≤ (k : ℝ) * (1 / N) * 3 := mul_le_mul_of_nonneg_left hpow_le_3 (by positivity)
    _ ≤ (c * N) * (1 / N) * 3 := by gcongr
    _ ≤ 1 / 16 := by field_simp [hN_pos.ne']; norm_num [c]

end MinorArcs

/-! ### Part 4: Main Proposition -/

/-- **Fourier analytic criterion for unit fractions**: there exist absolute constants $c, c_0 > 0$
such that for any $N \ge M \ge N^{3/4}$, $1 \le k \le cM$, $\eta \in (0, 1)$,
$N^{3/4} \le K \le M/2$, and $A \subseteq [M, N]$ satisfying $R(A) \in [2/k - 1/M, 2/k)$,
$k \mid \mathrm{lcm}(A)$, $q \le c \min(M/k, \eta M K^2 / (N^2 (\log N)^2))$ for all
$q \in \mathcal{Q}_A$, and the short-interval divisibility dichotomy on every interval of length
$K$, there exists $S \subseteq A$ with $R(S) = 1/k$, and in fact at least $2^{c_0 |A|}$ such
subsets. -/
theorem exists_card_subset_recSum_eq_one_div_of_fourier :
    ∃ c c₀ : ℝ, 0 < c ∧ 0 < c₀ ∧
      ∀ (N M K η : ℝ) (k : ℕ) (A : Finset ℕ),
        (N : ℝ) ^ ((3 : ℝ) / 4) ≤ M → M ≤ N → 1 ≤ k → (k : ℝ) ≤ c * M → 0 < η → η < 1 →
        N ^ ((3 : ℝ) / 4) ≤ K → K ≤ M / 2 → (∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ N) →
        (2 : ℝ) / (k : ℝ) - 1 / M ≤ (recSum A : ℝ) → (recSum A : ℝ) < (2 : ℝ) / (k : ℝ) →
        k ∣ A.lcm id → (∀ q ∈ primePowersIn A, (q : ℝ) ≤
          c * min (M / (k : ℝ)) (η * M * K ^ 2 / (N ^ 2 * (Real.log N) ^ 2))) →
        (∀ a : ℝ, (M / Real.log N ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
            ∀ x : ℤ, a ≤ (x : ℝ) → (x : ℝ) ≤ a + K → ¬ (n : ℤ) ∣ x)
              (Classical.decPred _) A).card : ℝ)) ∨
          (∃ x : ℤ, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ a + K ∧
            ∀ q ∈ @Finset.filter ℕ (fun q : ℕ ↦
              ((@Finset.filter ℕ (fun n : ℕ ↦
                ∀ y : ℤ, a ≤ (y : ℝ) → (y : ℝ) ≤ a + K → ¬ (n : ℤ) ∣ y)
                  (Classical.decPred _) (exactDivSub A q)).card : ℝ) <
                η * M / (q : ℝ)) (Classical.decPred _) (primePowersIn A),
              (q : ℤ) ∣ x)) →
        (∃ S ⊆ A, recSum S = 1 / (k : ℚ)) ∧
          (2 : ℝ) ^ (c₀ * (A.card : ℝ)) ≤
            ((A.powerset.filter (fun S ↦ recSum S = 1 / (k : ℚ))).card : ℝ) := by
  refine ⟨1 / (10 : ℝ) ^ 24, 1 / 2, by positivity, by positivity, ?_⟩
  intro N M K η k A hM_lo hMN hk_lo hk_hi hη_lo hη_hi hK_lo hK_hi hA_mem
    hRA_lo hRA_hi hk_lcm hq_hi hI
  set c : ℝ := 1 / (10 : ℝ) ^ 24
  have hc_pos : 0 < c := by positivity
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk_lo
  have hM_big : (10 : ℝ) ^ 24 ≤ M := by
    have : (1 : ℝ) ≤ c * M := (by exact_mod_cast hk_lo : (1 : ℝ) ≤ k).trans hk_hi
    dsimp [c] at this; linarith
  have hN_big : (10 : ℝ) ^ 24 ≤ N := hM_big.trans hMN
  have hM_pos : 0 < M := by linarith
  have hM_ge_one : 1 ≤ M := by linarith
  have hM_ge_2 : 2 ≤ M := by linarith
  have hN_pos : 0 < N := by linarith
  have hkM : (k : ℝ) ≤ M := hk_hi.trans (by norm_num [c]; linarith)
  have hlogN_ge : 4 ≤ Real.log N := (Real.le_log_iff_exp_le hN_pos).mpr ((by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    linarith [pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide : 4 ≠ 0),
      show (3 : ℝ) ^ 4 < (10 : ℝ) ^ 24 by norm_num] : Real.exp 4 < (10 : ℝ) ^ 24).le.trans hN_big)
  have hlogN_pos : 0 < Real.log N := by linarith
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hK_lo
  have hA_pos : ∀ n ∈ A, 0 < n := fun n hn ↦
    by exact_mod_cast (by linarith [(hA_mem n hn).1] : (0 : ℝ) < (n : ℝ))
  have hcard_ge : M / (k : ℝ) ≤ (A.card : ℝ) := by
    have hRA_ub : (recSum A : ℝ) ≤ (A.card : ℝ) / M := by
      rw [cast_recSum]
      exact (Finset.sum_le_sum fun n hn ↦ one_div_le_one_div_of_le hM_pos (hA_mem n hn).1).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div])
    have hmul := mul_le_mul_of_nonneg_left (hRA_lo.trans hRA_ub) hM_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hM_pos.ne', mul_div_cancel₀ _ hM_pos.ne'] at hmul
    have hMk : 1 ≤ M / (k : ℝ) := (one_le_div hk_pos).mpr hkM
    linarith [show M * (2 / (k : ℝ)) = 2 * (M / (k : ℝ)) by ring]
  have hcard_big : (10 : ℝ) ^ 24 ≤ (A.card : ℝ) :=
    ((le_div_iff₀ hk_pos).mpr (by dsimp [c] at hk_hi; linarith)).trans hcard_ge
  set Q : ℕ := A.lcm id
  have hQ_eq : Q = (primePowersIn A).lcm id := lcm_eq_lcm_primePowersIn hA_pos
  have hA_dvd : ∀ n ∈ A, n ∣ Q ∧ 0 < n := fun n hn ↦ ⟨Finset.dvd_lcm hn, hA_pos n hn⟩
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < A.card))
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun n hn ↦ (hA_pos n hn).ne')
  have hQ_ge_M : M ≤ (Q : ℝ) := by
    obtain ⟨n₀, hn₀⟩ := hA_ne
    exact (hA_mem n₀ hn₀).1.trans (by exact_mod_cast Nat.le_of_dvd hQ_pos (hA_dvd n₀ hn₀).1)
  have hQ2 : 2 ≤ Q := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Q : ℝ))
  set X : ℝ := c * min (M / (k : ℝ)) (η * M * K ^ 2 / (N ^ 2 * (Real.log N) ^ 2))
  have hQ_exp : (Q : ℝ) ≤ Real.exp (6 * X) := hQ_eq ▸ lcm_primePowersIn_le_exp (by positivity) hq_hi
  have hQ_pow : (Q : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 : ℝ) * (A.card : ℝ)) := by
    have hX_le : X ≤ c * (A.card : ℝ) := (mul_le_mul_of_nonneg_left (min_le_left _ _)
      hc_pos.le).trans (mul_le_mul_of_nonneg_left hcard_ge hc_pos.le)
    have h6c : 6 * c ≤ (1 / 4 : ℝ) * Real.log 2 := by
      have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      norm_num [c]; linarith
    exact hQ_exp.trans ((Real.exp_le_exp.mpr ((by linarith : 6 * X ≤ 6 * c * (A.card : ℝ)).trans
      (mul_le_mul_of_nonneg_right h6c (Nat.cast_nonneg _)))).trans_eq
      (by rw [Real.rpow_def_of_pos two_pos]; congr 1; ring))
  have hfourier := fourier_sol_count_lower_bound hQ2 hk_lo hkM hk_lcm hK_pos hK_hi
    (fun n hn ↦ (hA_mem n hn).1) hA_dvd hRA_lo hRA_hi
  set mPos := (minorArcs Q k K).filter (0 < ·)
  let pred1 : ℤ → Prop := fun h ↦ M / Real.log N ≤ ((@Finset.filter ℕ (fun n : ℕ ↦
    ∀ x : ℤ, (k : ℝ) * (h : ℝ) - K / 2 ≤ (x : ℝ) → (x : ℝ) ≤ (k : ℝ) * (h : ℝ) + K / 2 →
      ¬ (n : ℤ) ∣ x) (Classical.decPred _) A).card : ℝ)
  set m₁ := @Finset.filter ℤ pred1 (Classical.decPred _) mPos
  set m₂ := mPos \ m₁
  have hm1_bound : (∑ h ∈ m₁, prodCos A k h) ≤ 1 / 16 := minorArcsOne_sum_le hN_big hM_lo hM_ge_one
    hK_lo hK_hi hη_hi.le hQ_pos hA_mem (fun h hh ↦ Finset.filter_subset _ _ (Finset.sdiff_subset
      (Finset.filter_subset _ _ (Finset.filter_subset _ _ hh))))
    (fun h hh ↦ (Finset.mem_filter.mp hh).2) hQ_exp
  have hm2_bound : (∑ h ∈ m₂, prodCos A k h) ≤ 1 / 16 :=
    minorArcsTwo_sum_le hMN hM_ge_2 hk_lo hk_hi hK_pos hK_hi hlogN_pos hQ_pos hQ_ge_M
      hQ_eq hA_pos hA_mem hq_hi
      (fun h hh ↦ by
        have hp := Finset.sdiff_subset hh; have hm := Finset.filter_subset _ _ hp
        exact ⟨(Finset.mem_filter.mp hp).2, Finset.sdiff_subset hm, (Finset.mem_sdiff.mp hm).2⟩)
      (fun h hh ↦ by
        have hh_not1 : ¬ pred1 h := fun hp ↦
          (Finset.mem_sdiff.mp hh).2 (Finset.mem_filter.mpr ⟨Finset.sdiff_subset hh, hp⟩)
        have ha := hI ((k : ℝ) * (h : ℝ) - K / 2)
        rw [show (k : ℝ) * (h : ℝ) - K / 2 + K = (k : ℝ) * (h : ℝ) + K / 2 by ring] at ha
        exact ha.resolve_left hh_not1)
  have hm_bound : 2 * ∑ h ∈ mPos, prodCos A k h ≤ 1 / 4 := by
    rw [← Finset.union_sdiff_of_subset (Finset.filter_subset _ _ : m₁ ⊆ mPos),
      Finset.sum_union disjoint_sdiff_self_right]; linarith
  have hm_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ A.card ≤ (Q : ℝ) *
      ((A.powerset.filter (fun S ↦ recSum S = 1 / (k : ℚ))).card + 1 : ℕ) :=
    (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ A.card by positivity,
        show 1 / 2 ≤ 1 - 2 * ∑ h ∈ mPos, prodCos A k h by linarith] :
      (1 / 2 : ℝ) * (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ A.card * (1 - 2 * ∑ h ∈ mPos, prodCos A k h)).trans
      hfourier
  have hF_ge : (2 : ℝ) ^ ((3 / 4 : ℝ) * (A.card : ℝ) - 1) ≤
      ((A.powerset.filter (fun S ↦ recSum S = 1 / (k : ℚ))).card + 1 : ℕ) := by
    have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ A.card =
        (2 : ℝ) ^ ((1 / 4 : ℝ) * (A.card : ℝ)) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (A.card : ℝ) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add two_pos,
        show (1 / 4 : ℝ) * (A.card : ℝ) + ((3 / 4 : ℝ) * (A.card : ℝ) - 1) = (A.card : ℝ) + (-1) by
          ring, Real.rpow_add two_pos, Real.rpow_neg two_pos.le, Real.rpow_one, one_div]; ring
    have hmul := mul_le_mul_of_nonneg_right hQ_pow
      (Real.rpow_nonneg two_pos.le ((3 / 4 : ℝ) * (A.card : ℝ) - 1))
    have h3 : (Q : ℝ) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (A.card : ℝ) - 1) ≤
        (Q : ℝ) * ((A.powerset.filter (fun S ↦ recSum S = 1 / (k : ℚ))).card + 1 : ℕ) := by
      linarith
    exact le_of_mul_le_mul_left h3 (by exact_mod_cast hQ_pos)
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (A.card : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hcount_ge : (2 : ℝ) ^ ((1 / 2 : ℝ) * (A.card : ℝ)) ≤
      ((A.powerset.filter (fun S ↦ recSum S = 1 / (k : ℚ))).card : ℝ) := by
    have h2pow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (1 / 2 : ℝ) * (A.card : ℝ) + 1 ≤ (3 / 4 : ℝ) * (A.card : ℝ) - 1)
    have hmul2 : (2 : ℝ) ^ ((1 / 2 : ℝ) * (A.card : ℝ) + 1) =
        2 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (A.card : ℝ)) := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    push_cast at hF_ge; linarith
  obtain ⟨S, hS⟩ := Finset.card_pos.mp (by exact_mod_cast (by
    linarith : (0 : ℝ) < ((A.powerset.filter (fun S ↦ recSum S = 1 / (k : ℚ))).card : ℝ)))
  rw [Finset.mem_filter, Finset.mem_powerset] at hS; exact ⟨⟨S, hS.1, hS.2⟩, hcount_ge⟩

end Papers.arxiv_2112_03726
