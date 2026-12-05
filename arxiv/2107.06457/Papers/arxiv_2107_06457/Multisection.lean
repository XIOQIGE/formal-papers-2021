module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Chavan, Sarth Chavan, Christophe
   Vignat, Tanay Wakhare, "Dirichlet Series Under Standard Convolutions: Variations on
   Ramanujan's Identity for Odd Zeta Values", arXiv:2107.06457,
   https://arxiv.org/abs/2107.06457, DOI: https://doi.org/10.1007/s11139-022-00624-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2107_06457.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2107_06457.InfiniteConv

/-!
# Multisection Identities and Odd-Order Zeta Convolutions

Formalizes the odd-order cotangent multisection identity (`eq:multisection`,
`eq:multisection2`), its hyperbolic cotangent specialization, the Dixit-type convolution
theorem (`Dixit_thm`, `eq:multisection identity`, repaired with the odd sign
`(-1)^((m+1)/2)` and `m ≥ 3`), and the Dixit–Maji remark (`rem3.13`, `eq:Atul`, repaired with
`α * β^m = π^(m+1)` and `-(-1)^(N+(m+1)/2)`). All results hold under standard Lean axioms.
-/

open Complex Filter
open scoped BigOperators Real

public section

namespace Papers.arxiv_2107_06457

/-! ### Elementary roots-of-unity, hyperbolic, and Dirichlet helpers -/

private lemma pnat_zeta_eq {p : ℕ} (hp : 1 < p) :
    ∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ p = riemannZeta p := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ p),
    zeta_eq_tsum_one_div_nat_add_one_cpow (by exact_mod_cast hp : 1 < (p : ℂ).re)]
  exact tsum_congr fun n ↦ by simp [cpow_natCast, Nat.cast_add_one]

private lemma summable_pnat_inv_pow_real {p : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ p) :=
  ((Real.summable_nat_pow_inv.mpr hp).subtype (fun n : ℕ ↦ 0 < n)).congr fun _ ↦
    (one_div _).symm

private lemma sum_Icc_neg_to_range (k : ℕ) (f : ℤ → ℂ) :
    ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), f j =
      ∑ t ∈ Finset.range (2 * k + 1), f ((t : ℤ) - k) := by
  refine Finset.sum_bij (fun (j : ℤ) _ ↦ (j + k).toNat)
    (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
    (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun t ht ↦ ⟨(t : ℤ) - k, Finset.mem_Icc.mpr
      ⟨by rw [Finset.mem_range] at ht; omega, by rw [Finset.mem_range] at ht; omega⟩,
      by omega⟩)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 1; omega)

private lemma sum_Icc_neg_zpow_zero {r : ℂ} (k : ℕ) (hm : r ^ (2 * k + 1) = 1) (hr : r ≠ 1) :
    ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), r ^ j = 0 := by
  have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hm; exact zero_ne_one hm
  rw [sum_Icc_neg_to_range]
  have hterm : ∀ t : ℕ, r ^ ((t : ℤ) - k) = r ^ (-(k : ℤ)) * r ^ t := fun t ↦ by
    rw [sub_eq_add_neg, add_comm, zpow_add₀ hr0, zpow_natCast]
  simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq hr (2 * k + 1), hm, sub_self, zero_div, mul_zero]

private lemma sum_Icc_neg_one_zpow (k : ℕ) :
    ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (-1 : ℂ) ^ j = (-1 : ℂ) ^ k := by
  rw [sum_Icc_neg_to_range]
  have hterm : ∀ t : ℕ, (-1 : ℂ) ^ ((t : ℤ) - k) = (-1 : ℂ) ^ (-(k : ℤ)) * (-1 : ℂ) ^ t :=
    fun t ↦ by rw [sub_eq_add_neg, add_comm, zpow_add₀ (by norm_num), zpow_natCast]
  simp_rw [hterm, ← Finset.mul_sum, geom_sum_eq (by norm_num : (-1 : ℂ) ≠ 1) (2 * k + 1),
    Odd.neg_one_pow ⟨k, rfl⟩]
  rw [show ((-1 : ℂ) - 1) / (-1 - 1) = 1 by norm_num, mul_one, zpow_neg, zpow_natCast,
    ← inv_pow, inv_neg, inv_one]

private lemma cexp_pi_div_pow {m : ℕ} (hm : m ≠ 0) :
    (Complex.exp (Complex.I * (Real.pi : ℂ) / (m : ℂ))) ^ m = -1 := by
  rw [← Complex.exp_nat_mul,
    show (m : ℂ) * (Complex.I * (Real.pi : ℂ) / (m : ℂ)) = (Real.pi : ℂ) * Complex.I by
      field_simp [Nat.cast_ne_zero.mpr hm],
    Complex.exp_pi_mul_I]

private lemma cexp_pi_div_ne_neg_one {m : ℕ} (hm : 3 ≤ m) :
    Complex.exp (Complex.I * (Real.pi : ℂ) / (m : ℂ)) ≠ -1 := by
  intro h
  have him := congrArg Complex.im h
  rw [show Complex.I * (Real.pi : ℂ) / (m : ℂ) = ((Real.pi / m : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im, Complex.neg_im, Complex.one_im, neg_zero]
    at him
  have hlt : Real.pi / m < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  linarith [Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) hlt]

private lemma root_pow_ne_one {m r : ℕ} (hm : 3 ≤ m) (hr1 : 1 ≤ r) (hrm : r < m) :
    (-Complex.exp (Complex.I * (Real.pi : ℂ) / (m : ℂ))) ^ r ≠ 1 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hneg : -Complex.exp (Complex.I * (Real.pi : ℂ) / (m : ℂ)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I + Complex.I * (Real.pi : ℂ) / (m : ℂ)) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  rw [hneg, ← Complex.exp_nat_mul]
  intro h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hmul : (r : ℂ) * ((Real.pi : ℂ) * Complex.I + Complex.I * (Real.pi : ℂ) / (m : ℂ)) =
      (((r * m + r : ℕ) : ℂ) / (m : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hm0]
  rw [hmul, show (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      ((2 * n : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring] at hn
  have h3 := mul_right_cancel₀ hpiI hn
  have h4 : ((r * m + r : ℕ) : ℂ) = ((2 * n * m : ℤ) : ℂ) := by
    calc ((r * m + r : ℕ) : ℂ) = (((r * m + r : ℕ) : ℂ) / (m : ℂ)) * (m : ℂ) := by
          field_simp [hm0]
      _ = ((2 * n : ℤ) : ℂ) * (m : ℂ) := by rw [h3]
      _ = ((2 * n * m : ℤ) : ℂ) := by push_cast; ring
  have h5 : (r * m + r : ℤ) = 2 * n * m := by exact_mod_cast h4
  have hdiv : (r : ℤ) = (2 * n - r) * m := by linarith
  rcases le_or_gt (2 * n - r) 0 with hle | hgt <;> nlinarith

private lemma coth_eq_one_add_two_div {w : ℂ} (hw : 0 < w.re) :
    Complex.coth w = 1 + 2 / (Complex.exp (2 * w) - 1) := by
  have hexp_norm : 1 < ‖Complex.exp (2 * w)‖ := by
    rw [Complex.norm_exp, show (2 * w).re = 2 * w.re by simp, Real.one_lt_exp_iff]; linarith
  have hexp_ne : Complex.exp (2 * w) - 1 ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0, norm_one] at hexp_norm; exact lt_irrefl 1 hexp_norm
  have h2w : Complex.exp (2 * w) = Complex.exp w * Complex.exp w := by
    rw [← Complex.exp_add, two_mul]
  have hfac : 2 * Complex.exp w * Complex.sinh w = Complex.exp (2 * w) - 1 := by
    rw [Complex.sinh, Complex.exp_neg, h2w]; field_simp [Complex.exp_ne_zero w]
  have hfac_c : 2 * Complex.exp w * Complex.cosh w = Complex.exp (2 * w) + 1 := by
    rw [Complex.cosh, Complex.exp_neg, h2w]; field_simp [Complex.exp_ne_zero w]
  have hsh : Complex.sinh w ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hfac; exact hexp_ne hfac.symm
  rw [Complex.coth_def,
    show Complex.cosh w / Complex.sinh w =
      (2 * Complex.exp w * Complex.cosh w) / (2 * Complex.exp w * Complex.sinh w) by
      field_simp [hsh, Complex.exp_ne_zero _],
    hfac_c, hfac]
  field_simp [hexp_ne]; ring

private lemma real_coth_eq_one_add_two_div {t : ℝ} (ht : 0 < t) :
    Real.coth t = 1 + 2 / (Real.exp (2 * t) - 1) := by
  have hc := congrArg Complex.re (coth_eq_one_add_two_div (w := (t : ℂ)) (by simpa using ht))
  rw [Complex.coth_ofReal, Complex.ofReal_re,
    show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp] at hc
  exact_mod_cast hc

private lemma real_eq_of_pow_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ} (hk : k ≠ 0)
    (h : x ^ k = y ^ k) : x = y :=
  (pow_left_inj₀ hx hy hk).mp h

private lemma rpow_nat_div_add_one_pow {x : ℝ} (hx : 0 ≤ x) (m k : ℕ) :
    (x ^ ((k : ℝ) / ((m : ℝ) + 1))) ^ (m + 1) = x ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    show ((k : ℝ) / ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) = (k : ℝ) by
      push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity],
    Real.rpow_natCast]

/-! ### Cotangent multisection identity (`eq:multisection`, `eq:multisection2`) -/

private lemma multisection_single_lin_sum {m : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) (z p : ℂ)
    (hzp : z ^ m ≠ p ^ m) :
    ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
        1 / (z * (-Complex.exp (Complex.I * (Real.pi : ℂ) / (m : ℂ))) ^ j - p) =
      (m : ℂ) * p ^ (m - 1) / (z ^ m - p ^ m) := by
  let k : ℕ := (m - 1) / 2
  have hm_eq : m = 2 * k + 1 := by obtain ⟨s, hs⟩ := hm_odd; dsimp [k]; omega
  rw [show ((m : ℤ) - 1) / 2 = (k : ℤ) by dsimp [k]; omega]
  let ζ : ℂ := -Complex.exp (Complex.I * (Real.pi : ℂ) / (m : ℂ))
  have hζm : ζ ^ m = 1 := by
    dsimp [ζ]; rw [neg_pow, hm_odd.neg_one_pow, cexp_pi_div_pow (by omega), mul_neg_one, neg_neg]
  have hζjm : ∀ j : ℤ, (ζ ^ j) ^ m = 1 := fun j ↦ by
    rw [← zpow_natCast (ζ ^ j), ← zpow_mul, mul_comm j (m : ℤ), zpow_mul, zpow_natCast, hζm,
      one_zpow]
  have hsub : z ^ m - p ^ m ≠ 0 := sub_ne_zero.mpr hzp
  have hden : ∀ j : ℤ, z * ζ ^ j - p ≠ 0 := fun j h0 ↦
    hzp (by simpa [mul_pow, hζjm j] using congrArg (· ^ m) (sub_eq_zero.mp h0))
  have hterm : ∀ j : ℤ, 1 / (z * ζ ^ j - p) =
      (∑ r ∈ Finset.range m, z ^ r * p ^ (m - 1 - r) * (ζ ^ r) ^ j) / (z ^ m - p ^ m) :=
    fun j ↦ by
      have hg := geom_sum₂_mul (z * ζ ^ j) p m
      rw [mul_pow, hζjm j, mul_one] at hg
      have hsum_eq : ∑ r ∈ Finset.range m, (z * ζ ^ j) ^ r * p ^ (m - 1 - r) =
          ∑ r ∈ Finset.range m, z ^ r * p ^ (m - 1 - r) * (ζ ^ r) ^ j := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_pow, ← zpow_natCast (ζ ^ j), ← zpow_natCast ζ, ← zpow_mul, mul_comm j (r : ℤ),
          zpow_mul, zpow_natCast]; ring
      rw [hsum_eq] at hg
      exact (div_eq_div_iff (hden j) hsub).mpr (by linear_combination -hg)
  change ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), 1 / (z * ζ ^ j - p) = _
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hr_sum : ∑ r ∈ Finset.range m, ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
      z ^ r * p ^ (m - 1 - r) * (ζ ^ r) ^ j = (m : ℂ) * p ^ (m - 1) := by
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, one_mul, Nat.sub_zero, one_zpow, mul_one, Finset.sum_const,
        Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul]
      rw [show (k : ℤ) + 1 + (k : ℤ) = (m : ℤ) by omega]; simp
    · intro r hr hr0
      rw [Finset.mem_range] at hr
      rw [← Finset.mul_sum]
      have hzr : (ζ ^ r) ^ (2 * k + 1) = 1 := by
        rw [← hm_eq, ← pow_mul, mul_comm r m, pow_mul, hζm, one_pow]
      rw [sum_Icc_neg_zpow_zero k hzr (root_pow_ne_one hm (by omega) hr), mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  rw [hr_sum]

private lemma multisection_partial_frac_sum {m : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) {z p : ℂ}
    (hzp : z ^ (2 * m) ≠ p ^ (2 * m)) :
    2 * z * ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
        ((-1 : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) /
          (z ^ 2 * Complex.exp (2 * Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)) - p ^ 2) =
      2 * (m : ℂ) * z ^ m * p ^ (m - 1) / (z ^ (2 * m) - p ^ (2 * m)) := by
  have hzm_sub : z ^ m ≠ p ^ m := fun h ↦
    hzp (by rw [mul_comm 2 m, pow_mul, h, ← pow_mul, mul_comm m 2])
  have hzm_neg : z ^ m ≠ (-p) ^ m := fun h ↦ hzp (by
    rw [mul_comm 2 m, pow_mul, h, ← pow_mul, mul_comm m 2, neg_pow,
      (Even.neg_one_pow ⟨m, two_mul m⟩), one_mul])
  let ζ : ℂ := -Complex.exp (Complex.I * (Real.pi : ℂ) / (m : ℂ))
  have hζm : ζ ^ m = 1 := by
    dsimp [ζ]; rw [neg_pow, hm_odd.neg_one_pow, cexp_pi_div_pow (by omega), mul_neg_one, neg_neg]
  have hζjm : ∀ j : ℤ, (ζ ^ j) ^ m = 1 := fun j ↦ by
    rw [← zpow_natCast (ζ ^ j), ← zpow_mul, mul_comm j (m : ℤ), zpow_mul, zpow_natCast, hζm,
      one_zpow]
  have hterm : ∀ j : ℤ, 2 * z *
      ((-1 : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)) /
        (z ^ 2 * Complex.exp (2 * Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)) - p ^ 2)) =
      1 / (z * ζ ^ j - p) + 1 / (z * ζ ^ j + p) := fun j ↦ by
    have hpow1 : (-1 : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)) =
        ζ ^ j := by
      dsimp [ζ]
      rw [show -Complex.exp (Complex.I * (Real.pi : ℂ) / (m : ℂ)) =
        (-1 : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) / (m : ℂ)) from (neg_one_mul _).symm,
        mul_zpow, ← Complex.exp_int_mul]
      congr 2; ring
    have hneg1 : ((-1 : ℂ) ^ j) ^ 2 = 1 := by
      rw [sq, ← mul_zpow, neg_one_mul, neg_neg, one_zpow]
    have hpow2 : Complex.exp (2 * Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)) =
        (ζ ^ j) ^ 2 := by
      rw [← hpow1, mul_pow, hneg1, one_mul, ← Complex.exp_nat_mul]; congr 1; ring
    have h1 : z * ζ ^ j - p ≠ 0 := fun h0 ↦
      hzm_sub (by simpa [mul_pow, hζjm j] using congrArg (· ^ m) (sub_eq_zero.mp h0))
    have h2 : z * ζ ^ j + p ≠ 0 := fun h0 ↦
      hzm_neg (by simpa [mul_pow, hζjm j] using congrArg (· ^ m) (eq_neg_of_add_eq_zero_left h0))
    have h3 : z ^ 2 * (ζ ^ j) ^ 2 - p ^ 2 ≠ 0 := fun h0 ↦
      (mul_eq_zero.mp (by linear_combination h0 : (z * ζ ^ j - p) * (z * ζ ^ j + p) = 0)).elim
        h1 h2
    rw [hpow1, hpow2]; field_simp [h1, h2, h3]; ring
  rw [Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 := multisection_single_lin_sum hm hm_odd z p hzm_sub
  have hs2 := multisection_single_lin_sum hm hm_odd z (-p) hzm_neg
  simp_rw [sub_neg_eq_add] at hs2
  have hm_sub_ev : Even (m - 1) := ⟨(m - 1) / 2, by obtain ⟨s, rfl⟩ := hm_odd; omega⟩
  rw [hs1, hs2, neg_pow, hm_sub_ev.neg_one_pow, one_mul, neg_pow, hm_odd.neg_one_pow,
    neg_one_mul, sub_neg_eq_add]
  have hs1_ne : z ^ m - p ^ m ≠ 0 := sub_ne_zero.mpr hzm_sub
  have hs2_ne : z ^ m + p ^ m ≠ 0 := fun h ↦ hzm_neg (by
    rw [neg_pow, hm_odd.neg_one_pow, neg_one_mul]; exact eq_neg_of_add_eq_zero_left h)
  have h2m_ne : z ^ (2 * m) - p ^ (2 * m) ≠ 0 := sub_ne_zero.mpr hzp
  field_simp [hs1_ne, hs2_ne, h2m_ne]
  rw [show z ^ (2 * m) - p ^ (2 * m) = (z ^ m - p ^ m) * (z ^ m + p ^ m) by
    rw [mul_comm 2 m, pow_mul, pow_mul]; ring]; ring

/-- Odd-order cotangent multisection identity (`eq:multisection` / `eq:multisection2`,
lines 928 and 1374-1397 of `arXiv:2107.06457`, repaired with `3 ≤ m`). -/
theorem multisection_cot_identity {m : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) {z : ℂ}
    (hz : ∀ p : ℕ+, z ^ (2 * m) ≠ (p : ℂ) ^ (2 * m)) :
    ∑' p : ℕ+, (z ^ (2 * m) * (p : ℂ) ^ (m - 1)) / (z ^ (2 * m) - (p : ℂ) ^ (2 * m)) =
      ((Real.pi : ℂ) * z ^ m / (2 * (m : ℂ))) *
        ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
          (-1 : ℂ) ^ j * Complex.cot ((Real.pi : ℂ) * z *
            Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) := by
  by_cases hz0 : z = 0
  · subst hz0; simp [show m ≠ 0 by omega, show 2 * m ≠ 0 by omega]
  let k : ℕ := (m - 1) / 2
  have hm_eq : m = 2 * k + 1 := by obtain ⟨s, hs⟩ := hm_odd; dsimp [k]; omega
  have hk_cast : ((m : ℤ) - 1) / 2 = (k : ℤ) := by dsimp [k]; omega
  let ω : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) / (m : ℂ))
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hωm : ω ^ m = -1 := cexp_pi_div_pow (by omega)
  have hω2m : ω ^ (2 * m) = 1 := by rw [mul_comm 2 m, pow_mul, hωm, neg_one_sq]
  have hω_pow : ∀ j : ℤ, Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)) = ω ^ j :=
    fun j ↦ by rw [← Complex.exp_int_mul]; congr 1; ring
  let w : ℤ → ℂ := fun j ↦ z * ω ^ j
  have hw_comp : ∀ j : ℤ, w j ∈ Complex.integerComplement := fun j ⟨n, hn⟩ ↦ by
    have hn0 : n ≠ 0 := by
      rintro rfl; simp only [Int.cast_zero, w] at hn
      exact (mul_eq_zero.mp hn.symm).elim hz0 (zpow_ne_zero j hω0)
    let p : ℕ+ := ⟨n.natAbs, Int.natAbs_pos.mpr hn0⟩
    have hpow_n : ((n : ℤ) : ℂ) ^ (2 * m) = (p : ℂ) ^ (2 * m) := by
      dsimp [p]; rw [← Int.cast_natCast n.natAbs]
      exact_mod_cast (by rw [pow_mul, pow_mul, Int.natAbs_sq] :
        (n : ℤ) ^ (2 * m) = (n.natAbs : ℤ) ^ (2 * m))
    have hpow_w : (w j) ^ (2 * m) = z ^ (2 * m) := by
      dsimp [w]
      rw [mul_pow, ← zpow_natCast (ω ^ j), ← zpow_mul, mul_comm j ((2 * m : ℕ) : ℤ), zpow_mul,
        zpow_natCast, hω2m, one_zpow, mul_one]
    exact hz p (by rw [← hpow_w, ← hn, hpow_n])
  have hsumm_p : ∀ j : ℤ,
      Summable (fun p : ℕ+ ↦ 1 / (w j - (p : ℂ)) + 1 / (w j + (p : ℂ))) := fun j ↦
    (Equiv.pnatEquivNat.symm.summable_iff
      (f := fun p : ℕ+ ↦ 1 / (w j - (p : ℂ)) + 1 / (w j + (p : ℂ)))).mp
      ((summable_cotTerm (hw_comp j)).congr fun p ↦ by simp [cotTerm, Nat.cast_add_one])
  have hterm : ∀ (j : ℤ) (p : ℕ+),
      (-1 : ℂ) ^ j * ω ^ (-j) * w j * (1 / (w j - (p : ℂ)) + 1 / (w j + (p : ℂ))) =
        2 * z ^ 2 * (((-1 : ℂ) ^ j * ω ^ j) / (z ^ 2 * ω ^ (2 * j) - (p : ℂ) ^ 2)) :=
    fun j p ↦ by
      have hmn : w j - (p : ℂ) ≠ 0 := by
        simpa [sub_eq_add_neg] using Complex.integerComplement_add_ne_zero (hw_comp j) (-(p : ℤ))
      have hpn : w j + (p : ℂ) ≠ 0 := Complex.integerComplement_add_ne_zero (hw_comp j) (p : ℤ)
      have hden : (w j) ^ 2 - (p : ℂ) ^ 2 ≠ 0 := fun h0 ↦
        Complex.integerComplement_pow_two_ne_pow_two (hw_comp j) p (sub_eq_zero.mp h0)
      have hsq : (w j) ^ 2 = z ^ 2 * ω ^ (2 * j) := by
        dsimp [w]
        rw [mul_pow, ← zpow_natCast (ω ^ j), ← zpow_mul]
        congr 2; push_cast; ring
      rw [show 1 / (w j - (p : ℂ)) + 1 / (w j + (p : ℂ)) =
          2 * w j / ((w j) ^ 2 - (p : ℂ) ^ 2) by field_simp [hmn, hpn, hden]; ring, hsq]
      dsimp [w]
      field_simp [hsq ▸ hden]
      rw [← zpow_add₀ hω0, neg_add_cancel, zpow_zero]
  have hsingle : ∀ j : ℤ,
      (-1 : ℂ) ^ j * (Real.pi : ℂ) * z * Complex.cot ((Real.pi : ℂ) * w j) =
        (-1 : ℂ) ^ j * ω ^ (-j) +
          ∑' p : ℕ+, 2 * z ^ 2 * (((-1 : ℂ) ^ j * ω ^ j) / (z ^ 2 * ω ^ (2 * j) - (p : ℂ) ^ 2)) :=
    fun j ↦ by
      have hmul := congrArg (fun t ↦ (-1 : ℂ) ^ j * ω ^ (-j) * w j * t)
        (cot_series_rep (hw_comp j))
      have hleft : (-1 : ℂ) ^ j * ω ^ (-j) * w j *
            ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w j)) =
          (-1 : ℂ) ^ j * (Real.pi : ℂ) * z * Complex.cot ((Real.pi : ℂ) * w j) := by
        dsimp [w]
        rw [mul_assoc ((-1 : ℂ) ^ j) (ω ^ (-j)) (z * ω ^ j),
          mul_left_comm (ω ^ (-j)) z (ω ^ j), ← zpow_add₀ hω0, neg_add_cancel, zpow_zero, mul_one]
        ring
      have hconst : (-1 : ℂ) ^ j * ω ^ (-j) * w j * (1 / w j) = (-1 : ℂ) ^ j * ω ^ (-j) := by
        field_simp [Complex.integerComplement.ne_zero (hw_comp j)]
      rwa [hleft, mul_add, hconst, ← (hsumm_p j).tsum_mul_left, tsum_congr (hterm j)] at hmul
  have hsum_j :
      (Real.pi : ℂ) * z * ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          (-1 : ℂ) ^ j * Complex.cot ((Real.pi : ℂ) * w j) =
        ∑' p : ℕ+, 2 * z ^ 2 * ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          ((-1 : ℂ) ^ j * ω ^ j) / (z ^ 2 * ω ^ (2 * j) - (p : ℂ) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ by
        rw [show (Real.pi : ℂ) * z * ((-1 : ℂ) ^ j * Complex.cot ((Real.pi : ℂ) * w j)) =
            (-1 : ℂ) ^ j * (Real.pi : ℂ) * z * Complex.cot ((Real.pi : ℂ) * w j) by ring,
          hsingle j], Finset.sum_add_distrib]
    have hr0 : ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (-1 : ℂ) ^ j * ω ^ (-j) = 0 := by
      simp_rw [fun j : ℤ ↦ show (-1 : ℂ) ^ j * ω ^ (-j) = (-ω⁻¹) ^ j by
        rw [show -ω⁻¹ = (-1 : ℂ) * ω⁻¹ from (neg_one_mul _).symm, mul_zpow, inv_zpow, zpow_neg]]
      refine sum_Icc_neg_zpow_zero k
        (by rw [← hm_eq, neg_pow, hm_odd.neg_one_pow, inv_pow, hωm]; norm_num) fun heq ↦
        cexp_pi_div_ne_neg_one hm
          (by linear_combination inv_inj.mp (by linear_combination -heq : ω⁻¹ = (-1 : ℂ)⁻¹))
    have hsumm_term : ∀ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        Summable (fun p : ℕ+ ↦
          2 * z ^ 2 * (((-1 : ℂ) ^ j * ω ^ j) / (z ^ 2 * ω ^ (2 * j) - (p : ℂ) ^ 2))) :=
      fun j _ ↦ ((hsumm_p j).mul_left ((-1 : ℂ) ^ j * ω ^ (-j) * w j)).congr (hterm j)
    rw [hr0, zero_add, ← Summable.tsum_finsetSum hsumm_term]
    exact tsum_congr fun p ↦ (Finset.mul_sum _ _ _).symm
  have hpf : ∀ p : ℕ+, 2 * z ^ 2 * ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        ((-1 : ℂ) ^ j * ω ^ j) / (z ^ 2 * ω ^ (2 * j) - (p : ℂ) ^ 2) =
      2 * (m : ℂ) * z ^ (m + 1) * (p : ℂ) ^ (m - 1) / (z ^ (2 * m) - (p : ℂ) ^ (2 * m)) :=
    fun p ↦ by
      have hmul_pf := multisection_partial_frac_sum hm hm_odd (hz p)
      rw [hk_cast] at hmul_pf
      have hω_arg : ∀ j : ℤ,
          ((-1 : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) /
            (z ^ 2 * Complex.exp (2 * Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)) -
              (p : ℂ) ^ 2) =
          ((-1 : ℂ) ^ j * ω ^ j) / (z ^ 2 * ω ^ (2 * j) - (p : ℂ) ^ 2) := fun j ↦ by
        rw [hω_pow j, show 2 * Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ) =
          Complex.I * ((2 * j : ℤ) : ℂ) * (Real.pi : ℂ) / (m : ℂ) by push_cast; ring,
          hω_pow (2 * j)]
      simp_rw [hω_arg] at hmul_pf
      rw [show 2 * z ^ 2 * ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          ((-1 : ℂ) ^ j * ω ^ j) / (z ^ 2 * ω ^ (2 * j) - (p : ℂ) ^ 2) =
        z * (2 * z * ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          ((-1 : ℂ) ^ j * ω ^ j) / (z ^ 2 * ω ^ (2 * j) - (p : ℂ) ^ 2)) by ring, hmul_pf,
        pow_succ']
      ring
  simp_rw [hpf] at hsum_j
  have hmul_z := congrArg (fun t ↦ (z ^ (m - 1) / (2 * (m : ℂ))) * t) hsum_j
  have hm_ne : (2 * (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hw_cot : ∀ j : ℤ, Complex.cot ((Real.pi : ℂ) * w j) =
      Complex.cot ((Real.pi : ℂ) * z *
        Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) := fun j ↦ by
    dsimp [w]; rw [hω_pow j, mul_assoc]
  rw [show z ^ (m - 1) / (2 * (m : ℂ)) * ((Real.pi : ℂ) * z * ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        (-1 : ℂ) ^ j * Complex.cot ((Real.pi : ℂ) * w j)) =
      ((Real.pi : ℂ) * (z ^ (m - 1) * z) / (2 * (m : ℂ))) * ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        (-1 : ℂ) ^ j * Complex.cot ((Real.pi : ℂ) * w j) by ring,
    ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), ← tsum_mul_left] at hmul_z
  simp_rw [hw_cot, ← hk_cast] at hmul_z
  rw [hmul_z]
  refine tsum_congr fun p ↦ ?_
  have hz_pow : z ^ (m - 1) * z ^ (m + 1) = z ^ (2 * m) := by rw [← pow_add]; congr 1; omega
  symm
  calc z ^ (m - 1) / (2 * (m : ℂ)) *
          (2 * (m : ℂ) * z ^ (m + 1) * (p : ℂ) ^ (m - 1) / (z ^ (2 * m) - (p : ℂ) ^ (2 * m)))
      = (z ^ (m - 1) * z ^ (m + 1)) * (p : ℂ) ^ (m - 1) /
          (z ^ (2 * m) - (p : ℂ) ^ (2 * m)) * ((2 * (m : ℂ)) / (2 * (m : ℂ))) := by ring
    _ = (z ^ (2 * m) * (p : ℂ) ^ (m - 1)) / (z ^ (2 * m) - (p : ℂ) ^ (2 * m)) := by
        rw [hz_pow, div_self hm_ne, mul_one]

/-! ### Hyperbolic `coth` multisection and `zetaGenFun` specializations -/

/-- Cotangent-to-hyperbolic-cotangent conversion `Complex.cot (I * z) = -I * Complex.coth z`. -/
theorem cot_I_mul (z : ℂ) :
    Complex.cot (Complex.I * z) = -Complex.I * Complex.coth z := by
  rw [mul_comm Complex.I z, Complex.cot, Complex.cos_mul_I, Complex.sin_mul_I, Complex.coth_def]
  by_cases hsh : Complex.sinh z = 0
  · simp [hsh]
  · field_simp [hsh, Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- Odd-order hyperbolic cotangent multisection identity (`z ↦ I * w` in
`multisection_cot_identity`). -/
theorem multisection_coth_identity {m : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) {w : ℂ}
    (hw : ∀ p : ℕ+, w ^ (2 * m) ≠ -(p : ℂ) ^ (2 * m)) :
    ∑' p : ℕ+, (w ^ (2 * m) * (p : ℂ) ^ (m - 1)) / (w ^ (2 * m) + (p : ℂ) ^ (2 * m)) =
      (-1 : ℂ) ^ ((m - 1) / 2) * ((Real.pi : ℂ) * w ^ m / (2 * (m : ℂ))) *
        ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
          (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * w *
            Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) := by
  have hI2 : (Complex.I * w) ^ (2 * m) = -(w ^ (2 * m)) := by
    rw [mul_pow, pow_mul Complex.I 2, Complex.I_sq, hm_odd.neg_one_pow, neg_one_mul]
  have hIm : (Complex.I * w) ^ m = (-1 : ℂ) ^ ((m - 1) / 2) * Complex.I * w ^ m := by
    obtain ⟨k, hk⟩ := hm_odd
    rw [show (m - 1) / 2 = k by omega, mul_pow, hk, pow_add, pow_one, pow_mul, Complex.I_sq]
  have hz : ∀ p : ℕ+, (Complex.I * w) ^ (2 * m) ≠ (p : ℂ) ^ (2 * m) := fun p hp ↦
    hw p (neg_injective (by simpa [hI2] using hp))
  have hcot := multisection_cot_identity hm hm_odd hz
  have hlhs :
      ∑' p : ℕ+, ((Complex.I * w) ^ (2 * m) * (p : ℂ) ^ (m - 1)) /
          ((Complex.I * w) ^ (2 * m) - (p : ℂ) ^ (2 * m)) =
        ∑' p : ℕ+, (w ^ (2 * m) * (p : ℂ) ^ (m - 1)) / (w ^ (2 * m) + (p : ℂ) ^ (2 * m)) :=
    tsum_congr fun p ↦ by
      rw [hI2, neg_mul, show -(w ^ (2 * m)) - (p : ℂ) ^ (2 * m) =
        -(w ^ (2 * m) + (p : ℂ) ^ (2 * m)) by ring, neg_div, div_neg, neg_neg]
  have hsum_c :
      ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
          (-1 : ℂ) ^ j * Complex.cot ((Real.pi : ℂ) * (Complex.I * w) *
            Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) =
        -Complex.I * ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
          (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * w *
            Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (Real.pi : ℂ) * (Complex.I * w) *
        Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)) =
      Complex.I * ((Real.pi : ℂ) * w *
        Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) by ring, cot_I_mul]; ring
  rw [hlhs, hIm, hsum_c] at hcot
  rw [hcot]
  have hI_cancel : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  linear_combination (((Real.pi : ℂ) * (-1 : ℂ) ^ ((m - 1) / 2) * w ^ m / (2 * (m : ℂ))) *
    ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
      (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * w *
        Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)))) * hI_cancel

/-- Evaluation of `zetaGenFun y b (x n)` for `x n = n^2 / α`, `y p = -p^(2m) / β`,
`b p = p^(m-1)` (`L1426` of `arXiv:2107.06457`, repaired with `(-1)^((m+1)/2)`). -/
theorem zetaGenFun_neg_pow_div_at_sq_div {m : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (n : ℕ+) :
    zetaGenFun (fun p : ℕ+ ↦ -((p : ℂ) ^ (2 * m)) / (β : ℂ)) (fun p : ℕ+ ↦ (p : ℂ) ^ (m - 1))
        ((n : ℂ) ^ 2 / (α : ℂ)) =
      (-1 : ℂ) ^ ((m + 1) / 2) * ((Real.pi : ℂ) * (n : ℂ) / (2 * (m : ℂ))) *
        (Real.sqrt (β / α) : ℂ) *
        ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
          (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (β / α) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  let w_r : ℝ := (n : ℝ) ^ (1 / (m : ℝ)) * Real.sqrt (β / α) ^ (1 / (m : ℝ))
  have hw_m : w_r ^ m = (n : ℝ) * Real.sqrt (β / α) := by
    dsimp [w_r]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hm0,
      Real.rpow_one, Real.rpow_one]
  have hw_2m : w_r ^ (2 * m) = (n : ℝ) ^ 2 * (β / α) := by
    rw [mul_comm 2 m, pow_mul, hw_m, mul_pow, Real.sq_sqrt (div_pos hβ hα).le]
  let w : ℂ := (w_r : ℂ)
  have hw_ne : ∀ p : ℕ+, w ^ (2 * m) ≠ -(p : ℂ) ^ (2 * m) := fun p hp ↦ by
    have hre := congrArg Complex.re hp
    rw [show (w ^ (2 * m)).re = w_r ^ (2 * m) by
        dsimp [w]; rw [← Complex.ofReal_pow, Complex.ofReal_re],
      show (-(p : ℂ) ^ (2 * m)).re = -((p : ℝ) ^ (2 * m)) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
          Complex.ofReal_re]] at hre
    linarith [show 0 < w_r ^ (2 * m) by positivity, show 0 < ((p : ℝ) ^ (2 * m)) by positivity]
  have hterm : ∀ p : ℕ+, (p : ℂ) ^ (m - 1) * (((n : ℂ) ^ 2 / (α : ℂ)) /
        (-((p : ℂ) ^ (2 * m)) / (β : ℂ) - (n : ℂ) ^ 2 / (α : ℂ))) =
      -((w ^ (2 * m) * (p : ℂ) ^ (m - 1)) / (w ^ (2 * m) + (p : ℂ) ^ (2 * m))) := fun p ↦ by
    have hw2m_c : w ^ (2 * m) = (β : ℂ) * ((n : ℂ) ^ 2 / (α : ℂ)) := by
      dsimp [w]; rw [← Complex.ofReal_pow, hw_2m]; push_cast; ring
    have hden1 : -((p : ℂ) ^ (2 * m)) / (β : ℂ) - (n : ℂ) ^ 2 / (α : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      rw [show -((p : ℂ) ^ (2 * m)) / (β : ℂ) - (n : ℂ) ^ 2 / (α : ℂ) =
        ((-((p : ℝ) ^ (2 * m) / β + (n : ℝ) ^ 2 / α) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re, Complex.zero_re] at hre
      linarith [show 0 < (p : ℝ) ^ (2 * m) / β + (n : ℝ) ^ 2 / α by positivity]
    have hden2 : w ^ (2 * m) + (p : ℂ) ^ (2 * m) ≠ 0 := by
      simpa [add_eq_zero_iff_eq_neg] using hw_ne p
    rw [hw2m_c]; field_simp [hαc, hβc, hden1, hden2]; rw [← div_neg]; congr 1; ring
  rw [zetaGenFun_apply]
  simp_rw [hterm, tsum_neg, multisection_coth_identity hm hm_odd hw_ne]
  have hwm_c : w ^ m = (n : ℂ) * (Real.sqrt (β / α) : ℂ) := by
    dsimp [w]; rw [← Complex.ofReal_pow, hw_m, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hsign : -((-1 : ℂ) ^ ((m - 1) / 2)) = (-1 : ℂ) ^ ((m + 1) / 2) := by
    obtain ⟨s, _⟩ := hm_odd
    rw [show (m - 1) / 2 = s by omega, show (m + 1) / 2 = s + 1 by omega, pow_succ']; ring
  rw [hwm_c, show (Real.pi : ℂ) * w = (Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
    ((Real.sqrt (β / α) ^ (1 / (m : ℝ)) : ℝ) : ℂ) by dsimp [w]; rw [Complex.ofReal_mul]; ring]
  linear_combination (((Real.pi : ℂ) * (n : ℂ) * (Real.sqrt (β / α) : ℂ) / (2 * (m : ℂ))) *
    ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
      (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (β / α) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)))) * hsign

/-- Evaluation of `zetaGenFun x 1 (y n)` for `x p = p^2 / α`, `y n = -n^(2m) / β`
(`L1422` of `arXiv:2107.06457`). -/
theorem zetaGenFun_sq_div_at_neg_pow_div {m : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ+) :
    zetaGenFun (fun p : ℕ+ ↦ (p : ℂ) ^ 2 / (α : ℂ)) (fun _ ↦ 1)
        (-((n : ℂ) ^ (2 * m)) / (β : ℂ)) =
      (1 - (Real.pi : ℂ) * (Real.sqrt (α / β) : ℂ) * (n : ℂ) ^ m *
        (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ)) / 2 := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  let r : ℝ := Real.sqrt (α / β) * (n : ℝ) ^ m
  have hr_pos : 0 < r := by positivity
  have hr_sq : r ^ 2 = (α / β) * (n : ℝ) ^ (2 * m) := by
    dsimp [r]; rw [mul_pow, Real.sq_sqrt (div_pos hα hβ).le, ← pow_mul, mul_comm m 2]
  let u : ℂ := Complex.I * (r : ℂ)
  have hu_comp : u ∈ Complex.integerComplement := fun ⟨k, hk⟩ ↦ by
    have him := congrArg Complex.im hk
    have hu_im : u.im = r := by simp [u]
    have hk_im : ((k : ℤ) : ℂ).im = 0 := by simp
    linarith
  have hs : Summable (fun p : ℕ+ ↦ 1 / (u - (p : ℂ)) + 1 / (u + (p : ℂ))) :=
    (Equiv.pnatEquivNat.symm.summable_iff
      (f := fun p : ℕ+ ↦ 1 / (u - (p : ℂ)) + 1 / (u + (p : ℂ)))).mp
      ((summable_cotTerm hu_comp).congr fun p ↦ by simp [cotTerm, Nat.cast_add_one])
  have hterm : ∀ p : ℕ+, u * (1 / (u - (p : ℂ)) + 1 / (u + (p : ℂ))) =
      -2 * (1 * ((-((n : ℂ) ^ (2 * m)) / (β : ℂ)) /
        ((p : ℂ) ^ 2 / (α : ℂ) - (-((n : ℂ) ^ (2 * m)) / (β : ℂ))))) := fun p ↦ by
    have hmn : u - (p : ℂ) ≠ 0 := by
      simpa [sub_eq_add_neg] using Complex.integerComplement_add_ne_zero hu_comp (-(p : ℤ))
    have hpn : u + (p : ℂ) ≠ 0 := Complex.integerComplement_add_ne_zero hu_comp (p : ℤ)
    have hden : u ^ 2 - (p : ℂ) ^ 2 ≠ 0 := fun h0 ↦
      Complex.integerComplement_pow_two_ne_pow_two hu_comp p (sub_eq_zero.mp h0)
    have hu2 : u ^ 2 = -((α : ℂ) * (n : ℂ) ^ (2 * m) / (β : ℂ)) := by
      dsimp [u]; rw [mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow, hr_sq]; push_cast
      ring
    have hden2 : (p : ℂ) ^ 2 / (α : ℂ) - -((n : ℂ) ^ (2 * m)) / (β : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      rw [neg_div, sub_neg_eq_add, show (p : ℂ) ^ 2 / (α : ℂ) + (n : ℂ) ^ (2 * m) / (β : ℂ) =
        (((p : ℝ) ^ 2 / α + (n : ℝ) ^ (2 * m) / β : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re, Complex.zero_re] at hre
      linarith [show 0 < (p : ℝ) ^ 2 / α + (n : ℝ) ^ (2 * m) / β by positivity]
    rw [show u * (1 / (u - (p : ℂ)) + 1 / (u + (p : ℂ))) = 2 * u ^ 2 / (u ^ 2 - (p : ℂ) ^ 2) by
        field_simp [hmn, hpn, hden]; ring]
    rw [hu2] at hden ⊢; field_simp [hαc, hβc, hden, hden2]; rw [← div_neg]; congr 1; ring
  have hmul := congrArg (fun t ↦ u * t) (cot_series_rep hu_comp)
  rw [mul_add, mul_one_div_cancel (Complex.integerComplement.ne_zero hu_comp),
    ← hs.tsum_mul_left, tsum_congr hterm, tsum_mul_left, ← zetaGenFun_apply] at hmul
  have hcoth_u : u * Complex.cot ((Real.pi : ℂ) * u) =
      (Real.sqrt (α / β) : ℂ) * (n : ℂ) ^ m *
        (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ) := by
    rw [show (Real.pi : ℂ) * u = Complex.I * ((Real.pi * r : ℝ) : ℂ) by
        dsimp [u]; push_cast; ring, cot_I_mul, Complex.coth_ofReal]
    dsimp [u, r]; rw [← mul_assoc Real.pi (Real.sqrt (α / β))]; push_cast
    have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    linear_combination ((Real.sqrt (α / β) : ℂ) * (n : ℂ) ^ m *
      (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ)) * hI
  rw [show u * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * u)) =
    (Real.pi : ℂ) * (u * Complex.cot ((Real.pi : ℂ) * u)) by ring, hcoth_u] at hmul
  linear_combination (1 / 2 : ℂ) * hmul

/-! ### Multisection Dirichlet convolution theorem (`Dixit_thm`, `eq:multisection identity`) -/

/-- Repaired Theorem 3.12 (`Dixit_thm`, lines 920-936 of `arXiv:2107.06457`), requiring `3 ≤ m`
odd and carrying the corrected `(-1) ^ ((m + 1) / 2)` sign on the multisection `coth` series. -/
theorem dixit_multisection_convolution {m : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N,
        (α : ℂ) ^ k * (-(β : ℂ)) ^ (N + 1 - k) *
          riemannZeta (2 * (k : ℂ)) * riemannZeta (2 * (m : ℂ) * ((N : ℂ) - k) + m + 1) =
      (-1 : ℂ) ^ ((m + 1) / 2) * (α : ℂ) ^ (N + 1) * ((Real.pi : ℂ) / (2 * (m : ℂ))) *
          (Real.sqrt (β / α) : ℂ) *
          ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
            ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
              (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                ((Real.sqrt (β / α) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) +
        ((-(β : ℂ)) ^ (N + 1) / 2) * riemannZeta (2 * (m : ℂ) * N + m + 1) -
        (-(β : ℂ)) ^ (N + 1) * ((Real.pi : ℂ) / 2) * (Real.sqrt (α / β) : ℂ) *
          ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * m * N + 1)) *
            (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ) := by
  let x : ℕ+ → ℂ := fun n ↦ (n : ℂ) ^ 2 / (α : ℂ)
  let a : ℕ+ → ℂ := fun _ ↦ 1
  let y : ℕ+ → ℂ := fun n ↦ -((n : ℂ) ^ (2 * m)) / (β : ℂ)
  let b : ℕ+ → ℂ := fun n ↦ (n : ℂ) ^ (m - 1)
  have hx_r : ∀ p : ℕ+, x p = (((p : ℝ) ^ 2 / α : ℝ) : ℂ) := fun p ↦ by dsimp [x]; push_cast; rfl
  have hy_r : ∀ q : ℕ+, y q = -(((q : ℝ) ^ (2 * m) / β : ℝ) : ℂ) := fun q ↦ by
    dsimp [y]; push_cast; ring
  have hconv := dirichletConv_tsum_two_of_bound x a y b hN 1 1 zero_le_one zero_le_one
    (fun p ↦ by simp [x, p.ne_zero, hα.ne'])
    (fun q ↦ by simp [y, q.ne_zero, hβ.ne'])
    (fun p q h ↦ by
      have hre := congrArg Complex.re h
      rw [hx_r p, hy_r q, Complex.ofReal_re, Complex.neg_re, Complex.ofReal_re] at hre
      linarith [show 0 < (p : ℝ) ^ 2 / α by positivity,
        show 0 < (q : ℝ) ^ (2 * m) / β by positivity])
    (fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [show (fun p : ℕ+ ↦ ‖a p / x p ^ k‖) =
          fun p : ℕ+ ↦ α ^ k * ((1 : ℝ) / (p : ℝ) ^ (2 * k)) from funext fun p ↦ by
        simp only [a, x, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hα]
        rw [div_pow, ← pow_mul, one_div_div, mul_comm, div_eq_mul_inv, one_div]]
      exact (summable_pnat_inv_pow_real (by omega : 1 < 2 * k)).mul_left _)
    (fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have h2mk : 2 * m ≤ 2 * m * k := Nat.le_mul_of_pos_right _ hk1
      have hpow_le : m - 1 ≤ 2 * m * k := by omega
      rw [show (fun q : ℕ+ ↦ ‖b q / y q ^ k‖) =
          fun q : ℕ+ ↦ β ^ k * ((1 : ℝ) / (q : ℝ) ^ (2 * m * k - (m - 1))) from funext fun q ↦ by
        simp only [b, y, norm_div, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hβ]
        rw [div_pow, ← pow_mul, div_div_eq_mul_div, mul_comm ((q : ℝ) ^ (m - 1)) (β ^ k),
          mul_div_assoc]
        congr 1
        have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
        rw [div_eq_div_iff (pow_ne_zero _ hq0) (pow_ne_zero _ hq0), one_mul, ← pow_add,
          Nat.add_sub_of_le hpow_le]]
      exact (summable_pnat_inv_pow_real (by omega : 1 < 2 * m * k - (m - 1))).mul_left _)
    (fun p q ↦ by
      rw [hx_r p, hy_r q, sub_neg_eq_add, one_mul, ← Complex.ofReal_add, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      linarith [show 0 < (q : ℝ) ^ (2 * m) / β by positivity])
    (fun p q ↦ by
      rw [hx_r p, hy_r q, norm_neg, sub_eq_add_neg, ← neg_add, norm_neg, one_mul,
        ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      linarith [show 0 < (p : ℝ) ^ 2 / α by positivity])
  have hlhs : dirichletConv (dirichletSeries x a) (dirichletSeries y b) N =
      ∑ k ∈ Finset.Icc 1 N, (α : ℂ) ^ k * (-(β : ℂ)) ^ (N + 1 - k) *
        riemannZeta (2 * (k : ℂ)) * riemannZeta (2 * (m : ℂ) * ((N : ℂ) - k) + m + 1) := by
    rw [dirichletConv_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    have hx_ser : dirichletSeries x a k = (α : ℂ) ^ k * riemannZeta (2 * (k : ℂ)) := by
      simp only [dirichletSeries_apply, a, x]
      have ht : ∀ p : ℕ+, (1 : ℂ) / ((p : ℂ) ^ 2 / (α : ℂ)) ^ k =
          (α : ℂ) ^ k * ((1 : ℂ) / (p : ℂ) ^ (2 * k)) := fun p ↦ by
        rw [div_pow, ← pow_mul, mul_comm 2 k]; field_simp
      simp_rw [ht, tsum_mul_left, pnat_zeta_eq (by omega : 1 < 2 * k)]; push_cast; rfl
    have hy_ser : dirichletSeries y b (N + 1 - k) =
        (-(β : ℂ)) ^ (N + 1 - k) * riemannZeta (2 * (m : ℂ) * ((N : ℂ) - k) + m + 1) := by
      simp only [dirichletSeries_apply, b, y]
      have h2m_sub : 2 * m ≤ 2 * m * (N + 1 - k) := Nat.le_mul_of_pos_right _ (by omega)
      have hpow_q : ∀ q : ℕ+, (q : ℂ) ^ (m - 1) * (q : ℂ) ^ (2 * m * (N - k) + m + 1) =
          (q : ℂ) ^ (2 * m * (N + 1 - k)) := fun q ↦ by
        rw [← pow_add]; congr 1
        zify [hk'.2, show k ≤ N + 1 by omega, show 1 ≤ m by omega]; ring
      have ht : ∀ q : ℕ+, (q : ℂ) ^ (m - 1) / (-((q : ℂ) ^ (2 * m)) / (β : ℂ)) ^ (N + 1 - k) =
          (-(β : ℂ)) ^ (N + 1 - k) * ((1 : ℂ) / (q : ℂ) ^ (2 * m * (N - k) + m + 1)) := fun q ↦ by
        have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
        have hβc : (-(β : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hβ.ne')
        rw [show -((q : ℂ) ^ (2 * m)) / (β : ℂ) = (q : ℂ) ^ (2 * m) / (-(β : ℂ)) by
            rw [neg_div, div_neg], div_pow, ← pow_mul]
        field_simp [hq0, hβc]
        exact hpow_q q
      simp_rw [ht, tsum_mul_left,
        pnat_zeta_eq (by nlinarith : 1 < 2 * m * (N - k) + m + 1)]
      push_cast [Nat.cast_sub hk'.2]; ring
    rw [hx_ser, hy_ser]; ring
  have hterm1 : dirichletSeries x (fun p ↦ a p * zetaGenFun y b (x p)) (N + 1) =
      (-1 : ℂ) ^ ((m + 1) / 2) * (α : ℂ) ^ (N + 1) * ((Real.pi : ℂ) / (2 * (m : ℂ))) *
        (Real.sqrt (β / α) : ℂ) *
        ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
          ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
            (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt (β / α) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) := by
    simp only [dirichletSeries_apply, a, one_mul]
    have ht : ∀ n : ℕ+, zetaGenFun y b (x n) / x n ^ (N + 1) =
        ((-1 : ℂ) ^ ((m + 1) / 2) * (α : ℂ) ^ (N + 1) * ((Real.pi : ℂ) / (2 * (m : ℂ))) *
          (Real.sqrt (β / α) : ℂ)) * ((1 / (n : ℂ) ^ (2 * N + 1)) *
            ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
              (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) *
                (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                ((Real.sqrt (β / α) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)))) := fun n ↦ by
      rw [show zetaGenFun y b (x n) = _ from zetaGenFun_neg_pow_div_at_sq_div hm hm_odd hα hβ n]
      dsimp [x]
      rw [div_pow, ← pow_mul, show 2 * (N + 1) = (2 * N + 1) + 1 by ring, pow_succ]
      field_simp [Nat.cast_ne_zero.mpr n.ne_zero, Complex.ofReal_ne_zero.mpr hα.ne',
        Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
    simp_rw [ht, tsum_mul_left]
  have hterm2 : dirichletSeries y (fun q ↦ b q * zetaGenFun x a (y q)) (N + 1) =
      ((-(β : ℂ)) ^ (N + 1) / 2) * riemannZeta (2 * (m : ℂ) * N + m + 1) -
        (-(β : ℂ)) ^ (N + 1) * ((Real.pi : ℂ) / 2) * (Real.sqrt (α / β) : ℂ) *
          ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * m * N + 1)) *
            (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ) := by
    simp only [dirichletSeries_apply, b]
    have hr_pos : 0 < Real.pi * Real.sqrt (α / β) :=
      mul_pos Real.pi_pos (Real.sqrt_pos.mpr (div_pos hα hβ))
    have hcoth_bd : ∀ n : ℕ+,
        ‖(1 / (n : ℂ) ^ (2 * m * N + 1)) *
          (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ)‖ ≤
          Real.coth (Real.pi * Real.sqrt (α / β)) * ((1 : ℝ) / (n : ℝ) ^ (2 * m * N + 1)) :=
      fun n ↦ by
        have hu : 0 < Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m := by positivity
        have hu_ge : Real.pi * Real.sqrt (α / β) ≤ Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m :=
          le_mul_of_one_le_right hr_pos.le (one_le_pow₀ (Nat.one_le_cast.mpr n.pos))
        have hsh_pos : 0 < Real.exp (2 * (Real.pi * Real.sqrt (α / β))) - 1 := by
          rw [sub_pos, Real.one_lt_exp_iff]; linarith
        have hc_le : Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) ≤
            Real.coth (Real.pi * Real.sqrt (α / β)) := by
          rw [real_coth_eq_one_add_two_div hu, real_coth_eq_one_add_two_div hr_pos]; gcongr
        rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.coth_pos_of_pos hu), mul_comm]
        exact mul_le_mul_of_nonneg_right hc_le (by positivity)
    have hsumm_coth : Summable (fun n : ℕ+ ↦ (1 / (n : ℂ) ^ (2 * m * N + 1)) *
        (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ)) :=
      Summable.of_norm_bounded
        ((summable_pnat_inv_pow_real (by nlinarith : 1 < 2 * m * N + 1)).mul_left _) hcoth_bd
    have hsumm_p : Summable (fun n : ℕ+ ↦ (1 : ℂ) / (n : ℂ) ^ (2 * m * N + m + 1)) :=
      (Complex.ofRealCLM.summable
        (summable_pnat_inv_pow_real (by nlinarith : 1 < 2 * m * N + m + 1))).congr fun _ ↦ by
        simp [one_div]
    have ht : ∀ n : ℕ+, (n : ℂ) ^ (m - 1) * zetaGenFun x a (y n) / y n ^ (N + 1) =
        ((-(β : ℂ)) ^ (N + 1) / 2) * ((1 : ℂ) / (n : ℂ) ^ (2 * m * N + m + 1)) -
          (-(β : ℂ)) ^ (N + 1) * ((Real.pi : ℂ) / 2) * (Real.sqrt (α / β) : ℂ) *
            ((1 / (n : ℂ) ^ (2 * m * N + 1)) *
              (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ)) := fun n ↦ by
      rw [show zetaGenFun x a (y n) = _ from zetaGenFun_sq_div_at_neg_pow_div hα hβ n]
      dsimp [y]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
      have hβc : (-(β : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hβ.ne')
      have hp1 : (n : ℂ) ^ (m - 1) * (n : ℂ) ^ (2 * m * N + m + 1) =
          (n : ℂ) ^ (2 * m * (N + 1)) := by
        rw [← pow_add]; congr 1; zify [show 1 ≤ m by omega]; ring
      have hp2 : (n : ℂ) ^ (m - 1) * (n : ℂ) ^ m * (n : ℂ) ^ (2 * m * N + 1) =
          (n : ℂ) ^ (2 * m * (N + 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; zify [show 1 ≤ m by omega]; ring
      rw [show -((n : ℂ) ^ (2 * m)) / (β : ℂ) = (n : ℂ) ^ (2 * m) / (-(β : ℂ)) by
          rw [neg_div, div_neg], div_pow, ← pow_mul]
      field_simp [hn0, hβc]
      rw [show (n : ℂ) ^ (m - 1) * (1 - (Real.pi : ℂ) * (Real.sqrt (α / β) : ℂ) * (n : ℂ) ^ m *
            (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ)) *
          (n : ℂ) ^ (2 * m * N + m + 1) * (n : ℂ) ^ (2 * m * N + 1) =
        ((n : ℂ) ^ (m - 1) * (n : ℂ) ^ (2 * m * N + m + 1)) * (n : ℂ) ^ (2 * m * N + 1) -
          (Real.pi : ℂ) * (Real.sqrt (α / β) : ℂ) *
            (Real.coth (Real.pi * Real.sqrt (α / β) * (n : ℝ) ^ m) : ℂ) *
            ((n : ℂ) ^ (m - 1) * (n : ℂ) ^ m * (n : ℂ) ^ (2 * m * N + 1)) *
            (n : ℂ) ^ (2 * m * N + m + 1) by ring, hp1, hp2]
      ring
    simp_rw [ht]
    rw [(hsumm_p.mul_left _).tsum_sub (hsumm_coth.mul_left _), tsum_mul_left, tsum_mul_left,
      pnat_zeta_eq (by nlinarith : 1 < 2 * m * N + m + 1)]
    push_cast; rfl
  rw [hlhs, hterm1, hterm2] at hconv
  simpa only [add_sub_assoc] using hconv

/-! ### The Dixit–Maji modular-type transformation (`rem3.13`, `eq:Atul`) -/

private lemma dixit_maji_param_relations {m : ℕ} (hm : 3 ≤ m) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hαβ : α * β ^ m = Real.pi ^ (m + 1)) :
    let A : ℝ := 2 ^ (2 * (m - 1)) * α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))
    let B : ℝ := β ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))
    Real.pi * Real.sqrt (A / B) = 2 ^ (m - 1) * α ∧
      Real.pi * Real.sqrt (B / A) ^ (1 / (m : ℝ)) = 2 ^ ((1 - (m : ℝ)) / m) * β ∧
      Real.pi * Real.sqrt (α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) * B) = α * B := by
  intro A B
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA₀_pow : (α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^ (m + 1) = α ^ (2 * m) := by
    simpa [Nat.cast_mul] using rpow_nat_div_add_one_pow hα.le m (2 * m)
  have hA_pow : A ^ (m + 1) = (2 ^ (2 * (m - 1))) ^ (m + 1) * α ^ (2 * m) := by
    dsimp [A]; rw [mul_pow, hA₀_pow]
  have hB_pow : B ^ (m + 1) = β ^ (2 * m) := by
    simpa [B, Nat.cast_mul] using rpow_nat_div_add_one_pow hβ.le m (2 * m)
  have h1 : Real.pi * Real.sqrt (A / B) = 2 ^ (m - 1) * α := by
    apply real_eq_of_pow_eq (by positivity) (by positivity) (by omega : 2 * (m + 1) ≠ 0)
    have h2p : ((2 : ℝ) ^ (2 * (m - 1))) ^ (m + 1) = ((2 : ℝ) ^ (m - 1)) ^ ((m + 1) * 2) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity),
      show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul Real.pi, ← hαβ, div_pow, hA_pow, hB_pow,
      mul_pow, ← pow_mul]
    field_simp [hβ.ne']
    rw [h2p, mul_pow α ((2 : ℝ) ^ (m - 1)), mul_comm m 2]
    calc α ^ 2 * β ^ (2 * m) * ((2 : ℝ) ^ (m - 1)) ^ ((m + 1) * 2) * α ^ (2 * m)
        = (α ^ 2 * α ^ (2 * m)) * β ^ (2 * m) * ((2 : ℝ) ^ (m - 1)) ^ ((m + 1) * 2) := by ring
      _ = α ^ ((m + 1) * 2) * β ^ (2 * m) * ((2 : ℝ) ^ (m - 1)) ^ ((m + 1) * 2) := by
          rw [← pow_add, show 2 + 2 * m = (m + 1) * 2 by ring]
      _ = _ := by ring
  have h2 : Real.pi * Real.sqrt (B / A) ^ (1 / (m : ℝ)) = 2 ^ ((1 - (m : ℝ)) / m) * β := by
    apply real_eq_of_pow_eq (by positivity) (by positivity)
      (Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero (by omega)) (by omega) : 2 * m * (m + 1) ≠ 0)
    have h2m_lhs : (Real.pi * Real.sqrt (B / A) ^ (1 / (m : ℝ))) ^ (2 * m) =
        Real.pi ^ (2 * m) * (B / A) := by
      rw [mul_pow, mul_comm 2 m, pow_mul (Real.sqrt (B / A) ^ (1 / (m : ℝ))),
        ← Real.rpow_natCast (Real.sqrt (B / A) ^ _), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hm0, Real.rpow_one, Real.sq_sqrt (by positivity)]
    have h2_2m : ((2 : ℝ) ^ ((1 - (m : ℝ)) / m)) ^ (2 * m) = (2 ^ (2 * (m - 1)))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((1 - (m : ℝ)) / m) * ((2 * m : ℕ) : ℝ) = -((2 * (m - 1) : ℕ) : ℝ) by
          push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; field_simp [hm0]; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have h2m_rhs : (2 ^ ((1 - (m : ℝ)) / m) * β) ^ ((m + 1) * (2 * m)) =
        (2 ^ (2 * (m - 1) * (m + 1)))⁻¹ * β ^ (2 * m * (m + 1)) := by
      rw [mul_comm (m + 1) (2 * m), pow_mul, mul_pow, h2_2m, mul_pow, inv_pow, ← pow_mul,
        ← pow_mul]
    rw [pow_mul _ (2 * m), h2m_lhs, mul_pow, ← pow_mul Real.pi, mul_comm (2 * m) (m + 1),
      pow_mul Real.pi, ← hαβ, div_pow, hB_pow, hA_pow, h2m_rhs, mul_pow, ← pow_mul β, ← pow_mul]
    field_simp [(by positivity : 2 ^ (2 * (m - 1) * (m + 1)) * α ^ (2 * m) ≠ 0)]
    rw [← pow_add, show m * (2 * m) + 2 * m = 2 * m * (m + 1) by ring]
  have h3 : Real.pi * Real.sqrt (α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) * B) = α * B := by
    apply real_eq_of_pow_eq (by positivity) (by positivity) (by omega : 2 * (m + 1) ≠ 0)
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity),
      show 2 * (m + 1) = (m + 1) * 2 by ring, pow_mul Real.pi, ← hαβ,
      mul_pow (α ^ (2 * (m : ℝ) / ((m : ℝ) + 1))), hA₀_pow, hB_pow,
      mul_pow α B, pow_mul B (m + 1) 2, hB_pow,
      mul_pow α (β ^ m), ← pow_mul β m 2, show m * 2 = 2 * m by ring,
      show (m + 1) * 2 = 2 + 2 * m by ring]
    calc α ^ 2 * β ^ (2 * m) * (α ^ (2 * m) * β ^ (2 * m))
        = (α ^ 2 * α ^ (2 * m)) * (β ^ (2 * m) * β ^ (2 * m)) := by ring
      _ = α ^ (2 + 2 * m) * (β ^ (2 * m)) ^ 2 := by rw [← pow_add, ← sq]
  exact ⟨h1, h2, h3⟩

private lemma dixit_maji_S1_eval {m N : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) (hN : 1 ≤ N)
    {β B A : ℝ} (hβ : 0 < β)
    (hrel2 : Real.pi * Real.sqrt (B / A) ^ (1 / (m : ℝ)) = 2 ^ ((1 - (m : ℝ)) / m) * β) :
    let k_lim : ℕ := (m - 1) / 2
    ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
        ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
          (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (B / A) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) =
      (-1 : ℂ) ^ k_lim * riemannZeta (2 * (N : ℂ) + 1) +
        2 * ∑ j ∈ Finset.Icc (-(k_lim : ℤ)) (k_lim : ℤ), (-1 : ℂ) ^ j *
          ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * N + 1) *
            (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (m : ℝ)) * β : ℝ) : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (m : ℂ))) - 1)) := by
  intro k_lim
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_cast : ((m : ℤ) - 1) / 2 = (k_lim : ℤ) := by dsimp [k_lim]; omega
  let w₁ : ℕ+ → ℤ → ℂ := fun n j ↦
    (((n : ℝ) ^ (1 / (m : ℝ)) * (2 ^ ((1 - (m : ℝ)) / m) * β) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))
  have h2w₁ : ∀ (n : ℕ+) (j : ℤ), 2 * w₁ n j =
      (((2 * (n : ℝ)) ^ (1 / (m : ℝ)) * β : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (m : ℂ)) := fun n j ↦ by
    dsimp [w₁]
    have h2pow : (2 : ℝ) * 2 ^ ((1 - (m : ℝ)) / m) = (2 : ℝ) ^ (1 / (m : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one 2]
      rw [← Real.rpow_add (by norm_num)]; congr 1; field_simp [hm0]; ring
    rw [← mul_assoc (2 : ℂ), ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      show 2 * ((n : ℝ) ^ (1 / (m : ℝ)) * (2 ^ ((1 - (m : ℝ)) / m) * β)) =
        (2 ^ (1 / (m : ℝ)) * (n : ℝ) ^ (1 / (m : ℝ))) * β by rw [← h2pow]; ring,
      ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 2; ring
  let δ : ℝ := Real.cos (((k_lim : ℝ) / m) * Real.pi)
  have hk_lt : (k_lim : ℝ) / m < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    exact_mod_cast (by obtain ⟨s, hs⟩ := hm_odd; dsimp [k_lim]; omega : k_lim * 2 < 1 * m)
  have hδ_pos : 0 < δ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ (k_lim : ℝ) / m * Real.pi by positivity],
     by nlinarith [Real.pi_pos]⟩
  let c₁ : ℝ := 2 ^ ((1 - (m : ℝ)) / m) * β * δ
  have hc₁_pos : 0 < c₁ := by positivity
  have hw₁_re : ∀ (n : ℕ+) (j : ℤ), j ∈ Finset.Icc (-(k_lim : ℤ)) (k_lim : ℤ) →
      c₁ ≤ (w₁ n j).re := fun n j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hexp_re : (Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))).re =
        Real.cos ((j : ℝ) / m * Real.pi) := by
      rw [show Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ) =
        (((j : ℝ) / m * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    have hcos_le : δ ≤ Real.cos ((j : ℝ) / m * Real.pi) := by
      dsimp [δ]; rw [← Real.cos_abs ((j : ℝ) / m * Real.pi)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos]) ?_
      have habs_j : |(j : ℝ)| ≤ (k_lim : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
      rw [abs_mul, abs_div, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < m)]
      gcongr
    have hn_ge : 1 ≤ (n : ℝ) ^ (1 / (m : ℝ)) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr n.pos) (by positivity)
    rw [show (w₁ n j).re = (n : ℝ) ^ (1 / (m : ℝ)) * (2 ^ ((1 - (m : ℝ)) / m) * β) *
        Real.cos ((j : ℝ) / m * Real.pi) by
      dsimp [w₁]; rw [Complex.re_ofReal_mul, hexp_re, mul_assoc]]
    calc c₁ = 1 * (2 ^ ((1 - (m : ℝ)) / m) * β * δ) := (one_mul _).symm
      _ ≤ (n : ℝ) ^ (1 / (m : ℝ)) * (2 ^ ((1 - (m : ℝ)) / m) * β *
            Real.cos ((j : ℝ) / m * Real.pi)) :=
          mul_le_mul hn_ge (mul_le_mul_of_nonneg_left hcos_le (by positivity)) (by positivity)
            (by positivity)
      _ = _ := by ring
  have hexp_ge : ∀ (n : ℕ+) (j : ℤ), j ∈ Finset.Icc (-(k_lim : ℤ)) (k_lim : ℤ) →
      Real.exp (2 * c₁) - 1 ≤ ‖Complex.exp (2 * w₁ n j) - 1‖ := fun n j hj ↦ by
    have hnorm : Real.exp (2 * c₁) ≤ ‖Complex.exp (2 * w₁ n j)‖ := by
      rw [Complex.norm_exp, show (2 * w₁ n j).re = 2 * (w₁ n j).re by simp]
      exact Real.exp_le_exp.mpr (by linarith [hw₁_re n j hj])
    linarith [norm_sub_norm_le (Complex.exp (2 * w₁ n j)) 1, norm_one (α := ℂ)]
  have hc₁_exp : 0 < Real.exp (2 * c₁) - 1 := by rw [sub_pos, Real.one_lt_exp_iff]; linarith
  have hsumm_exp₁ : ∀ j ∈ Finset.Icc (-(k_lim : ℤ)) (k_lim : ℤ),
      Summable (fun n : ℕ+ ↦ 1 / ((n : ℂ) ^ (2 * N + 1) * (Complex.exp (2 * w₁ n j) - 1))) :=
    fun j hj ↦ by
      refine Summable.of_norm_bounded ((summable_pnat_inv_pow_real
        (by omega : 1 < 2 * N + 1)).mul_left (Real.exp (2 * c₁) - 1)⁻¹) fun n ↦ ?_
      rw [norm_div, norm_one, norm_mul, norm_pow, Complex.norm_natCast, one_div, one_div, mul_inv,
        mul_comm ((n : ℝ) ^ (2 * N + 1))⁻¹]
      have hn_nn : (0 : ℝ) ≤ ((n : ℝ) ^ (2 * N + 1))⁻¹ := by positivity
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₁_exp (hexp_ge n j hj)) hn_nn
  have hsumm_p₁ : Summable (fun n : ℕ+ ↦ (1 : ℂ) / (n : ℂ) ^ (2 * N + 1)) :=
    (Complex.ofRealCLM.summable (summable_pnat_inv_pow_real (by omega : 1 < 2 * N + 1))).congr
      fun _ ↦ by simp [one_div]
  have hsumm_coth₁ : ∀ j ∈ Finset.Icc (-(k_lim : ℤ)) (k_lim : ℤ),
      Summable (fun n : ℕ+ ↦ (-1 : ℂ) ^ j * (Complex.coth (w₁ n j) / (n : ℂ) ^ (2 * N + 1))) :=
    fun j hj ↦ ((hsumm_p₁.add ((hsumm_exp₁ j hj).mul_left 2)).mul_left ((-1 : ℂ) ^ j)).congr
      fun n ↦ by
        have hexp_ne : Complex.exp (2 * w₁ n j) - 1 ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le hc₁_exp (hexp_ge n j hj))
        rw [coth_eq_one_add_two_div (lt_of_lt_of_le hc₁_pos (hw₁_re n j hj))]
        field_simp [Nat.cast_ne_zero.mpr n.ne_zero, hexp_ne]
  have harg : ∀ (n : ℕ+) (j : ℤ), (Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (B / A) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)) = w₁ n j := fun n j ↦ by
    dsimp [w₁]
    rw [show (Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (B / A) ^ (1 / (m : ℝ)) : ℝ) : ℂ) =
        (((n : ℝ) ^ (1 / (m : ℝ)) * (Real.pi * Real.sqrt (B / A) ^ (1 / (m : ℝ))) : ℝ) : ℂ) by
      push_cast; ring, hrel2]
  simp_rw [harg, hk_cast, ← h2w₁]
  rw [show ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
        ∑ j ∈ Finset.Icc (-(k_lim : ℤ)) (k_lim : ℤ), (-1 : ℂ) ^ j * Complex.coth (w₁ n j) =
      ∑ j ∈ Finset.Icc (-(k_lim : ℤ)) (k_lim : ℤ),
        ∑' n : ℕ+, (-1 : ℂ) ^ j * (Complex.coth (w₁ n j) / (n : ℂ) ^ (2 * N + 1)) by
    rw [← Summable.tsum_finsetSum hsumm_coth₁]
    exact tsum_congr fun n ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  have hsplit_j : ∀ j ∈ Finset.Icc (-(k_lim : ℤ)) (k_lim : ℤ),
      ∑' n : ℕ+, (-1 : ℂ) ^ j * (Complex.coth (w₁ n j) / (n : ℂ) ^ (2 * N + 1)) =
        (-1 : ℂ) ^ j * riemannZeta (2 * (N : ℂ) + 1) +
          2 * ((-1 : ℂ) ^ j * ∑' n : ℕ+,
            1 / ((n : ℂ) ^ (2 * N + 1) * (Complex.exp (2 * w₁ n j) - 1))) := fun j hj ↦ by
    rw [tsum_mul_left]
    have hterm_n : ∀ n : ℕ+, Complex.coth (w₁ n j) / (n : ℂ) ^ (2 * N + 1) =
        1 / (n : ℂ) ^ (2 * N + 1) +
          2 * (1 / ((n : ℂ) ^ (2 * N + 1) * (Complex.exp (2 * w₁ n j) - 1))) := fun n ↦ by
      have hexp_ne : Complex.exp (2 * w₁ n j) - 1 ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hc₁_exp (hexp_ge n j hj))
      rw [coth_eq_one_add_two_div (lt_of_lt_of_le hc₁_pos (hw₁_re n j hj))]
      field_simp [Nat.cast_ne_zero.mpr n.ne_zero, hexp_ne]
    simp_rw [hterm_n]
    rw [hsumm_p₁.tsum_add ((hsumm_exp₁ j hj).mul_left 2), tsum_mul_left,
      pnat_zeta_eq (by omega : 1 < 2 * N + 1)]
    push_cast; ring
  rw [Finset.sum_congr rfl hsplit_j, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_Icc_neg_one_zpow k_lim, ← Finset.mul_sum]

private lemma dixit_maji_S3_eval {m N : ℕ} (hm : 3 ≤ m) (hN : 1 ≤ N) {α A B : ℝ} (hα : 0 < α)
    (hrel1 : Real.pi * Real.sqrt (A / B) = 2 ^ (m - 1) * α) :
    ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * m * N + 1)) *
        (Real.coth (Real.pi * Real.sqrt (A / B) * (n : ℝ) ^ m) : ℂ) =
      riemannZeta (2 * (m : ℂ) * N + 1) +
        2 * ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * m * N + 1) *
          (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1)) := by
  have hu₃_2 : ∀ n : ℕ+, 2 * (2 ^ (m - 1) * α * (n : ℝ) ^ m) = (2 * (n : ℝ)) ^ m * α := fun n ↦ by
    rw [mul_pow, show 2 * (2 ^ (m - 1) * α * (n : ℝ) ^ m) =
      (2 * 2 ^ (m - 1)) * (n : ℝ) ^ m * α by ring, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hc₃_exp : 0 < Real.exp (2 * (2 ^ (m - 1) * α)) - 1 := by
    rw [sub_pos, Real.one_lt_exp_iff]; positivity
  have hsumm_exp₃ : Summable (fun n : ℕ+ ↦ 1 / ((n : ℂ) ^ (2 * m * N + 1) *
      (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1))) := by
    refine Summable.of_norm_bounded ((summable_pnat_inv_pow_real
      (by nlinarith : 1 < 2 * m * N + 1)).mul_left (Real.exp (2 * (2 ^ (m - 1) * α)) - 1)⁻¹)
      fun n ↦ ?_
    have hexp_pos : 0 < Real.exp ((2 * (n : ℝ)) ^ m * α) - 1 := by
      rw [sub_pos, Real.one_lt_exp_iff]; positivity
    have hge : Real.exp (2 * (2 ^ (m - 1) * α)) - 1 ≤ Real.exp ((2 * (n : ℝ)) ^ m * α) - 1 := by
      rw [← hu₃_2 n]
      have : 2 ^ (m - 1) * α ≤ 2 ^ (m - 1) * α * (n : ℝ) ^ m :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Nat.one_le_cast.mpr n.pos))
      gcongr
    rw [norm_div, norm_one, norm_mul, norm_pow, Complex.norm_natCast,
      show Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1 =
        ((Real.exp ((2 * (n : ℝ)) ^ m * α) - 1 : ℝ) : ℂ) by
        rw [← Complex.ofReal_exp]; push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hexp_pos, one_div, one_div, mul_inv,
      mul_comm ((n : ℝ) ^ (2 * m * N + 1))⁻¹]
    have hn_nn : (0 : ℝ) ≤ ((n : ℝ) ^ (2 * m * N + 1))⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₃_exp hge) hn_nn
  have hsumm_p₃ : Summable (fun n : ℕ+ ↦ (1 : ℂ) / (n : ℂ) ^ (2 * m * N + 1)) :=
    (Complex.ofRealCLM.summable
      (summable_pnat_inv_pow_real (by nlinarith : 1 < 2 * m * N + 1))).congr fun _ ↦ by
      simp [one_div]
  have hterm : ∀ n : ℕ+, (1 / (n : ℂ) ^ (2 * m * N + 1)) *
        (Real.coth (Real.pi * Real.sqrt (A / B) * (n : ℝ) ^ m) : ℂ) =
      1 / (n : ℂ) ^ (2 * m * N + 1) + 2 * (1 / ((n : ℂ) ^ (2 * m * N + 1) *
        (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1))) := fun n ↦ by
    have hexp_ne : Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1 ≠ 0 := by
      intro h0; have hre := congrArg Complex.re h0
      rw [← Complex.ofReal_exp, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
        Complex.zero_re] at hre
      linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < (2 * (n : ℝ)) ^ m * α)]
    rw [hrel1, ← Complex.coth_ofReal,
      coth_eq_one_add_two_div (by rw [Complex.ofReal_re]; positivity),
      show (2 : ℂ) * ((2 ^ (m - 1) * α * (n : ℝ) ^ m : ℝ) : ℂ) =
        (((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ) by exact_mod_cast hu₃_2 n]
    field_simp [Nat.cast_ne_zero.mpr n.ne_zero, hexp_ne]
  simp_rw [hterm]
  rw [hsumm_p₃.tsum_add (hsumm_exp₃.mul_left 2), tsum_mul_left,
    pnat_zeta_eq (by nlinarith : 1 < 2 * m * N + 1)]
  push_cast; rfl

/-- Repaired Remark 3.13 (`eq:Atul`, lines 937-952 of `arXiv:2107.06457`), requiring `3 ≤ m` odd,
the corrected parameter condition `α * β ^ m = π ^ (m + 1)`, and `-(-1) ^ (N + (m + 1) / 2)` on
the Bernoulli sum (note `⌊N + (m + 1) / (2m)⌋ = N` for `m ≥ 3`). -/
theorem dixit_maji_rem {m : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hαβ : α * β ^ m = Real.pi ^ (m + 1)) {N : ℕ} (hN : 1 ≤ N) :
    ((α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ (-(N : ℤ)) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (m : ℂ) * N + 1) +
          ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * m * N + 1) *
            (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1))) =
      (-((β ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ)) ^ (-(N : ℤ)) *
          ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) *
          ((1 / 2 : ℂ) * riemannZeta (2 * (N : ℂ) + 1) +
            (-1 : ℂ) ^ ((m + 3) / 2) *
              ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
                (-1 : ℂ) ^ j * ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * N + 1) *
                  (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (m : ℝ)) * β : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (m : ℂ))) - 1))) -
        (-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
          ∑ j ∈ Finset.Icc 0 N,
            (-1 : ℂ) ^ j * ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
              ((bernoulli (2 * m * (N - j) + m + 1) : ℂ) /
                ((2 * m * (N - j) + m + 1).factorial : ℂ)) *
              ((α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) *
              ((β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1)) : ℝ) : ℂ) := by
  have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let A₀ : ℝ := α ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))
  let A : ℝ := 2 ^ (2 * (m - 1)) * A₀
  let B : ℝ := β ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))
  have hA₀_pos : 0 < A₀ := by positivity
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  obtain ⟨hrel1, hrel2, hrel3⟩ := dixit_maji_param_relations hm hα hβ hαβ
  have hconv := dixit_multisection_convolution hm hm_odd hA_pos hB_pos hN
  have hS1_eval := dixit_maji_S1_eval hm hm_odd hN hβ hrel2
  have hS3_eval := dixit_maji_S3_eval hm hN hα hrel1
  let k_lim : ℕ := (m - 1) / 2
  have hk_cast : ((m : ℤ) - 1) / 2 = (k_lim : ℤ) := by dsimp [k_lim]; omega
  let C₃ : ℂ := (-(B : ℂ)) ^ (N + 1) * (2 : ℂ) ^ (m - 1) * (α : ℂ) * (A₀ : ℂ) ^ N
  have hC₃_ne : C₃ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hB_pos.ne')))
    (pow_ne_zero _ two_ne_zero)) (Complex.ofReal_ne_zero.mpr hα.ne'))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hA₀_pos.ne'))
  have hT3_eq :
      (-(B : ℂ)) ^ (N + 1) * ((Real.pi : ℂ) / 2) * (Real.sqrt (A / B) : ℂ) *
          ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * m * N + 1)) *
            (Real.coth (Real.pi * Real.sqrt (A / B) * (n : ℝ) ^ m) : ℂ) =
        C₃ * ((A₀ : ℂ) ^ (-(N : ℤ)) * ((1 / 2 : ℂ) * riemannZeta (2 * (m : ℂ) * N + 1) +
          ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * m * N + 1) *
            (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1)))) := by
    rw [hS3_eval]
    have hpi_c : (Real.pi : ℂ) * (Real.sqrt (A / B) : ℂ) = (2 : ℂ) ^ (m - 1) * (α : ℂ) := by
      simpa [A, B] using congrArg ((↑) : ℝ → ℂ) hrel1
    have hA₀_inv : (A₀ : ℂ) ^ N * (A₀ : ℂ) ^ (-(N : ℤ)) = 1 := by
      rw [← zpow_natCast (A₀ : ℂ), ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hA₀_pos.ne'),
        add_neg_cancel, zpow_zero]
    rw [show (-(B : ℂ)) ^ (N + 1) * ((Real.pi : ℂ) / 2) * (Real.sqrt (A / B) : ℂ) *
          (riemannZeta (2 * (m : ℂ) * N + 1) + 2 * ∑' n : ℕ+, _) =
        (-(B : ℂ)) ^ (N + 1) * ((Real.pi : ℂ) * (Real.sqrt (A / B) : ℂ)) *
          ((1 / 2 : ℂ) * riemannZeta (2 * (m : ℂ) * N + 1) + ∑' n : ℕ+, _) by ring,
      hpi_c]
    dsimp [C₃]
    linear_combination -((-(B : ℂ)) ^ (N + 1) * (2 : ℂ) ^ (m - 1) * (α : ℂ) *
      ((1 / 2 : ℂ) * riemannZeta (2 * (m : ℂ) * N + 1) +
        ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * m * N + 1) *
          (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1)))) * hA₀_inv
  have hT1_eq :
      (-1 : ℂ) ^ ((m + 1) / 2) * (A : ℂ) ^ (N + 1) * ((Real.pi : ℂ) / (2 * (m : ℂ))) *
          (Real.sqrt (B / A) : ℂ) *
          ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
            ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
              (-1 : ℂ) ^ j * Complex.coth ((Real.pi : ℂ) * (((n : ℝ) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                ((Real.sqrt (B / A) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ))) =
        C₃ * ((-(B : ℂ)) ^ (-(N : ℤ)) * ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) *
          ((1 / 2 : ℂ) * riemannZeta (2 * (N : ℂ) + 1) +
            (-1 : ℂ) ^ ((m + 3) / 2) *
              ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
                (-1 : ℂ) ^ j * ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * N + 1) *
                  (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (m : ℝ)) * β : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (m : ℂ))) - 1)))) := by
    rw [hS1_eval]
    have hBA_fac : (2 : ℂ) ^ (m - 1) * ((Real.pi : ℂ) * (A₀ : ℂ) * (Real.sqrt (B / A) : ℂ)) =
        (α : ℂ) * (B : ℂ) := by
      have hid_r : 2 ^ (m - 1) * (Real.pi * A₀ * Real.sqrt (B / A)) = α * B := by
        have hA_c : A = (2 ^ (m - 1)) ^ 2 * A₀ := by dsimp [A]; rw [← pow_mul, mul_comm 2 (m - 1)]
        have hsq_A : 2 ^ (m - 1) * Real.sqrt (B / A) = Real.sqrt (B / A₀) := by
          rw [hA_c, div_mul_eq_div_div_swap, Real.sqrt_div (by positivity),
            Real.sqrt_sq (by positivity), mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
        have hA₀_sq : A₀ * Real.sqrt (B / A₀) = Real.sqrt (A₀ * B) := by
          rw [Real.sqrt_div hB_pos.le, Real.sqrt_mul hA₀_pos.le]
          field_simp [(Real.sqrt_pos.mpr hA₀_pos).ne']; rw [Real.sq_sqrt hA₀_pos.le]
        rw [show 2 ^ (m - 1) * (Real.pi * A₀ * Real.sqrt (B / A)) =
          Real.pi * (A₀ * (2 ^ (m - 1) * Real.sqrt (B / A))) by ring, hsq_A, hA₀_sq, hrel3]
      simpa [A₀, A, B] using congrArg ((↑) : ℝ → ℂ) hid_r
    have hB_inv : (-(B : ℂ)) ^ (N + 1) * (-(B : ℂ)) ^ (-(N : ℤ)) = -(B : ℂ) := by
      rw [← zpow_natCast (-(B : ℂ)), ← zpow_add₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
        hB_pos.ne')), show ((N + 1 : ℕ) : ℤ) + -(N : ℤ) = 1 by omega, zpow_one]
    have hsign_prod : (-1 : ℂ) ^ ((m + 1) / 2) * (-1 : ℂ) ^ k_lim = -1 := by
      have hsum_k : (m + 1) / 2 + k_lim = m := by obtain ⟨t, _⟩ := hm_odd; dsimp [k_lim]; omega
      rw [← pow_add, hsum_k]; exact hm_odd.neg_one_pow
    have hsign_prod2 : (-1 : ℂ) ^ ((m + 1) / 2) = -((-1 : ℂ) ^ ((m + 3) / 2)) := by
      rw [show (m + 3) / 2 = (m + 1) / 2 + 1 by omega, pow_succ']; ring
    have h2_pow : (2 : ℂ) ^ (2 * (m - 1) * (N + 1)) =
        (2 : ℂ) ^ (m - 1) * (2 : ℂ) ^ (m - 1) * (2 : ℂ) ^ (2 * N * (m - 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have hA_split : (A : ℂ) ^ (N + 1) =
        (2 : ℂ) ^ (2 * (m - 1) * (N + 1)) * (A₀ : ℂ) ^ N * (A₀ : ℂ) := by
      dsimp [A]; push_cast; rw [mul_pow, ← pow_mul, pow_succ]; ring
    have hpref :
        (-1 : ℂ) ^ ((m + 1) / 2) * (A : ℂ) ^ (N + 1) * ((Real.pi : ℂ) / (2 * (m : ℂ))) *
            (Real.sqrt (B / A) : ℂ) =
          (-1 : ℂ) ^ ((m + 1) / 2) * (-(C₃ * (-(B : ℂ)) ^ (-(N : ℤ)) *
            ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) / 2)) := by
      rw [hA_split, h2_pow, show (-1 : ℂ) ^ ((m + 1) / 2) * ((2 : ℂ) ^ (m - 1) *
          (2 : ℂ) ^ (m - 1) * (2 : ℂ) ^ (2 * N * (m - 1)) * (A₀ : ℂ) ^ N * (A₀ : ℂ)) *
          ((Real.pi : ℂ) / (2 * (m : ℂ))) * (Real.sqrt (B / A) : ℂ) =
        (-1 : ℂ) ^ ((m + 1) / 2) * (2 : ℂ) ^ (m - 1) * (2 : ℂ) ^ (2 * N * (m - 1)) *
          (A₀ : ℂ) ^ N * ((2 : ℂ) ^ (m - 1) * ((Real.pi : ℂ) * (A₀ : ℂ) *
            (Real.sqrt (B / A) : ℂ))) / (2 * (m : ℂ)) by ring, hBA_fac]
      dsimp [C₃]
      rw [show (-(B : ℂ)) ^ (N + 1) * (2 : ℂ) ^ (m - 1) * (α : ℂ) * (A₀ : ℂ) ^ N *
          (-(B : ℂ)) ^ (-(N : ℤ)) =
        ((-(B : ℂ)) ^ (N + 1) * (-(B : ℂ)) ^ (-(N : ℤ))) * (2 : ℂ) ^ (m - 1) *
          (α : ℂ) * (A₀ : ℂ) ^ N by ring, hB_inv]
      field_simp [hm_c, two_ne_zero]
    rw [hpref, mul_add]
    have ht_a : (-1 : ℂ) ^ ((m + 1) / 2) * (-(C₃ * (-(B : ℂ)) ^ (-(N : ℤ)) *
        ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) / 2)) *
        ((-1 : ℂ) ^ k_lim * riemannZeta (2 * (N : ℂ) + 1)) =
      C₃ * ((-(B : ℂ)) ^ (-(N : ℤ)) * ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (N : ℂ) + 1))) := by
      linear_combination -(C₃ * (-(B : ℂ)) ^ (-(N : ℤ)) *
        ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) / 2 * riemannZeta (2 * (N : ℂ) + 1)) * hsign_prod
    have ht_b (S : ℂ) : (-1 : ℂ) ^ ((m + 1) / 2) * (-(C₃ * (-(B : ℂ)) ^ (-(N : ℤ)) *
        ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) / 2)) * (2 * S) =
      C₃ * ((-(B : ℂ)) ^ (-(N : ℤ)) * ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) *
        ((-1 : ℂ) ^ ((m + 3) / 2) * S)) := by
      linear_combination -(C₃ * (-(B : ℂ)) ^ (-(N : ℤ)) *
        ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) * S) * hsign_prod2
    rw [ht_a, ht_b, hk_cast]; ring
  let S_lhs : ℕ → ℂ := fun k ↦ (A : ℂ) ^ k * (-(B : ℂ)) ^ (N + 1 - k) *
    riemannZeta (2 * (k : ℂ)) * riemannZeta (2 * (m : ℂ) * ((N : ℂ) - k) + m + 1)
  have hS_lhs_sub : ∑ k ∈ Finset.Icc 1 N, S_lhs k -
      ((-(B : ℂ)) ^ (N + 1) / 2) * riemannZeta (2 * (m : ℂ) * N + m + 1) =
      ∑ k ∈ Finset.Icc 0 N, S_lhs k := by
    have h0 : S_lhs 0 =
        -(((-(B : ℂ)) ^ (N + 1) / 2) * riemannZeta (2 * (m : ℂ) * N + m + 1)) := by
      dsimp [S_lhs]; simp [riemannZeta_zero]; ring
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 0 ≤ N),
      show Finset.Ioc 0 N = Finset.Icc 1 N from rfl, h0]; ring
  have hBern_term : ∀ j ∈ Finset.Icc 0 N, S_lhs j =
      C₃ * ((-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
        ((-1 : ℂ) ^ j * ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((bernoulli (2 * m * (N - j) + m + 1) : ℂ) /
            ((2 * m * (N - j) + m + 1).factorial : ℂ)) *
          ((α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) *
          ((β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1)) : ℝ) : ℂ))) := by
    intro j hj
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    let s : ℕ := m * (N - j) + (m + 1) / 2
    have hm1_div : 2 * ((m + 1) / 2) = m + 1 := by obtain ⟨t, _⟩ := hm_odd; omega
    have hs_nat : 2 * s = 2 * m * (N - j) + m + 1 := by
      dsimp [s]; rw [mul_add, ← mul_assoc, hm1_div, add_assoc]
    have hs_eq : 2 * (m : ℂ) * ((N : ℂ) - j) + m + 1 = 2 * (s : ℂ) := by
      dsimp [s]; push_cast [Nat.cast_sub hjN]
      rw [mul_add, ← mul_assoc, show ((2 : ℂ) * (((m + 1) / 2 : ℕ) : ℂ)) = (m : ℂ) + 1 by
        exact_mod_cast hm1_div]; ring
    dsimp [S_lhs]
    rw [hs_eq, riemannZeta_two_mul_nat' (k := j), riemannZeta_two_mul_nat' (k := s)]
    have hr_pow : A₀ ^ j * B ^ (N + 1 - j) * Real.pi ^ (2 * j + 2 * s) =
        (B ^ (N + 1) * α * A₀ ^ N) * (α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1)) *
          β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1))) := by
      apply real_eq_of_pow_eq (by positivity) (by positivity) (by omega : m + 1 ≠ 0)
      have hA₀_t : ∀ t : ℕ, (A₀ ^ t) ^ (m + 1) = α ^ (2 * m * t) := fun t ↦ by
        dsimp [A₀]; rw [pow_right_comm, show (α ^ (2 * (m : ℝ) / ((m : ℝ) + 1))) ^ (m + 1) =
          α ^ (2 * m) by simpa [Nat.cast_mul] using rpow_nat_div_add_one_pow hα.le m (2 * m),
          ← pow_mul]
      have hB_t : ∀ t : ℕ, (B ^ t) ^ (m + 1) = β ^ (2 * m * t) := fun t ↦ by
        dsimp [B]; rw [pow_right_comm, show (β ^ (2 * (m : ℝ) / ((m : ℝ) + 1))) ^ (m + 1) =
          β ^ (2 * m) by simpa [Nat.cast_mul] using rpow_nat_div_add_one_pow hβ.le m (2 * m),
          ← pow_mul]
      have hα_j : (α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1))) ^ (m + 1) = α ^ (2 * j) := by
        simpa [Nat.cast_mul] using rpow_nat_div_add_one_pow hα.le m (2 * j)
      have hβ_j : (β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1))) ^ (m + 1) =
          β ^ (m * (m + 1) + 2 * m ^ 2 * (N - j)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le,
          show ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1)) * ((m + 1 : ℕ) : ℝ) =
            ((m * (m + 1) + 2 * m ^ 2 * (N - j) : ℕ) : ℝ) by
            push_cast [Nat.cast_sub hjN]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity],
          Real.rpow_natCast]
      have hpi_exp : (Real.pi ^ (2 * j + 2 * s)) ^ (m + 1) = (α * β ^ m) ^ (2 * j + 2 * s) := by
        rw [← pow_mul, mul_comm, pow_mul, ← hαβ]
      rw [mul_pow, mul_pow, hA₀_t j, hB_t (N + 1 - j), hpi_exp,
        mul_pow (B ^ (N + 1) * α * A₀ ^ N), mul_pow (B ^ (N + 1) * α), mul_pow (B ^ (N + 1)),
        mul_pow (α ^ _), hB_t (N + 1), hA₀_t N, hα_j, hβ_j, mul_pow, ← pow_mul β]
      have hα_eq : 2 * m * j + (2 * j + 2 * s) = (m + 1) + 2 * m * N + 2 * j := by
        zify [hjN, hs_nat]; linarith
      have hβ_eq : 2 * m * (N + 1 - j) + m * (2 * j + 2 * s) =
          2 * m * (N + 1) + (m * (m + 1) + 2 * m ^ 2 * (N - j)) := by
        zify [hjN, hs_nat, show j ≤ N + 1 by omega]; ring
      rw [show α ^ (2 * m * j) * β ^ (2 * m * (N + 1 - j)) *
            (α ^ (2 * j + 2 * s) * β ^ (m * (2 * j + 2 * s))) =
          α ^ (2 * m * j + (2 * j + 2 * s)) * β ^ (2 * m * (N + 1 - j) + m * (2 * j + 2 * s)) by
          rw [pow_add, pow_add]; ring,
        show β ^ (2 * m * (N + 1)) * α ^ (m + 1) * α ^ (2 * m * N) *
            (α ^ (2 * j) * β ^ (m * (m + 1) + 2 * m ^ 2 * (N - j))) =
          α ^ ((m + 1) + 2 * m * N + 2 * j) *
            β ^ (2 * m * (N + 1) + (m * (m + 1) + 2 * m ^ 2 * (N - j))) by
          rw [pow_add, pow_add, pow_add]; ring,
        hα_eq, hβ_eq]
    have hr_pow_c : (A₀ : ℂ) ^ j * (B : ℂ) ^ (N + 1 - j) * (Real.pi : ℂ) ^ (2 * j + 2 * s) =
        ((B : ℂ) ^ (N + 1) * (α : ℂ) * (A₀ : ℂ) ^ N) *
          (((α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) *
            ((β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1)) : ℝ) : ℂ)) := by
      simpa [A₀, B] using congrArg ((↑) : ℝ → ℂ) hr_pow
    have hsign_eq : (-1 : ℂ) ^ (N + 1 - j) * (-1 : ℂ) ^ (j + 1) * (-1 : ℂ) ^ (s + 1) =
        (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + (m + 1) / 2) * (-1 : ℂ) ^ j := by
      have hm_nat : m = 2 * k_lim + 1 := by obtain ⟨t, _⟩ := hm_odd; dsimp [k_lim]; omega
      have hexp_eq : (N + 1 - j) + (j + 1) + (s + 1) + 2 * j =
          (N + 1) + (N + (m + 1) / 2) + j + 2 * (k_lim * (N - j) + 1) := by
        dsimp [s]; rw [hm_nat, add_mul, one_mul, mul_assoc 2 k_lim]; omega
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      calc (-1 : ℂ) ^ ((N + 1 - j) + (j + 1) + (s + 1))
          = (-1 : ℂ) ^ ((N + 1 - j) + (j + 1) + (s + 1)) * ((-1 : ℂ) ^ 2) ^ j := by norm_num
        _ = (-1 : ℂ) ^ ((N + 1 - j) + (j + 1) + (s + 1) + 2 * j) := by
            rw [← pow_mul, ← pow_add]
        _ = (-1 : ℂ) ^ ((N + 1) + (N + (m + 1) / 2) + j + 2 * (k_lim * (N - j) + 1)) := by
            rw [hexp_eq]
        _ = (-1 : ℂ) ^ ((N + 1) + (N + (m + 1) / 2) + j) *
              ((-1 : ℂ) ^ 2) ^ (k_lim * (N - j) + 1) := by rw [pow_add, pow_mul]
        _ = (-1 : ℂ) ^ ((N + 1) + (N + (m + 1) / 2) + j) := by norm_num
    have h2_eq : ((2 : ℂ) ^ (2 * (m - 1))) ^ j * ((2 : ℂ) ^ (2 * (j : ℤ) - 1) *
        (2 : ℂ) ^ (2 * (s : ℤ) - 1)) = (2 : ℂ) ^ (m - 1) * (2 : ℂ) ^ (2 * m * N) := by
      have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub (by omega)
      have hNj : ((N - j : ℕ) : ℤ) = (N : ℤ) - (j : ℤ) := Int.ofNat_sub hjN
      have hs_z : 2 * (s : ℤ) = 2 * (m : ℤ) * ((N : ℤ) - (j : ℤ)) + (m : ℤ) + 1 := by
        have h := congrArg ((↑) : ℕ → ℤ) hs_nat
        push_cast [hNj] at h; exact h
      rw [← pow_mul, ← zpow_natCast (2 : ℂ), ← zpow_natCast (2 : ℂ), ← zpow_natCast (2 : ℂ),
        ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      congr 1; push_cast [hm1]; linear_combination hs_z
    rw [show (A : ℂ) ^ j = ((2 : ℂ) ^ (2 * (m - 1))) ^ j * (A₀ : ℂ) ^ j by
        dsimp [A]; push_cast; rw [mul_pow],
      neg_pow (B : ℂ) (N + 1 - j)]
    dsimp [C₃]; rw [neg_pow (B : ℂ) (N + 1)]
    have hdiv_num :
        (((2 : ℂ) ^ (2 * (m - 1))) ^ j * (A₀ : ℂ) ^ j) *
            ((-1 : ℂ) ^ (N + 1 - j) * (B : ℂ) ^ (N + 1 - j)) *
          ((-1 : ℂ) ^ (j + 1) * (2 : ℂ) ^ (2 * (j : ℤ) - 1) * (Real.pi : ℂ) ^ (2 * j) *
            (bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
          ((-1 : ℂ) ^ (s + 1) * (2 : ℂ) ^ (2 * (s : ℤ) - 1) * (Real.pi : ℂ) ^ (2 * s) *
            (bernoulli (2 * s) : ℂ) / ((2 * s).factorial : ℂ)) =
          (((-1 : ℂ) ^ (N + 1 - j) * (-1 : ℂ) ^ (j + 1) * (-1 : ℂ) ^ (s + 1)) *
            (((2 : ℂ) ^ (2 * (m - 1))) ^ j *
              ((2 : ℂ) ^ (2 * (j : ℤ) - 1) * (2 : ℂ) ^ (2 * (s : ℤ) - 1))) *
            ((A₀ : ℂ) ^ j * (B : ℂ) ^ (N + 1 - j) *
              ((Real.pi : ℂ) ^ (2 * j) * (Real.pi : ℂ) ^ (2 * s))) *
            (((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
              ((bernoulli (2 * s) : ℂ) / ((2 * s).factorial : ℂ)))) := by ring
    rw [hdiv_num, ← pow_add (Real.pi : ℂ) (2 * j) (2 * s), hsign_eq, h2_eq, hr_pow_c, hs_nat]
    ring
  have hS_lhs_eq : ∑ k ∈ Finset.Icc 0 N, S_lhs k =
      C₃ * ((-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
        ∑ j ∈ Finset.Icc 0 N,
          (-1 : ℂ) ^ j * ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
            ((bernoulli (2 * m * (N - j) + m + 1) : ℂ) /
              ((2 * m * (N - j) + m + 1).factorial : ℂ)) *
            ((α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) *
            ((β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1)) : ℝ) : ℂ)) := by
    rw [Finset.sum_congr rfl hBern_term, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
  have hcomb : C₃ * ((A₀ : ℂ) ^ (-(N : ℤ)) *
        ((1 / 2 : ℂ) * riemannZeta (2 * (m : ℂ) * N + 1) +
          ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * m * N + 1) *
            (Complex.exp ((((2 * (n : ℝ)) ^ m * α : ℝ) : ℂ)) - 1)))) =
      C₃ * ((-(B : ℂ)) ^ (-(N : ℤ)) * ((2 : ℂ) ^ (2 * N * (m - 1)) / (m : ℂ)) *
          ((1 / 2 : ℂ) * riemannZeta (2 * (N : ℂ) + 1) +
            (-1 : ℂ) ^ ((m + 3) / 2) *
              ∑ j ∈ Finset.Icc (-(((m : ℤ) - 1) / 2)) (((m : ℤ) - 1) / 2),
                (-1 : ℂ) ^ j * ∑' n : ℕ+, 1 / ((n : ℂ) ^ (2 * N + 1) *
                  (Complex.exp ((((2 * (n : ℝ)) ^ (1 / (m : ℝ)) * β : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / (m : ℂ))) - 1))) -
        (-1 : ℂ) ^ (N + (m + 1) / 2) * (2 : ℂ) ^ (2 * m * N) *
          ∑ j ∈ Finset.Icc 0 N,
            (-1 : ℂ) ^ j * ((bernoulli (2 * j) : ℂ) / ((2 * j).factorial : ℂ)) *
              ((bernoulli (2 * m * (N - j) + m + 1) : ℂ) /
                ((2 * m * (N - j) + m + 1).factorial : ℂ)) *
              ((α ^ ((2 * (j : ℝ)) / ((m : ℝ) + 1)) : ℝ) : ℂ) *
              ((β ^ ((m : ℝ) + 2 * (m : ℝ) ^ 2 * ((N : ℝ) - j) / ((m : ℝ) + 1)) : ℝ) : ℂ)) := by
    rw [mul_sub, ← hS_lhs_eq, ← hS_lhs_sub]
    have hconv' : ∑ k ∈ Finset.Icc 1 N, S_lhs k = _ := hconv
    rw [hT1_eq, hT3_eq] at hconv'
    linear_combination hconv'
  simpa [A₀, B] using mul_left_cancel₀ hC₃_ne hcomb

end Papers.arxiv_2107_06457
