module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "An online bin-packing
   problem with an underlying ternary structure", arXiv:2109.03117 (2021-09-07),
   https://arxiv.org/abs/2109.03117. Original paper copyright (c) 2021 Helmut Prodinger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Expand

import PaperLib.Combinatorics.Analytic.LagrangeHermite
import PaperLib.NumberTheory.Zsqrtd.PellUnitHeight
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Cubic Algebraic Kernel for Ternary Bin-Packing Walks

Reusable algebraic and formal power series infrastructure for Helmut Prodinger's kernel-method
analysis of ternary online bin-packing walks (`arXiv:2109.03117`): Girard–Waring identities,
integer-exponent binomial series `(1 - X)^m`, the cubic Lagrange-inversion series `t(x)` and
Hermite–Lagrange coefficient extraction, the quadratic field `ℚ(√3)` with discriminant square root
`W`, conjugate roots `σ, τ`, rational root `U₁`, cubic kernel factorizations, and continuous
outer-series evaluation.

## Main declarations

* `Papers.arxiv_2109_03117.dickson_two_eq_sum`, `girardWaring_add_pow`,
  `girardWaring_add_pow_field`, `girardWaring_geomSum₂`, `girardWaring_sub_div`
* `Papers.arxiv_2109_03117.oneSubPow`, `oneSubPow_def`, `oneSubPow_add`,
  `oneSubPow_natCast`, `oneSubPow_neg_natCast`, `coeff_oneSubPow`, `coeff_oneSubPow_neg_natCast`
* `Papers.arxiv_2109_03117.cubicParam`, `cubicParam_def`, `cubicParam_eq_mul_inv_sq`,
  `cubicParam_defining_eq`, `coeff_cubicParam_eq_sub`, `coeff_cubicParam_of_pos`,
  `coeff_inv_one_sub_cubicParam`, `coeff_two_thirds_inv_one_sub_cubicParam`,
  `coeff_zero_inv_one_sub_cubicParam_ne_two_thirds`, `cubicHermite_coeff`
* `Papers.arxiv_2109_03117.SqrtThreeField`, `sqrtThree`, `cubicParamS`, `cubicDiscSqrt`,
  `cubicSigma`, `cubicTau`, `cubicBadRoot`, `one_sub_sigma_mul_one_sub_tau`,
  `firstKernel_factorization_rat`, `firstKernel_factorization_sqrtThree`,
  `dualKernel_factorization_sqrtThree`
* `Papers.arxiv_2109_03117.evalOuter`, `evalOuter_def`, `evalOuter_C`, `evalOuter_X`,
  `evalOuter_apply`, `coeff_evalOuter`, `continuous_evalOuter`

## Source correspondence

`main.tex` (`arXiv:2109.03117v1`): Section 2 (lines 189–248,
298–310, 316–323, 344–350) and Section 3 (lines 431–434, 463–469).

## Formalization notes

* Line 224 of `main.tex` states
  `\frac{1}{1 - t} = \sum_{k \ge 0} \frac{1}{2k + 1} \binom{3k}{k} \frac{2^{2k+1}}{3^{3k+1}}`,
  whose constant term on the right-hand side is `2 / 3`, whereas `(1 - t)⁻¹` has constant term
  `1 ≠ 2 / 3` (`coeff_zero_inv_one_sub_cubicParam_ne_two_thirds`). The right-hand series is
  `(2 / 3) * (1 - t)⁻¹ = U₁` (`coeff_two_thirds_inv_one_sub_cubicParam`).
-/

@[expose] public section

namespace Papers.arxiv_2109_03117

open scoped PowerSeries

/-! ### Girard–Waring Identities -/

section GirardWaring

/-- Explicit binomial expansion of the Dickson polynomial of the second kind. -/
theorem dickson_two_eq_sum {R : Type*} [CommRing R] (a : R) :
    ∀ m : ℕ, Polynomial.dickson 2 a m =
      ∑ k ∈ Finset.range (m / 2 + 1),
        Polynomial.C ((Nat.choose (m - k) k : R) * (-a) ^ k) * Polynomial.X ^ (m - 2 * k)
  | 0 => by simp; norm_num
  | 1 => by simp
  | m + 2 => by
    rw [Polynomial.dickson_add_two, dickson_two_eq_sum a (m + 1), dickson_two_eq_sum a m,
      show (m + 2) / 2 = m / 2 + 1 by omega]
    have hsum1 : Polynomial.X * ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
          Polynomial.C ((Nat.choose (m + 1 - k) k : R) * (-a) ^ k) *
            Polynomial.X ^ (m + 1 - 2 * k) = ∑ k ∈ Finset.range (m / 2 + 2),
          Polynomial.C ((Nat.choose (m + 1 - k) k : R) * (-a) ^ k) *
            Polynomial.X ^ (m + 2 - 2 * k) := by
      rw [Finset.mul_sum, show ∑ k ∈ Finset.range ((m + 1) / 2 + 1), Polynomial.X *
          (Polynomial.C ((Nat.choose (m + 1 - k) k : R) * (-a) ^ k) *
            Polynomial.X ^ (m + 1 - 2 * k)) = ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
          Polynomial.C ((Nat.choose (m + 1 - k) k : R) * (-a) ^ k) *
            Polynomial.X ^ (m + 2 - 2 * k) from Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [← mul_assoc, mul_comm Polynomial.X (Polynomial.C _),
          mul_assoc, ← pow_succ', show m + 1 - 2 * k + 1 = m + 2 - 2 * k by omega]]
      by_cases hlen : (m + 1) / 2 + 1 = m / 2 + 2
      · rw [hlen]
      · rw [show (m + 1) / 2 + 1 = m / 2 + 1 by omega, eq_comm,
          show m / 2 + 2 = (m / 2 + 1) + 1 by omega, Finset.sum_range_succ,
          Nat.choose_eq_zero_of_lt (by omega : m + 1 - (m / 2 + 1) < m / 2 + 1),
          Nat.cast_zero, zero_mul, Polynomial.C_0, zero_mul, add_zero]
    have hsum2 : -(Polynomial.C a * ∑ k ∈ Finset.range (m / 2 + 1),
          Polynomial.C ((Nat.choose (m - k) k : R) * (-a) ^ k) * Polynomial.X ^ (m - 2 * k)) =
        ∑ k ∈ Finset.range (m / 2 + 1), Polynomial.C ((Nat.choose (m - k) k : R) *
          (-a) ^ (k + 1)) * Polynomial.X ^ (m + 2 - 2 * (k + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← Polynomial.C_mul, ← neg_mul, ← Polynomial.C_neg,
        show -(a * ((Nat.choose (m - k) k : R) * (-a) ^ k)) =
          (Nat.choose (m - k) k : R) * (-a) ^ (k + 1) by ring,
        show m + 2 - 2 * (k + 1) = m - 2 * k by omega]
    rw [sub_eq_add_neg, hsum1, hsum2, show m / 2 + 1 + 1 = (m / 2 + 1) + 1 from rfl,
      Finset.sum_range_succ' _ (m / 2 + 1), Finset.sum_range_succ' _ (m / 2 + 1)]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      Polynomial.C_1, Nat.mul_zero]
    rw [add_right_comm, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [show m + 1 - (k + 1) = m - k by omega, show m + 2 - (k + 1) = m - k + 1 by omega,
      Nat.choose_succ_succ (m - k) k]; simp only [Nat.cast_add, add_mul, Polynomial.C_add]; ring

private lemma dicksonBinomCoeff_cast_alg {R : Type*} [CommRing R] [Algebra ℚ R]
    {m k : ℕ} (hm : 1 ≤ m) (hk : 2 * k ≤ m) :
    (Pell.dicksonBinomCoeff m k : R) =
      (Nat.choose (m - k) k : R) * algebraMap ℚ R ((m : ℚ) / ((m - k : ℕ) : ℚ)) := by
  have hQ : (Pell.dicksonBinomCoeff m k : ℚ) =
      (Nat.choose (m - k) k : ℚ) * ((m : ℚ) / ((m - k : ℕ) : ℚ)) := by
    cases k with
    | zero =>
      rw [Pell.dicksonBinomCoeff_zero_right hm, Nat.sub_zero, Nat.choose_zero_right,
        div_self (Nat.cast_ne_zero.mpr (by omega))]; norm_num
    | succ i =>
      rw [Pell.dicksonBinomCoeff_def]; simp only [hk, ↓reduceIte]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m - (i + 1) by omega)
      have hchooseQ : ((d + 1 : ℕ) : ℚ) * (Nat.choose d i : ℚ) =
          ((i + 1 : ℕ) : ℚ) * (Nat.choose (d + 1) (i + 1) : ℚ) := by
        exact_mod_cast (by linarith [Nat.add_one_mul_choose_eq d i] :
          (d + 1) * Nat.choose d i = (i + 1) * Nat.choose (d + 1) (i + 1))
      rw [mul_div_assoc', eq_div_iff (Nat.cast_ne_zero.mpr (by omega)),
        show m - (i + 1) = d + 1 by omega, show m - i - 2 = d by omega,
        show m = (d + 1) + (i + 1) by omega]
      push_cast at hchooseQ ⊢; linear_combination hchooseQ
  rw [show (Pell.dicksonBinomCoeff m k : R) = algebraMap ℚ R (Pell.dicksonBinomCoeff m k : ℚ)
    by simp, hQ, map_mul, map_natCast]

/-- **Girard–Waring power-sum identity** in any commutative `ℚ`-algebra `R` for `m ≥ 1`. -/
theorem girardWaring_add_pow {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R) {m : ℕ}
    (hm : 1 ≤ m) : x ^ m + y ^ m = ∑ k ∈ Finset.range (m / 2 + 1),
      (-1 : R) ^ k * (Nat.choose (m - k) k : R) *
        algebraMap ℚ R ((m : ℚ) / ((m - k : ℕ) : ℚ)) * (x * y) ^ k * (x + y) ^ (m - 2 * k) := by
  rw [← Polynomial.dickson_one_eval_add (rfl : x * y = x * y) m,
    Pell.dickson_one_eq_sum_dicksonBinomCoeff]
  simp only [← Polynomial.coe_evalRingHom (x + y), map_sum, map_mul, map_pow,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  rw [dicksonBinomCoeff_cast_alg hm (by omega), show -(x * y) = (-1 : R) * (x * y) by ring,
    mul_pow]; ring

/-- **Girard–Waring power-sum identity over fields of characteristic zero**. -/
theorem girardWaring_add_pow_field {K : Type*} [Field K] [CharZero K] (x y : K) {m : ℕ}
    (hm : 1 ≤ m) : x ^ m + y ^ m = ∑ k ∈ Finset.range (m / 2 + 1),
      (-1 : K) ^ k * (Nat.choose (m - k) k : K) * ((m : K) / ((m - k : ℕ) : K)) *
        (x * y) ^ k * (x + y) ^ (m - 2 * k) := by
  rw [girardWaring_add_pow x y hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [map_div₀, map_natCast]

/-- **Girard–Waring complete homogeneous symmetric sum identity** for `m ≥ 1`. -/
theorem girardWaring_geomSum₂ {R : Type*} [CommRing R] (x y : R) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i) = ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
      (-1 : R) ^ k * (Nat.choose (m - 1 - k) k : R) * (x * y) ^ k *
        (x + y) ^ (m - 1 - 2 * k) := by
  have hdick := Polynomial.dickson_two_eval_add (x := x) (y := y) (a := x * y) rfl (m - 1)
  rw [Nat.sub_add_cancel hm, dickson_two_eq_sum] at hdick; rw [← hdick]
  simp only [← Polynomial.coe_evalRingHom (x + y), map_sum, map_mul, map_pow,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show -(x * y) = (-1 : R) * (x * y) by ring, mul_pow]; ring

/-- **Girard–Waring difference-quotient identity** over a field `K` for `x ≠ y` and `m ≥ 1`. -/
theorem girardWaring_sub_div {K : Type*} [Field K] {x y : K} (hxy : x ≠ y) {m : ℕ} (hm : 1 ≤ m) :
    (x ^ m - y ^ m) / (x - y) = ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
      (-1 : K) ^ k * (Nat.choose (m - 1 - k) k : K) * (x * y) ^ k *
        (x + y) ^ (m - 1 - 2 * k) := by
  rw [← girardWaring_geomSum₂ x y hm, div_eq_iff (sub_ne_zero.mpr hxy), geom_sum₂_mul]

end GirardWaring

/-! ### Generalized `(1 - X)^m` Power Series -/

section OneSubPow

/-- Generalized binomial power series `(1 - X) ^ m ∈ ℚ⟦X⟧` for `m : ℤ`. -/
noncomputable def oneSubPow (m : ℤ) : PowerSeries ℚ :=
  PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℚ m)

/-- Definitional formula for `oneSubPow`. -/
theorem oneSubPow_def (m : ℤ) :
    oneSubPow m = PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℚ m) := rfl

@[simp] theorem oneSubPow_zero : oneSubPow 0 = 1 := by
  rw [oneSubPow_def, PowerSeries.binomialSeries_zero, map_one]

/-- Exponential law `oneSubPow (m + n) = oneSubPow m * oneSubPow n`. -/
theorem oneSubPow_add (m n : ℤ) : oneSubPow (m + n) = oneSubPow m * oneSubPow n := by
  rw [oneSubPow_def, PowerSeries.binomialSeries_add, map_mul, ← oneSubPow_def, ← oneSubPow_def]

/-- For natural exponents `d : ℕ`, `oneSubPow d = (1 - X) ^ d`. -/
theorem oneSubPow_natCast (d : ℕ) : oneSubPow (d : ℤ) = (1 - PowerSeries.X) ^ d := by
  rw [oneSubPow_def, PowerSeries.binomialSeries_nat, map_pow, map_add, map_one,
    PowerSeries.rescale_X, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]

/-- For negative integer exponents `-d`, `oneSubPow (-d)` equals `PowerSeries.invOneSubPow ℚ d`. -/
theorem oneSubPow_neg_natCast (d : ℕ) :
    oneSubPow (-(d : ℤ)) = (PowerSeries.invOneSubPow ℚ d : PowerSeries ℚ) := by
  have h := congrArg (PowerSeries.rescale (-1 : ℚ))
    (PowerSeries.rescale_neg_one_invOneSubPow (A := ℚ) d)
  rw [PowerSeries.rescale_rescale, neg_one_mul, neg_neg] at h
  have hid : PowerSeries.rescale (1 : ℚ) (PowerSeries.invOneSubPow ℚ d : PowerSeries ℚ) =
      (PowerSeries.invOneSubPow ℚ d : PowerSeries ℚ) := by
    ext n; rw [PowerSeries.coeff_rescale, one_pow, one_mul]
  rw [hid] at h; exact h.symm

/-- Coefficient formula `[X^r] (1 - X)^m = (-1)^r * Ring.choose (m : ℚ) r`. -/
theorem coeff_oneSubPow (m : ℤ) (r : ℕ) :
    PowerSeries.coeff r (oneSubPow m) = (-1 : ℚ) ^ r * Ring.choose (m : ℚ) r := by
  rw [oneSubPow_def, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
    zsmul_eq_mul, mul_one]; congr 1; simpa using (Ring.map_choose (Int.castRingHom ℚ) m r)

@[simp] theorem constantCoeff_oneSubPow (m : ℤ) : PowerSeries.constantCoeff (oneSubPow m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_oneSubPow, pow_zero, one_mul,
    Ring.choose_zero_right]

/-- Coefficient formula for negative integer exponents (`1 ≤ d`). -/
theorem coeff_oneSubPow_neg_natCast {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    PowerSeries.coeff r (oneSubPow (-(d : ℤ))) = (Nat.choose (d - 1 + r) r : ℚ) := by
  rw [oneSubPow_neg_natCast, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ d hd,
    PowerSeries.coeff_mk, Nat.choose_symm_add]

end OneSubPow

/-! ### Cubic Lagrange-Inversion Series and Hermite–Lagrange Extraction -/

section CubicParam

private theorem rescale_subst {R : Type*} [CommRing R] (a : R) {g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) (f : PowerSeries R) :
    PowerSeries.rescale a (f.subst g) = f.subst (PowerSeries.rescale a g) := by
  rw [PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hg) (.smul_X' a),
    ← PowerSeries.rescale_eq_subst]

private theorem rescale_inv {k : Type*} [Field k] (a : k) {f : k⟦X⟧}
    (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.rescale a (f⁻¹) = (PowerSeries.rescale a f)⁻¹ := by
  have hres : PowerSeries.constantCoeff (PowerSeries.rescale a f) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hf
  rw [PowerSeries.eq_inv_iff_mul_eq_one hres, ← map_mul, PowerSeries.inv_mul_cancel _ hf, map_one]

private theorem subst_invOneSubPow_one {g : PowerSeries ℚ} (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ).subst g = (1 - g)⁻¹ := by
  have hs : PowerSeries.HasSubst g := .of_constantCoeff_zero' hg
  have hg1 : (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) * (1 - PowerSeries.X) = 1 := by
    rw [← pow_one (1 - PowerSeries.X), ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ 1]
    exact (PowerSeries.invOneSubPow ℚ 1).val_inv
  have hsub := congrArg (PowerSeries.substAlgHom hs) hg1
  rw [map_mul, map_one, map_sub, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hs] at hsub
  exact (PowerSeries.eq_inv_iff_mul_eq_one (by simp [hg])).mpr hsub

private theorem invOneSubPow_pow (d m : ℕ) : (PowerSeries.invOneSubPow ℚ d : PowerSeries ℚ) ^ m =
    (PowerSeries.invOneSubPow ℚ (d * m) : PowerSeries ℚ) := by
  induction m with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ m ih => rw [pow_succ, ih, ← Units.val_mul, ← PowerSeries.invOneSubPow_add, Nat.mul_succ]

private theorem pow_four_div_twenty_seven (k : ℕ) :
    (4 / 27 : ℚ) ^ k = (2 : ℚ) ^ (2 * k) / (3 : ℚ) ^ (3 * k) := by
  rw [div_pow, show (4 : ℚ) = 2 ^ 2 by norm_num, show (27 : ℚ) = 3 ^ 3 by norm_num,
    ← pow_mul, ← pow_mul]

private theorem choose_three_mul_succ_mul (m : ℕ) :
    (m + 1) * Nat.choose (3 * m + 3) (m + 1) = (2 * m + 3) * Nat.choose (3 * m + 3) m := by
  have h := Nat.add_one_mul_choose_eq (3 * m + 3) m
  have hch := Nat.choose_succ_succ (3 * m + 3) m
  nlinarith [Nat.choose_symm_of_eq_add (by omega : 3 * m + 3 + 1 = (2 * m + 3) + (m + 1))]

/-- The cubic Lagrange-inversion series `t(x) ∈ ℚ⟦X⟧` satisfying `x = (27 / 4) t (1 - t)^2`
with `t(0) = 0`, defined as `rescale (4 / 27) (lagrangeSeries (invOneSubPow ℚ 2) _)`. -/
noncomputable def cubicParam : PowerSeries ℚ := PowerSeries.rescale (4 / 27 : ℚ)
  (PowerSeries.lagrangeSeries (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ)
    ((PowerSeries.invOneSubPow ℚ 2).isUnit.map PowerSeries.constantCoeff))

/-- Definitional formula for `cubicParam`. -/
theorem cubicParam_def : cubicParam = PowerSeries.rescale (4 / 27 : ℚ)
    (PowerSeries.lagrangeSeries (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ)
      ((PowerSeries.invOneSubPow ℚ 2).isUnit.map PowerSeries.constantCoeff)) := rfl
private noncomputable def cubicU : PowerSeries ℚ :=
  PowerSeries.lagrangeSeries (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ)
    ((PowerSeries.invOneSubPow ℚ 2).isUnit.map PowerSeries.constantCoeff)
private theorem constantCoeff_cubicU : PowerSeries.constantCoeff cubicU = 0 :=
  PowerSeries.constantCoeff_lagrangeSeries _ _
private theorem subst_invOneSubPow_two_cubicU :
    (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ).subst cubicU = ((1 - cubicU)⁻¹) ^ 2 := by
  rw [show (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ) =
      (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) ^ 2 from (invOneSubPow_pow 1 2).symm,
    ← PowerSeries.coe_substAlgHom (.of_constantCoeff_zero' constantCoeff_cubicU), map_pow,
    PowerSeries.coe_substAlgHom, subst_invOneSubPow_one constantCoeff_cubicU]
private theorem rescale_inv_one_sub_cubicU :
    PowerSeries.rescale (4 / 27 : ℚ) ((1 - cubicU)⁻¹) = (1 - cubicParam)⁻¹ := by
  rw [rescale_inv (4 / 27 : ℚ) (by simp [constantCoeff_cubicU]), map_sub, map_one]; rfl
@[simp] theorem constantCoeff_cubicParam : PowerSeries.constantCoeff cubicParam = 0 := by
  rw [cubicParam, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← cubicU,
    constantCoeff_cubicU]
/-- `cubicParam` can be substituted into arbitrary power series. -/
theorem hasSubst_cubicParam : PowerSeries.HasSubst cubicParam :=
  .of_constantCoeff_zero' constantCoeff_cubicParam
@[simp] theorem constantCoeff_one_sub_cubicParam :
    PowerSeries.constantCoeff (1 - cubicParam) = 1 := by simp
/-- `1 - cubicParam` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_one_sub_cubicParam : IsUnit (1 - cubicParam) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
@[simp] theorem constantCoeff_one_sub_three_mul_cubicParam :
    PowerSeries.constantCoeff (1 - 3 * cubicParam) = 1 := by simp
/-- `1 - 3 * cubicParam` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_one_sub_three_mul_cubicParam : IsUnit (1 - 3 * cubicParam) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
@[simp] theorem constantCoeff_four_sub_three_mul_cubicParam :
    PowerSeries.constantCoeff (4 - 3 * cubicParam) = 4 := by
  rw [map_sub, map_mul, map_ofNat, map_ofNat, constantCoeff_cubicParam, mul_zero, sub_zero]
/-- `4 - 3 * cubicParam` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_four_sub_three_mul_cubicParam : IsUnit (4 - 3 * cubicParam) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [isUnit_iff_ne_zero])

/-- Implicit functional equation `t(x) = (4 / 27) x (1 - t(x))^{-2}`. -/
theorem cubicParam_eq_mul_inv_sq :
    cubicParam = (4 / 27 : ℚ) • PowerSeries.X * ((1 - cubicParam)⁻¹) ^ 2 := by
  have hu : cubicU = PowerSeries.X * ((1 - cubicU)⁻¹) ^ 2 := by
    nth_rw 1 [cubicU]
    rw [PowerSeries.lagrangeSeries_eq_X_mul_subst, ← cubicU, subst_invOneSubPow_two_cubicU]
  have hres := congrArg (PowerSeries.rescale (4 / 27 : ℚ)) hu
  rw [map_mul, map_pow, PowerSeries.rescale_X, rescale_inv_one_sub_cubicU] at hres
  rwa [← PowerSeries.smul_eq_C_mul] at hres

/-- Polynomial defining relation `(27 / 4) t (1 - t)^2 = x` for `cubicParam`. -/
theorem cubicParam_defining_eq :
    (27 / 4 : ℚ) • cubicParam * (1 - cubicParam) ^ 2 = PowerSeries.X := by
  conv_lhs =>
    lhs; rhs; rw [cubicParam_eq_mul_inv_sq]
  simp only [PowerSeries.smul_eq_C_mul]
  rw [show PowerSeries.C (27 / 4 : ℚ) * (PowerSeries.C (4 / 27 : ℚ) * PowerSeries.X *
      ((1 - cubicParam)⁻¹) ^ 2) * (1 - cubicParam) ^ 2 = PowerSeries.C ((27 / 4 : ℚ) * (4 / 27)) *
      PowerSeries.X * ((1 - cubicParam)⁻¹ * (1 - cubicParam)) ^ 2 by rw [map_mul]; ring,
    PowerSeries.inv_mul_cancel _ (by simp), one_pow, mul_one,
    show (27 / 4 : ℚ) * (4 / 27 : ℚ) = 1 by norm_num, map_one, one_mul]
@[simp] theorem coeff_one_cubicParam : PowerSeries.coeff 1 cubicParam = 4 / 27 := by
  rw [cubicParam, PowerSeries.coeff_rescale, pow_one, PowerSeries.coeff_one_lagrangeSeries,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]; norm_num

/-- Positive-degree coefficients of `cubicParam` (`1 ≤ k`). -/
theorem coeff_cubicParam_of_pos {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k cubicParam = (1 / (k : ℚ)) *
      (Nat.choose (3 * k - 2) (k - 1) : ℚ) * ((2 : ℚ) ^ (2 * k) / (3 : ℚ) ^ (3 * k)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hlag := PowerSeries.coeff_succ_lagrangeSeries
    (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ)
    ((PowerSeries.invOneSubPow ℚ 2).isUnit.map PowerSeries.constantCoeff) n
  rw [invOneSubPow_pow, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ
    (2 * (n + 1)) (by omega), PowerSeries.coeff_mk] at hlag
  have hsymm : Nat.choose (2 * (n + 1) - 1 + n) (2 * (n + 1) - 1) = Nat.choose (3 * n + 1) n := by
    rw [show 2 * (n + 1) - 1 + n = 3 * n + 1 by omega]
    exact Nat.choose_symm_of_eq_add (by omega : 3 * n + 1 = (2 * (n + 1) - 1) + n)
  rw [hsymm, Algebra.algebraMap_self, RingHom.id_apply] at hlag
  rw [cubicParam, PowerSeries.coeff_rescale, hlag, show 3 * (n + 1) - 2 = 3 * n + 1 by omega,
    show n + 1 - 1 = n by omega, pow_four_div_twenty_seven]; push_cast; ring

/-- Difference-of-binomials formula for `cubicParam` (`2 ≤ k`). -/
theorem coeff_cubicParam_eq_sub {k : ℕ} (hk : 2 ≤ k) : PowerSeries.coeff k cubicParam =
    (4 / 27 : ℚ) ^ k * ((Nat.choose (3 * k - 1) (k - 1) : ℚ) -
      3 * (Nat.choose (3 * k - 2) (k - 2) : ℚ)) := by
  rw [coeff_cubicParam_of_pos (by omega)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← pow_four_div_twenty_seven, show 3 * (m + 2) - 1 = (3 * m + 4) + 1 by omega,
    show 3 * (m + 2) - 2 = 3 * m + 4 by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 2 - 2 = m by omega, Nat.choose_succ_succ (3 * m + 4) m]
  have hrelQ : ((m + 1 : ℕ) : ℚ) * (Nat.choose (3 * m + 4) (m + 1) : ℚ) =
      ((2 * m + 4 : ℕ) : ℚ) * (Nat.choose (3 * m + 4) m : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (3 * m + 4) m
    have hch := Nat.choose_succ_succ (3 * m + 4) m
    have hsym := Nat.choose_symm_of_eq_add (by omega : 3 * m + 4 + 1 = (m + 1) + (2 * m + 4))
    have hsym2 := Nat.choose_symm_of_eq_add (by omega : 3 * m + 4 = (2 * m + 4) + m)
    exact_mod_cast (by nlinarith :
      (m + 1) * Nat.choose (3 * m + 4) (m + 1) = (2 * m + 4) * Nat.choose (3 * m + 4) m)
  have hid : (1 / ((m + 2 : ℕ) : ℚ)) * (Nat.choose (3 * m + 4) (m + 1) : ℚ) =
      ((Nat.choose (3 * m + 4) m + Nat.choose (3 * m + 4) (m + 1) : ℕ) : ℚ) -
        3 * (Nat.choose (3 * m + 4) m : ℚ) := by
    rw [one_div_mul_eq_div, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1)))]
    push_cast at hrelQ ⊢; linear_combination -hrelQ
  rw [hid]; push_cast; ring

private theorem derivative_invOneSubPow_one :
    PowerSeries.derivative (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) =
      (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ) := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm 1 n, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one]

/-- Exact coefficients of `(1 - cubicParam)⁻¹`. -/
theorem coeff_inv_one_sub_cubicParam (k : ℕ) :
    PowerSeries.coeff k ((1 - cubicParam)⁻¹) = (1 / (2 * (k : ℚ) + 1)) *
      (Nat.choose (3 * k) k : ℚ) * ((2 : ℚ) ^ (2 * k) / (3 : ℚ) ^ (3 * k)) := by
  cases k with
  | zero => simp
  | succ n =>
    let g : PowerSeries ℚ := (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)
    have hgu : g.subst cubicU = (1 - cubicU)⁻¹ := subst_invOneSubPow_one constantCoeff_cubicU
    have hlag := PowerSeries.coeff_succ_subst_lagrangeSeries
      (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ) g
      ((PowerSeries.invOneSubPow ℚ 2).isUnit.map PowerSeries.constantCoeff) n
    rw [← cubicU, hgu, derivative_invOneSubPow_one, ← pow_succ', invOneSubPow_pow,
      PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ (2 * (n + 2)) (by omega),
      PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply] at hlag
    have hsymm : Nat.choose (2 * (n + 2) - 1 + n) (2 * (n + 2) - 1) =
        Nat.choose (3 * n + 3) n := by
      rw [show 2 * (n + 2) - 1 + n = 3 * n + 3 by omega]
      exact Nat.choose_symm_of_eq_add (by omega : 3 * n + 3 = (2 * (n + 2) - 1) + n)
    rw [hsymm] at hlag
    have hchooseQ : ((n + 1 : ℕ) : ℚ) * (Nat.choose (3 * n + 3) (n + 1) : ℚ) =
        ((2 * n + 3 : ℕ) : ℚ) * (Nat.choose (3 * n + 3) n : ℚ) :=
      by exact_mod_cast choose_three_mul_succ_mul n
    have hfrac : (1 / ((n : ℚ) + 1)) * (Nat.choose (3 * n + 3) n : ℚ) =
        (1 / (2 * ((n + 1 : ℕ) : ℚ) + 1)) * (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) := by
      rw [one_div_mul_eq_div, one_div_mul_eq_div, div_eq_div_iff (by positivity) (by positivity),
        show 3 * (n + 1) = 3 * n + 3 by omega]
      push_cast at hchooseQ ⊢; linear_combination -hchooseQ
    rw [← rescale_inv_one_sub_cubicU, PowerSeries.coeff_rescale, hlag, hfrac,
      pow_four_div_twenty_seven]; push_cast; ring

/-- Exact coefficients of `U₁ = (2 / 3) * (1 - cubicParam)⁻¹`. -/
theorem coeff_two_thirds_inv_one_sub_cubicParam (k : ℕ) :
    PowerSeries.coeff k ((2 / 3 : ℚ) • (1 - cubicParam)⁻¹) = (1 / (2 * (k : ℚ) + 1)) *
      (Nat.choose (3 * k) k : ℚ) * ((2 : ℚ) ^ (2 * k + 1) / (3 : ℚ) ^ (3 * k + 1)) := by
  rw [map_smul, smul_eq_mul, coeff_inv_one_sub_cubicParam, pow_succ (2 : ℚ), pow_succ (3 : ℚ)]
  ring

/-- Constant-term separation showing `(1 - cubicParam)⁻¹` has constant term `1 ≠ 2 / 3`. -/
theorem coeff_zero_inv_one_sub_cubicParam_ne_two_thirds :
    PowerSeries.coeff 0 ((1 - cubicParam)⁻¹) ≠ (2 / 3 : ℚ) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    constantCoeff_one_sub_cubicParam, inv_one]; norm_num

/-- **Hermite–Lagrange cubic coefficient-extraction formula** for `ψ : PowerSeries ℚ`, `N : ℕ`. -/
theorem cubicHermite_coeff (ψ : PowerSeries ℚ) (N : ℕ) :
    PowerSeries.coeff N (ψ.subst cubicParam * (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹) =
      (4 / 27 : ℚ) ^ N *
        PowerSeries.coeff N (ψ * (PowerSeries.invOneSubPow ℚ (2 * N + 2) : PowerSeries ℚ)) := by
  let φ : PowerSeries ℚ := (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ)
  have hφ : IsUnit (PowerSeries.constantCoeff φ) :=
    (PowerSeries.invOneSubPow ℚ 2).isUnit.map PowerSeries.constantCoeff
  have hasU : PowerSeries.HasSubst cubicU := .of_constantCoeff_zero' constantCoeff_cubicU
  have hsq : φ = (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) ^ 2 :=
    (invOneSubPow_pow 1 2).symm
  have hdphi : PowerSeries.derivative φ =
      2 * (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) * φ := by
    rw [hsq, PowerSeries.derivative_pow, pow_one, derivative_invOneSubPow_one, ← hsq]
    push_cast; ring
  have hdenom :
      (1 - PowerSeries.X * (PowerSeries.derivative φ).subst cubicU) * (1 - cubicU) =
        1 - 3 * cubicU := by
    have hsubst_mul : (PowerSeries.derivative φ).subst cubicU =
        2 * (1 - cubicU)⁻¹ * φ.subst cubicU := by
      rw [hdphi, ← PowerSeries.coe_substAlgHom hasU, map_mul, map_mul, map_ofNat,
        PowerSeries.coe_substAlgHom, subst_invOneSubPow_one constantCoeff_cubicU]
    have hXphi : PowerSeries.X * φ.subst cubicU = cubicU :=
      (PowerSeries.lagrangeSeries_eq_X_mul_subst φ hφ).symm
    rw [hsubst_mul, show PowerSeries.X * (2 * (1 - cubicU)⁻¹ * φ.subst cubicU) =
        2 * (1 - cubicU)⁻¹ * (PowerSeries.X * φ.subst cubicU) by ring, hXphi, sub_mul, one_mul,
      show 2 * (1 - cubicU)⁻¹ * cubicU * (1 - cubicU) =
        2 * cubicU * ((1 - cubicU)⁻¹ * (1 - cubicU)) by ring,
      PowerSeries.inv_mul_cancel _ (by simp [constantCoeff_cubicU]), mul_one]; ring
  have hLH := congrArg (fun F ↦ ((1 - cubicU) * (1 - 3 * cubicU)⁻¹) * F)
    (PowerSeries.one_sub_X_mul_deriv_subst_mul_lagrangeHermiteSeries φ (ψ * φ) hφ)
  rw [← cubicU] at hLH
  rw [show ((1 - cubicU) * (1 - 3 * cubicU)⁻¹) * ((1 - PowerSeries.X *
        (PowerSeries.derivative φ).subst cubicU) * PowerSeries.lagrangeHermiteSeries φ (ψ * φ)) =
      ((1 - PowerSeries.X * (PowerSeries.derivative φ).subst cubicU) * (1 - cubicU)) *
        (1 - 3 * cubicU)⁻¹ * PowerSeries.lagrangeHermiteSeries φ (ψ * φ) by ring,
    hdenom, PowerSeries.mul_inv_cancel _ (by simp [constantCoeff_cubicU]), one_mul,
    ← PowerSeries.coe_substAlgHom hasU, map_mul, PowerSeries.coe_substAlgHom,
    subst_invOneSubPow_two_cubicU, show ((1 - cubicU) * (1 - 3 * cubicU)⁻¹) *
      (ψ.subst cubicU * ((1 - cubicU)⁻¹) ^ 2) = ψ.subst cubicU * ((1 - cubicU) * (1 - cubicU)⁻¹) *
      (1 - cubicU)⁻¹ * (1 - 3 * cubicU)⁻¹ by ring,
    PowerSeries.mul_inv_cancel _ (by simp [constantCoeff_cubicU]), mul_one] at hLH
  have hres := congrArg (PowerSeries.rescale (4 / 27 : ℚ)) hLH
  have hinv3 : PowerSeries.rescale (4 / 27 : ℚ) ((1 - 3 * cubicU)⁻¹) = (1 - 3 * cubicParam)⁻¹ := by
    rw [rescale_inv (4 / 27 : ℚ) (by simp [constantCoeff_cubicU]), map_sub, map_one, map_mul,
      map_ofNat]; rfl
  rw [map_mul, map_mul, rescale_subst (4 / 27 : ℚ) constantCoeff_cubicU ψ,
    show PowerSeries.rescale (4 / 27 : ℚ) cubicU = cubicParam from rfl,
    rescale_inv_one_sub_cubicU, hinv3] at hres
  have hcoeff := congrArg (PowerSeries.coeff N) hres
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_lagrangeHermiteSeries, mul_assoc, ← pow_succ',
    show φ = (PowerSeries.invOneSubPow ℚ 2 : PowerSeries ℚ) from rfl, invOneSubPow_pow,
    show 2 * (N + 1) = 2 * N + 2 by omega] at hcoeff
  exact hcoeff.symm

end CubicParam

/-! ### Quadratic Field `ℚ(√3)`, Formal Square Root `W`, and Factorizations -/

section SqrtThree

/-- `X ^ 2 - 3` is irreducible over `ℚ`. -/
theorem irreducible_X_sq_sub_three : Irreducible (Polynomial.X ^ 2 - 3 : Polynomial ℚ) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by
    rw [show (3 : Polynomial ℚ) = Polynomial.C 3 from (map_ofNat Polynomial.C 3).symm,
      Polynomial.natDegree_X_pow_sub_C]; decide) fun r hr ↦ ?_
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat, sub_eq_zero] at hr
  have hnum_den : r.num ^ 2 = 3 * (r.den : ℤ) ^ 2 := by
    have hq : r * (r.den : ℚ) = r.num := by
      nth_rw 1 [← Rat.num_div_den r]
      exact div_mul_cancel₀ _ ((Nat.cast_ne_zero (R := ℚ)).mpr r.den_nz)
    have hq2 : (r * (r.den : ℚ)) ^ 2 = 3 * (r.den : ℚ) ^ 2 := by
      rw [mul_pow, congrArg (fun q : ℚ ↦ q * (r.den : ℚ) ^ 2) hr]
    rw [hq] at hq2; exact_mod_cast hq2
  have hnat : r.num.natAbs ^ 2 = 3 * r.den ^ 2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hnum_den
  have hp3 : Nat.Prime 3 := by decide
  obtain ⟨k, hk⟩ := hp3.dvd_of_dvd_pow ⟨r.den ^ 2, hnat⟩
  have hnat2 : 3 * k ^ 2 = r.den ^ 2 := by
    rw [hk, mul_pow, pow_two 3, mul_assoc] at hnat
    exact Nat.mul_left_cancel (by decide : 0 < 3) hnat
  have hdvd1 : 3 ∣ Nat.gcd r.num.natAbs r.den :=
    Nat.dvd_gcd (hk ▸ dvd_mul_right 3 k) (hp3.dvd_of_dvd_pow ⟨k ^ 2, hnat2.symm⟩)
  rw [r.reduced] at hdvd1; omega

/-- `Fact` instance witnessing irreducibility of `X ^ 2 - 3 : ℚ[X]`. -/
noncomputable scoped instance instFactIrreducibleXSqSubThree :
    Fact (Irreducible (Polynomial.X ^ 2 - 3 : Polynomial ℚ)) := ⟨irreducible_X_sq_sub_three⟩

/-- The quadratic number field `ℚ(√3) := AdjoinRoot (X ^ 2 - 3 : ℚ[X])`. -/
abbrev SqrtThreeField : Type := AdjoinRoot (Polynomial.X ^ 2 - 3 : Polynomial ℚ)
/-- Definitional formula for `SqrtThreeField`. -/
theorem SqrtThreeField_def :
    SqrtThreeField = AdjoinRoot (Polynomial.X ^ 2 - 3 : Polynomial ℚ) := rfl
/-- `SqrtThreeField` has characteristic zero. -/
noncomputable scoped instance instCharZeroSqrtThreeField : CharZero SqrtThreeField := by
  refine ⟨fun m n hmn ↦ Nat.cast_injective
    (AdjoinRoot.coe_injective' (f := (Polynomial.X ^ 2 - 3 : Polynomial ℚ)) ?_)⟩
  change AdjoinRoot.of (Polynomial.X ^ 2 - 3 : Polynomial ℚ) (m : ℚ) =
    AdjoinRoot.of (Polynomial.X ^ 2 - 3 : Polynomial ℚ) (n : ℚ)
  simpa only [map_natCast] using hmn
/-- Invertibility of `2` in `SqrtThreeField`. -/
noncomputable scoped instance instInvertibleTwoSqrtThreeField : Invertible (2 : SqrtThreeField) :=
  invertibleOfNonzero two_ne_zero
/-- The canonical square root of `3` in `SqrtThreeField`. -/
noncomputable def sqrtThree : SqrtThreeField :=
  AdjoinRoot.root (Polynomial.X ^ 2 - 3 : Polynomial ℚ)
/-- Definitional formula for `sqrtThree`. -/
theorem sqrtThree_def :
    sqrtThree = AdjoinRoot.root (Polynomial.X ^ 2 - 3 : Polynomial ℚ) := rfl
@[simp] theorem sqrtThree_sq : sqrtThree ^ 2 = 3 := by
  have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - 3 : Polynomial ℚ)
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
    sub_eq_zero] at h0; exact h0
/-- `sqrtThree` is nonzero. -/
theorem sqrtThree_ne_zero : sqrtThree ≠ 0 := fun h ↦ by
  have hsq := sqrtThree_sq; rw [h, zero_pow two_ne_zero] at hsq; norm_num at hsq
/-- The cubic parameter series `t(s^2) ∈ ℚ(√3)⟦s⟧`. -/
noncomputable def cubicParamS : PowerSeries SqrtThreeField :=
  PowerSeries.expand 2 (Nat.succ_ne_zero 1) (cubicParam.map (algebraMap ℚ SqrtThreeField))
/-- Definitional formula for `cubicParamS`. -/
theorem cubicParamS_def : cubicParamS = PowerSeries.expand 2 (Nat.succ_ne_zero 1)
    (cubicParam.map (algebraMap ℚ SqrtThreeField)) := rfl
@[simp] theorem constantCoeff_cubicParamS : PowerSeries.constantCoeff cubicParamS = 0 := by
  rw [cubicParamS_def, PowerSeries.constantCoeff_expand,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_cubicParam, map_zero]
/-- `cubicParamS` can be substituted into arbitrary power series over `SqrtThreeField`. -/
theorem hasSubst_cubicParamS : PowerSeries.HasSubst cubicParamS :=
  .of_constantCoeff_zero' constantCoeff_cubicParamS
@[simp] theorem constantCoeff_one_sub_cubicParamS :
    PowerSeries.constantCoeff (1 - cubicParamS) = 1 := by simp
/-- `1 - cubicParamS` is a unit in `SqrtThreeField⟦X⟧`. -/
theorem isUnit_one_sub_cubicParamS : IsUnit (1 - cubicParamS) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
@[simp] theorem constantCoeff_one_sub_three_mul_cubicParamS :
    PowerSeries.constantCoeff (1 - 3 * cubicParamS) = 1 := by simp
/-- `1 - 3 * cubicParamS` is a unit in `SqrtThreeField⟦X⟧`. -/
theorem isUnit_one_sub_three_mul_cubicParamS : IsUnit (1 - 3 * cubicParamS) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
@[simp] theorem constantCoeff_four_sub_three_mul_cubicParamS :
    PowerSeries.constantCoeff (4 - 3 * cubicParamS) = 4 := by
  rw [map_sub, map_mul, map_ofNat, map_ofNat, constantCoeff_cubicParamS, mul_zero, sub_zero]
/-- `4 - 3 * cubicParamS` is a unit in `SqrtThreeField⟦X⟧`. -/
theorem isUnit_four_sub_three_mul_cubicParamS : IsUnit (4 - 3 * cubicParamS) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [isUnit_iff_ne_zero])
private theorem expand_map_inv_one_sub_cubicParam :
    PowerSeries.expand 2 (Nat.succ_ne_zero 1)
        (((1 - cubicParam)⁻¹).map (algebraMap ℚ SqrtThreeField)) = (1 - cubicParamS)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_
  rw [show (1 - cubicParamS) = PowerSeries.expand 2 (Nat.succ_ne_zero 1)
      ((1 - cubicParam).map (algebraMap ℚ SqrtThreeField)) by
      simp only [map_sub, map_one, cubicParamS_def], ← map_mul, ← map_mul,
    PowerSeries.inv_mul_cancel _ (by simp), map_one, map_one]
/-- Implicit functional equation `t(s^2) = (4 / 27) s^2 (1 - t(s^2))^{-2}`. -/
theorem cubicParamS_eq_mul_inv_sq :
    cubicParamS = (4 / 27 : SqrtThreeField) • PowerSeries.X ^ 2 * ((1 - cubicParamS)⁻¹) ^ 2 := by
  have h := congrArg (fun f ↦ PowerSeries.expand 2 (Nat.succ_ne_zero 1)
    (f.map (algebraMap ℚ SqrtThreeField))) cubicParam_eq_mul_inv_sq
  simp only [PowerSeries.smul_eq_C_mul, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    PowerSeries.expand_C, PowerSeries.expand_X, map_div₀, map_ofNat] at h
  rw [← cubicParamS_def, expand_map_inv_one_sub_cubicParam] at h
  rwa [← PowerSeries.smul_eq_C_mul] at h
/-- Polynomial defining equation `(27 / 4) t(s^2) (1 - t(s^2))^2 = s^2`. -/
theorem cubicParamS_defining_eq :
    (27 / 4 : SqrtThreeField) • cubicParamS * (1 - cubicParamS) ^ 2 = PowerSeries.X ^ 2 := by
  have h := congrArg (fun f ↦ PowerSeries.expand 2 (Nat.succ_ne_zero 1)
    (f.map (algebraMap ℚ SqrtThreeField))) cubicParam_defining_eq
  simp only [PowerSeries.smul_eq_C_mul, map_mul, map_pow, map_sub, map_one, PowerSeries.map_C,
    PowerSeries.map_X, PowerSeries.expand_C, PowerSeries.expand_X] at h
  simpa [PowerSeries.smul_eq_C_mul, cubicParamS_def] using h
@[simp] theorem coeff_one_cubicParamS : PowerSeries.coeff 1 cubicParamS = 0 := by
  rw [cubicParamS_def, PowerSeries.coeff_expand_of_not_dvd]; decide
/-- Quadratic coefficient `[s^2] t(s^2) = 4 / 27`. -/
theorem coeff_two_cubicParamS : PowerSeries.coeff 2 cubicParamS = 4 / 27 := by
  rw [cubicParamS_def]; simpa [PowerSeries.coeff_map] using PowerSeries.coeff_expand_mul 2
    (Nat.succ_ne_zero 1) (cubicParam.map (algebraMap ℚ SqrtThreeField)) 1
/-- Formal discriminant square root `W = √(4t - 3t^2) ∈ ℚ(√3)⟦s⟧`. -/
noncomputable def cubicDiscSqrt : PowerSeries SqrtThreeField := PowerSeries.C (4 * sqrtThree / 9) *
  PowerSeries.X * PowerSeries.posSqrt (PowerSeries.expand 2 (Nat.succ_ne_zero 1)
    (((1 - (3 / 4 : ℚ) • cubicParam) * ((1 - cubicParam)⁻¹) ^ 2).map
      (algebraMap ℚ SqrtThreeField)))
/-- Definitional formula for `cubicDiscSqrt`. -/
theorem cubicDiscSqrt_def : cubicDiscSqrt = PowerSeries.C (4 * sqrtThree / 9) * PowerSeries.X *
    PowerSeries.posSqrt (PowerSeries.expand 2 (Nat.succ_ne_zero 1)
      (((1 - (3 / 4 : ℚ) • cubicParam) * ((1 - cubicParam)⁻¹) ^ 2).map
        (algebraMap ℚ SqrtThreeField))) := rfl
private theorem constantCoeff_cubicDiscRadicand : PowerSeries.constantCoeff (PowerSeries.expand 2
    (Nat.succ_ne_zero 1) (((1 - (3 / 4 : ℚ) • cubicParam) * ((1 - cubicParam)⁻¹) ^ 2).map
      (algebraMap ℚ SqrtThreeField))) = 1 := by
  rw [PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [PowerSeries.constantCoeff_inv]
/-- `W ^ 2 = 4 * cubicParamS - 3 * cubicParamS ^ 2`. -/
theorem cubicDiscSqrt_sq : cubicDiscSqrt ^ 2 = 4 * cubicParamS - 3 * cubicParamS ^ 2 := by
  rw [cubicDiscSqrt_def, mul_pow, mul_pow, PowerSeries.posSqrt_sq constantCoeff_cubicDiscRadicand,
    ← map_pow PowerSeries.C]
  have hc : (4 * sqrtThree / 9) ^ 2 = (16 / 27 : SqrtThreeField) := by
    calc (4 * sqrtThree / 9) ^ 2 = 16 * (sqrtThree ^ 2) / 81 := by ring
      _ = 16 * 3 / 81 := by rw [sqrtThree_sq]
      _ = 16 / 27 := by norm_num
  have hrad : PowerSeries.expand 2 (Nat.succ_ne_zero 1) (((1 - (3 / 4 : ℚ) • cubicParam) *
        ((1 - cubicParam)⁻¹) ^ 2).map (algebraMap ℚ SqrtThreeField)) =
      (1 - (3 / 4 : SqrtThreeField) • cubicParamS) * ((1 - cubicParamS)⁻¹) ^ 2 := by
    simp only [PowerSeries.smul_eq_C_mul, map_mul, map_sub, map_one, map_pow, PowerSeries.map_C,
      PowerSeries.expand_C, map_div₀, map_ofNat]
    rw [← cubicParamS_def, expand_map_inv_one_sub_cubicParam]
  have hsub : 4 * cubicParamS - 3 * cubicParamS ^ 2 =
      cubicParamS * (4 * (1 - (3 / 4 : SqrtThreeField) • cubicParamS)) := by
    rw [PowerSeries.smul_eq_C_mul, show (4 : PowerSeries SqrtThreeField) = PowerSeries.C 4 from
        (map_ofNat PowerSeries.C 4).symm, show PowerSeries.C 4 * (1 - PowerSeries.C
        (3 / 4 : SqrtThreeField) * cubicParamS) = PowerSeries.C 4 - PowerSeries.C
        (4 * (3 / 4 : SqrtThreeField)) * cubicParamS by rw [map_mul]; ring,
      show 4 * (3 / 4 : SqrtThreeField) = 3 by norm_num, map_ofNat, map_ofNat]; ring
  rw [hc, hrad]; conv_rhs => rw [hsub]; lhs; rw [cubicParamS_eq_mul_inv_sq]
  simp only [PowerSeries.smul_eq_C_mul, show PowerSeries.C (16 / 27 : SqrtThreeField) =
      PowerSeries.C (4 / 27 : SqrtThreeField) * 4 by
      rw [show (4 : PowerSeries SqrtThreeField) = PowerSeries.C 4 from
        (map_ofNat PowerSeries.C 4).symm, ← map_mul]; norm_num]; ring
@[simp] theorem constantCoeff_cubicDiscSqrt : PowerSeries.constantCoeff cubicDiscSqrt = 0 := by
  rw [cubicDiscSqrt_def, map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul]
/-- The linear coefficient `[s^1] W` equals `4 * √3 / 9`. -/
theorem coeff_one_cubicDiscSqrt : PowerSeries.coeff 1 cubicDiscSqrt = 4 * sqrtThree / 9 := by
  rw [cubicDiscSqrt_def, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul 0,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_posSqrt, mul_one]
/-- `cubicDiscSqrt` is nonzero. -/
theorem cubicDiscSqrt_ne_zero : cubicDiscSqrt ≠ 0 := fun h ↦ by
  have h1 := coeff_one_cubicDiscSqrt; rw [h, map_zero] at h1
  exact div_ne_zero (mul_ne_zero (by norm_num) sqrtThree_ne_zero) (by norm_num) h1.symm
/-- Root `σ = (3 / 4) * (t - W) ∈ ℚ(√3)⟦s⟧`. -/
noncomputable def cubicSigma : PowerSeries SqrtThreeField :=
  (3 / 4 : SqrtThreeField) • (cubicParamS - cubicDiscSqrt)
/-- Definitional formula for `cubicSigma`. -/
theorem cubicSigma_def :
    cubicSigma = (3 / 4 : SqrtThreeField) • (cubicParamS - cubicDiscSqrt) := rfl
/-- Root `τ = (3 / 4) * (t + W) ∈ ℚ(√3)⟦s⟧`. -/
noncomputable def cubicTau : PowerSeries SqrtThreeField :=
  (3 / 4 : SqrtThreeField) • (cubicParamS + cubicDiscSqrt)
/-- Definitional formula for `cubicTau`. -/
theorem cubicTau_def :
    cubicTau = (3 / 4 : SqrtThreeField) • (cubicParamS + cubicDiscSqrt) := rfl
/-- The rational "bad root" `U₁ = 2 / (3 * (1 - t)) ∈ ℚ⟦X⟧`. -/
noncomputable def cubicBadRoot : PowerSeries ℚ := (2 / 3 : ℚ) • (1 - cubicParam)⁻¹
/-- Definitional formula for `cubicBadRoot`. -/
theorem cubicBadRoot_def : cubicBadRoot = (2 / 3 : ℚ) • (1 - cubicParam)⁻¹ := rfl
@[simp] theorem constantCoeff_cubicBadRoot : PowerSeries.constantCoeff cubicBadRoot = 2 / 3 := by
  simp [cubicBadRoot_def]
/-- `cubicBadRoot * (1 - cubicParam) = C (2 / 3)`. -/
theorem cubicBadRoot_mul_one_sub_cubicParam :
    cubicBadRoot * (1 - cubicParam) = PowerSeries.C (2 / 3 : ℚ) := by
  rw [cubicBadRoot_def, PowerSeries.smul_eq_C_mul, mul_assoc,
    PowerSeries.inv_mul_cancel _ (by simp), mul_one]
/-- `cubicBadRoot` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_cubicBadRoot : IsUnit cubicBadRoot :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [isUnit_iff_ne_zero])
@[simp] theorem constantCoeff_cubicSigma : PowerSeries.constantCoeff cubicSigma = 0 := by
  simp [cubicSigma_def]
@[simp] theorem constantCoeff_cubicTau : PowerSeries.constantCoeff cubicTau = 0 := by
  simp [cubicTau_def]
/-- The linear coefficient `[s^1] σ` equals `-√3 / 3`. -/
theorem coeff_one_cubicSigma : PowerSeries.coeff 1 cubicSigma = -sqrtThree / 3 := by
  rw [cubicSigma_def, map_smul, map_sub, coeff_one_cubicParamS, zero_sub,
    coeff_one_cubicDiscSqrt, smul_eq_mul]; ring
/-- The linear coefficient `[s^1] τ` equals `√3 / 3`. -/
theorem coeff_one_cubicTau : PowerSeries.coeff 1 cubicTau = sqrtThree / 3 := by
  rw [cubicTau_def, map_smul, map_add, coeff_one_cubicParamS, zero_add,
    coeff_one_cubicDiscSqrt, smul_eq_mul]; ring
private lemma two_mul_C {K : Type*} [Field K] (a : K) :
    (2 : PowerSeries K) * PowerSeries.C a = PowerSeries.C (2 * a) := by
  rw [← map_ofNat PowerSeries.C 2, ← map_mul]
private lemma three_mul_C {K : Type*} [Field K] (a : K) :
    (3 : PowerSeries K) * PowerSeries.C a = PowerSeries.C (3 * a) := by
  rw [← map_ofNat PowerSeries.C 3, ← map_mul]
/-- `σ + τ = (3 / 2) * t(s^2)`. -/
theorem cubicSigma_add_cubicTau :
    cubicSigma + cubicTau = (3 / 2 : SqrtThreeField) • cubicParamS := by
  rw [cubicSigma_def, cubicTau_def]; simp only [PowerSeries.smul_eq_C_mul]
  rw [show PowerSeries.C (3 / 2 : SqrtThreeField) = 2 * PowerSeries.C (3 / 4 : SqrtThreeField) by
      rw [two_mul_C]; norm_num]; ring
/-- `σ * τ = (9 / 4) * t(s^2) * (t(s^2) - 1)`. -/
theorem cubicSigma_mul_cubicTau :
    cubicSigma * cubicTau = (9 / 4 : SqrtThreeField) • (cubicParamS * (cubicParamS - 1)) := by
  rw [cubicSigma_def, cubicTau_def]; simp only [PowerSeries.smul_eq_C_mul]
  rw [show PowerSeries.C (3 / 4 : SqrtThreeField) * (cubicParamS - cubicDiscSqrt) *
      (PowerSeries.C (3 / 4 : SqrtThreeField) * (cubicParamS + cubicDiscSqrt)) =
      PowerSeries.C (9 / 16 : SqrtThreeField) * (cubicParamS ^ 2 - cubicDiscSqrt ^ 2) by
      rw [show (9 / 16 : SqrtThreeField) = (3 / 4) * (3 / 4) by norm_num, map_mul]; ring,
    cubicDiscSqrt_sq, show cubicParamS ^ 2 - (4 * cubicParamS - 3 * cubicParamS ^ 2) =
      2 * (2 * (cubicParamS * (cubicParamS - 1))) by ring,
    show PowerSeries.C (9 / 16 : SqrtThreeField) * (2 * (2 * (cubicParamS * (cubicParamS - 1)))) =
      (2 * (2 * PowerSeries.C (9 / 16 : SqrtThreeField))) * (cubicParamS * (cubicParamS - 1)) by
      ring, two_mul_C, two_mul_C]; norm_num
/-- `τ - σ = (3 / 2) * W`. -/
theorem cubicTau_sub_cubicSigma :
    cubicTau - cubicSigma = (3 / 2 : SqrtThreeField) • cubicDiscSqrt := by
  rw [cubicSigma_def, cubicTau_def]; simp only [PowerSeries.smul_eq_C_mul]
  rw [show PowerSeries.C (3 / 2 : SqrtThreeField) = 2 * PowerSeries.C (3 / 4 : SqrtThreeField) by
      rw [two_mul_C]; norm_num]; ring
/-- `τ - σ ≠ 0`. -/
theorem cubicTau_sub_cubicSigma_ne_zero : cubicTau - cubicSigma ≠ 0 := by
  rw [cubicTau_sub_cubicSigma, PowerSeries.smul_eq_C_mul]
  refine mul_ne_zero (fun h ↦ ?_) cubicDiscSqrt_ne_zero
  have hc := congrArg PowerSeries.constantCoeff h
  simp only [PowerSeries.constantCoeff_C, map_zero] at hc; norm_num at hc
/-- `1 - σ ≠ 0`. -/
theorem one_sub_cubicSigma_ne_zero : 1 - cubicSigma ≠ 0 := fun h ↦ by
  have hc := congrArg PowerSeries.constantCoeff h; simp at hc
/-- `1 - τ ≠ 0`. -/
theorem one_sub_cubicTau_ne_zero : 1 - cubicTau ≠ 0 := fun h ↦ by
  have hc := congrArg PowerSeries.constantCoeff h; simp at hc
/-- `σ ≠ 0`. -/
theorem cubicSigma_ne_zero : cubicSigma ≠ 0 := fun h ↦ by
  have h1 := coeff_one_cubicSigma; rw [h, map_zero] at h1
  exact div_ne_zero (neg_ne_zero.mpr sqrtThree_ne_zero) (by norm_num) h1.symm
/-- `τ ≠ 0`. -/
theorem cubicTau_ne_zero : cubicTau ≠ 0 := fun h ↦ by
  have h1 := coeff_one_cubicTau; rw [h, map_zero] at h1
  exact div_ne_zero sqrtThree_ne_zero (by norm_num) h1.symm

/-- Quadratic factor identity `(1 - σ U)(1 - τ U) = 1 - (3 / 2) t U + (9 / 4) t(t - 1) U^2`. -/
theorem one_sub_sigma_mul_one_sub_tau {R : Type*} [CommRing R]
    (φ : PowerSeries SqrtThreeField →+* R) (U : R) :
    (1 - φ cubicSigma * U) * (1 - φ cubicTau * U) =
      1 - φ ((3 / 2 : SqrtThreeField) • cubicParamS) * U +
        φ ((9 / 4 : SqrtThreeField) • (cubicParamS * (cubicParamS - 1))) * U ^ 2 := by
  rw [← cubicSigma_add_cubicTau, ← cubicSigma_mul_cubicTau, map_add, map_mul]; ring

/-- First-model cubic denominator factorization over `ℚ⟦X⟧`. -/
theorem firstKernel_factorization_rat {R : Type*} [CommRing R]
    (φ : PowerSeries ℚ →+* R) (U : R) :
    φ PowerSeries.X * U ^ 3 - 3 * U + 2 =
      (-3) * φ (1 - cubicParam) * (U - φ cubicBadRoot) *
        (1 - φ ((3 / 2 : ℚ) • cubicParam) * U +
          φ ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * U ^ 2) := by
  have hbad : (-3 : PowerSeries ℚ) * (1 - cubicParam) * cubicBadRoot = -2 := by
    rw [mul_assoc, mul_comm (1 - cubicParam), cubicBadRoot_mul_one_sub_cubicParam, neg_mul,
      three_mul_C]; norm_num; exact (map_ofNat PowerSeries.C 2).symm
  have hsum : (-3 : PowerSeries ℚ) * (1 - cubicParam) + (-2) * ((3 / 2 : ℚ) • cubicParam) = -3 := by
    simp only [PowerSeries.smul_eq_C_mul]
    rw [show (-2 : PowerSeries ℚ) * (PowerSeries.C (3 / 2) * cubicParam) =
        -(2 * PowerSeries.C (3 / 2 : ℚ)) * cubicParam by ring,
      two_mul_C, show (2 : ℚ) * (3 / 2) = 3 by norm_num, map_ofNat]; ring
  have hquad : (-3 : PowerSeries ℚ) * (1 - cubicParam) * ((3 / 2 : ℚ) • cubicParam) +
      (-2) * ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) = 0 := by
    simp only [PowerSeries.smul_eq_C_mul]
    rw [show (-3 : PowerSeries ℚ) * (1 - cubicParam) * (PowerSeries.C (3 / 2) * cubicParam) =
        -(3 * PowerSeries.C (3 / 2 : ℚ)) * (1 - cubicParam) * cubicParam by ring,
      show (-2 : PowerSeries ℚ) * (PowerSeries.C (9 / 4) * (cubicParam * (cubicParam - 1))) =
        -(2 * PowerSeries.C (9 / 4 : ℚ)) * (cubicParam * (cubicParam - 1)) by ring,
      three_mul_C, two_mul_C]; norm_num; ring
  have hdef : (-3 : PowerSeries ℚ) * (1 - cubicParam) *
      ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) = PowerSeries.X := by
    simp only [PowerSeries.smul_eq_C_mul]
    rw [show (-3 : PowerSeries ℚ) * (1 - cubicParam) *
        (PowerSeries.C (9 / 4) * (cubicParam * (cubicParam - 1))) =
        -(3 * PowerSeries.C (9 / 4 : ℚ)) * (1 - cubicParam) * cubicParam *
          (cubicParam - 1) by ring,
      three_mul_C, show (3 : ℚ) * (9 / 4) = 27 / 4 by norm_num,
      ← cubicParam_defining_eq, PowerSeries.smul_eq_C_mul]; ring
  have h1 := congrArg φ hbad; have h2 := congrArg φ hsum
  have h3 := congrArg φ hquad; have h4 := congrArg φ hdef
  simp only [map_mul, map_add, map_neg, map_ofNat, map_zero] at h1 h2 h3 h4
  have hlin : (-3) * φ (1 - cubicParam) * (U - φ cubicBadRoot) =
      (-3) * φ (1 - cubicParam) * U + 2 := by linear_combination -h1
  rw [hlin]; linear_combination (U ^ 3) * (-h4) + (U ^ 2) * h3 + U * (-h2)

/-- First-model cubic denominator factorization over `ℚ(√3)⟦s⟧`. -/
theorem firstKernel_factorization_sqrtThree {R : Type*} [CommRing R]
    (φ : PowerSeries SqrtThreeField →+* R) (U : R) :
    φ (PowerSeries.X ^ 2) * U ^ 3 - 3 * U + 2 =
      (-3) * φ (1 - cubicParamS) *
        (U - φ (PowerSeries.expand 2 (Nat.succ_ne_zero 1)
          (cubicBadRoot.map (algebraMap ℚ SqrtThreeField)))) *
        (1 - φ cubicSigma * U) * (1 - φ cubicTau * U) := by
  let ι : PowerSeries ℚ →+* PowerSeries SqrtThreeField :=
    (PowerSeries.expand 2 (Nat.succ_ne_zero 1)).toRingHom.comp
      (PowerSeries.map (algebraMap ℚ SqrtThreeField))
  have hι_smul (q : ℚ) (f : PowerSeries ℚ) :
      ι (q • f) = (algebraMap ℚ SqrtThreeField q) • ι f := by
    simp [ι, PowerSeries.smul_eq_C_mul, PowerSeries.expand_C]
  have hrat := firstKernel_factorization_rat (φ.comp ι) U
  simp only [RingHom.comp_apply, show ι PowerSeries.X = PowerSeries.X ^ 2 by simp [ι], map_sub,
    map_one, map_mul, show ι cubicParam = cubicParamS from rfl, hι_smul,
    show algebraMap ℚ SqrtThreeField (3 / 2 : ℚ) = (3 / 2 : SqrtThreeField) by simp,
    show algebraMap ℚ SqrtThreeField (9 / 4 : ℚ) = (9 / 4 : SqrtThreeField) by simp] at hrat
  rw [hrat, mul_assoc (_ * _ * _), ← one_sub_sigma_mul_one_sub_tau φ U]
  simp only [ι, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_one]

/-- Dual-model cubic denominator factorization over `ℚ(√3)⟦s⟧`. -/
theorem dualKernel_factorization_sqrtThree {R : Type*} [CommRing R]
    (φ : PowerSeries SqrtThreeField →+* R) (V : R) :
    2 * (V - φ ((3 / 2 : SqrtThreeField) • (1 - cubicParamS))) *
        (V - φ cubicSigma) * (V - φ cubicTau) =
      2 * V ^ 3 - 3 * V ^ 2 + φ (PowerSeries.X ^ 2) := by
  have hV :
      (V - φ cubicSigma) * (V - φ cubicTau) =
        V ^ 2 - φ ((3 / 2 : SqrtThreeField) • cubicParamS) * V +
          φ ((9 / 4 : SqrtThreeField) • (cubicParamS * (cubicParamS - 1))) := by
    rw [← cubicSigma_add_cubicTau, ← cubicSigma_mul_cubicTau, map_add, map_mul]; ring
  have h1 : 2 * ((3 / 2 : SqrtThreeField) • (1 - cubicParamS)) +
      2 * ((3 / 2 : SqrtThreeField) • cubicParamS) = 3 := by
    simp only [PowerSeries.smul_eq_C_mul]
    rw [← mul_assoc 2, ← mul_assoc 2, two_mul_C, show (2 : SqrtThreeField) * (3 / 2) = 3 by
      norm_num, map_ofNat]; ring
  have h2 : 2 * ((9 / 4 : SqrtThreeField) • (cubicParamS * (cubicParamS - 1))) +
      2 * ((3 / 2 : SqrtThreeField) • (1 - cubicParamS)) *
        ((3 / 2 : SqrtThreeField) • cubicParamS) = 0 := by
    simp only [PowerSeries.smul_eq_C_mul]
    rw [← mul_assoc 2, two_mul_C, show 2 * (PowerSeries.C (3 / 2 : SqrtThreeField) *
        (1 - cubicParamS)) * (PowerSeries.C (3 / 2 : SqrtThreeField) * cubicParamS) =
        (2 * PowerSeries.C (3 / 2 : SqrtThreeField)) * PowerSeries.C (3 / 2 : SqrtThreeField) *
          ((1 - cubicParamS) * cubicParamS) by ring,
      two_mul_C, show (2 : SqrtThreeField) * (3 / 2) = 3 by norm_num, map_ofNat, three_mul_C]
    norm_num; ring
  have h3 : -(2 * ((3 / 2 : SqrtThreeField) • (1 - cubicParamS)) *
      ((9 / 4 : SqrtThreeField) • (cubicParamS * (cubicParamS - 1)))) = PowerSeries.X ^ 2 := by
    simp only [PowerSeries.smul_eq_C_mul]
    rw [show -(2 * (PowerSeries.C (3 / 2 : SqrtThreeField) * (1 - cubicParamS)) *
        (PowerSeries.C (9 / 4 : SqrtThreeField) * (cubicParamS * (cubicParamS - 1)))) =
        -((2 * PowerSeries.C (3 / 2 : SqrtThreeField)) * PowerSeries.C (9 / 4 : SqrtThreeField)) *
        (1 - cubicParamS) * cubicParamS * (cubicParamS - 1) by ring,
      two_mul_C, show (2 : SqrtThreeField) * (3 / 2) = 3 by norm_num, map_ofNat, three_mul_C,
      show (3 : SqrtThreeField) * (9 / 4) = 27 / 4 by norm_num, ← cubicParamS_defining_eq,
      PowerSeries.smul_eq_C_mul]; ring
  have h1' := congrArg φ h1; have h2' := congrArg φ h2; have h3' := congrArg φ h3
  simp only [map_add, map_mul, map_neg, map_ofNat, map_zero] at h1' h2' h3'
  rw [mul_assoc (2 * (V - _)), hV]; linear_combination -(V ^ 2) * h1' + V * h2' + h3'

end SqrtThree

/-! ### Continuous Outer-Series Evaluation -/

section EvalOuter

private noncomputable def evalOuterHom {A : Type*} [CommRing A] (r : PowerSeries A)
    (hr : PowerSeries.constantCoeff r = 0) : PowerSeries (PowerSeries A) →+* PowerSeries A :=
  let _ : UniformSpace A := ⊥
  let _ : DiscreteUniformity A := ⟨rfl⟩
  open scoped PowerSeries.WithPiTopology in
  PowerSeries.eval₂Hom (φ := RingHom.id (PowerSeries A))
    (continuous_id : Continuous (RingHom.id (PowerSeries A)))
    (PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero hr)

private theorem coeff_evalOuterHom {A : Type*} [CommRing A] (r : PowerSeries A)
    (hr : PowerSeries.constantCoeff r = 0) (F : PowerSeries (PowerSeries A)) (n : ℕ) :
    PowerSeries.coeff n (evalOuterHom r hr F) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k F * r ^ k) := by
  let _ : UniformSpace A := ⊥
  let _ : DiscreteUniformity A := ⟨rfl⟩
  open scoped PowerSeries.WithPiTopology in
  have hsum := PowerSeries.hasSum_eval₂ (φ := RingHom.id (PowerSeries A)) (a := r)
    (continuous_id : Continuous (RingHom.id (PowerSeries A)))
    (PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero hr) F
  have hcoeff := hsum.map (PowerSeries.coeff n) (PowerSeries.WithPiTopology.continuous_coeff A n)
  rw [← PowerSeries.coe_eval₂Hom (φ := RingHom.id (PowerSeries A))
    (continuous_id : Continuous (RingHom.id (PowerSeries A)))
    (PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero hr)] at hcoeff
  simp only [Function.comp_def, RingHom.id_apply] at hcoeff
  have hfin : ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k F * r ^ k) =
      ∑' k : ℕ, PowerSeries.coeff n (PowerSeries.coeff k F * r ^ k) := by
    refine (tsum_eq_sum fun k hk ↦ ?_).symm; rw [Finset.mem_range, not_lt] at hk
    have hord : (k : ENat) ≤ (r ^ k).order := by
      simpa using PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hr
    exact PowerSeries.coeff_of_lt_order n ((Nat.cast_lt.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
      hk)).trans_le (hord.trans (le_add_self.trans (PowerSeries.le_order_mul _ (r ^ k)))))
  rw [hfin]; exact hcoeff.tsum_eq.symm

private theorem mk_coeff_eq_evalOuterHom {A : Type*} [CommRing A] (r : PowerSeries A)
    (hr : PowerSeries.constantCoeff r = 0) (H : PowerSeries (PowerSeries A)) :
    PowerSeries.mk (fun m ↦ ∑ k ∈ Finset.range (m + 1),
      PowerSeries.coeff m (PowerSeries.coeff k H * r ^ k)) = evalOuterHom r hr H :=
  PowerSeries.ext fun m ↦ by rw [PowerSeries.coeff_mk, coeff_evalOuterHom]

/-- Continuous outer-series evaluation homomorphism `PowerSeries (PowerSeries A) →+* PowerSeries A`
substituting `r : PowerSeries A` (`constantCoeff r = 0`) for the outer indeterminate `X`. -/
noncomputable def evalOuter {A : Type*} [CommRing A] (r : PowerSeries A)
    (hr : PowerSeries.constantCoeff r = 0) : PowerSeries (PowerSeries A) →+* PowerSeries A where
  toFun F := PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k F * r ^ k)
  map_one' := by ext n; rw [PowerSeries.coeff_mk, ← coeff_evalOuterHom r hr 1 n, map_one]
  map_mul' F G := by
    ext n; rw [PowerSeries.coeff_mk, mk_coeff_eq_evalOuterHom r hr F,
      mk_coeff_eq_evalOuterHom r hr G, ← map_mul, ← coeff_evalOuterHom r hr]
  map_zero' := by ext n; simp
  map_add' F G := by
    ext n; rw [PowerSeries.coeff_mk, mk_coeff_eq_evalOuterHom r hr F,
      mk_coeff_eq_evalOuterHom r hr G, ← map_add, ← coeff_evalOuterHom r hr]

/-- Definitional function equality for `evalOuter`. -/
theorem evalOuter_def {A : Type*} [CommRing A] (r : PowerSeries A)
    (hr : PowerSeries.constantCoeff r = 0) : ⇑(evalOuter r hr) = fun F ↦ PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k F * r ^ k) := rfl

/-- Application formula for `evalOuter`. -/
theorem evalOuter_apply {A : Type*} [CommRing A] (r : PowerSeries A)
    (hr : PowerSeries.constantCoeff r = 0) (F : PowerSeries (PowerSeries A)) :
    evalOuter r hr F = PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k F * r ^ k) := rfl

@[simp] theorem coeff_evalOuter {A : Type*} [CommRing A] (r : PowerSeries A)
    (hr : PowerSeries.constantCoeff r = 0) (F : PowerSeries (PowerSeries A)) (n : ℕ) :
    PowerSeries.coeff n (evalOuter r hr F) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k F * r ^ k) := by
  rw [evalOuter_apply, PowerSeries.coeff_mk]

@[simp] theorem evalOuter_C {A : Type*} [CommRing A] (r : PowerSeries A)
    (hr : PowerSeries.constantCoeff r = 0) (c : PowerSeries A) :
    evalOuter r hr (PowerSeries.C c) = c := by
  ext n; rw [coeff_evalOuter, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [PowerSeries.coeff_C, hk0]
  · simp

@[simp] theorem evalOuter_X {A : Type*} [CommRing A] (r : PowerSeries A)
    (hr : PowerSeries.constantCoeff r = 0) : evalOuter r hr PowerSeries.X = r := by
  ext n; rw [coeff_evalOuter]; cases n with
  | zero => simp [hr]
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk1; simp [PowerSeries.coeff_X, hk1]
    · simp

open scoped PowerSeries.WithPiTopology in
/-- Continuity of `evalOuter r hr` with respect to `PowerSeries.WithPiTopology`. -/
theorem continuous_evalOuter {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (r : PowerSeries A) (hr : PowerSeries.constantCoeff r = 0) : Continuous (evalOuter r hr) := by
  classical
  refine continuous_pi_iff.mpr fun d ↦ ?_
  have hsingle : Finsupp.single () (d ()) = d := Finsupp.ext fun u ↦ by cases u; simp
  have hfun : (fun F : PowerSeries (PowerSeries A) ↦ evalOuter r hr F d) = fun F ↦
      ∑ k ∈ Finset.range (d () + 1), PowerSeries.coeff (d ()) (PowerSeries.coeff k F * r ^ k) := by
    funext F; rw [show evalOuter r hr F d = PowerSeries.coeff (d ()) (evalOuter r hr F) from
      by rw [PowerSeries.coeff, hsingle]; rfl, coeff_evalOuter]
  rw [hfun]; refine continuous_finsetSum _ fun k _ ↦ ?_
  exact (PowerSeries.WithPiTopology.continuous_coeff A (d ())).comp
    ((PowerSeries.WithPiTopology.continuous_coeff (PowerSeries A) k).mul continuous_const)

end EvalOuter

end Papers.arxiv_2109_03117
