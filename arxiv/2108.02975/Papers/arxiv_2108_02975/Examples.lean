module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshan Bi, Zhen-Feng Cai, Kit Ian Kou,
   "Biquaternion Z Transform", arXiv:2108.02975, https://arxiv.org/abs/2108.02975. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_02975.Properties

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Biquaternion Linear Recurrence Equations and Worked Z-Transform Examples

This module formalizes Section 4 of Wenshan Bi, Zhen-Feng Cai, and Kit Ian Kou,
*Biquaternion Z Transform* (`arXiv:2108.02975v1`, `elsarticle-Z-0130.tex`, lines 758–1045:
Eq. (49), Remark 4.1, Remark 4.2, and Examples 4.1–4.5) under standard Lean axioms, building on
`Papers.arxiv_2108_02975.Properties`.

## Main declarations

* `Papers.arxiv_2108_02975.rightLinearRecurrence`,
  `Papers.arxiv_2108_02975.IsHomogeneousRightRecurrence`,
  `Papers.arxiv_2108_02975.biquatZTransform_rightLinearRecurrence`,
  `Papers.arxiv_2108_02975.biquatZTransform_eq_of_isHomogeneousRightRecurrence`,
  `Papers.arxiv_2108_02975.eq_zero_of_biquatZTransform_eq_zero_exterior`,
  `Papers.arxiv_2108_02975.eq_of_biquatZTransform_eq_exterior`: general order-`M` right-side
  coefficient linear biquaternion recurrence operator, Z-domain algebraic reduction at complex
  evaluation points, and exterior uniqueness of `biquatZTransform`.
* `Papers.arxiv_2108_02975.norm_biquatI_add_biquatJ`,
  `Papers.arxiv_2108_02975.example4_1_solution_iff`,
  `Papers.arxiv_2108_02975.example4_1_zTransform`: closed-form solution `(biquatI + biquatJ) ^ n`
  and exterior Z transform for the homogeneous recurrence with coefficients `biquatI + biquatJ - 1`
  and `biquatI + biquatJ`.
* `Papers.arxiv_2108_02975.example4_2_paper_formula_disproof`,
  `Papers.arxiv_2108_02975.example4_2Sol`,
  `Papers.arxiv_2108_02975.example4_2_printed_solution_iff`,
  `Papers.arxiv_2108_02975.example4_2_printed_zTransform`,
  `Papers.arxiv_2108_02975.example4_2_repaired_solution_iff`,
  `Papers.arxiv_2108_02975.example4_2_repaired_zTransform`: disproof of `(Complex.I • biquatJ)^n`
  on the printed recurrence `f_{n+2} = 2 f_n + f_{n+1} (I j)`, exact idempotent-decomposed solution
  and Z transform of the printed initial-value problem, and exact solution `(Complex.I • biquatJ)^n`
  and Z transform of the sign-repaired recurrence `f_{n+2} = 2 f_n - f_{n+1} (I j)`.
* `Papers.arxiv_2108_02975.norm_I_biquatI_add_I`,
  `Papers.arxiv_2108_02975.example4_3_solution_iff`,
  `Papers.arxiv_2108_02975.example4_3_zTransform`: closed-form solution
  `(Complex.I • biquatI + Complex.I) ^ n` and exterior Z-domain algebraic reduction and closed form.
* `Papers.arxiv_2108_02975.pow_I_biquatK_add_one`,
  `Papers.arxiv_2108_02975.norm_I_biquatK_add_one`,
  `Papers.arxiv_2108_02975.example4_4Sol`,
  `Papers.arxiv_2108_02975.example4_4_solution_iff`,
  `Papers.arxiv_2108_02975.example4_4_zTransform`: powers and Banach-algebra norm of the null
  biquaternion `Complex.I • biquatK + 1`, exact solution `n^2 - (I k + 1)^n + (I k)^n` of the
  inhomogeneous second-order recurrence, parity specializations, and partial-fraction Z transform.
* `Papers.arxiv_2108_02975.example4_5_noncausal_zero_disproof`,
  `Papers.arxiv_2108_02975.example4_5Sol`,
  `Papers.arxiv_2108_02975.example4_5_solution_iff`,
  `Papers.arxiv_2108_02975.example4_5_conv_solution_iff`,
  `Papers.arxiv_2108_02975.example4_5_zTransform`,
  `Papers.arxiv_2108_02975.example4_5_conv_zTransform`: causal solution of the discrete
  convolution equation `∑_{n=0}^t (3 j)^n f(t - n) = (2 i)^t` via `causalShift` and its exterior Z
  transform.

## Source correspondence

* Section 4, Eq. (49) (`\label{difference}`, lines 758–770) and Remark 4.1 (`\label{step1}`–
  `\label{step4}`, lines 897–905): `rightLinearRecurrence`, `IsHomogeneousRightRecurrence`,
  `biquatZTransform_rightLinearRecurrence`, `biquatZTransform_eq_of_isHomogeneousRightRecurrence`,
  `eq_zero_of_biquatZTransform_eq_zero_exterior`, `eq_of_biquatZTransform_eq_exterior`.
* Section 4, Example 4.1 (Eqs. (50)–(54) `\label{ex1}`,
  lines 772–836): `norm_biquatI_add_biquatJ`, `example4_1_solution_iff`, `example4_1_zTransform`.
* Section 4, Example 4.2 (Eqs. (55)–(59) `\label{ex3-1}`, lines 838–865):
  `sq_I_smul_biquatJ`, `norm_I_smul_biquatJ`, `example4_2_paper_formula_disproof`, `example4_2Sol`,
  `example4_2_printed_solution_iff`, `example4_2_printed_zTransform`,
  `example4_2_repaired_solution_iff`, `example4_2_repaired_zTransform`.
* Section 4, Example 4.3 (Eqs. (60)–(64), lines 866–896): `norm_I_biquatI_add_I`,
  `example4_3_solution_iff`, `example4_3_zTransform`.
* Section 4, Example 4.4 and Remark 4.2 (Eqs. (65)–(75) `\label{F}`, lines 909–1021):
  `pow_I_biquatK_add_one`, `norm_I_biquatK_add_one`,
  `example4_4Sol`, `example4_4Sol_odd`, `example4_4Sol_even`, `example4_4_solution_iff`,
  `example4_4_zTransform`.
* Section 4, Example 4.5 (Eqs. (76)–(78) `\label{ex22}`, lines 1023–1045):
  `example4_5_noncausal_zero_disproof`, `example4_5Sol`, `example4_5_solution_iff`,
  `example4_5_conv_solution_iff`, `example4_5_zTransform`, `example4_5_conv_zTransform`.

## Formalization Notes

* Section 4, Example 4.2 (`arXiv:2108.02975v1`, Eqs. (55)–(59) on lines 838–865): because
  `(Complex.I • biquatJ) ^ 2 = (Complex.I ^ 2) • biquatJ ^ 2 = (-1) • (-1) = 1`, the claimed
  sequence `g_n = (I j)^n` satisfies `g_2 = 1`, whereas the printed recurrence
  `f_{n+2} = 2 f_n + f_{n+1} (I j)` (Eq. (55), line 841) with `f_0 = 1` and `f_1 = I j` gives
  `f_2 = 2 + (I j)^2 = 3 ≠ 1` (`example4_2_paper_formula_disproof`; note also that line 854 omits
  the right factor `I j` on `[F(x) - f_0] x`). Both natural resolutions are formalized: the unique
  solution `example4_2Sol` of the printed initial-value problem (`example4_2_printed_solution_iff`,
  `example4_2_printed_zTransform`) and the sign-repaired recurrence
  `f_{n+2} = 2 f_n - f_{n+1} (I j)` whose unique solution is `(I j)^n`
  (`example4_2_repaired_solution_iff`, `example4_2_repaired_zTransform`).
* Section 4, Example 4.5 (`arXiv:2108.02975v1`, Eqs. (76)–(78) on lines 1023–1045): in Eq. (78) on
  line 1043, applying the causal backward-shift property of Theorem 3.1(IV) to
  `-3 j x^{-1} (1 - 2 i x^{-1})^{-1}` yields `0` at `t = 0` rather than `-3 j (2 i)^{-1}`;
  evaluating `(2 i)^t - 3 j (2 i)^{t-1}` at `t = 0` via the biquaternion inverse `(2 i)^{-1}` gives
  `1 - (3 / 2) k ≠ 1 = f(0)` (`example4_5_noncausal_zero_disproof`). Using `causalShift 1` gives the
  exact solution `example4_5Sol` for all `t : ℕ` (`example4_5_solution_iff`). Minor typographical
  slips in intermediate display equations — a minus sign before `\mathcal{X}[\mathbf{f}](x)(i + j)`
  on line 816, a missing `+` at the line break on line 935, and the exponent `n` instead of `t` on
  the right-hand side `(2 i)^t` of Eq. (76) on line 1026 — are quietly normalized to match the
  surrounding derivations.
-/

public section

open Filter Topology Finset
open scoped Quaternion

namespace Papers.arxiv_2108_02975

@[simp] private theorem re_ofNat_biquat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : ℍ[ℂ]).re = ofNat(n) := rfl
@[simp] private theorem imI_ofNat_biquat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : ℍ[ℂ]).imI = 0 := rfl
@[simp] private theorem imJ_ofNat_biquat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : ℍ[ℂ]).imJ = 0 := rfl
@[simp] private theorem imK_ofNat_biquat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : ℍ[ℂ]).imK = 0 := rfl

/-! ### 1. General Right-Coefficient Linear Biquaternion Recurrences and Z-Transform Uniqueness -/

/-- General order-`M` right-coefficient linear biquaternion recurrence operator sending a sequence
`f : ℕ → ℍ[ℂ]` to `n ↦ ∑ m ∈ Finset.range (M + 1), f (n + m) * p m`. -/
def rightLinearRecurrence (M : ℕ) (p : ℕ → ℍ[ℂ]) (f : ℕ → ℍ[ℂ]) (n : ℕ) : ℍ[ℂ] :=
  ∑ m ∈ Finset.range (M + 1), f (n + m) * p m

/-- Defining finite-sum formula for `rightLinearRecurrence`. -/
theorem rightLinearRecurrence_def (M : ℕ) (p : ℕ → ℍ[ℂ]) (f : ℕ → ℍ[ℂ]) (n : ℕ) :
    rightLinearRecurrence M p f n = ∑ m ∈ Finset.range (M + 1), f (n + m) * p m := by rfl

/-- Order-zero evaluation `rightLinearRecurrence 0 p f n = f n * p 0`. -/
@[simp, grind =] theorem rightLinearRecurrence_zero (p : ℕ → ℍ[ℂ]) (f : ℕ → ℍ[ℂ]) (n : ℕ) :
    rightLinearRecurrence 0 p f n = f n * p 0 := by
  simp [rightLinearRecurrence_def]

/-- Order-successor step expansion of `rightLinearRecurrence (M + 1) p f n`. -/
theorem rightLinearRecurrence_succ (M : ℕ) (p : ℕ → ℍ[ℂ]) (f : ℕ → ℍ[ℂ]) (n : ℕ) :
    rightLinearRecurrence (M + 1) p f n =
      rightLinearRecurrence M p f n + f (n + M + 1) * p (M + 1) := by
  rw [rightLinearRecurrence_def, rightLinearRecurrence_def, Finset.sum_range_succ, Nat.add_assoc]

/-- Explicit three-term expansion of a second-order `rightLinearRecurrence`. -/
theorem rightLinearRecurrence_two (p : ℕ → ℍ[ℂ]) (f : ℕ → ℍ[ℂ]) (n : ℕ) :
    rightLinearRecurrence 2 p f n =
      f n * p 0 + f (n + 1) * p 1 + f (n + 2) * p 2 := by
  rw [rightLinearRecurrence_succ, rightLinearRecurrence_succ, rightLinearRecurrence_zero]

/-- Predicate stating that `f : ℕ → ℍ[ℂ]` satisfies the homogeneous order-`M` right-coefficient
linear biquaternion recurrence `∀ n : ℕ, rightLinearRecurrence M p f n = 0`. -/
def IsHomogeneousRightRecurrence (M : ℕ) (p : ℕ → ℍ[ℂ]) (f : ℕ → ℍ[ℂ]) : Prop :=
  ∀ n : ℕ, rightLinearRecurrence M p f n = 0

/-- Defining formula for `IsHomogeneousRightRecurrence`. -/
theorem isHomogeneousRightRecurrence_def (M : ℕ) (p : ℕ → ℍ[ℂ]) (f : ℕ → ℍ[ℂ]) :
    IsHomogeneousRightRecurrence M p f = (∀ n : ℕ, rightLinearRecurrence M p f n = 0) := by rfl

/-- Pointwise characterization of `IsHomogeneousRightRecurrence`. -/
@[simp, grind =] theorem isHomogeneousRightRecurrence_iff
    {M : ℕ} {p : ℕ → ℍ[ℂ]} {f : ℕ → ℍ[ℂ]} :
    IsHomogeneousRightRecurrence M p f ↔ ∀ n : ℕ, rightLinearRecurrence M p f n = 0 := by rfl

/-- General Z-domain algebraic reduction of an order-`M` right-coefficient linear biquaternion
recurrence at a complex evaluation point `x : ℂ`: if `BiquatZConvergesAt f (x : ℍ[ℂ])`, then
`rightLinearRecurrence M p f` also has convergent Z transform at `(x : ℍ[ℂ])`, and its Z transform
equals `𝒳[f](x) * P(x)` minus the initial-value polynomial built from `f 0, …, f (M - 1)`. -/
theorem biquatZTransform_rightLinearRecurrence (M : ℕ) (p f : ℕ → ℍ[ℂ]) {x : ℂ}
    (hf : BiquatZConvergesAt f (x : ℍ[ℂ])) :
    BiquatZConvergesAt (rightLinearRecurrence M p f) (x : ℍ[ℂ]) ∧
      biquatZTransform (rightLinearRecurrence M p f) (x : ℍ[ℂ]) =
        biquatZTransform f (x : ℍ[ℂ]) *
            (∑ m ∈ Finset.range (M + 1), ((x ^ m : ℂ) : ℍ[ℂ]) * p m) -
          ∑ m ∈ Finset.range (M + 1),
            (∑ j ∈ Finset.range m, f j * ((x ^ (m - j) : ℂ) : ℍ[ℂ])) * p m := by
  induction M with
  | zero =>
    have hfun : rightLinearRecurrence 0 p f = fun n ↦ f n * p 0 :=
      funext fun n ↦ rightLinearRecurrence_zero p f n
    obtain ⟨hconv, hz⟩ := biquatZTransform_mul_right_complex (p 0) hf
    rw [hfun]
    exact ⟨hconv, by simp [hz]⟩
  | succ M ih =>
    obtain ⟨hconvM, hzM⟩ := ih
    have hshift_conv : BiquatZConvergesAt (fun n ↦ f (n + (M + 1))) (x : ℍ[ℂ]) :=
      (biquatZConvergesAt_shift_add_iff (M + 1)).mpr hf
    obtain ⟨hterm_conv, hterm_z⟩ := biquatZTransform_mul_right_complex (p (M + 1)) hshift_conv
    have hfun :
        rightLinearRecurrence (M + 1) p f =
          fun n ↦ rightLinearRecurrence M p f n + f (n + (M + 1)) * p (M + 1) :=
      funext fun n ↦ by simpa [Nat.add_assoc] using rightLinearRecurrence_succ M p f n
    obtain ⟨hadd_conv, hadd_z⟩ := biquatZTransform_add hconvM hterm_conv
    rw [hfun]
    refine ⟨hadd_conv, ?_⟩
    rw [hadd_z, hzM, hterm_z, biquatZTransform_shift_add hf (M + 1)]
    simp_rw [← Quaternion.coe_pow]
    rw [Finset.sum_range_succ _ (M + 1), Finset.sum_range_succ _ (M + 1), mul_add, sub_mul,
      ← mul_assoc, sub_add_sub_comm]

/-- Monadic Z-domain equation for any solution `f` of `IsHomogeneousRightRecurrence M p f` whose Z
transform converges at `(x : ℍ[ℂ])`: `𝒳[f](x) * P(x)` equals the initial-value polynomial. -/
theorem biquatZTransform_eq_of_isHomogeneousRightRecurrence {M : ℕ} {p f : ℕ → ℍ[ℂ]} {x : ℂ}
    (hrec : IsHomogeneousRightRecurrence M p f) (hf : BiquatZConvergesAt f (x : ℍ[ℂ])) :
    biquatZTransform f (x : ℍ[ℂ]) *
        (∑ m ∈ Finset.range (M + 1), ((x ^ m : ℂ) : ℍ[ℂ]) * p m) =
      ∑ m ∈ Finset.range (M + 1),
        (∑ j ∈ Finset.range m, f j * ((x ^ (m - j) : ℂ) : ℍ[ℂ])) * p m := by
  have hz := (biquatZTransform_rightLinearRecurrence M p f hf).2
  have hzero : rightLinearRecurrence M p f = 0 := funext (isHomogeneousRightRecurrence_iff.mp hrec)
  rw [hzero, biquatZTransform_zero] at hz
  exact sub_eq_zero.mp hz.symm

private theorem apply_zero_eq_zero_of_biquatZTransform_eq_zero_exterior {d : ℕ → ℍ[ℂ]} {R : ℝ}
    (hd : ∀ z : ℂ, R < ‖z‖ → BiquatZConvergesAt d (z : ℍ[ℂ]))
    (hzero : ∀ z : ℂ, R < ‖z‖ → biquatZTransform d (z : ℍ[ℂ]) = 0) :
    d 0 = 0 := by
  by_contra hd0
  have hpos : 0 < ‖d 0‖ := norm_pos_iff.mpr hd0
  let r₀ : ℝ := max R 1 + 1
  have hr₀_gt_R : R < r₀ := by dsimp [r₀]; linarith [le_max_left R 1]
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [le_max_right R 1]
  have hr₀_norm : ‖(r₀ : ℂ)‖ = r₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
  have hsum_r₀ :
      Summable fun m : ℕ ↦ ‖d (m + 1) * biquatInv ((r₀ : ℂ) : ℍ[ℂ]) ^ (m + 1)‖ :=
    (_root_.summable_nat_add_iff 1).mpr
      (summable_norm_of_biquatZConvergesAt_exterior hd (x := (r₀ : ℂ)) (by rwa [hr₀_norm])).1
  let M₀ : ℝ := ∑' m : ℕ, ‖d (m + 1) * biquatInv ((r₀ : ℂ) : ℍ[ℂ]) ^ (m + 1)‖
  have hM₀_nonneg : 0 ≤ M₀ := tsum_nonneg fun _ ↦ norm_nonneg _
  let r : ℝ := r₀ + 2 * r₀ * M₀ / ‖d 0‖
  have hr_ge : r₀ ≤ r := by
    have hnn : 0 ≤ 2 * r₀ * M₀ / ‖d 0‖ := by positivity
    dsimp [r]; linarith
  have hr_pos : 0 < r := hr₀_pos.trans_le hr_ge
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hr_gt_R : R < ‖(r : ℂ)‖ := by rw [hr_norm]; exact hr₀_gt_R.trans_le hr_ge
  have hsum_r_norm :
      Summable fun m : ℕ ↦ ‖d (m + 1) * biquatInv ((r : ℂ) : ℍ[ℂ]) ^ (m + 1)‖ :=
    (_root_.summable_nat_add_iff 1).mpr
      (summable_norm_of_biquatZConvergesAt_exterior hd hr_gt_R).1
  have hsplit := (hd (r : ℂ) hr_gt_R).summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, pow_zero, mul_one, ← biquatZTransform_def, hzero (r : ℂ) hr_gt_R]
    at hsplit
  have hd0_eq : d 0 = -∑' m : ℕ, d (m + 1) * biquatInv ((r : ℂ) : ℍ[ℂ]) ^ (m + 1) :=
    eq_neg_of_add_eq_zero_left hsplit
  have hterm_le :
      ∀ m : ℕ,
        ‖d (m + 1) * biquatInv ((r : ℂ) : ℍ[ℂ]) ^ (m + 1)‖ ≤
          (r₀ / r) * ‖d (m + 1) * biquatInv ((r₀ : ℂ) : ℍ[ℂ]) ^ (m + 1)‖ := fun m ↦ by
    have hinv_le : r⁻¹ ≤ r₀⁻¹ := (inv_le_inv₀ hr_pos hr₀_pos).mpr hr_ge
    have hpow_le : r⁻¹ ^ m ≤ r₀⁻¹ ^ m := pow_le_pow_left₀ (by positivity) hinv_le m
    have hnorm_eq (s : ℝ) (hs : 0 < s) :
        ‖d (m + 1) * biquatInv ((s : ℂ) : ℍ[ℂ]) ^ (m + 1)‖ = ‖d (m + 1)‖ * s⁻¹ ^ (m + 1) := by
      rw [biquatInv_coe_complex, ← Quaternion.coe_pow, Quaternion.mul_coe_eq_smul, norm_smul,
        norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_comm]
    rw [hnorm_eq r hr_pos, hnorm_eq r₀ hr₀_pos]
    calc
      ‖d (m + 1)‖ * r⁻¹ ^ (m + 1) = ‖d (m + 1)‖ * (r⁻¹ * r⁻¹ ^ m) := by rw [pow_succ']
      _ ≤ ‖d (m + 1)‖ * (r⁻¹ * r₀⁻¹ ^ m) := by gcongr
      _ = (r₀ / r) * (‖d (m + 1)‖ * r₀⁻¹ ^ (m + 1)) := by
          have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
          rw [pow_succ', div_eq_mul_inv]; field_simp [hr₀_ne]
  have hnorm_le : ‖d 0‖ ≤ (r₀ / r) * M₀ := by
    rw [hd0_eq, norm_neg]
    exact (norm_tsum_le_tsum_norm hsum_r_norm).trans
      ((Summable.tsum_le_tsum hterm_le hsum_r_norm (hsum_r₀.mul_left (r₀ / r))).trans_eq
        tsum_mul_left)
  have hmul_le : ‖d 0‖ * r ≤ r₀ * M₀ := by
    have h := mul_le_mul_of_nonneg_right hnorm_le hr_pos.le
    have hr_ne : r ≠ 0 := hr_pos.ne'
    rwa [show (r₀ / r) * M₀ * r = r₀ * M₀ by field_simp [hr_ne]] at h
  have hmul_eq : ‖d 0‖ * r = ‖d 0‖ * r₀ + 2 * r₀ * M₀ := by
    have hd_ne : ‖d 0‖ ≠ 0 := hpos.ne'
    dsimp [r]; field_simp [hd_ne]
  linarith [mul_pos hpos hr₀_pos, mul_nonneg hr₀_pos.le hM₀_nonneg]

/-- Exterior vanishing theorem for `biquatZTransform`: if `d : ℕ → ℍ[ℂ]` has convergent Z transform
equal to `0` at all complex scalars `z : ℂ` with `R < ‖z‖`, then `d = 0`. -/
theorem eq_zero_of_biquatZTransform_eq_zero_exterior {d : ℕ → ℍ[ℂ]} {R : ℝ}
    (hd : ∀ z : ℂ, R < ‖z‖ → BiquatZConvergesAt d (z : ℍ[ℂ]))
    (hzero : ∀ z : ℂ, R < ‖z‖ → biquatZTransform d (z : ℍ[ℂ]) = 0) :
    d = 0 := by
  funext N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    let s : ℕ → ℍ[ℂ] := fun n ↦ d (n + N)
    have hs_conv : ∀ z : ℂ, R < ‖z‖ → BiquatZConvergesAt s (z : ℍ[ℂ]) := fun z hz ↦
      (biquatZConvergesAt_shift_add_iff N).mpr (hd z hz)
    have hs_zero : ∀ z : ℂ, R < ‖z‖ → biquatZTransform s (z : ℍ[ℂ]) = 0 := fun z hz ↦ by
      rw [biquatZTransform_shift_add (hd z hz) N, hzero z hz, zero_mul, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun k hk ↦ by simp [ih k (Finset.mem_range.mp hk)]
    simpa [s] using apply_zero_eq_zero_of_biquatZTransform_eq_zero_exterior hs_conv hs_zero

/-- Exterior uniqueness theorem for `biquatZTransform`: two unilateral biquaternion sequences whose
Z transforms converge and agree on `{z : ℂ | R < ‖z‖}` are identical. -/
theorem eq_of_biquatZTransform_eq_exterior {f g : ℕ → ℍ[ℂ]} {R : ℝ}
    (hf : ∀ z : ℂ, R < ‖z‖ → BiquatZConvergesAt f (z : ℍ[ℂ]))
    (hg : ∀ z : ℂ, R < ‖z‖ → BiquatZConvergesAt g (z : ℍ[ℂ]))
    (heq : ∀ z : ℂ, R < ‖z‖ → biquatZTransform f (z : ℍ[ℂ]) = biquatZTransform g (z : ℍ[ℂ])) :
    f = g := by
  have hd_zero := eq_zero_of_biquatZTransform_eq_zero_exterior (d := fun n ↦ f n - g n) (R := R)
    (fun z hz ↦ (biquatZTransform_sub (hf z hz) (hg z hz)).1)
    (fun z hz ↦ by rw [(biquatZTransform_sub (hf z hz) (hg z hz)).2, heq z hz, sub_self])
  funext n
  exact sub_eq_zero.mp (congrFun hd_zero n)

/-! ### 2. Homogeneous Recurrence with Real-Quaternion Basis Sum `i + j` -/

/-- The Banach-algebra norm of `biquatI + biquatJ` in `ℍ[ℂ]` equals `√2`. -/
theorem norm_biquatI_add_biquatJ : ‖biquatI + biquatJ‖ = Real.sqrt 2 := by
  rw [← toComplex_basisI_eq_biquatI, ← toComplex_basisJ_eq_biquatJ, ← map_add, norm_toComplex]
  let u : ℍ[ℝ] := Quaternion.basisI ℝ + Quaternion.basisJ ℝ
  have hns : u.normSq = 2 := by simp [u, Quaternion.normSq_def']; norm_num
  have hsq : ‖u‖ ^ 2 = 2 := by rw [sq, ← Quaternion.normSq_eq_norm_mul_self, hns]
  rw [← Real.sqrt_sq (norm_nonneg u), hsq]

/-- Solution characterization for the second-order homogeneous right-coefficient recurrence
`f (n + 2) = f (n + 1) * (i + j - 1) + f n * (i + j)` with `f 0 = 1` and `f 1 = i + j`:
its unique solution is `f n = (biquatI + biquatJ) ^ n`. -/
theorem example4_1_solution_iff (f : ℕ → ℍ[ℂ]) :
    (f 0 = 1 ∧ f 1 = biquatI + biquatJ ∧
        ∀ n : ℕ,
          f (n + 2) = f (n + 1) * (biquatI + biquatJ - 1) + f n * (biquatI + biquatJ)) ↔
      ∀ n : ℕ, f n = (biquatI + biquatJ) ^ n := by
  let q : ℍ[ℂ] := biquatI + biquatJ
  have hstep (n : ℕ) : q ^ (n + 1) * (q - 1) + q ^ n * q = q ^ (n + 2) := by
    rw [pow_succ, pow_succ, pow_succ]; noncomm_ring
  refine ⟨?_, fun h ↦ ⟨by simp [h 0], by simp [h 1], fun n ↦ by rw [h, h, h, hstep]⟩⟩
  rintro ⟨hf0, hf1, hrec⟩ n
  induction n using Nat.twoStepInduction with
  | zero => simpa using hf0
  | one => simpa [q] using hf1
  | more n ih0 ih1 => rw [hrec n, ih1, ih0, hstep]

/-- Exterior Z-transform convergence, intermediate Z-domain algebraic identity, and closed-form
inverse formula for the sequence solving
`f (n + 2) = f (n + 1) * (i + j - 1) + f n * (i + j)` with `f 0 = 1` and `f 1 = i + j` on
`Real.sqrt 2 < ‖x‖`. -/
theorem example4_1_zTransform {f : ℕ → ℍ[ℂ]}
    (hf0 : f 0 = 1) (hf1 : f 1 = biquatI + biquatJ)
    (hrec : ∀ n : ℕ, f (n + 2) = f (n + 1) * (biquatI + biquatJ - 1) + f n * (biquatI + biquatJ))
    {x : ℂ} (hx : Real.sqrt 2 < ‖x‖) :
    BiquatZConvergesAt f (x : ℍ[ℂ]) ∧
      (biquatZTransform f (x : ℍ[ℂ]) - 1 - (biquatI + biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) *
          ((x ^ 2 : ℂ) : ℍ[ℂ]) =
        (biquatZTransform f (x : ℍ[ℂ]) - 1) * (x : ℍ[ℂ]) * (biquatI + biquatJ - 1) +
          biquatZTransform f (x : ℍ[ℂ]) * (biquatI + biquatJ) ∧
      biquatZTransform f (x : ℍ[ℂ]) =
        biquatInv (1 - (biquatI + biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) := by
  have hsol : f = fun n ↦ (biquatI + biquatJ) ^ n :=
    funext ((example4_1_solution_iff f).mp ⟨hf0, hf1, hrec⟩)
  obtain ⟨hconv_q, hz_q⟩ :=
    biquatZTransform_geom_complex (biquatI + biquatJ) (by rwa [norm_biquatI_add_biquatJ])
  have hconv : BiquatZConvergesAt f (x : ℍ[ℂ]) := hsol ▸ hconv_q
  refine ⟨hconv, ?_, hsol ▸ hz_q⟩
  have hlhs :
      biquatZTransform (fun n ↦ f (n + 2)) (x : ℍ[ℂ]) =
        (biquatZTransform f (x : ℍ[ℂ]) - 1 - (biquatI + biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) *
          ((x ^ 2 : ℂ) : ℍ[ℂ]) := by
    rw [biquatZTransform_shift_add_factored hconv 2, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, mul_one, pow_one, hf0, hf1, biquatInv_coe_complex, Quaternion.coe_pow,
      sub_add_eq_sub_sub]
  have hs1 : BiquatZConvergesAt (fun n ↦ f (n + 1)) (x : ℍ[ℂ]) :=
    (biquatZConvergesAt_shift_add_iff 1).mpr hconv
  have hrhs :
      biquatZTransform
          (fun n ↦ f (n + 1) * (biquatI + biquatJ - 1) + f n * (biquatI + biquatJ)) (x : ℍ[ℂ]) =
        (biquatZTransform f (x : ℍ[ℂ]) - 1) * (x : ℍ[ℂ]) * (biquatI + biquatJ - 1) +
          biquatZTransform f (x : ℍ[ℂ]) * (biquatI + biquatJ) := by
    rw [(biquatZTransform_right_linear_complex (biquatI + biquatJ - 1) (biquatI + biquatJ)
      hs1 hconv).2, biquatZTransform_shift_add_factored hconv 1, Finset.sum_range_one, pow_zero,
      mul_one, hf0, pow_one]
  rw [← hlhs, ← hrhs, funext hrec]

/-! ### 3. Involutive Biquaternion Recurrence `I • j`: Disproof, Printed IVP, and Repaired IVP -/

/-- Involutive square identity `(Complex.I • biquatJ) ^ 2 = 1` in `ℍ[ℂ]`. -/
@[simp, grind =] theorem sq_I_smul_biquatJ : (Complex.I • biquatJ) ^ 2 = 1 := by
  rw [smul_pow, Complex.I_sq, biquatJ_sq, neg_smul, one_smul, neg_neg]

/-- Unit Banach-algebra norm `‖Complex.I • biquatJ‖ = 1`. -/
@[simp, grind =] theorem norm_I_smul_biquatJ : ‖Complex.I • biquatJ‖ = 1 := by
  rw [norm_smul, Complex.norm_I, norm_biquatJ, mul_one]

/-- Disproof of the formula `g n = (Complex.I • biquatJ) ^ n` for the recurrence
`f (n + 2) = (2 : ℂ) • f n + f (n + 1) * (Complex.I • biquatJ)`: although `g 0 = 1` and
`g 1 = Complex.I • biquatJ`, at `n = 0` we have `g 2 = 1 ≠ 3 = 2 • g 0 + g 1 * (I • j)`. -/
theorem example4_2_paper_formula_disproof :
    let g : ℕ → ℍ[ℂ] := fun n ↦ (Complex.I • biquatJ) ^ n
    (Complex.I • biquatJ) ^ 2 = 1 ∧
      g 0 = 1 ∧
      g 1 = Complex.I • biquatJ ∧
      g 2 = 1 ∧
      (2 : ℂ) • g 0 + g 1 * (Complex.I • biquatJ) = 3 ∧
      g 2 ≠ (2 : ℂ) • g 0 + g 1 * (Complex.I • biquatJ) := by
  dsimp only
  have hg2 : (Complex.I • biquatJ) ^ 2 = 1 := sq_I_smul_biquatJ
  have hrhs :
      (2 : ℂ) • ((Complex.I • biquatJ) ^ 0) +
        (Complex.I • biquatJ) ^ 1 * (Complex.I • biquatJ) = 3 := by
    rw [pow_zero, pow_one, ← sq, hg2]
    ext <;> simp; norm_num
  refine ⟨hg2, pow_zero _, pow_one _, hg2, hrhs, ?_⟩
  rw [hg2, hrhs]
  intro h
  have hre := congrArg QuaternionAlgebra.re h
  simp at hre

/-- Exact closed-form solution of the recurrence
`f (n + 2) = (2 : ℂ) • f n + f (n + 1) * (Complex.I • biquatJ)` with `f 0 = 1` and
`f 1 = Complex.I • biquatJ`, decomposed along the orthogonal idempotents
`(2⁻¹ : ℂ) • (1 ± Complex.I • biquatJ)`. -/
noncomputable def example4_2Sol (n : ℕ) : ℍ[ℂ] :=
  ((2 / 3 : ℂ) * (2 : ℂ) ^ n + (1 / 3 : ℂ) * (-1 : ℂ) ^ n) •
      ((2⁻¹ : ℂ) • (1 + Complex.I • biquatJ)) +
    ((2 / 3 : ℂ) * (-2 : ℂ) ^ n + (1 / 3 : ℂ)) •
      ((2⁻¹ : ℂ) • (1 - Complex.I • biquatJ))

/-- Defining idempotent-decomposition formula for `example4_2Sol`. -/
theorem example4_2Sol_def (n : ℕ) :
    example4_2Sol n =
      ((2 / 3 : ℂ) * (2 : ℂ) ^ n + (1 / 3 : ℂ) * (-1 : ℂ) ^ n) •
          ((2⁻¹ : ℂ) • (1 + Complex.I • biquatJ)) +
        ((2 / 3 : ℂ) * (-2 : ℂ) ^ n + (1 / 3 : ℂ)) •
          ((2⁻¹ : ℂ) • (1 - Complex.I • biquatJ)) := by rfl

/-- Initial value `example4_2Sol 0 = 1`. -/
@[simp, grind =] theorem example4_2Sol_zero : example4_2Sol 0 = 1 := by
  rw [example4_2Sol_def]
  ext <;> simp; ring

/-- First value `example4_2Sol 1 = Complex.I • biquatJ`. -/
@[simp, grind =] theorem example4_2Sol_one : example4_2Sol 1 = Complex.I • biquatJ := by
  rw [example4_2Sol_def]
  ext <;> simp [Complex.ext_iff] <;> ring

/-- Second value `example4_2Sol 2 = 3`. -/
@[simp, grind =] theorem example4_2Sol_two : example4_2Sol 2 = 3 := by
  rw [example4_2Sol_def]
  ext <;> simp; norm_num

private theorem idempotent_pos_mul_I_biquatJ :
    ((2⁻¹ : ℂ) • (1 + Complex.I • biquatJ)) * (Complex.I • biquatJ) =
      (2⁻¹ : ℂ) • (1 + Complex.I • biquatJ) := by
  rw [smul_mul_assoc, add_mul, one_mul, ← sq, sq_I_smul_biquatJ, add_comm]

private theorem idempotent_neg_mul_I_biquatJ :
    ((2⁻¹ : ℂ) • (1 - Complex.I • biquatJ)) * (Complex.I • biquatJ) =
      -((2⁻¹ : ℂ) • (1 - Complex.I • biquatJ)) := by
  rw [smul_mul_assoc, sub_mul, one_mul, ← sq, sq_I_smul_biquatJ, ← smul_neg, neg_sub]

private theorem I_biquatJ_mul_idempotent_pos :
    (Complex.I • biquatJ) * ((2⁻¹ : ℂ) • (1 + Complex.I • biquatJ)) =
      (2⁻¹ : ℂ) • (1 + Complex.I • biquatJ) := by
  rw [mul_smul_comm, mul_add, mul_one, ← sq, sq_I_smul_biquatJ, add_comm]

private theorem I_biquatJ_mul_idempotent_neg :
    (Complex.I • biquatJ) * ((2⁻¹ : ℂ) • (1 - Complex.I • biquatJ)) =
      -((2⁻¹ : ℂ) • (1 - Complex.I • biquatJ)) := by
  rw [mul_smul_comm, mul_sub, mul_one, ← sq, sq_I_smul_biquatJ, ← smul_neg, neg_sub]

/-- Complete solution characterization for the printed recurrence
`f (n + 2) = (2 : ℂ) • f n + f (n + 1) * (Complex.I • biquatJ)` with `f 0 = 1` and
`f 1 = Complex.I • biquatJ`: `f` solves this initial-value problem if and only if
`∀ n, f n = example4_2Sol n`. -/
theorem example4_2_printed_solution_iff (f : ℕ → ℍ[ℂ]) :
    (f 0 = 1 ∧ f 1 = Complex.I • biquatJ ∧
        ∀ n : ℕ, f (n + 2) = (2 : ℂ) • f n + f (n + 1) * (Complex.I • biquatJ)) ↔
      ∀ n : ℕ, f n = example4_2Sol n := by
  have hstep (n : ℕ) :
      example4_2Sol (n + 2) =
        (2 : ℂ) • example4_2Sol n + example4_2Sol (n + 1) * (Complex.I • biquatJ) := by
    rw [example4_2Sol_def (n + 2), example4_2Sol_def n, example4_2Sol_def (n + 1),
      smul_add (2 : ℂ), add_mul, smul_mul_assoc, idempotent_pos_mul_I_biquatJ,
      smul_mul_assoc, idempotent_neg_mul_I_biquatJ, smul_neg,
      smul_smul (2 : ℂ), smul_smul (2 : ℂ)]
    have ha :
        (2 / 3 : ℂ) * (2 : ℂ) ^ (n + 2) + (1 / 3 : ℂ) * (-1 : ℂ) ^ (n + 2) =
          2 * ((2 / 3 : ℂ) * (2 : ℂ) ^ n + (1 / 3 : ℂ) * (-1 : ℂ) ^ n) +
            ((2 / 3 : ℂ) * (2 : ℂ) ^ (n + 1) + (1 / 3 : ℂ) * (-1 : ℂ) ^ (n + 1)) := by
      simp only [pow_succ]; ring
    have hb :
        (2 / 3 : ℂ) * (-2 : ℂ) ^ (n + 2) + (1 / 3 : ℂ) =
          2 * ((2 / 3 : ℂ) * (-2 : ℂ) ^ n + (1 / 3 : ℂ)) -
            ((2 / 3 : ℂ) * (-2 : ℂ) ^ (n + 1) + (1 / 3 : ℂ)) := by
      simp only [pow_succ]; ring
    rw [ha, hb, add_smul, sub_smul]
    abel
  refine ⟨?_, fun h ↦ ⟨by simp [h 0], by simp [h 1], fun n ↦ by rw [h, h, h, hstep]⟩⟩
  rintro ⟨hf0, hf1, hrec⟩ n
  induction n using Nat.twoStepInduction with
  | zero => simpa using hf0
  | one => simpa using hf1
  | more n ih0 ih1 => rw [hrec n, ih0, ih1, ← hstep n]

/-- Exterior Z-transform convergence, intermediate Z-domain equation, idempotent closed form, and
rational biquaternion inverse formula for `example4_2Sol` on `2 < ‖x‖`. -/
theorem example4_2_printed_zTransform {x : ℂ} (hx : 2 < ‖x‖) :
    BiquatZConvergesAt example4_2Sol (x : ℍ[ℂ]) ∧
      (biquatZTransform example4_2Sol (x : ℍ[ℂ]) - 1 -
            (Complex.I • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) * ((x ^ 2 : ℂ) : ℍ[ℂ]) =
        (2 : ℂ) • biquatZTransform example4_2Sol (x : ℍ[ℂ]) +
          (biquatZTransform example4_2Sol (x : ℍ[ℂ]) - 1) * (x : ℍ[ℂ]) *
            (Complex.I • biquatJ) ∧
      biquatZTransform example4_2Sol (x : ℍ[ℂ]) =
        ((x ^ 2 * (x ^ 2 - x - 2)⁻¹ : ℂ)) • ((2⁻¹ : ℂ) • (1 + Complex.I • biquatJ)) +
          ((x ^ 2 * (x ^ 2 + x - 2)⁻¹ : ℂ)) • ((2⁻¹ : ℂ) • (1 - Complex.I • biquatJ)) ∧
      biquatZTransform example4_2Sol (x : ℍ[ℂ]) =
        ((x ^ 2 : ℂ) : ℍ[ℂ]) *
          biquatInv (((x ^ 2 - 2 : ℂ) : ℍ[ℂ]) - (x : ℍ[ℂ]) * (Complex.I • biquatJ)) := by
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hx_sub2 : x - 2 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h, Complex.norm_ofNat] at hx; linarith
  have hx_add2 : x + 2 ≠ 0 := fun h ↦ by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, Complex.norm_ofNat] at hx; linarith
  have hx_add1 : x + 1 ≠ 0 := fun h ↦ by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one] at hx; linarith
  have hx_sub1 : x - 1 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h, norm_one] at hx; linarith
  obtain ⟨hc2, hz2⟩ := biquatZTransform_classical_geom (2 : ℂ) (x := x)
    (by rwa [Complex.norm_ofNat])
  obtain ⟨hcm2, hzm2⟩ := biquatZTransform_classical_geom (-2 : ℂ) (x := x)
    (by rwa [norm_neg, Complex.norm_ofNat])
  obtain ⟨hcm1, hzm1⟩ := biquatZTransform_classical_geom (-1 : ℂ) (x := x)
    (by rw [norm_neg, norm_one]; linarith)
  obtain ⟨hc1, hz1⟩ := biquatZTransform_classical_geom (1 : ℂ) (x := x)
    (by rw [norm_one]; linarith)
  let ePos : ℍ[ℂ] := (2⁻¹ : ℂ) • (1 + Complex.I • biquatJ)
  let eNeg : ℍ[ℂ] := (2⁻¹ : ℂ) • (1 - Complex.I • biquatJ)
  let sPos : ℕ → ℍ[ℂ] := fun n ↦
    ((2 / 3 : ℂ) * (2 : ℂ) ^ n + (1 / 3 : ℂ) * (-1 : ℂ) ^ n) • ePos
  let sNeg : ℕ → ℍ[ℂ] := fun n ↦
    ((2 / 3 : ℂ) * (-2 : ℂ) ^ n + (1 / 3 : ℂ)) • eNeg
  have hsPos_eq : sPos = fun n ↦
      (2 / 3 : ℂ) • ((((2 ^ n : ℂ) : ℍ[ℂ])) * ePos) +
        (1 / 3 : ℂ) • ((((-1 : ℂ) ^ n : ℂ) : ℍ[ℂ]) * ePos) := by
    funext n; simp only [sPos, Quaternion.coe_mul_eq_smul, add_smul, mul_smul]
  have hsNeg_eq : sNeg = fun n ↦
      (2 / 3 : ℂ) • ((((-2 : ℂ) ^ n : ℂ) : ℍ[ℂ]) * eNeg) +
        (1 / 3 : ℂ) • ((((1 : ℂ) ^ n : ℂ) : ℍ[ℂ]) * eNeg) := by
    funext n; simp only [sNeg, one_pow, Quaternion.coe_mul_eq_smul, add_smul, mul_smul, one_smul]
  obtain ⟨hc2e, hz2e⟩ := biquatZTransform_mul_right_complex ePos hc2
  obtain ⟨hcm1e, hzm1e⟩ := biquatZTransform_mul_right_complex ePos hcm1
  obtain ⟨hcm2e, hzm2e⟩ := biquatZTransform_mul_right_complex eNeg hcm2
  obtain ⟨hc1e, hz1e⟩ := biquatZTransform_mul_right_complex eNeg hc1
  obtain ⟨hcPos, hzPos⟩ := biquatZTransform_add
    (biquatZConvergesAt_smul_complex (2 / 3 : ℂ) hc2e)
    (biquatZConvergesAt_smul_complex (1 / 3 : ℂ) hcm1e)
  obtain ⟨hcNeg, hzNeg⟩ := biquatZTransform_add
    (biquatZConvergesAt_smul_complex (2 / 3 : ℂ) hcm2e)
    (biquatZConvergesAt_smul_complex (1 / 3 : ℂ) hc1e)
  rw [← hsPos_eq] at hcPos hzPos
  rw [← hsNeg_eq] at hcNeg hzNeg
  have hsol_split : example4_2Sol = fun n ↦ sPos n + sNeg n := funext example4_2Sol_def
  obtain ⟨hconv, hz_sum⟩ := biquatZTransform_add hcPos hcNeg
  rw [← hsol_split] at hconv hz_sum
  have hquad_pos : x ^ 2 - x - 2 = (x - 2) * (x + 1) := by ring
  have hquad_neg : x ^ 2 + x - 2 = (x + 2) * (x - 1) := by ring
  have hquad_pos_ne : x ^ 2 - x - 2 ≠ 0 := hquad_pos ▸ mul_ne_zero hx_sub2 hx_add1
  have hquad_neg_ne : x ^ 2 + x - 2 ≠ 0 := hquad_neg ▸ mul_ne_zero hx_add2 hx_sub1
  have hscalar_pos :
      (2 / 3 : ℂ) * (1 - 2 * x⁻¹)⁻¹ + (1 / 3 : ℂ) * (1 - (-1) * x⁻¹)⁻¹ =
        x ^ 2 * (x ^ 2 - x - 2)⁻¹ := by
    have h1 : 1 - 2 * x⁻¹ = (x - 2) * x⁻¹ := by field_simp [hx_ne]
    have h2 : 1 - (-1) * x⁻¹ = (x + 1) * x⁻¹ := by field_simp [hx_ne]; ring
    rw [h1, h2, hquad_pos]; field_simp [hx_ne, hx_sub2, hx_add1]; ring
  have hscalar_neg :
      (2 / 3 : ℂ) * (1 - (-2) * x⁻¹)⁻¹ + (1 / 3 : ℂ) * (1 - 1 * x⁻¹)⁻¹ =
        x ^ 2 * (x ^ 2 + x - 2)⁻¹ := by
    have h1 : 1 - (-2) * x⁻¹ = (x + 2) * x⁻¹ := by field_simp [hx_ne]; ring
    have h2 : 1 - 1 * x⁻¹ = (x - 1) * x⁻¹ := by field_simp [hx_ne]
    rw [h1, h2, hquad_neg]; field_simp [hx_ne, hx_add2, hx_sub1]; ring
  have hz_idem :
      biquatZTransform example4_2Sol (x : ℍ[ℂ]) =
        ((x ^ 2 * (x ^ 2 - x - 2)⁻¹ : ℂ)) • ePos +
          ((x ^ 2 * (x ^ 2 + x - 2)⁻¹ : ℂ)) • eNeg := by
    rw [hz_sum, hzPos, hzNeg, biquatZTransform_smul_complex, biquatZTransform_smul_complex,
      biquatZTransform_smul_complex, biquatZTransform_smul_complex, hz2e, hzm1e, hzm2e, hz1e,
      hz2, hzm1, hzm2, hz1]
    simp only [Quaternion.coe_mul_eq_smul, smul_smul, ← add_smul, hscalar_pos, hscalar_neg]
  have hrec : ∀ n : ℕ,
      example4_2Sol (n + 2) =
        (2 : ℂ) • example4_2Sol n + example4_2Sol (n + 1) * (Complex.I • biquatJ) :=
    ((example4_2_printed_solution_iff example4_2Sol).mpr fun _ ↦ rfl).2.2
  have hz_eq :
      (biquatZTransform example4_2Sol (x : ℍ[ℂ]) - 1 -
            (Complex.I • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) * ((x ^ 2 : ℂ) : ℍ[ℂ]) =
        (2 : ℂ) • biquatZTransform example4_2Sol (x : ℍ[ℂ]) +
          (biquatZTransform example4_2Sol (x : ℍ[ℂ]) - 1) * (x : ℍ[ℂ]) *
            (Complex.I • biquatJ) := by
    have hlhs :
        biquatZTransform (fun n ↦ example4_2Sol (n + 2)) (x : ℍ[ℂ]) =
          (biquatZTransform example4_2Sol (x : ℍ[ℂ]) - 1 -
              (Complex.I • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) * ((x ^ 2 : ℂ) : ℍ[ℂ]) := by
      rw [biquatZTransform_shift_add_factored hconv 2, Finset.sum_range_succ, Finset.sum_range_one,
        pow_zero, mul_one, pow_one, example4_2Sol_zero, example4_2Sol_one, biquatInv_coe_complex,
        Quaternion.coe_pow, sub_add_eq_sub_sub]
    have hs1 : BiquatZConvergesAt (fun n ↦ example4_2Sol (n + 1)) (x : ℍ[ℂ]) :=
      (biquatZConvergesAt_shift_add_iff 1).mpr hconv
    obtain ⟨hsmul_c, hsmul_z⟩ := biquatZTransform_mul_left ((2 : ℂ) : ℍ[ℂ]) hconv
    obtain ⟨hr_c, hr_z⟩ := biquatZTransform_mul_right_complex (Complex.I • biquatJ) hs1
    have hcoe : (fun n ↦ ((2 : ℂ) : ℍ[ℂ]) * example4_2Sol n) =
        fun n ↦ (2 : ℂ) • example4_2Sol n :=
      funext fun _ ↦ Quaternion.coe_mul_eq_smul 2 _
    rw [hcoe] at hsmul_c hsmul_z
    have hrhs :
        biquatZTransform
            (fun n ↦ (2 : ℂ) • example4_2Sol n +
              example4_2Sol (n + 1) * (Complex.I • biquatJ)) (x : ℍ[ℂ]) =
          (2 : ℂ) • biquatZTransform example4_2Sol (x : ℍ[ℂ]) +
            (biquatZTransform example4_2Sol (x : ℍ[ℂ]) - 1) * (x : ℍ[ℂ]) *
              (Complex.I • biquatJ) := by
      rw [(biquatZTransform_add hsmul_c hr_c).2, hsmul_z, Quaternion.coe_mul_eq_smul, hr_z,
        biquatZTransform_shift_add_factored hconv 1, Finset.sum_range_one, pow_zero, mul_one,
        example4_2Sol_zero, pow_one]
    rw [← hlhs, ← hrhs, funext hrec]
  let D : ℍ[ℂ] := ((x ^ 2 - 2 : ℂ) : ℍ[ℂ]) - (x : ℍ[ℂ]) * (Complex.I • biquatJ)
  let R : ℍ[ℂ] := (x ^ 2 - x - 2)⁻¹ • ePos + (x ^ 2 + x - 2)⁻¹ • eNeg
  have hDR : D * R = 1 := by
    have hePos_D : D * ePos = (x ^ 2 - x - 2) • ePos := by
      dsimp [D]
      rw [sub_mul, Quaternion.coe_mul_eq_smul, mul_assoc, Quaternion.coe_mul_eq_smul,
        show (Complex.I • biquatJ) * ePos = ePos from I_biquatJ_mul_idempotent_pos, ← sub_smul]
      congr 1; ring
    have heNeg_D : D * eNeg = (x ^ 2 + x - 2) • eNeg := by
      dsimp [D]
      rw [sub_mul, Quaternion.coe_mul_eq_smul, mul_assoc, Quaternion.coe_mul_eq_smul,
        show (Complex.I • biquatJ) * eNeg = -eNeg from I_biquatJ_mul_idempotent_neg, smul_neg,
        sub_neg_eq_add, ← add_smul]
      congr 1; ring
    have h1 : (x ^ 2 - x - 2)⁻¹ • ((x ^ 2 - x - 2) • ePos) = ePos := by
      rw [smul_smul, inv_mul_cancel₀ hquad_pos_ne, one_smul]
    have h2 : (x ^ 2 + x - 2)⁻¹ • ((x ^ 2 + x - 2) • eNeg) = eNeg := by
      rw [smul_smul, inv_mul_cancel₀ hquad_neg_ne, one_smul]
    rw [show R = (x ^ 2 - x - 2)⁻¹ • ePos + (x ^ 2 + x - 2)⁻¹ • eNeg from rfl,
      mul_add, mul_smul_comm (x ^ 2 - x - 2)⁻¹ D ePos, mul_smul_comm (x ^ 2 + x - 2)⁻¹ D eNeg,
      hePos_D, heNeg_D, h1, h2]
    dsimp [ePos, eNeg]
    ext <;> simp; ring
  have hD_unit : IsUnit D := by
    rw [Quaternion.isUnit_iff_normSq_ne_zero]
    have hns : D.normSq = (x ^ 2 - x - 2) * (x ^ 2 + x - 2) := by
      suffices (x ^ 2 - 2) * (x ^ 2 - 2) + (Complex.I * x) * (Complex.I * x) =
          (x ^ 2 - x - 2) * (x ^ 2 + x - 2) by
        dsimp [D]; simpa [Quaternion.normSq_def', sq] using this
      rw [show (Complex.I * x) * (Complex.I * x) = (Complex.I * Complex.I) * x ^ 2 by ring,
        Complex.I_mul_I]; ring
    rw [hns]; exact mul_ne_zero hquad_pos_ne hquad_neg_ne
  have hinv_D : biquatInv D = R := by
    rw [← mul_one (biquatInv D), ← hDR, ← mul_assoc, biquatInv_mul hD_unit, one_mul]
  have hz_rat :
      biquatZTransform example4_2Sol (x : ℍ[ℂ]) = ((x ^ 2 : ℂ) : ℍ[ℂ]) * biquatInv D := by
    rw [hz_idem, hinv_D, Quaternion.coe_mul_eq_smul, smul_add,
      smul_smul (x ^ 2) (x ^ 2 - x - 2)⁻¹ ePos, smul_smul (x ^ 2) (x ^ 2 + x - 2)⁻¹ eNeg]
  exact ⟨hconv, hz_eq, hz_idem, hz_rat⟩

/-- Solution characterization for the sign-repaired second-order recurrence
`f (n + 2) = (2 : ℂ) • f n - f (n + 1) * (Complex.I • biquatJ)` with `f 0 = 1` and
`f 1 = Complex.I • biquatJ`: its unique solution is `f n = (Complex.I • biquatJ) ^ n`. -/
theorem example4_2_repaired_solution_iff (f : ℕ → ℍ[ℂ]) :
    (f 0 = 1 ∧ f 1 = Complex.I • biquatJ ∧
        ∀ n : ℕ, f (n + 2) = (2 : ℂ) • f n - f (n + 1) * (Complex.I • biquatJ)) ↔
      ∀ n : ℕ, f n = (Complex.I • biquatJ) ^ n := by
  let u : ℍ[ℂ] := Complex.I • biquatJ
  have hstep (n : ℕ) : (2 : ℂ) • u ^ n - u ^ (n + 1) * u = u ^ (n + 2) := by
    rw [pow_succ u n, mul_assoc, ← sq, sq_I_smul_biquatJ, mul_one,
      pow_add u n 2, sq_I_smul_biquatJ, mul_one,
      show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul, add_sub_cancel_right]
  refine ⟨?_, fun h ↦ ⟨by simp [h 0], by simp [h 1], fun n ↦ by rw [h, h, h, hstep]⟩⟩
  rintro ⟨hf0, hf1, hrec⟩ n
  induction n using Nat.twoStepInduction with
  | zero => simpa using hf0
  | one => simpa [u] using hf1
  | more n ih0 ih1 => rw [hrec n, ih0, ih1, hstep]

/-- Exterior Z-transform convergence and closed-form inverse formula for the sign-repaired
recurrence `f (n + 2) = (2 : ℂ) • f n - f (n + 1) * (Complex.I • biquatJ)` on `1 < ‖x‖`. -/
theorem example4_2_repaired_zTransform {f : ℕ → ℍ[ℂ]}
    (hf0 : f 0 = 1) (hf1 : f 1 = Complex.I • biquatJ)
    (hrec : ∀ n : ℕ, f (n + 2) = (2 : ℂ) • f n - f (n + 1) * (Complex.I • biquatJ))
    {x : ℂ} (hx : 1 < ‖x‖) :
    BiquatZConvergesAt f (x : ℍ[ℂ]) ∧
      biquatZTransform f (x : ℍ[ℂ]) =
        biquatInv (1 - (Complex.I • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) := by
  have hsol : f = fun n ↦ (Complex.I • biquatJ) ^ n :=
    funext ((example4_2_repaired_solution_iff f).mp ⟨hf0, hf1, hrec⟩)
  rw [hsol]
  exact biquatZTransform_geom_complex (Complex.I • biquatJ) (by rwa [norm_I_smul_biquatJ])

/-! ### 4. Homogeneous Recurrence with Complexified Basis Element `I • i + I` -/

/-- The Banach-algebra norm of `Complex.I • biquatI + (Complex.I : ℍ[ℂ])` equals `√2`. -/
theorem norm_I_biquatI_add_I :
    ‖Complex.I • biquatI + (Complex.I : ℍ[ℂ])‖ = Real.sqrt 2 := by
  have hfactor :
      Complex.I • biquatI + (Complex.I : ℍ[ℂ]) =
        Complex.I • Quaternion.toComplex (1 + Quaternion.basisI ℝ) := by
    rw [map_add, map_one, toComplex_basisI_eq_biquatI, smul_add, Algebra.smul_def Complex.I 1,
      mul_one, Quaternion.algebraMap_def, add_comm]
  rw [hfactor, norm_smul, Complex.norm_I, one_mul, norm_toComplex]
  let u : ℍ[ℝ] := 1 + Quaternion.basisI ℝ
  have hns : u.normSq = 2 := by simp [u, Quaternion.normSq_def']; norm_num
  have hsq : ‖u‖ ^ 2 = 2 := by rw [sq, ← Quaternion.normSq_eq_norm_mul_self, hns]
  rw [← Real.sqrt_sq (norm_nonneg u), hsq]

/-- Solution characterization for the second-order homogeneous recurrence
`f (n + 2) = f (n + 1) * (-2 * I⁻¹) + 2 • f n` with `f 0 = 1` and `f 1 = I • i + I`:
its unique solution is `f n = (Complex.I • biquatI + (Complex.I : ℍ[ℂ])) ^ n`. -/
theorem example4_3_solution_iff (f : ℕ → ℍ[ℂ]) :
    (f 0 = 1 ∧ f 1 = Complex.I • biquatI + (Complex.I : ℍ[ℂ]) ∧
        ∀ n : ℕ,
          f (n + 2) =
            f (n + 1) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) + (2 : ℂ) • f n) ↔
      ∀ n : ℕ, f n = (Complex.I • biquatI + (Complex.I : ℍ[ℂ])) ^ n := by
  let q : ℍ[ℂ] := Complex.I • biquatI + (Complex.I : ℍ[ℂ])
  have hq_quad : q * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) + ((2 : ℂ) : ℍ[ℂ]) = q * q := by
    dsimp [q]
    rw [Complex.inv_I]
    ext <;> simp [Complex.ext_iff]; norm_num
  have hstep (n : ℕ) :
      q ^ (n + 1) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) + (2 : ℂ) • q ^ n = q ^ (n + 2) := by
    rw [pow_succ, mul_assoc, ← Quaternion.coe_mul_eq_smul,
      (commute_coe_complex 2 (q ^ n)).eq, ← mul_add, hq_quad, ← mul_assoc, ← pow_succ, ← pow_succ]
  refine ⟨?_, fun h ↦ ⟨by simp [h 0], by simp [h 1], fun n ↦ by rw [h, h, h, hstep]⟩⟩
  rintro ⟨hf0, hf1, hrec⟩ n
  induction n using Nat.twoStepInduction with
  | zero => simpa using hf0
  | one => simpa [q] using hf1
  | more n ih0 ih1 => rw [hrec n, ih1, ih0, hstep]

/-- Exterior Z-transform convergence, monadic Z-domain algebraic equation, and closed-form inverse
formula for `f (n + 2) = f (n + 1) * (-2 * I⁻¹) + 2 • f n` with `f 0 = 1` and
`f 1 = I • i + I` on `Real.sqrt 2 < ‖x‖`. -/
theorem example4_3_zTransform {f : ℕ → ℍ[ℂ]}
    (hf0 : f 0 = 1) (hf1 : f 1 = Complex.I • biquatI + (Complex.I : ℍ[ℂ]))
    (hrec : ∀ n : ℕ,
      f (n + 2) = f (n + 1) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) + (2 : ℂ) • f n)
    {x : ℂ} (hx : Real.sqrt 2 < ‖x‖) :
    BiquatZConvergesAt f (x : ℍ[ℂ]) ∧
      biquatZTransform f (x : ℍ[ℂ]) *
          (((x ^ 2 + 2 * Complex.I⁻¹ * x - 2 : ℂ)) : ℍ[ℂ]) =
        (x : ℍ[ℂ]) *
          ((x : ℍ[ℂ]) + Complex.I • biquatI + (Complex.I : ℍ[ℂ]) +
            ((2 * Complex.I⁻¹ : ℂ) : ℍ[ℂ])) ∧
      biquatZTransform f (x : ℍ[ℂ]) =
        biquatInv (1 - (Complex.I • biquatI + (Complex.I : ℍ[ℂ])) * ((x⁻¹ : ℂ) : ℍ[ℂ])) := by
  let q : ℍ[ℂ] := Complex.I • biquatI + (Complex.I : ℍ[ℂ])
  have hsol : f = fun n ↦ q ^ n :=
    funext ((example4_3_solution_iff f).mp ⟨hf0, hf1, hrec⟩)
  obtain ⟨hconv_q, hz_q⟩ :=
    biquatZTransform_geom_complex q (by dsimp [q]; rwa [norm_I_biquatI_add_I])
  have hconv : BiquatZConvergesAt f (x : ℍ[ℂ]) := hsol ▸ hconv_q
  refine ⟨hconv, ?_, hsol ▸ hz_q⟩
  let F : ℍ[ℂ] := biquatZTransform f (x : ℍ[ℂ])
  have hlhs : biquatZTransform (fun n ↦ f (n + 2)) (x : ℍ[ℂ]) =
      F * (x : ℍ[ℂ]) ^ 2 - (x : ℍ[ℂ]) ^ 2 - q * (x : ℍ[ℂ]) := by
    rw [(biquatZTransform_shift_two hconv).2, hf0, one_mul, hf1]
  have hs1 : BiquatZConvergesAt (fun n ↦ f (n + 1)) (x : ℍ[ℂ]) :=
    (biquatZConvergesAt_shift_add_iff 1).mpr hconv
  obtain ⟨hrc, hrz⟩ :=
    biquatZTransform_mul_right_complex (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) hs1
  obtain ⟨hlc, hlz⟩ := biquatZTransform_mul_left ((2 : ℂ) : ℍ[ℂ]) hconv
  have hcoe : (fun n ↦ ((2 : ℂ) : ℍ[ℂ]) * f n) = fun n ↦ (2 : ℂ) • f n :=
    funext fun n ↦ Quaternion.coe_mul_eq_smul 2 (f n)
  rw [hcoe] at hlc hlz
  have hrhs :
      biquatZTransform
          (fun n ↦ f (n + 1) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) + (2 : ℂ) • f n) (x : ℍ[ℂ]) =
        (F * (x : ℍ[ℂ]) - (x : ℍ[ℂ])) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) +
          ((2 : ℂ) : ℍ[ℂ]) * F := by
    rw [(biquatZTransform_add hrc hlc).2, hrz, (biquatZTransform_shift_one hconv).2, hf0, one_mul,
      hlz]
  have heq_z :
      F * (x : ℍ[ℂ]) ^ 2 - (x : ℍ[ℂ]) ^ 2 - q * (x : ℍ[ℂ]) =
        (F * (x : ℍ[ℂ]) - (x : ℍ[ℂ])) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) +
          ((2 : ℂ) : ℍ[ℂ]) * F := by
    rw [← hlhs, ← hrhs, funext hrec]
  have hF_lhs :
      F * (((x ^ 2 + 2 * Complex.I⁻¹ * x - 2 : ℂ)) : ℍ[ℂ]) =
        F * (x : ℍ[ℂ]) ^ 2 -
          (F * (x : ℍ[ℂ])) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) -
          ((2 : ℂ) : ℍ[ℂ]) * F := by
    have hpoly :
        (((x ^ 2 + 2 * Complex.I⁻¹ * x - 2 : ℂ)) : ℍ[ℂ]) =
          (x : ℍ[ℂ]) ^ 2 - (x : ℍ[ℂ]) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) -
            ((2 : ℂ) : ℍ[ℂ]) := by
      have hc : x ^ 2 + 2 * Complex.I⁻¹ * x - 2 = x ^ 2 - x * (-2 * Complex.I⁻¹) - 2 := by ring
      rw [hc, Quaternion.coe_sub, Quaternion.coe_sub, Quaternion.coe_mul, Quaternion.coe_pow]
    rw [hpoly, mul_sub, mul_sub, mul_assoc, (commute_coe_complex 2 F).symm.eq]
  have hF_rhs :
      (x : ℍ[ℂ]) * ((x : ℍ[ℂ]) + q + ((2 * Complex.I⁻¹ : ℂ) : ℍ[ℂ])) =
        (x : ℍ[ℂ]) ^ 2 + q * (x : ℍ[ℂ]) -
          (x : ℍ[ℂ]) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) := by
    rw [mul_add, mul_add, ← sq, (commute_coe_complex x q).eq]
    have hneg : (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) = -((2 * Complex.I⁻¹ : ℂ) : ℍ[ℂ]) := by
      rw [← Quaternion.coe_neg]; congr 1; ring
    rw [hneg, mul_neg, sub_neg_eq_add]
  change F * (((x ^ 2 + 2 * Complex.I⁻¹ * x - 2 : ℂ)) : ℍ[ℂ]) =
    (x : ℍ[ℂ]) * ((x : ℍ[ℂ]) + Complex.I • biquatI + (Complex.I : ℍ[ℂ]) +
      ((2 * Complex.I⁻¹ : ℂ) : ℍ[ℂ]))
  rw [show (x : ℍ[ℂ]) + Complex.I • biquatI + (Complex.I : ℍ[ℂ]) = (x : ℍ[ℂ]) + q from
    add_assoc _ _ _, hF_lhs, hF_rhs]
  rw [sub_mul] at heq_z
  calc
    F * (x : ℍ[ℂ]) ^ 2 - F * (x : ℍ[ℂ]) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) -
        ((2 : ℂ) : ℍ[ℂ]) * F
        = (F * (x : ℍ[ℂ]) ^ 2 - (x : ℍ[ℂ]) ^ 2 - q * (x : ℍ[ℂ])) -
            (F * (x : ℍ[ℂ]) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) -
              (x : ℍ[ℂ]) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) + ((2 : ℂ) : ℍ[ℂ]) * F) +
            ((x : ℍ[ℂ]) ^ 2 + q * (x : ℍ[ℂ]) -
              (x : ℍ[ℂ]) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ])) := by abel
    _ = (x : ℍ[ℂ]) ^ 2 + q * (x : ℍ[ℂ]) -
          (x : ℍ[ℂ]) * (((-2 * Complex.I⁻¹ : ℂ)) : ℍ[ℂ]) := by rw [heq_z, sub_self, zero_add]

/-! ### 5. Inhomogeneous Second-Order Recurrence with Null Biquaternions -/

/-- Involutive square identity `(Complex.I • biquatK) ^ 2 = 1` in `ℍ[ℂ]`. -/
@[simp, grind =] theorem sq_I_smul_biquatK : (Complex.I • biquatK) ^ 2 = 1 := by
  rw [smul_pow, Complex.I_sq, biquatK_sq, neg_smul, one_smul, neg_neg]

/-- Unit Banach-algebra norm `‖Complex.I • biquatK‖ = 1`. -/
@[simp, grind =] theorem norm_I_smul_biquatK : ‖Complex.I • biquatK‖ = 1 := by
  rw [norm_smul, Complex.norm_I, norm_biquatK, mul_one]

/-- Positive powers of the null biquaternion `Complex.I • biquatK + 1`: for `1 ≤ n`,
`(Complex.I • biquatK + 1) ^ n = ((2 : ℂ) ^ (n - 1)) • (Complex.I • biquatK + 1)`. -/
theorem pow_I_biquatK_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Complex.I • biquatK + 1) ^ n = ((2 : ℂ) ^ (n - 1)) • (Complex.I • biquatK + 1) := by
  let w : ℍ[ℂ] := Complex.I • biquatK + 1
  have hw_sq : w * w = (2 : ℂ) • w := by
    dsimp [w]; ext <;> simp [Complex.ext_iff] <;> norm_num
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    change w ^ (m + 1 + 1) = ((2 : ℂ) ^ (m + 1)) • w
    rw [pow_succ w (m + 1), ih, smul_mul_assoc, hw_sq, smul_smul, ← pow_succ]

/-- The Banach-algebra norm of the null biquaternion `Complex.I • biquatK + 1` equals `2`. -/
theorem norm_I_biquatK_add_one : ‖Complex.I • biquatK + 1‖ = 2 := by
  let w : ℍ[ℂ] := Complex.I • biquatK + 1
  have hw_ne : w ≠ 0 := fun h ↦ by
    have hre := congrArg QuaternionAlgebra.re h
    simp [w] at hre
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_le : ‖w‖ ≤ 2 := by
    calc
      ‖w‖ ≤ ‖Complex.I • biquatK‖ + ‖(1 : ℍ[ℂ])‖ := norm_add_le _ _
      _ = 2 := by rw [norm_I_smul_biquatK, norm_one]; norm_num
  have hw_sq : w * w = (2 : ℂ) • w := by
    simpa [w, sq] using pow_I_biquatK_add_one (n := 2) (by omega)
  have hw_mul : 2 * ‖w‖ ≤ ‖w‖ * ‖w‖ := by
    calc
      2 * ‖w‖ = ‖(2 : ℂ)‖ * ‖w‖ := by rw [Complex.norm_ofNat]
      _ = ‖(2 : ℂ) • w‖ := (norm_smul (2 : ℂ) w).symm
      _ = ‖w * w‖ := by rw [← hw_sq]
      _ ≤ ‖w‖ * ‖w‖ := norm_mul_le w w
  nlinarith

/-- Closed-form solution `n^2 - (Complex.I • biquatK + 1)^n + (Complex.I • biquatK)^n` of the
inhomogeneous second-order biquaternion recurrence with null-biquaternion forcing. -/
def example4_4Sol (n : ℕ) : ℍ[ℂ] :=
  ((n ^ 2 : ℕ) : ℍ[ℂ]) - (Complex.I • biquatK + 1) ^ n + (Complex.I • biquatK) ^ n

/-- Defining formula for `example4_4Sol`. -/
theorem example4_4Sol_def (n : ℕ) :
    example4_4Sol n =
      ((n ^ 2 : ℕ) : ℍ[ℂ]) - (Complex.I • biquatK + 1) ^ n + (Complex.I • biquatK) ^ n := by rfl

/-- Initial value `example4_4Sol 0 = 0`. -/
@[simp, grind =] theorem example4_4Sol_zero : example4_4Sol 0 = 0 := by
  simp [example4_4Sol_def]

/-- First value `example4_4Sol 1 = 0`. -/
@[simp, grind =] theorem example4_4Sol_one : example4_4Sol 1 = 0 := by
  simp [example4_4Sol_def]

/-- Odd-index presentation of `example4_4Sol`: when `Odd n`,
`example4_4Sol n = n^2 - (Complex.I • biquatK + 1)^n + Complex.I • biquatK`. -/
theorem example4_4Sol_odd {n : ℕ} (hn : Odd n) :
    example4_4Sol n =
      ((n ^ 2 : ℕ) : ℍ[ℂ]) - (Complex.I • biquatK + 1) ^ n + Complex.I • biquatK := by
  obtain ⟨k, rfl⟩ := hn
  rw [example4_4Sol_def, pow_add (Complex.I • biquatK) (2 * k) 1,
    pow_mul (Complex.I • biquatK) 2 k, sq_I_smul_biquatK, one_pow, one_mul, pow_one]

/-- Even-index presentation of `example4_4Sol`: when `Even n`,
`example4_4Sol n = n^2 - (Complex.I • biquatK + 1)^n + 1`. -/
theorem example4_4Sol_even {n : ℕ} (hn : Even n) :
    example4_4Sol n =
      ((n ^ 2 : ℕ) : ℍ[ℂ]) - (Complex.I • biquatK + 1) ^ n + 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [example4_4Sol_def, ← two_mul, pow_mul (Complex.I • biquatK) 2 k, sq_I_smul_biquatK, one_pow]

/-- Solution characterization for the inhomogeneous second-order recurrence
`f (n + 2) - 2 • f (n + 1) + f n = 2 + (2 - (2 * I) • k) * (I • k) ^ n - (I • k + 1) ^ n`
with homogeneous initial data `f 0 = 0` and `f 1 = 0`: its unique solution is `example4_4Sol`. -/
theorem example4_4_solution_iff (f : ℕ → ℍ[ℂ]) :
    (f 0 = 0 ∧ f 1 = 0 ∧
        ∀ n : ℕ,
          f (n + 2) - (2 : ℂ) • f (n + 1) + f n =
            2 + (2 - (2 * Complex.I) • biquatK) * (Complex.I • biquatK) ^ n -
              (Complex.I • biquatK + 1) ^ n) ↔
      ∀ n : ℕ, f n = example4_4Sol n := by
  let w : ℍ[ℂ] := Complex.I • biquatK + 1
  let u : ℍ[ℂ] := Complex.I • biquatK
  have hw_step (n : ℕ) : w ^ (n + 2) - (2 : ℂ) • w ^ (n + 1) + w ^ n = w ^ n := by
    have hw_sq : w * w = (2 : ℂ) • w := by
      simpa [w, sq] using pow_I_biquatK_add_one (n := 2) (by omega)
    have hw2 : w ^ (n + 2) = (2 : ℂ) • w ^ (n + 1) := by
      rw [pow_succ w (n + 1), pow_succ w n, mul_assoc, hw_sq, mul_smul_comm]
    rw [hw2, sub_self, zero_add]
  have hu_step (n : ℕ) :
      u ^ (n + 2) - (2 : ℂ) • u ^ (n + 1) + u ^ n =
        (2 - (2 * Complex.I) • biquatK) * u ^ n := by
    have hu2 : u ^ (n + 2) = u ^ n := by rw [pow_add, sq_I_smul_biquatK, mul_one]
    have htwo_u : u ^ n + u ^ n = (2 : ℂ) • u ^ n := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [hu2, pow_succ' u n, sub_add_eq_add_sub, htwo_u]
    have hcoeff :
        (2 : ℂ) • u ^ n - (2 : ℂ) • (u * u ^ n) =
          ((2 : ℂ) • (1 : ℍ[ℂ]) - (2 : ℂ) • u) * u ^ n := by
      rw [sub_mul, smul_mul_assoc (2 : ℂ) (1 : ℍ[ℂ]) (u ^ n), one_mul,
        smul_mul_assoc (2 : ℂ) u (u ^ n)]
    rw [hcoeff]
    congr 1
    dsimp [u]
    rw [smul_smul]
    ext <;> simp
  have hpoly_step (n : ℕ) :
      (((n + 2) ^ 2 : ℕ) : ℍ[ℂ]) - (2 : ℂ) • (((n + 1) ^ 2 : ℕ) : ℍ[ℂ]) +
        ((n ^ 2 : ℕ) : ℍ[ℂ]) = 2 := by
    have hcast (m : ℕ) : ((m : ℕ) : ℍ[ℂ]) = ((m : ℂ) : ℍ[ℂ]) := rfl
    rw [hcast, hcast, hcast, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul,
      ← Quaternion.coe_sub, ← Quaternion.coe_add, show (2 : ℍ[ℂ]) = ((2 : ℂ) : ℍ[ℂ]) by rfl]
    congr 1; push_cast; ring
  have hsol_step (n : ℕ) :
      example4_4Sol (n + 2) - (2 : ℂ) • example4_4Sol (n + 1) + example4_4Sol n =
        2 + (2 - (2 * Complex.I) • biquatK) * u ^ n - w ^ n := by
    rw [example4_4Sol_def (n + 2), example4_4Sol_def (n + 1), example4_4Sol_def n]
    change ((((n + 2) ^ 2 : ℕ) : ℍ[ℂ]) - w ^ (n + 2) + u ^ (n + 2)) -
        (2 : ℂ) • ((((n + 1) ^ 2 : ℕ) : ℍ[ℂ]) - w ^ (n + 1) + u ^ (n + 1)) +
        (((n ^ 2 : ℕ) : ℍ[ℂ]) - w ^ n + u ^ n) =
      2 + (2 - (2 * Complex.I) • biquatK) * u ^ n - w ^ n
    rw [smul_add, smul_sub]
    calc
      ((((n + 2) ^ 2 : ℕ) : ℍ[ℂ]) - w ^ (n + 2) + u ^ (n + 2)) -
          ((2 : ℂ) • (((n + 1) ^ 2 : ℕ) : ℍ[ℂ]) - (2 : ℂ) • w ^ (n + 1) +
            (2 : ℂ) • u ^ (n + 1)) +
          (((n ^ 2 : ℕ) : ℍ[ℂ]) - w ^ n + u ^ n)
          = ((((n + 2) ^ 2 : ℕ) : ℍ[ℂ]) - (2 : ℂ) • (((n + 1) ^ 2 : ℕ) : ℍ[ℂ]) +
              ((n ^ 2 : ℕ) : ℍ[ℂ])) +
              (u ^ (n + 2) - (2 : ℂ) • u ^ (n + 1) + u ^ n) -
              (w ^ (n + 2) - (2 : ℂ) • w ^ (n + 1) + w ^ n) := by abel
      _ = 2 + (2 - (2 * Complex.I) • biquatK) * u ^ n - w ^ n := by
          rw [hpoly_step n, hu_step n, hw_step n]
  refine ⟨?_, fun h ↦ ⟨by simp [h 0], by simp [h 1], fun n ↦ by rw [h, h, h, hsol_step]⟩⟩
  rintro ⟨hf0, hf1, hrec⟩ n
  induction n using Nat.twoStepInduction with
  | zero => simpa using hf0
  | one => simpa using hf1
  | more n ih0 ih1 =>
    have hf_eq := hrec n
    have hg_eq := hsol_step n
    dsimp [u, w] at hg_eq
    rw [← hg_eq, ih0, ih1] at hf_eq
    exact sub_eq_zero.mp (by
      have hsub := sub_eq_zero.mpr hf_eq
      abel_nf at hsub ⊢
      exact hsub)

/-- Exterior Z-transform convergence and partial-fraction closed-form formula for the inhomogeneous
second-order biquaternion recurrence with null-biquaternion forcing on `2 < ‖x‖`. -/
theorem example4_4_zTransform {f : ℕ → ℍ[ℂ]}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hrec : ∀ n : ℕ,
      f (n + 2) - (2 : ℂ) • f (n + 1) + f n =
        2 + (2 - (2 * Complex.I) • biquatK) * (Complex.I • biquatK) ^ n -
          (Complex.I • biquatK + 1) ^ n)
    {x : ℂ} (hx : 2 < ‖x‖) :
    BiquatZConvergesAt f (x : ℍ[ℂ]) ∧
      biquatZTransform f (x : ℍ[ℂ]) =
        (2 : ℂ) • (1 - Complex.I • biquatK) * (((x - 1)⁻¹ ^ 2 : ℂ) : ℍ[ℂ]) *
            biquatInv (1 - (Complex.I • biquatK) * ((x⁻¹ : ℂ) : ℍ[ℂ])) +
          (((2 * x * (x - 1)⁻¹ ^ 3 : ℂ)) : ℍ[ℂ]) -
          (((x - 1)⁻¹ ^ 2 : ℂ) : ℍ[ℂ]) *
            biquatInv (1 - (Complex.I • biquatK + 1) * ((x⁻¹ : ℂ) : ℍ[ℂ])) := by
  have hsol : f = example4_4Sol :=
    funext ((example4_4_solution_iff f).mp ⟨hf0, hf1, hrec⟩)
  have hx1 : 1 < ‖x‖ := by linarith
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hx_sub1 : x - 1 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h, norm_one] at hx; linarith
  have hconst1 : ∀ z : ℂ, 1 < ‖z‖ → BiquatZConvergesAt (fun _ : ℕ ↦ (1 : ℍ[ℂ])) (z : ℍ[ℂ]) :=
    fun z hz ↦ by
      simpa using (biquatZTransform_classical_geom (1 : ℂ) (x := z) (by rwa [norm_one])).1
  have hnat1 : ∀ z : ℂ, 1 < ‖z‖ → BiquatZConvergesAt (fun n : ℕ ↦ (n : ℍ[ℂ])) (z : ℍ[ℂ]) :=
    fun z hz ↦ by simpa using (hasDerivAt_biquatZTransform_complex hconst1 hz).1
  have hnat2 : BiquatZConvergesAt (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ])) (x : ℍ[ℂ]) := by
    have hc := (hasDerivAt_biquatZTransform_complex hnat1 hx1).1
    have hfn : (fun n : ℕ ↦ (n : ℍ[ℂ]) * (n : ℍ[ℂ])) = fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℍ[ℂ]) :=
      funext fun n ↦ by rw [Nat.cast_pow, sq]
    rwa [hfn] at hc
  obtain ⟨hc_w, hz_w⟩ := biquatZTransform_geom_complex (Complex.I • biquatK + 1)
    (x := x) (by rwa [norm_I_biquatK_add_one])
  obtain ⟨hc_u, hz_u⟩ := biquatZTransform_geom_complex (Complex.I • biquatK)
    (x := x) (by rwa [norm_I_smul_biquatK])
  have hconv_sol : BiquatZConvergesAt example4_4Sol (x : ℍ[ℂ]) := by
    have hc_add := (biquatZTransform_add (biquatZTransform_sub hnat2 hc_w).1 hc_u).1
    have hfn : (fun n ↦ (((n ^ 2 : ℕ) : ℍ[ℂ]) - (Complex.I • biquatK + 1) ^ n) +
        (Complex.I • biquatK) ^ n) = example4_4Sol :=
      funext fun n ↦ (example4_4Sol_def n).symm
    rwa [hfn] at hc_add
  have hconv : BiquatZConvergesAt f (x : ℍ[ℂ]) := hsol ▸ hconv_sol
  refine ⟨hconv, ?_⟩
  let F : ℍ[ℂ] := biquatZTransform f (x : ℍ[ℂ])
  obtain ⟨hs2_c, hs2_z⟩ := biquatZTransform_shift_two hconv
  obtain ⟨hs1_c, hs1_z⟩ := biquatZTransform_shift_one hconv
  rw [hf0, hf1, zero_mul, sub_zero, zero_mul, sub_zero] at hs2_z
  rw [hf0, zero_mul, sub_zero] at hs1_z
  have hs1_smul_c : BiquatZConvergesAt (fun n ↦ (2 : ℂ) • f (n + 1)) (x : ℍ[ℂ]) :=
    biquatZConvergesAt_smul_complex (2 : ℂ) hs1_c
  obtain ⟨hlhs_sub_c, hlhs_sub_z⟩ := biquatZTransform_sub hs2_c hs1_smul_c
  obtain ⟨_, hlhs_z⟩ := biquatZTransform_add hlhs_sub_c hconv
  rw [hlhs_sub_z, hs2_z, biquatZTransform_smul_complex, hs1_z] at hlhs_z
  have hlhs_factor :
      F * (x : ℍ[ℂ]) ^ 2 - (2 : ℂ) • (F * (x : ℍ[ℂ])) + F =
        F * (((x - 1) ^ 2 : ℂ) : ℍ[ℂ]) := by
    have hsmul : (2 : ℂ) • (F * (x : ℍ[ℂ])) = F * ((2 * x : ℂ) : ℍ[ℂ]) := by
      rw [← Quaternion.coe_mul_eq_smul, (commute_coe_complex 2 (F * (x : ℍ[ℂ]))).eq,
        mul_assoc, ← Quaternion.coe_mul, mul_comm x 2]
    have hpoly :
        (((x - 1) ^ 2 : ℂ) : ℍ[ℂ]) = (x : ℍ[ℂ]) ^ 2 - ((2 * x : ℂ) : ℍ[ℂ]) + 1 := by
      have hc : (x - 1) ^ 2 = x ^ 2 - 2 * x + 1 := by ring
      rw [hc, Quaternion.coe_add, Quaternion.coe_sub, Quaternion.coe_pow, Quaternion.coe_one]
    rw [hsmul, hpoly, mul_add, mul_sub, mul_one]
  rw [hlhs_factor] at hlhs_z
  obtain ⟨hc1, hz1⟩ := biquatZTransform_classical_geom (1 : ℂ) (x := x) (by rwa [norm_one])
  have hfn2 : (fun _ : ℕ ↦ (2 : ℍ[ℂ])) = fun n : ℕ ↦ (2 : ℂ) • (((1 ^ n : ℂ) : ℍ[ℂ])) := by
    funext n; ext <;> simp
  have hc2 : BiquatZConvergesAt (fun _ : ℕ ↦ (2 : ℍ[ℂ])) (x : ℍ[ℂ]) := by
    rw [hfn2]; exact biquatZConvergesAt_smul_complex (2 : ℂ) hc1
  have hz2 : biquatZTransform (fun _ : ℕ ↦ (2 : ℍ[ℂ])) (x : ℍ[ℂ]) =
      (((2 * x * (x - 1)⁻¹ : ℂ)) : ℍ[ℂ]) := by
    rw [hfn2, biquatZTransform_smul_complex, hz1, Quaternion.smul_coe]
    congr 1
    have h1 : 1 - 1 * x⁻¹ = (x - 1) * x⁻¹ := by field_simp [hx_ne]
    rw [h1]; field_simp [hx_ne, hx_sub1]
  obtain ⟨hc_mid, hz_mid⟩ := biquatZTransform_mul_left (2 - (2 * Complex.I) • biquatK) hc_u
  obtain ⟨hc_rhs12, hz_rhs12⟩ := biquatZTransform_add hc2 hc_mid
  obtain ⟨_, hz_rhs⟩ := biquatZTransform_sub hc_rhs12 hc_w
  rw [hz_rhs12, hz2, hz_mid, hz_u, hz_w] at hz_rhs
  rw [funext hrec] at hlhs_z
  have hF_mul :
      F * (((x - 1) ^ 2 : ℂ) : ℍ[ℂ]) =
        (((2 * x * (x - 1)⁻¹ : ℂ)) : ℍ[ℂ]) +
          (2 - (2 * Complex.I) • biquatK) *
            biquatInv (1 - (Complex.I • biquatK) * ((x⁻¹ : ℂ) : ℍ[ℂ])) -
          biquatInv (1 - (Complex.I • biquatK + 1) * ((x⁻¹ : ℂ) : ℍ[ℂ])) :=
    hlhs_z.symm.trans hz_rhs
  have hcancel :
      F * (((x - 1) ^ 2 : ℂ) : ℍ[ℂ]) * (((x - 1)⁻¹ ^ 2 : ℂ) : ℍ[ℂ]) = F := by
    rw [mul_assoc, ← Quaternion.coe_mul,
      show (x - 1) ^ 2 * (x - 1)⁻¹ ^ 2 = 1 by field_simp [hx_sub1],
      Quaternion.coe_one, mul_one]
  have htwo_coeff : 2 - (2 * Complex.I) • biquatK = (2 : ℂ) • (1 - Complex.I • biquatK) := by
    ext <;> simp
  have hmul_eq := congrArg (fun q : ℍ[ℂ] ↦ q * (((x - 1)⁻¹ ^ 2 : ℂ) : ℍ[ℂ])) hF_mul
  rw [hcancel, sub_mul, add_mul, ← Quaternion.coe_mul] at hmul_eq
  have hterm1 : 2 * x * (x - 1)⁻¹ * (x - 1)⁻¹ ^ 2 = 2 * x * (x - 1)⁻¹ ^ 3 := by ring
  have hterm2 :
      (2 - (2 * Complex.I) • biquatK) *
          biquatInv (1 - (Complex.I • biquatK) * ((x⁻¹ : ℂ) : ℍ[ℂ])) *
          (((x - 1)⁻¹ ^ 2 : ℂ) : ℍ[ℂ]) =
        (2 : ℂ) • (1 - Complex.I • biquatK) * (((x - 1)⁻¹ ^ 2 : ℂ) : ℍ[ℂ]) *
          biquatInv (1 - (Complex.I • biquatK) * ((x⁻¹ : ℂ) : ℍ[ℂ])) := by
    rw [htwo_coeff, mul_assoc ((2 : ℂ) • (1 - Complex.I • biquatK)),
      (commute_coe_complex ((x - 1)⁻¹ ^ 2) _).symm.eq, ← mul_assoc]
  have hterm3 :
      biquatInv (1 - (Complex.I • biquatK + 1) * ((x⁻¹ : ℂ) : ℍ[ℂ])) *
          (((x - 1)⁻¹ ^ 2 : ℂ) : ℍ[ℂ]) =
        (((x - 1)⁻¹ ^ 2 : ℂ) : ℍ[ℂ]) *
          biquatInv (1 - (Complex.I • biquatK + 1) * ((x⁻¹ : ℂ) : ℍ[ℂ])) :=
    (commute_coe_complex ((x - 1)⁻¹ ^ 2) _).symm.eq
  rw [hterm1, hterm2, hterm3, add_comm (((2 * x * (x - 1)⁻¹ ^ 3 : ℂ)) : ℍ[ℂ])] at hmul_eq
  exact hmul_eq

/-! ### 6. Unilateral Convolution Equation and Causal Shift Disproof at `t = 0` -/

/-- Non-causal evaluation disproof at `t = 0`: interpreting `(2 i)^t - (3 j) * (2 i)^{t - 1}` at
`t = 0` via the biquaternion inverse `biquatInv ((2 : ℂ) • biquatI)` yields
`1 - (3 / 2 : ℂ) • biquatK ≠ 1`, violating the `t = 0` convolution equation `(3 j)^0 * f 0 = 1`. -/
theorem example4_5_noncausal_zero_disproof :
    (1 : ℍ[ℂ]) - ((3 : ℂ) • biquatJ) * biquatInv ((2 : ℂ) • biquatI) =
        1 - ((3 / 2 : ℂ) • biquatK) ∧
      (1 : ℍ[ℂ]) - ((3 / 2 : ℂ) • biquatK) ≠ 1 ∧
      (1 : ℍ[ℂ]) - ((3 : ℂ) • biquatJ) * biquatInv ((2 : ℂ) • biquatI) ≠ 1 := by
  have hunit : IsUnit ((2 : ℂ) • biquatI) := by
    rw [Quaternion.isUnit_iff_normSq_ne_zero]; simp [Quaternion.normSq_def']
  have hinv : biquatInv ((2 : ℂ) • biquatI) = -((2⁻¹ : ℂ) • biquatI) := by
    have hmul : ((2 : ℂ) • biquatI) * (-((2⁻¹ : ℂ) • biquatI)) = 1 := by
      rw [mul_neg, smul_mul_smul_comm, ← sq, biquatI_sq]
      ext <;> simp
    rw [← mul_one (biquatInv ((2 : ℂ) • biquatI)), ← hmul, ← mul_assoc, biquatInv_mul hunit,
      one_mul]
  have heq :
      (1 : ℍ[ℂ]) - ((3 : ℂ) • biquatJ) * biquatInv ((2 : ℂ) • biquatI) =
        1 - ((3 / 2 : ℂ) • biquatK) := by
    rw [hinv, mul_neg, smul_mul_smul_comm, biquatJ_mul_biquatI, smul_neg, neg_neg]
    ext <;> simp; norm_num
  have hne : (1 : ℍ[ℂ]) - ((3 / 2 : ℂ) • biquatK) ≠ 1 := by
    intro h
    have himK := congrArg QuaternionAlgebra.imK h
    simp at himK
  exact ⟨heq, hne, heq.symm ▸ hne⟩

/-- Exact causal solution `((2 : ℂ) • biquatI) ^ t - ((3 : ℂ) • biquatJ) * causalShift 1 (...) t`
of the discrete biquaternion convolution equation `∑_{n=0}^t (3 j)^n f(t - n) = (2 i)^t`. -/
def example4_5Sol (t : ℕ) : ℍ[ℂ] :=
  ((2 : ℂ) • biquatI) ^ t - ((3 : ℂ) • biquatJ) * causalShift 1 (fun k ↦ ((2 : ℂ) • biquatI) ^ k) t

/-- Defining formula for `example4_5Sol`. -/
theorem example4_5Sol_def (t : ℕ) :
    example4_5Sol t =
      ((2 : ℂ) • biquatI) ^ t -
        ((3 : ℂ) • biquatJ) * causalShift 1 (fun k ↦ ((2 : ℂ) • biquatI) ^ k) t := by rfl

/-- Initial value `example4_5Sol 0 = 1`. -/
@[simp, grind =] theorem example4_5Sol_zero : example4_5Sol 0 = 1 := by
  simp [example4_5Sol_def]

/-- Positive-time value `example4_5Sol (t + 1) = (2 • i) ^ (t + 1) - (3 • j) * (2 • i) ^ t`. -/
@[simp, grind =] theorem example4_5Sol_succ (t : ℕ) :
    example4_5Sol (t + 1) =
      ((2 : ℂ) • biquatI) ^ (t + 1) - ((3 : ℂ) • biquatJ) * ((2 : ℂ) • biquatI) ^ t := by
  simp [example4_5Sol_def]

private theorem geom_conv_step (a : ℍ[ℂ]) (f : ℕ → ℍ[ℂ]) (t : ℕ) :
    ∑ n ∈ Finset.range (t + 2), a ^ n * f (t + 1 - n) =
      f (t + 1) + a * ∑ n ∈ Finset.range (t + 1), a ^ n * f (t - n) := by
  rw [Finset.sum_range_succ', pow_zero, Nat.sub_zero, one_mul, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [pow_succ', mul_assoc, Nat.succ_sub_succ_eq_sub]

/-- Complete solution characterization for the discrete convolution equation
`∀ t, ∑ n ∈ Finset.range (t + 1), ((3 : ℂ) • biquatJ) ^ n * f (t - n) = ((2 : ℂ) • biquatI) ^ t`:
`f` satisfies this equation if and only if `∀ t : ℕ, f t = example4_5Sol t`. -/
theorem example4_5_solution_iff (f : ℕ → ℍ[ℂ]) :
    (∀ t : ℕ,
        ∑ n ∈ Finset.range (t + 1), ((3 : ℂ) • biquatJ) ^ n * f (t - n) =
          ((2 : ℂ) • biquatI) ^ t) ↔
      ∀ t : ℕ, f t = example4_5Sol t := by
  let a : ℍ[ℂ] := (3 : ℂ) • biquatJ
  refine ⟨fun h t ↦ ?_, fun hf t ↦ ?_⟩
  · cases t with
    | zero => simpa using h 0
    | succ t =>
      have h1 := h (t + 1)
      rw [geom_conv_step a f t, h t] at h1
      rw [example4_5Sol_succ]
      exact eq_sub_of_add_eq h1
  · induction t with
    | zero => simp [hf 0]
    | succ t ih =>
      rw [geom_conv_step a f t, ih, hf (t + 1), example4_5Sol_succ]
      abel

/-- Function-level `biquatConv` solution characterization:
`biquatConv (fun n ↦ ((3 : ℂ) • biquatJ) ^ n) f = (fun t ↦ ((2 : ℂ) • biquatI) ^ t)` holds if and
only if `f = example4_5Sol`. -/
theorem example4_5_conv_solution_iff (f : ℕ → ℍ[ℂ]) :
    biquatConv (fun n ↦ ((3 : ℂ) • biquatJ) ^ n) f = (fun t ↦ ((2 : ℂ) • biquatI) ^ t) ↔
      f = example4_5Sol := by
  rw [funext_iff, funext_iff]
  simp_rw [biquatConv_eq_sum_right]
  exact example4_5_solution_iff f

/-- Exterior Z-transform convergence of `example4_5Sol` on `2 < ‖x‖`. -/
theorem biquatZConvergesAt_example4_5Sol {x : ℂ} (hx : 2 < ‖x‖) :
    BiquatZConvergesAt example4_5Sol (x : ℍ[ℂ]) := by
  have hnorm2 : ‖(2 : ℂ) • biquatI‖ < ‖x‖ := by
    rwa [norm_smul, Complex.norm_ofNat, norm_biquatI, mul_one]
  have hb := (biquatZTransform_geom_complex ((2 : ℂ) • biquatI) hnorm2).1
  have hshift : BiquatZConvergesAt (causalShift 1 (fun k ↦ ((2 : ℂ) • biquatI) ^ k)) (x : ℍ[ℂ]) :=
    (biquatZConvergesAt_causalShift_iff 1).mpr hb
  have hsub := (biquatZTransform_sub hb (biquatZTransform_mul_left ((3 : ℂ) • biquatJ) hshift).1).1
  have hfn :
      (fun t ↦ ((2 : ℂ) • biquatI) ^ t -
        ((3 : ℂ) • biquatJ) * causalShift 1 (fun k ↦ ((2 : ℂ) • biquatI) ^ k) t) =
        example4_5Sol :=
    funext fun t ↦ (example4_5Sol_def t).symm
  rwa [hfn] at hsub

/-- Convolution Z-domain product equation and causal-shift expansion for `example4_5Sol` on
`3 < ‖x‖`. -/
theorem example4_5_conv_zTransform {x : ℂ} (hx : 3 < ‖x‖) :
    biquatInv (1 - ((3 : ℂ) • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) *
        biquatZTransform example4_5Sol (x : ℍ[ℂ]) =
      biquatInv (1 - ((2 : ℂ) • biquatI) * ((x⁻¹ : ℂ) : ℍ[ℂ])) ∧
    biquatZTransform example4_5Sol (x : ℍ[ℂ]) =
      biquatInv (1 - ((2 : ℂ) • biquatI) * ((x⁻¹ : ℂ) : ℍ[ℂ])) -
        ((3 : ℂ) • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ]) *
          biquatInv (1 - ((2 : ℂ) • biquatI) * ((x⁻¹ : ℂ) : ℍ[ℂ])) := by
  have hg_ext : ∀ z : ℂ, 3 < ‖z‖ →
      BiquatZConvergesAt (fun n ↦ ((3 : ℂ) • biquatJ) ^ n) (z : ℍ[ℂ]) := fun z hz ↦
    (biquatZTransform_geom_complex ((3 : ℂ) • biquatJ)
      (by rwa [norm_smul, Complex.norm_ofNat, norm_biquatJ, mul_one])).1
  have hf_ext : ∀ z : ℂ, 2 < ‖z‖ → BiquatZConvergesAt example4_5Sol (z : ℍ[ℂ]) :=
    fun _ hz ↦ biquatZConvergesAt_example4_5Sol hz
  have hconv_prod := (biquatZTransform_biquatConv hg_ext hf_ext (max_lt hx (by linarith))).2
  rw [(example4_5_conv_solution_iff example4_5Sol).mpr rfl] at hconv_prod
  have hz3 := (biquatZTransform_geom_complex ((3 : ℂ) • biquatJ) (x := x)
    (by rw [norm_smul, Complex.norm_ofNat, norm_biquatJ, mul_one]; exact hx)).2
  have hz2_pair := biquatZTransform_geom_complex ((2 : ℂ) • biquatI) (x := x)
    (by rw [norm_smul, Complex.norm_ofNat, norm_biquatI, mul_one]; linarith)
  rw [hz3, hz2_pair.2] at hconv_prod
  refine ⟨hconv_prod.symm, ?_⟩
  have hshift_conv :
      BiquatZConvergesAt (causalShift 1 (fun k ↦ ((2 : ℂ) • biquatI) ^ k)) (x : ℍ[ℂ]) :=
    (biquatZConvergesAt_causalShift_iff 1).mpr hz2_pair.1
  obtain ⟨hmul_c, hmul_z⟩ := biquatZTransform_mul_left ((3 : ℂ) • biquatJ) hshift_conv
  have hsub_z := (biquatZTransform_sub hz2_pair.1 hmul_c).2
  have hfn :
      (fun t ↦ ((2 : ℂ) • biquatI) ^ t -
        ((3 : ℂ) • biquatJ) * causalShift 1 (fun k ↦ ((2 : ℂ) • biquatI) ^ k) t) =
        example4_5Sol :=
    funext fun t ↦ (example4_5Sol_def t).symm
  rw [hfn] at hsub_z
  rw [hsub_z, hmul_z, biquatZTransform_causalShift hz2_pair.1 1, pow_one, biquatInv_coe_complex,
    hz2_pair.2,
    (commute_coe_complex x⁻¹ (biquatInv (1 - ((2 : ℂ) • biquatI) * ((x⁻¹ : ℂ) : ℍ[ℂ])))).symm.eq,
    ← mul_assoc]

/-- Exterior Z-transform convergence and factored closed-form product formula for `example4_5Sol`
on `3 < ‖x‖`. -/
theorem example4_5_zTransform {x : ℂ} (hx : 3 < ‖x‖) :
    BiquatZConvergesAt example4_5Sol (x : ℍ[ℂ]) ∧
      biquatZTransform example4_5Sol (x : ℍ[ℂ]) =
        (1 - ((3 : ℂ) • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) *
          biquatInv (1 - ((2 : ℂ) • biquatI) * ((x⁻¹ : ℂ) : ℍ[ℂ])) := by
  refine ⟨biquatZConvergesAt_example4_5Sol (by linarith), ?_⟩
  have hx_pos : 0 < ‖x‖ := by linarith
  have hnorm_lt : ‖((3 : ℂ) • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])‖ < 1 := by
    rw [Quaternion.mul_coe_eq_smul, norm_smul, norm_smul, norm_inv, Complex.norm_ofNat,
      norm_biquatJ, mul_one, inv_mul_lt_iff₀ hx_pos, mul_one]
    exact hx
  have hunit : IsUnit (1 - ((3 : ℂ) • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) :=
    isUnit_one_sub_of_norm_lt_one hnorm_lt
  have hprod := (example4_5_conv_zTransform hx).1
  calc
    biquatZTransform example4_5Sol (x : ℍ[ℂ])
        = (1 - ((3 : ℂ) • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) *
            (biquatInv (1 - ((3 : ℂ) • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) *
              biquatZTransform example4_5Sol (x : ℍ[ℂ])) := by
          rw [← mul_assoc, mul_biquatInv hunit, one_mul]
    _ = (1 - ((3 : ℂ) • biquatJ) * ((x⁻¹ : ℂ) : ℍ[ℂ])) *
          biquatInv (1 - ((2 : ℂ) • biquatI) * ((x⁻¹ : ℂ) : ℍ[ℂ])) := by
          rw [hprod]

end Papers.arxiv_2108_02975
