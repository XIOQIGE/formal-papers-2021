module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanti V. Mardia, Stuart Barber, Philippa M.
   Burdett, John T. Kent, Thomas Hamelryck, "Mixture models for spherical data with applications
   to protein bioinformatics", arXiv:2104.13140, https://arxiv.org/abs/2104.13140. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Kent Normalizing Constant, Amos Backwards Recursion, and Anisotropy Condition Number

Formalization of the series representation (Eq. (5)) and partial derivatives of the Kent
normalizing constant `c(κ, β)`, Amos's backwards recursion for modified Bessel functions
`I_{2j + 1/2}(κ)`, and the high-concentration covariance condition number `CN` (Eq. (7))
from Mardia, Barber, Burdett, Kent, and Hamelryck (*Mixture models for spherical data with
applications to protein bioinformatics*, `arXiv:2104.13140`, §§2.1–2.3).

## Main declarations

* `Papers.arxiv_2104_13140.kentNormConstTerm`, `Papers.arxiv_2104_13140.kentNormConst`:
  the `j`-th term and exact infinite series `c(κ, β)` of the Kent normalizing constant on `S²`,
  together with `kentNormConstTerm_eq_besselI`, `hasSum_kentNormConst_besselI`,
  `kentNormConst_pos`, `kentNormConst_zero_beta`, `kentNormConst_zero_zero`, and tail truncation
  bound `abs_kentNormConst_sub_sum_range_le`.
* `Papers.arxiv_2104_13140.amos_besselI_recurrence`,
  `Papers.arxiv_2104_13140.amos_besselIRatio_recurrence`,
  `Papers.arxiv_2104_13140.amos_besselI_eq_prod_besselIRatio`,
  `Papers.arxiv_2104_13140.amos_besselI_half_odd`,
  `Papers.arxiv_2104_13140.amos_besselI_one_half`: Amos's backwards recursion for `I_ν(x)` and
  its half-integer specialization `I_{2j + 1/2}(κ)`.
* `Papers.arxiv_2104_13140.hasDerivAt_kentNormConst_kappa`,
  `Papers.arxiv_2104_13140.hasDerivAt_kentNormConst_beta`,
  `Papers.arxiv_2104_13140.hasDerivAt_log_kentNormConst_kappa`,
  `Papers.arxiv_2104_13140.hasDerivAt_log_kentNormConst_beta`: termwise analytic partial
  derivatives of `c(κ, β)` and `log c(κ, β)` with respect to `κ` and `β`.
* `Papers.arxiv_2104_13140.kentConditionNumber`: condition number `(κ + 2β) / (κ - 2β)` of
  the high-concentration bivariate normal covariance matrix, with `one_le_kentConditionNumber`,
  `kentConditionNumber_eq_one_iff`, and `strictMonoOn_kentConditionNumber_beta`.

## Source correspondence

* `d23-for-arxiv.tex`, §2.1 (Eq. (5), lines 309–341): `kentNormConstTerm`, `kentNormConst`,
  `hasSum_kentNormConst_besselI`, `amos_besselI_recurrence`, `amos_besselIRatio_recurrence`,
  `amos_besselI_eq_prod_besselIRatio`, `amos_besselI_half_odd`, `amos_besselI_one_half`,
  `abs_kentNormConst_sub_sum_range_le`.
* `d23-for-arxiv.tex`, §2.2 (Eq. (7), lines 361–368): `kentConditionNumber` and its
  isotropic/monotonicity properties.
* `d23-for-arxiv.tex`, §2.3 (lines 421–432):
  `hasDerivAt_kentNormConst_kappa`, `hasDerivAt_kentNormConst_beta`,
  `hasDerivAt_log_kentNormConst_kappa`, `hasDerivAt_log_kentNormConst_beta`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2104_13140

/-! ### 1. Kent Normalizing Constant Series (Eq. (5)) -/

/-- Desingularized `j`-th term of the Kent normalizing constant series (Eq. (5)),
extending `2π (Γ(j + 1/2) / Γ(j + 1)) β^{2j} (κ/2)^{-2j - 1/2} I_{2j + 1/2}(κ)` real-analytically
across `κ = 0`. -/
noncomputable def kentNormConstTerm (κ β : ℝ) (j : ℕ) : ℝ :=
  2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * β ^ (2 * j) *
    (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re

/-- Definitional unfolding of `kentNormConstTerm`. -/
theorem kentNormConstTerm_def (κ β : ℝ) (j : ℕ) :
    kentNormConstTerm κ β j =
      2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * β ^ (2 * j) *
        (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)}
          ((κ / 2) ^ 2 : ℝ)).re := rfl

/-- For `0 < κ`, `kentNormConstTerm κ β j` equals the exact Bessel-series term
`2π (Γ(j + 1/2) / Γ(j + 1)) β^{2j} (κ/2)^{-2j - 1/2} I_{2j + 1/2}(κ)` (Eq. (5)). -/
theorem kentNormConstTerm_eq_besselI {κ : ℝ} (hκ : 0 < κ) (β : ℝ) (j : ℕ) :
    kentNormConstTerm κ β j =
      2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * β ^ (2 * j) *
        (κ / 2) ^ (-(2 * (j : ℝ) + 1 / 2)) * Real.besselI (2 * (j : ℝ) + 1 / 2) κ := by
  have hκ2 : 0 < κ / 2 := half_pos hκ
  have hord : (2 * (j : ℝ) + 1 / 2) + 1 = 2 * (j : ℝ) + 3 / 2 := by ring
  rw [kentNormConstTerm_def, Real.besselI_eq_rpow_mul, hord]
  set C := 2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * β ^ (2 * j)
  set H := (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re
  calc C * H =
        C * (((κ / 2) ^ (-(2 * (j : ℝ) + 1 / 2)) *
          (κ / 2) ^ (2 * (j : ℝ) + 1 / 2)) * H) := by
        rw [← Real.rpow_add hκ2, neg_add_cancel, Real.rpow_zero, one_mul]
    _ = C * (κ / 2) ^ (-(2 * (j : ℝ) + 1 / 2)) * ((κ / 2) ^ (2 * (j : ℝ) + 1 / 2) * H) := by ring

private lemma regularizedHGFun_re_nonneg {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    0 ≤ (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℝ)).re := by
  refine (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re b y).nonneg fun m ↦ ?_
  have hm : 0 < b + (m : ℝ) := by linarith [m.cast_nonneg (α := ℝ)]
  have := Real.Gamma_pos_of_pos hm
  positivity

private lemma regularizedHGFun_re_pos {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    0 < (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℝ)).re := by
  have hsum := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re b y
  have hterm (m : ℕ) : 0 ≤ y ^ m / (m.factorial * Real.Gamma (b + m)) := by
    have hm : 0 < b + (m : ℝ) := by linarith [m.cast_nonneg (α := ℝ)]
    have := Real.Gamma_pos_of_pos hm
    positivity
  have h0 : 0 < y ^ 0 / ((0 : ℕ).factorial * Real.Gamma (b + (0 : ℕ))) := by
    have := Real.Gamma_pos_of_pos hb
    simpa using inv_pos.mpr this
  calc (0 : ℝ) < y ^ 0 / ((0 : ℕ).factorial * Real.Gamma (b + (0 : ℕ))) := h0
    _ = ∑ m ∈ ({0} : Finset ℕ), y ^ m / (m.factorial * Real.Gamma (b + m)) := by simp
    _ ≤ ∑' m : ℕ, y ^ m / (m.factorial * Real.Gamma (b + m)) :=
        hsum.summable.sum_le_tsum {0} fun m _ ↦ hterm m
    _ = (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℝ)).re := hsum.tsum_eq

private lemma gamma_le_gamma_add_nat {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    Real.Gamma x ≤ Real.Gamma (x + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : 1 ≤ x + k := by linarith [k.cast_nonneg (α := ℝ)]
    have hcast : x + ((k + 1 : ℕ) : ℝ) = (x + k) + 1 := by push_cast; ring
    rw [hcast, Real.Gamma_add_one (by linarith)]
    calc Real.Gamma x ≤ Real.Gamma (x + k) := ih
      _ = 1 * Real.Gamma (x + k) := (one_mul _).symm
      _ ≤ (x + k) * Real.Gamma (x + k) :=
          mul_le_mul_of_nonneg_right hxk (Real.Gamma_pos_of_pos (by linarith)).le

private lemma factorial_le_two_mul_gamma_add_three_halves (j m : ℕ) :
    (j.factorial : ℝ) ≤ 2 * Real.Gamma (2 * (j : ℝ) + 3 / 2 + m) := by
  have hbase : ∀ k : ℕ, (k.factorial : ℝ) ≤ 2 * Real.Gamma (2 * (k : ℝ) + 3 / 2) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, mul_zero, zero_add]
      have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have hpi1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
        have : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
        simpa using Real.sqrt_le_sqrt this
      linarith
    | succ k ih =>
      have hcast : 2 * ((k + 1 : ℕ) : ℝ) + 3 / 2 =
          ((2 * (k : ℝ) + 3 / 2) + 1) + 1 := by push_cast; ring
      have hk_pos : (0 : ℝ) < 2 * (k : ℝ) + 3 / 2 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, hcast,
        Real.Gamma_add_one (by linarith), Real.Gamma_add_one hk_pos.ne']
      have h1 : (k + 1 : ℝ) ≤ (2 * (k : ℝ) + 5 / 2) * (2 * (k : ℝ) + 3 / 2) := by
        nlinarith [k.cast_nonneg (α := ℝ)]
      calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)
          ≤ ((2 * (k : ℝ) + 5 / 2) * (2 * (k : ℝ) + 3 / 2)) *
              (2 * Real.Gamma (2 * (k : ℝ) + 3 / 2)) := by
            push_cast; exact mul_le_mul h1 ih (by positivity) (by positivity)
        _ = 2 * (((2 * (k : ℝ) + 3 / 2) + 1) *
              ((2 * (k : ℝ) + 3 / 2) * Real.Gamma (2 * (k : ℝ) + 3 / 2))) := by ring
  have hstep1 : Real.Gamma (2 * (j : ℝ) + 3 / 2) ≤ Real.Gamma (2 * (j : ℝ) + 3 / 2 + m) :=
    gamma_le_gamma_add_nat (by linarith [j.cast_nonneg (α := ℝ)]) m
  linarith [hbase j]

private lemma regularizedHGFun_re_le_two_exp_div_factorial (j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)} (y : ℝ)).re ≤
      2 * Real.exp y / j.factorial := by
  have hsum := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (2 * (j : ℝ) + 3 / 2) y
  rw [← hsum.tsum_eq]
  refine Real.tsum_le_of_sum_le (fun m ↦ ?_) fun s ↦ ?_
  · have hm : 0 < 2 * (j : ℝ) + 3 / 2 + m := by positivity
    have := Real.Gamma_pos_of_pos hm
    positivity
  · have hterm' : ∀ m ∈ s, y ^ m / ((m.factorial : ℝ) * Real.Gamma (2 * (j : ℝ) + 3 / 2 + m)) ≤
        (2 * (y ^ m / (m.factorial : ℝ))) / (j.factorial : ℝ) := fun m _ ↦ by
      have hfac : (j.factorial : ℝ) / 2 ≤ Real.Gamma (2 * (j : ℝ) + 3 / 2 + m) := by
        linarith [factorial_le_two_mul_gamma_add_three_halves j m]
      calc y ^ m / ((m.factorial : ℝ) * Real.Gamma (2 * (j : ℝ) + 3 / 2 + m))
          ≤ y ^ m / ((m.factorial : ℝ) * ((j.factorial : ℝ) / 2)) := by gcongr
        _ = (2 * (y ^ m / (m.factorial : ℝ))) / (j.factorial : ℝ) := by ring
    calc ∑ m ∈ s, y ^ m / ((m.factorial : ℝ) * Real.Gamma (2 * (j : ℝ) + 3 / 2 + m))
        ≤ ∑ m ∈ s, (2 * (y ^ m / (m.factorial : ℝ))) / (j.factorial : ℝ) :=
          Finset.sum_le_sum hterm'
      _ = (2 * ∑ m ∈ s, y ^ m / (m.factorial : ℝ)) / (j.factorial : ℝ) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ 2 * Real.exp y / (j.factorial : ℝ) := by
          gcongr
          obtain ⟨N, hN⟩ := s.exists_nat_subset_range
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hN fun m _ _ ↦ by positivity)
            (Real.sum_le_exp_of_nonneg hy N)

private lemma gamma_half_ratio_le (j : ℕ) :
    Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1) ≤ Real.sqrt Real.pi := by
  have hnum : Real.Gamma ((j : ℝ) + 1 / 2) ≤ Real.Gamma ((j : ℝ) + 1) * Real.sqrt Real.pi := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Real.Gamma_one, one_mul, Real.Gamma_one_half_eq, le_refl]
    | succ k ih =>
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkh : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
      have hcast1 : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
      rw [hcast, hcast1, Real.Gamma_add_one hkh, Real.Gamma_add_one hk1]
      have hle : (k : ℝ) + 1 / 2 ≤ (k : ℝ) + 1 := by linarith
      calc ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2)
          ≤ ((k : ℝ) + 1) * (Real.Gamma ((k : ℝ) + 1) * Real.sqrt Real.pi) :=
            mul_le_mul hle ih (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
        _ = ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) * Real.sqrt Real.pi := by ring
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  exact (div_le_iff₀ (Real.Gamma_pos_of_pos hj1)).mpr
    (by linarith [hnum, mul_comm (Real.Gamma ((j : ℝ) + 1)) (Real.sqrt Real.pi)])

/-- Every term of the Kent normalizing constant series is nonnegative. -/
theorem kentNormConstTerm_nonneg (κ β : ℝ) (j : ℕ) : 0 ≤ kentNormConstTerm κ β j := by
  rw [kentNormConstTerm_def]
  have h1 : 0 < Real.Gamma ((j : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma ((j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 ≤ β ^ (2 * j) := even_two_mul j |>.pow_nonneg β
  have h4 := regularizedHGFun_re_nonneg (b := 2 * (j : ℝ) + 3 / 2) (by positivity)
    (sq_nonneg (κ / 2))
  positivity

/-- The `j = 0` term of the Kent normalizing constant series is strictly positive. -/
theorem kentNormConstTerm_zero_pos (κ β : ℝ) : 0 < kentNormConstTerm κ β 0 := by
  rw [kentNormConstTerm_def]
  have h1 : 0 < Real.Gamma ((0 : ℕ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma ((0 : ℕ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h3 := regularizedHGFun_re_pos (b := 2 * ((0 : ℕ) : ℝ) + 3 / 2) (by positivity)
    (sq_nonneg (κ / 2))
  simpa using mul_pos (mul_pos (by positivity) (div_pos h1 h2)) h3

/-- Exponential majorant for `kentNormConstTerm κ β j`. -/
theorem kentNormConstTerm_le (κ β : ℝ) (j : ℕ) :
    kentNormConstTerm κ β j ≤
      4 * Real.pi * Real.sqrt Real.pi * Real.exp ((κ / 2) ^ 2) * ((β ^ 2) ^ j / j.factorial) := by
  rw [kentNormConstTerm_def]
  have hgam := gamma_half_ratio_le j
  have hhg := regularizedHGFun_re_le_two_exp_div_factorial j (sq_nonneg (κ / 2))
  have hhg_nn := regularizedHGFun_re_nonneg (b := 2 * (j : ℝ) + 3 / 2) (by positivity)
    (sq_nonneg (κ / 2))
  have hβ : β ^ (2 * j) = (β ^ 2) ^ j := pow_mul β 2 j
  have hnonneg : 0 ≤ Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1) :=
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.Gamma_pos_of_pos (by positivity)).le
  calc 2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * β ^ (2 * j) *
        (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re
      ≤ 2 * Real.pi * Real.sqrt Real.pi * (β ^ 2) ^ j *
          (2 * Real.exp ((κ / 2) ^ 2) / j.factorial) := by
        rw [hβ]
        gcongr
    _ = 4 * Real.pi * Real.sqrt Real.pi * Real.exp ((κ / 2) ^ 2) *
          ((β ^ 2) ^ j / j.factorial) := by ring

/-- Summability of the Kent normalizing constant series for all `κ, β : ℝ`. -/
theorem summable_kentNormConstTerm (κ β : ℝ) : Summable (kentNormConstTerm κ β) :=
  Summable.of_nonneg_of_le (kentNormConstTerm_nonneg κ β) (kentNormConstTerm_le κ β)
    ((Real.summable_pow_div_factorial (β ^ 2)).mul_left _)

/-- Exact Kent normalizing constant `c(κ, β)` (Eq. (5)). -/
noncomputable def kentNormConst (κ β : ℝ) : ℝ :=
  ∑' j : ℕ, kentNormConstTerm κ β j

/-- Definitional unfolding of `kentNormConst`. -/
theorem kentNormConst_def (κ β : ℝ) :
    kentNormConst κ β = ∑' j : ℕ, kentNormConstTerm κ β j := rfl

/-- `HasSum` characterization of `kentNormConst κ β`. -/
theorem hasSum_kentNormConst (κ β : ℝ) :
    HasSum (kentNormConstTerm κ β) (kentNormConst κ β) :=
  (summable_kentNormConstTerm κ β).hasSum

/-- For `0 < κ`, `kentNormConst κ β` is the sum of the Bessel series (Eq. (5)). -/
theorem hasSum_kentNormConst_besselI {κ : ℝ} (hκ : 0 < κ) (β : ℝ) :
    HasSum (fun j : ℕ ↦
      2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * β ^ (2 * j) *
        (κ / 2) ^ (-(2 * (j : ℝ) + 1 / 2)) * Real.besselI (2 * (j : ℝ) + 1 / 2) κ)
      (kentNormConst κ β) :=
  (hasSum_kentNormConst κ β).congr_fun fun j ↦ (kentNormConstTerm_eq_besselI hκ β j).symm

/-- The Kent normalizing constant `c(κ, β)` is strictly positive for all `κ, β : ℝ`. -/
theorem kentNormConst_pos (κ β : ℝ) : 0 < kentNormConst κ β := by
  calc (0 : ℝ) < kentNormConstTerm κ β 0 := kentNormConstTerm_zero_pos κ β
    _ = ∑ j ∈ ({0} : Finset ℕ), kentNormConstTerm κ β j := by simp
    _ ≤ ∑' j : ℕ, kentNormConstTerm κ β j :=
        (summable_kentNormConstTerm κ β).sum_le_tsum {0} fun j _ ↦ kentNormConstTerm_nonneg κ β j
    _ = kentNormConst κ β := (kentNormConst_def κ β).symm

/-- Evenness in `β`: `c(κ, -β) = c(κ, β)`. -/
@[simp]
theorem kentNormConst_neg_beta (κ β : ℝ) : kentNormConst κ (-β) = kentNormConst κ β := by
  simp only [kentNormConst_def, kentNormConstTerm_def, even_two_mul _ |>.neg_pow]

/-- Evenness in `κ`: `c(-κ, β) = c(κ, β)`. -/
@[simp]
theorem kentNormConst_neg_kappa (κ β : ℝ) : kentNormConst (-κ) β = kentNormConst κ β := by
  simp only [kentNormConst_def, kentNormConstTerm_def, neg_div, neg_sq]

/-- At `β = 0` and `0 < κ`, `c(κ, 0) = 2π √π (κ/2)^{-1/2} I_{1/2}(κ)`. -/
theorem kentNormConst_zero_beta_eq_besselI {κ : ℝ} (hκ : 0 < κ) :
    kentNormConst κ 0 =
      2 * Real.pi * Real.sqrt Real.pi * (κ / 2) ^ (-(1 / 2 : ℝ)) * Real.besselI (1 / 2) κ := by
  rw [kentNormConst_def, tsum_eq_single 0]
  · rw [kentNormConstTerm_eq_besselI hκ 0 0]
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one, Real.Gamma_one, div_one,
      one_div]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  · intro j hj
    simp [kentNormConstTerm_def, hj]

/-- At `β = 0` and `0 < κ`, `c(κ, 0) = 4π sinh κ / κ` (the von Mises–Fisher normalizing constant
on `S²`). -/
theorem kentNormConst_zero_beta {κ : ℝ} (hκ : 0 < κ) :
    kentNormConst κ 0 = 4 * Real.pi * Real.sinh κ / κ := by
  rw [kentNormConst_zero_beta_eq_besselI hκ, Real.besselI_one_half hκ]
  have hκ2 : 0 < κ / 2 := half_pos hκ
  have hrpow : (κ / 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (κ / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hκ2.le]
  rw [hrpow, Real.sqrt_div zero_le_two, Real.sqrt_div (by positivity),
    Real.sqrt_mul Real.pi_pos.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hκs : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hκsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  field_simp [hpi, h2, hκs, hκ.ne']
  rw [h2sq, hκsq]
  ring

/-- At `(κ, β) = (0, 0)`, `c(0, 0) = 4π` (the surface area of `S²`). -/
@[simp]
theorem kentNormConst_zero_zero : kentNormConst 0 0 = 4 * Real.pi := by
  rw [kentNormConst_def, tsum_eq_single 0]
  · rw [kentNormConstTerm_def]
    have hzero : ((0 / 2 : ℝ) ^ 2 : ℝ) = 0 := by norm_num
    rw [hzero, Complex.ofReal_zero, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
    simp only [Nat.cast_zero, zero_add, mul_zero, pow_zero, mul_one, Real.Gamma_one, div_one]
    have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    ring
  · intro j hj
    simp [kentNormConstTerm_def, hj]

/-- Truncation error bound for the `m`-term partial sum of `kentNormConst κ β` (`§2.1`). -/
theorem abs_kentNormConst_sub_sum_range_le (κ β : ℝ) (m : ℕ) :
    |kentNormConst κ β - ∑ j ∈ Finset.range m, kentNormConstTerm κ β j| ≤
      4 * Real.pi * Real.sqrt Real.pi * Real.exp ((κ / 2) ^ 2) *
        ∑' k : ℕ, (β ^ 2) ^ (k + m) / (k + m).factorial := by
  have hsum := summable_kentNormConstTerm κ β
  have hsplit := hsum.sum_add_tsum_nat_add m
  rw [kentNormConst_def, ← hsplit, add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg fun k ↦ kentNormConstTerm_nonneg κ β (k + m)),
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ kentNormConstTerm_le κ β (k + m))
    (hsum.comp_injective (add_left_injective m)) ?_
  exact ((Real.summable_pow_div_factorial (β ^ 2)).comp_injective (add_left_injective m)).mul_left _

/-! ### 2. Amos (1974) Backwards Recursion (`§2.1`) -/

/-- Amos's three-term recurrence `I_{ν - 1}(x) = (2ν / x) I_ν(x) + I_{ν + 1}(x)` for `x ≠ 0`. -/
theorem amos_besselI_recurrence (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Real.besselI (ν - 1) x = (2 * ν / x) * Real.besselI ν x + Real.besselI (ν + 1) x := by
  linarith [Real.besselI_sub_besselI ν hx]

/-- Amos's ratio recurrence `r_{ν - 1}(x) = (2ν / x + r_ν(x))⁻¹` where
`r_ν(x) = I_{ν + 1}(x) / I_ν(x)`. -/
theorem amos_besselIRatio_recurrence {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    Real.besselIRatio (ν - 1) x = (2 * ν / x + Real.besselIRatio ν x)⁻¹ := by
  have hν0 : -1 < ν := by linarith
  have hI0 : 0 < Real.besselI ν x := Real.besselI_pos hν0 hx
  rw [Real.besselIRatio_eq_div (ν - 1) hx, Real.besselIRatio_eq_div ν hx, sub_add_cancel,
    amos_besselI_recurrence ν hx.ne']
  field_simp [hx.ne', hI0.ne']

/-- Telescoping backwards-ratio product `I_ν(x) = I_α(x) ∏_{k=1}^{⌊ν⌋} r_{ν - k}(x)` with
`α = ν - ⌊ν⌋` (`§2.1`). -/
theorem amos_besselI_eq_prod_besselIRatio {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) :
    Real.besselI ν x =
      Real.besselI (ν - ⌊ν⌋₊) x *
        ∏ k ∈ Finset.Icc 1 ⌊ν⌋₊, Real.besselIRatio (ν - k) x := by
  set n := ⌊ν⌋₊
  have hn_le : (n : ℝ) ≤ ν := Nat.floor_le hν
  suffices h : ∀ m : ℕ, m ≤ n →
      Real.besselI ν x =
        Real.besselI (ν - m) x * ∏ k ∈ Finset.Icc 1 m, Real.besselIRatio (ν - k) x from
    h n le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := ih (Nat.le_of_succ_le hm)
    have hm1 : (m + 1 : ℝ) ≤ ν := le_trans (by exact_mod_cast hm) hn_le
    have hord : -1 < ν - (m + 1 : ℕ) := by push_cast; linarith
    have hpos : 0 < Real.besselI (ν - (m + 1 : ℕ)) x := Real.besselI_pos hord hx
    have hrat : Real.besselIRatio (ν - (m + 1 : ℕ)) x =
        Real.besselI (ν - m) x / Real.besselI (ν - (m + 1 : ℕ)) x := by
      rw [Real.besselIRatio_eq_div _ hx]
      congr 2; push_cast; ring
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hstep, hIcc, Finset.prod_insert (by simp), ← mul_assoc, hrat,
      mul_div_cancel₀ _ hpos.ne']

/-- Half-integer specialization `I_{2j + 1/2}(κ) = I_{1/2}(κ) ∏_{k=1}^{2j} r_{2j + 1/2 - k}(κ)`
(`§2.1`). -/
theorem amos_besselI_half_odd (j : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    Real.besselI (2 * (j : ℝ) + 1 / 2) κ =
      Real.besselI (1 / 2) κ *
        ∏ k ∈ Finset.Icc 1 (2 * j), Real.besselIRatio (2 * (j : ℝ) + 1 / 2 - k) κ := by
  have hfloor : ⌊2 * (j : ℝ) + 1 / 2⌋₊ = 2 * j := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> push_cast <;> linarith
  have h := amos_besselI_eq_prod_besselIRatio (ν := 2 * (j : ℝ) + 1 / 2) (by positivity) hκ
  rw [hfloor] at h
  convert h using 3
  push_cast; ring

/-- Base case `I_{1/2}(κ) = √(2 / (π κ)) sinh κ` (`§2.1`). -/
theorem amos_besselI_one_half {κ : ℝ} (hκ : 0 < κ) :
    Real.besselI (1 / 2) κ = Real.sqrt (2 / (Real.pi * κ)) * Real.sinh κ :=
  Real.besselI_one_half hκ

/-! ### 3. Analytic Partial Derivatives of `c(κ, β)` and `log c(κ, β)` (`§2.3`) -/

private noncomputable def kentNormConstTermDKappa (κ β : ℝ) (j : ℕ) : ℝ :=
  2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * β ^ (2 * j) *
    ((κ / 2) *
      (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 5 / 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re)

private noncomputable def kentNormConstTermDBeta (κ β : ℝ) (j : ℕ) : ℝ :=
  2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
    ((2 * (j : ℝ)) * β ^ (2 * j - 1)) *
    (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re

private lemma hasDerivAt_kentNormConstTerm_kappa (κ β : ℝ) (j : ℕ) :
    HasDerivAt (fun x ↦ kentNormConstTerm x β j) (kentNormConstTermDKappa κ β j) κ := by
  have hsq : HasDerivAt (fun x : ℝ ↦ (x / 2) ^ 2) (κ / 2) κ :=
    (((hasDerivAt_id' κ).div_const 2).pow 2).congr_deriv (by ring)
  have hhg := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re
    (2 * (j : ℝ) + 3 / 2) ((κ / 2) ^ 2)).comp κ hsq
  have hord : ((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ) + 1 = ((2 * (j : ℝ) + 5 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hord] at hhg
  refine (hhg.const_mul (2 * Real.pi *
    (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * β ^ (2 * j))).congr_deriv ?_
  rw [kentNormConstTermDKappa]; ring

private lemma hasDerivAt_kentNormConstTerm_beta (κ β : ℝ) (j : ℕ) :
    HasDerivAt (fun b ↦ kentNormConstTerm κ b j) (kentNormConstTermDBeta κ β j) β := by
  have hpow : HasDerivAt (fun b : ℝ ↦ b ^ (2 * j)) ((2 * (j : ℝ)) * β ^ (2 * j - 1)) β := by
    simpa using (hasDerivAt_pow (2 * j) β)
  refine ((hpow.const_mul (2 * Real.pi *
    (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)))).mul_const
    (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)}
      ((κ / 2) ^ 2 : ℝ)).re).congr_deriv ?_
  rw [kentNormConstTermDBeta]

private lemma abs_kentNormConstTermDKappa_le {R x β : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) (j : ℕ) :
    |kentNormConstTermDKappa x β j| ≤
      4 * Real.pi * Real.sqrt Real.pi * ((R / 2) * (Real.exp ((R / 2) ^ 2) / j.factorial)) *
        (β ^ 2) ^ j := by
  have hx2_sq : (x / 2) ^ 2 ≤ (R / 2) ^ 2 := by
    have : |x / 2| ≤ R / 2 := by
      rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right hx two_pos.le
    nlinarith [sq_abs (x / 2), abs_nonneg (x / 2)]
  have hgam := gamma_half_ratio_le j
  have hhg := regularizedHGFun_re_le_two_exp_div_factorial j (sq_nonneg (x / 2))
  have hpos_m (m : ℕ) :
      ((x / 2) ^ 2) ^ m / ((m.factorial : ℝ) * Real.Gamma (2 * (j : ℝ) + 5 / 2 + m)) ≤
      ((x / 2) ^ 2) ^ m / ((m.factorial : ℝ) * Real.Gamma (2 * (j : ℝ) + 3 / 2 + m)) := by
    have hm1 : 0 < 2 * (j : ℝ) + 3 / 2 + m := by positivity
    have hcast : 2 * (j : ℝ) + 5 / 2 + m = (2 * (j : ℝ) + 3 / 2 + m) + 1 := by ring
    rw [hcast, Real.Gamma_add_one hm1.ne']
    have hge1 : 1 ≤ 2 * (j : ℝ) + 3 / 2 + m := by
      linarith [j.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
    have hgle : Real.Gamma (2 * (j : ℝ) + 3 / 2 + m) ≤
        (2 * (j : ℝ) + 3 / 2 + m) * Real.Gamma (2 * (j : ℝ) + 3 / 2 + m) :=
      le_mul_of_one_le_left (Real.Gamma_pos_of_pos hm1).le hge1
    have := Real.Gamma_pos_of_pos hm1
    gcongr
  have hle5 : (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 5 / 2 : ℝ) : ℂ)}
      ((x / 2) ^ 2 : ℝ)).re ≤
      (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re :=
    hasSum_le hpos_m
      (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (2 * (j : ℝ) + 5 / 2) _)
      (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (2 * (j : ℝ) + 3 / 2) _)
  have hhg5 : (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 5 / 2 : ℝ) : ℂ)}
      ((x / 2) ^ 2 : ℝ)).re ≤ 2 * Real.exp ((x / 2) ^ 2) / j.factorial := le_trans hle5 hhg
  have hhg_nn := regularizedHGFun_re_nonneg (b := 2 * (j : ℝ) + 5 / 2)
    (by positivity) (sq_nonneg (x / 2))
  rw [kentNormConstTermDKappa, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_two, abs_of_pos Real.pi_pos,
    abs_of_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (Real.Gamma_pos_of_pos (by positivity)).le),
    abs_of_nonneg (even_two_mul j |>.pow_nonneg β),
    abs_of_nonneg hhg_nn, abs_div, abs_two, pow_mul β 2 j]
  have hx2_le : |x| / 2 ≤ R / 2 := div_le_div_of_nonneg_right hx two_pos.le
  have hexp_le : 2 * Real.exp ((x / 2) ^ 2) / j.factorial ≤
      2 * Real.exp ((R / 2) ^ 2) / j.factorial := by gcongr
  calc 2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * (β ^ 2) ^ j *
        (|x| / 2 *
          (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 5 / 2 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re)
      ≤ 2 * Real.pi * Real.sqrt Real.pi * (β ^ 2) ^ j *
          (R / 2 * (2 * Real.exp ((R / 2) ^ 2) / j.factorial)) := by
        gcongr
        exact le_trans hhg5 hexp_le
    _ = 4 * Real.pi * Real.sqrt Real.pi * ((R / 2) * (Real.exp ((R / 2) ^ 2) / j.factorial)) *
          (β ^ 2) ^ j := by ring

private lemma abs_kentNormConstTermDBeta_le {R κ b : ℝ} (hR1 : 1 ≤ R) (hb : |b| ≤ R) (j : ℕ) :
    |kentNormConstTermDBeta κ b j| ≤
      4 * Real.pi * Real.sqrt Real.pi * Real.exp ((κ / 2) ^ 2) *
        (2 * R * ((2 * R ^ 2) ^ j / j.factorial)) := by
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
  rw [kentNormConstTermDBeta]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul, abs_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    positivity
  · have h1 : |b| ^ (2 * j - 1) ≤ R ^ (2 * j - 1) := pow_le_pow_left₀ (abs_nonneg b) hb _
    have h2 : R ^ (2 * j - 1) * R = (R ^ 2) ^ j := by
      rw [← pow_succ, show 2 * j - 1 + 1 = 2 * j by omega, pow_mul]
    have hj2 : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self.le
    have hpow_le : (2 * (j : ℝ)) * |b| ^ (2 * j - 1) ≤ 2 * R * (2 * R ^ 2) ^ j := by
      calc (2 * (j : ℝ)) * |b| ^ (2 * j - 1)
          ≤ (2 * (j : ℝ)) * R ^ (2 * j - 1) := by gcongr
        _ = 2 * R * ((j : ℝ) * (R ^ 2) ^ j / R ^ 2) := by
            rw [← h2]; field_simp [hR.ne']
        _ ≤ 2 * R * ((j : ℝ) * (R ^ 2) ^ j) := by
            gcongr
            exact div_le_self (by positivity) hR2
        _ ≤ 2 * R * ((2 : ℝ) ^ j * (R ^ 2) ^ j) := by
            rw [mul_comm (j : ℝ), mul_comm ((2 : ℝ) ^ j)]
            gcongr
        _ = 2 * R * (2 * R ^ 2) ^ j := by rw [← mul_pow]
    have hgam := gamma_half_ratio_le j
    have hhg := regularizedHGFun_re_le_two_exp_div_factorial j (sq_nonneg (κ / 2))
    have hhg_nn := regularizedHGFun_re_nonneg (b := 2 * (j : ℝ) + 3 / 2)
      (by positivity) (sq_nonneg (κ / 2))
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
      abs_of_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (Real.Gamma_pos_of_pos (by positivity)).le),
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (j : ℝ)), abs_pow,
      abs_of_nonneg hhg_nn]
    calc 2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
          (2 * (j : ℝ) * |b| ^ (2 * j - 1)) *
          (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re
        ≤ 2 * Real.pi * Real.sqrt Real.pi * (2 * R * (2 * R ^ 2) ^ j) *
            (2 * Real.exp ((κ / 2) ^ 2) / (j.factorial : ℝ)) := by gcongr
      _ = 4 * Real.pi * Real.sqrt Real.pi * Real.exp ((κ / 2) ^ 2) *
            (2 * R * ((2 * R ^ 2) ^ j / j.factorial)) := by ring

/-- Partial derivative `∂c(κ, β) / ∂κ` obtained by differentiating Eq. (5) termwise
(`§2.3`). -/
theorem hasDerivAt_kentNormConst_kappa (κ β : ℝ) :
    HasDerivAt (fun x ↦ kentNormConst x β)
      (∑' j : ℕ, 2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
        β ^ (2 * j) * ((κ / 2) *
          (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 5 / 2 : ℝ) : ℂ)}
            ((κ / 2) ^ 2 : ℝ)).re)) κ := by
  let R : ℝ := |κ| + 1
  let u : ℕ → ℝ := fun j ↦
    4 * Real.pi * Real.sqrt Real.pi * ((R / 2) * (Real.exp ((R / 2) ^ 2) / j.factorial)) *
      (β ^ 2) ^ j
  have hu : Summable u := by
    have h := (Real.summable_pow_div_factorial (β ^ 2)).mul_left
      (4 * Real.pi * Real.sqrt Real.pi * ((R / 2) * Real.exp ((R / 2) ^ 2)))
    refine h.congr fun j ↦ ?_
    dsimp only [u]; ring
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (κ - 1) (κ + 1)) hu isOpen_Ioo
    isPreconnected_Ioo (fun j x _ ↦ hasDerivAt_kentNormConstTerm_kappa x β j)
    (fun j x hx ↦ ?_) (y₀ := κ) (by simp)
    (summable_kentNormConstTerm κ β) ⟨by linarith, by linarith⟩
  have hx_abs : |x| ≤ R := abs_le.mpr
    ⟨by linarith [neg_abs_le κ, hx.1], by linarith [le_abs_self κ, hx.2]⟩
  rw [Real.norm_eq_abs]
  exact abs_kentNormConstTermDKappa_le (by positivity) hx_abs j

/-- Partial derivative `∂c(κ, β) / ∂β` obtained by differentiating Eq. (5) termwise
(`§2.3`). -/
theorem hasDerivAt_kentNormConst_beta (κ β : ℝ) :
    HasDerivAt (fun b ↦ kentNormConst κ b)
      (∑' j : ℕ, 2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
        ((2 * (j : ℝ)) * β ^ (2 * j - 1)) *
        (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)}
          ((κ / 2) ^ 2 : ℝ)).re) β := by
  let R : ℝ := max (|β| + 1) 1
  let u : ℕ → ℝ := fun j ↦
    4 * Real.pi * Real.sqrt Real.pi * Real.exp ((κ / 2) ^ 2) *
      (2 * R * ((2 * R ^ 2) ^ j / j.factorial))
  have hu : Summable u := by
    have h := (Real.summable_pow_div_factorial (2 * R ^ 2)).mul_left
      (4 * Real.pi * Real.sqrt Real.pi * Real.exp ((κ / 2) ^ 2) * (2 * R))
    refine h.congr fun j ↦ ?_
    dsimp only [u]; ring
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (β - 1) (β + 1)) hu isOpen_Ioo
    isPreconnected_Ioo (fun j b _ ↦ hasDerivAt_kentNormConstTerm_beta κ b j)
    (fun j b hb ↦ ?_) (y₀ := β) (by simp) (summable_kentNormConstTerm κ β)
    ⟨by linarith, by linarith⟩
  have hb_abs : |b| ≤ R := le_trans (abs_le.mpr
    ⟨by linarith [neg_abs_le β, hb.1], by linarith [le_abs_self β, hb.2]⟩) (le_max_left _ _)
  rw [Real.norm_eq_abs]
  exact abs_kentNormConstTermDBeta_le (le_max_right _ _) hb_abs j

/-- Partial derivative `∂ log c(κ, β) / ∂κ = (∂c / ∂κ) / c(κ, β)` (`§2.3`). -/
theorem hasDerivAt_log_kentNormConst_kappa (κ β : ℝ) :
    HasDerivAt (fun x ↦ Real.log (kentNormConst x β))
      ((∑' j : ℕ, 2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
          β ^ (2 * j) * ((κ / 2) *
            (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 5 / 2 : ℝ) : ℂ)}
              ((κ / 2) ^ 2 : ℝ)).re)) / kentNormConst κ β) κ :=
  (hasDerivAt_kentNormConst_kappa κ β).log (kentNormConst_pos κ β).ne'

/-- Partial derivative `∂ log c(κ, β) / ∂β = (∂c / ∂β) / c(κ, β)` (`§2.3`). -/
theorem hasDerivAt_log_kentNormConst_beta (κ β : ℝ) :
    HasDerivAt (fun b ↦ Real.log (kentNormConst κ b))
      ((∑' j : ℕ, 2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
          ((2 * (j : ℝ)) * β ^ (2 * j - 1)) *
          (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)}
            ((κ / 2) ^ 2 : ℝ)).re) / kentNormConst κ β) β :=
  (hasDerivAt_kentNormConst_beta κ β).log (kentNormConst_pos κ β).ne'

/-! ### 4. High-Concentration Anisotropy Condition Number (Eq. (7)) -/

/-- Condition number `CN = (κ + 2β) / (κ - 2β)` of the bivariate normal covariance matrix in
the high-concentration limit (Eq. (7)). -/
noncomputable def kentConditionNumber (κ β : ℝ) : ℝ := (κ + 2 * β) / (κ - 2 * β)

/-- Definitional unfolding of `kentConditionNumber`. -/
theorem kentConditionNumber_def (κ β : ℝ) :
    kentConditionNumber κ β = (κ + 2 * β) / (κ - 2 * β) := rfl

/-- Dimensionless eccentricity form `CN = (1 + 2d) / (1 - 2d)` for `d = β / κ` (`κ ≠ 0`). -/
theorem kentConditionNumber_eq_ratio_of_div {κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) :
    kentConditionNumber κ β = (1 + 2 * (β / κ)) / (1 - 2 * (β / κ)) := by
  rw [kentConditionNumber_def]
  field_simp [hκ]

/-- In the elliptic regime `0 ≤ 2β < κ`, the condition number satisfies `1 ≤ CN`. -/
theorem one_le_kentConditionNumber {κ β : ℝ} (hβ : 0 ≤ β) (hκβ : 2 * β < κ) :
    1 ≤ kentConditionNumber κ β := by
  rw [kentConditionNumber_def, one_le_div (by linarith)]
  linarith

/-- In the elliptic regime `0 ≤ 2β < κ`, `CN = 1` if and only if `β = 0` (isotropy). -/
theorem kentConditionNumber_eq_one_iff {κ β : ℝ} (hβ : 0 ≤ β) (hκβ : 2 * β < κ) :
    kentConditionNumber κ β = 1 ↔ β = 0 := by
  rw [kentConditionNumber_def, div_eq_one_iff_eq (by linarith)]
  constructor <;> intro h <;> linarith

/-- For fixed `κ > 0`, `β ↦ kentConditionNumber κ β` is strictly increasing on `[0, κ / 2)`. -/
theorem strictMonoOn_kentConditionNumber_beta {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (fun β ↦ kentConditionNumber κ β) (Ico 0 (κ / 2)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hd₁ : 0 < κ - 2 * β₁ := by linarith [hβ₁.2]
  have hd₂ : 0 < κ - 2 * β₂ := by linarith [hβ₂.2]
  dsimp only
  rw [kentConditionNumber_def, kentConditionNumber_def, div_lt_div_iff₀ hd₁ hd₂]
  nlinarith

end Papers.arxiv_2104_13140
