module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Knutsen, "Daubechies' time-frequency
   localization operator on Cantor type sets II", arXiv:2104.10976v1,
   https://arxiv.org/abs/2104.10976v1, DOI: https://doi.org/10.1016/j.jfa.2022.109412. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2104_10976.CantorOperators
public import Papers.arxiv_2104_10976.TailBounds

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exponential Decay and Asymptotics for Cantor Localization Operators

This module combines the operator-norm eigenvalue reduction (`CantorOperators`) with the
geometric-scale product asymptotics (`TailBounds`) for Helge Knutsen, "Daubechies' time-frequency
localization operator on Cantor type sets II" (`arXiv:2104.10976`), entirely under standard Lean
axioms:

1. Two-sided uniform asymptotics for the canonical first eigenvalue $\lambda_0$ on
   $\pi R^2 \in [0, M^n]$.
2. Uniform exponential-decay upper bounds for
   $\|P_{\mathcal{C}_n(R, M, \mathcal{A})}\|_{\mathrm{op}}$ over all alphabets of fixed
   cardinality, together with the matching lower bound for the canonical alphabet.
3. Radius-condition upper and lower bounds in terms of $(|\mathcal{A}| / M)^n (\pi R^2)^{1 - d}$,
   the asymptotic sequence form for $R(n) \to \infty$, and the $n = 0$ counterexample showing that
   the lower bound requires $\pi R^2 \ge 1$ (or sufficiently large $n$).
-/

open MeasureTheory Filter Topology

namespace Papers.arxiv_2104_10976

public section

/-! ### 1. Canonical First-Eigenvalue Asymptotics -/

private lemma cantorEigenvalue_canonical_eq_prod (n : ℕ) (R : ℝ) {M kA : ℕ} (hM : 0 < M)
    (hkM : kA ≤ M) :
    cantorEigenvalue n R M (canonicalAlphabet kA) 0 =
      (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2))) *
        ∏ j ∈ Finset.Icc 1 n,
          ∑ i ∈ Finset.range kA, Real.exp (-(i : ℝ) * (Real.pi * R ^ 2) / (M : ℝ) ^ j) := by
  rw [lemma_first_eigenvalue_formula_div n R hM (canonicalAlphabet_subset_range hkM),
    canonicalAlphabet_def]
  congr 1
  · congr 2; ring
  · refine Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ring

/-- Cleared-denominator two-sided uniform asymptotics for the canonical first eigenvalue on
`π R^2 ≤ M^n`, including `R = 0`. -/
theorem proposition_first_eigenvalue_bounds_mul {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA)
    (hkM : kA ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) {R : ℝ}, Real.pi * R ^ 2 ≤ (M : ℝ) ^ n →
      B⁻¹ * ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)))) /
          (Real.pi * R ^ 2 + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) ≤
        cantorEigenvalue n R M (canonicalAlphabet kA) 0 ∧
      cantorEigenvalue n R M (canonicalAlphabet kA) 0 ≤
        B * ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)))) /
          (Real.pi * R ^ 2 + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) := by
  obtain ⟨B, hB, hprod⟩ := canonical_first_eigenvalue_product_bounds hM hkA
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  have hkpos : (0 : ℝ) < (kA : ℝ) := by exact_mod_cast hkA
  refine ⟨B, hB, fun n {R} hR ↦ ?_⟩
  set x : ℝ := Real.pi * R ^ 2
  have hx_nn : 0 ≤ x := by positivity
  have hbound := hprod n (x := x) ⟨hx_nn, hR⟩
  have hden_pos : 0 < (x + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hpre_nn : 0 ≤ 1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg M) n))) hx_nn))
  have hfac_nn : 0 ≤ (kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x)) /
      (x + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) :=
    div_nonneg (mul_nonneg (pow_nonneg hkpos.le n) hpre_nn) hden_pos.le
  have hident :
      (x + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) * ((kA : ℝ) ^ n)⁻¹ *
        (∏ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range kA, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j)) *
        ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x)) /
          (x + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ))) =
      cantorEigenvalue n R M (canonicalAlphabet kA) 0 := by
    rw [cantorEigenvalue_canonical_eq_prod n R hMpos hkM]
    simp only [x]
    field_simp [hden_pos.ne', (pow_pos hkpos n).ne']
  have hlo := mul_le_mul_of_nonneg_right hbound.1 hfac_nn
  have hhi := mul_le_mul_of_nonneg_right hbound.2 hfac_nn
  rw [hident] at hlo hhi
  exact ⟨by simpa [mul_div_assoc] using hlo, by simpa [mul_div_assoc] using hhi⟩

/-- Two-sided uniform asymptotics for the normalized canonical first eigenvalue on
`0 < R` with `π R^2 ≤ M^n`. -/
theorem proposition_first_eigenvalue_bounds {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA)
    (hkM : kA ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) {R : ℝ}, 0 < R → Real.pi * R ^ 2 ≤ (M : ℝ) ^ n →
      B⁻¹ ≤ (Real.pi * R ^ 2 + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) /
          ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)))) *
          cantorEigenvalue n R M (canonicalAlphabet kA) 0 ∧
      (Real.pi * R ^ 2 + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) /
          ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)))) *
          cantorEigenvalue n R M (canonicalAlphabet kA) 0 ≤ B := by
  obtain ⟨B, hB, hprod⟩ := canonical_first_eigenvalue_product_bounds hM hkA
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  have hkpos : (0 : ℝ) < (kA : ℝ) := by exact_mod_cast hkA
  refine ⟨B, hB, fun n {R} hRpos hR ↦ ?_⟩
  set x : ℝ := Real.pi * R ^ 2
  have hx_pos : 0 < x := mul_pos Real.pi_pos (sq_pos_of_pos hRpos)
  have hpre_pos : 0 < 1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
      (neg_lt_zero.mpr (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hMpos) n))) hx_pos))
  have hident :
      (x + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) /
        ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) *
        cantorEigenvalue n R M (canonicalAlphabet kA) 0 =
      (x + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) * ((kA : ℝ) ^ n)⁻¹ *
        ∏ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range kA, Real.exp (-(i : ℝ) * x / (M : ℝ) ^ j) := by
    rw [cantorEigenvalue_canonical_eq_prod n R hMpos hkM]
    simp only [x] at hpre_pos ⊢
    have hpre_ne : 1 - Real.exp (-(Real.pi * R ^ 2 / (M : ℝ) ^ n)) ≠ 0 := by
      rw [div_eq_inv_mul, ← neg_mul]; exact hpre_pos.ne'
    field_simp [(pow_pos hkpos n).ne', hpre_pos.ne', hpre_ne]
  rw [hident]
  exact hprod n ⟨hx_pos.le, hR⟩

/-! ### 2. Operator-Norm Exponential Decay and Canonical Precision -/

/-- Cleared-denominator operator-norm upper bound valid for all alphabets of cardinality `kA` and
all radii satisfying `π R^2 ≤ M^n`, including `R = 0`. -/
theorem theorem_operator_norm_exponential_decay_mul {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA)
    (hkM : kA ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : Finset ℕ), A ⊆ Finset.range M → A.card = kA →
      ∀ (n : ℕ) {R : ℝ}, Real.pi * R ^ 2 ≤ (M : ℝ) ^ n →
        ‖daubechiesCantorOp n R M A‖ ≤
          B * ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)))) /
            (Real.pi * R ^ 2 + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) := by
  obtain ⟨B₀, hB₀, hbound⟩ := proposition_first_eigenvalue_bounds_mul hM hkA hkM
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  refine ⟨2 * B₀, by linarith, fun A hA hcard n {R} hR ↦ ?_⟩
  have hnorm : ‖daubechiesCantorOp n R M A‖ ≤
      2 * cantorEigenvalue n R M (canonicalAlphabet kA) 0 := by
    simpa only [hcard] using theorem_operator_norm_eigenvalue_bound n R hMpos hA
  have hhi := (hbound n hR).2
  calc ‖daubechiesCantorOp n R M A‖
      ≤ 2 * cantorEigenvalue n R M (canonicalAlphabet kA) 0 := hnorm
    _ ≤ 2 * (B₀ * ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)))) /
          (Real.pi * R ^ 2 + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ))) := by linarith
    _ = (2 * B₀) * ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)))) /
          (Real.pi * R ^ 2 + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) := by ring

/-- Normalized operator-norm exponential-decay upper bound over all alphabets of cardinality `kA`
for `0 < R` with `π R^2 ≤ M^n`. -/
theorem theorem_operator_norm_exponential_decay {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA)
    (hkM : kA ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ (A : Finset ℕ), A ⊆ Finset.range M → A.card = kA →
      ∀ (n : ℕ) {R : ℝ}, 0 < R → Real.pi * R ^ 2 ≤ (M : ℝ) ^ n →
        (Real.pi * R ^ 2 + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) /
          ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)))) *
          ‖daubechiesCantorOp n R M A‖ ≤ B := by
  obtain ⟨B₀, hB₀, hbound⟩ := proposition_first_eigenvalue_bounds hM hkA hkM
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  have hkpos : (0 : ℝ) < (kA : ℝ) := by exact_mod_cast hkA
  refine ⟨2 * B₀, by linarith, fun A hA hcard n {R} hRpos hR ↦ ?_⟩
  have hx_pos : 0 < Real.pi * R ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hRpos)
  have hpre_pos : 0 < 1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
      (neg_lt_zero.mpr (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hMpos) n))) hx_pos))
  have hfac_pos : 0 < (Real.pi * R ^ 2 + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) /
      ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)))) :=
    div_pos (Real.rpow_pos_of_pos (by linarith) _) (mul_pos (pow_pos hkpos n) hpre_pos)
  have hnorm : ‖daubechiesCantorOp n R M A‖ ≤
      2 * cantorEigenvalue n R M (canonicalAlphabet kA) 0 := by
    simpa only [hcard] using theorem_operator_norm_eigenvalue_bound n R hMpos hA
  have hhi := (hbound n hRpos hR).2
  have hmul := mul_le_mul_of_nonneg_left hnorm hfac_pos.le
  linarith

/-- For the canonical alphabet, the normalized operator norm is uniformly bounded both below and
above on `0 < R` with `π R^2 ≤ M^n`. -/
theorem remark_canonical_asymptote_precise {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA) (hkM : kA ≤ M) :
    ∃ B_L B_U : ℝ, 0 < B_L ∧ B_L ≤ B_U ∧ ∀ (n : ℕ) {R : ℝ}, 0 < R → Real.pi * R ^ 2 ≤ (M : ℝ) ^ n →
      B_L ≤ (Real.pi * R ^ 2 + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) /
          ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)))) *
          ‖daubechiesCantorOp n R M (canonicalAlphabet kA)‖ ∧
      (Real.pi * R ^ 2 + 1) ^ (Real.log (kA : ℝ) / Real.log (M : ℝ)) /
          ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * (Real.pi * R ^ 2)))) *
          ‖daubechiesCantorOp n R M (canonicalAlphabet kA)‖ ≤ B_U := by
  obtain ⟨B, hB, hbound⟩ := proposition_first_eigenvalue_bounds hM hkA hkM
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  refine ⟨B⁻¹, B, inv_pos.mpr (by linarith), (inv_le_one_of_one_le₀ hB).trans hB,
    fun n {R} hRpos hR ↦ ?_⟩
  rw [opNorm_daubechiesCantorOp_canonical n R hMpos hkM]
  exact hbound n hRpos hR

/-! ### 3. Radius-Condition Bounds and `n = 0` Errata Counterexample -/

private lemma one_sub_exp_neg_one_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - Real.exp (-1)) * t ≤ 1 - Real.exp (-t) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

private lemma dim_mem_Icc {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA) (hkM : kA ≤ M) :
    0 ≤ Real.log (kA : ℝ) / Real.log (M : ℝ) ∧ Real.log (kA : ℝ) / Real.log (M : ℝ) ≤ 1 := by
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hkpos : (0 : ℝ) < (kA : ℝ) := by exact_mod_cast hkA
  refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hkA)) hlogM.le, ?_⟩
  exact (div_le_one hlogM).mpr (Real.log_le_log hkpos (by exact_mod_cast hkM))

/-- Joint upper bound over all alphabets of cardinality `kA` (for all `π R^2 ≤ M^n`) and lower
bound for the canonical alphabet (for `1 ≤ π R^2 ≤ M^n`) with constants depending only on
`M` and `kA`. -/
theorem theorem_radius_condition_bounds {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA) (hkM : kA ≤ M) :
    ∃ B_L B_U : ℝ, 0 < B_L ∧ B_L ≤ B_U ∧
      (∀ (A : Finset ℕ), A ⊆ Finset.range M → A.card = kA →
        ∀ (n : ℕ) {R : ℝ}, Real.pi * R ^ 2 ≤ (M : ℝ) ^ n →
          ‖daubechiesCantorOp n R M A‖ ≤
            B_U * ((kA : ℝ) / (M : ℝ)) ^ n *
              (Real.pi * R ^ 2) ^ (1 - Real.log (kA : ℝ) / Real.log (M : ℝ))) ∧
      (∀ (n : ℕ) {R : ℝ}, 1 ≤ Real.pi * R ^ 2 → Real.pi * R ^ 2 ≤ (M : ℝ) ^ n →
        B_L * ((kA : ℝ) / (M : ℝ)) ^ n *
          (Real.pi * R ^ 2) ^ (1 - Real.log (kA : ℝ) / Real.log (M : ℝ)) ≤
          ‖daubechiesCantorOp n R M (canonicalAlphabet kA)‖) := by
  obtain ⟨B₀, hB₀, hprop⟩ := proposition_first_eigenvalue_bounds_mul hM hkA hkM
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hk_rpos : (0 : ℝ) < (kA : ℝ) := by exact_mod_cast hkA
  obtain ⟨hd0, hd1⟩ := dim_mem_Icc hM hkA hkM
  set d : ℝ := Real.log (kA : ℝ) / Real.log (M : ℝ)
  set c₁ : ℝ := 1 - Real.exp (-1)
  have hc₁_pos : 0 < c₁ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc₁_le : c₁ ≤ 1 := sub_le_self 1 (Real.exp_pos (-1)).le
  set B_L : ℝ := B₀⁻¹ * c₁ / 2
  set B_U : ℝ := 2 * B₀
  have hBL_pos : 0 < B_L := div_pos (mul_pos (inv_pos.mpr (by linarith)) hc₁_pos) two_pos
  have hBL_le_BU : B_L ≤ B_U := by
    have h1 : B₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB₀
    have h2 : B₀⁻¹ * c₁ ≤ 1 := by nlinarith [inv_pos.mpr (show (0 : ℝ) < B₀ by linarith)]
    dsimp only [B_L, B_U]
    linarith
  refine ⟨B_L, B_U, hBL_pos, hBL_le_BU, ?_, ?_⟩
  · intro A hA hcard n R hR
    set x : ℝ := Real.pi * R ^ 2
    have hnorm : ‖daubechiesCantorOp n R M A‖ ≤
        2 * cantorEigenvalue n R M (canonicalAlphabet kA) 0 := by
      simpa only [hcard] using theorem_operator_norm_eigenvalue_bound n R hMpos hA
    have hhi := (hprop n hR).2
    rcases eq_or_lt_of_le (show 0 ≤ x by positivity) with hx0 | hx_pos
    · have hx0' : Real.pi * R ^ 2 = 0 := hx0.symm
      have hle0 : ‖daubechiesCantorOp n R M A‖ ≤ 0 := by
        have : cantorEigenvalue n R M (canonicalAlphabet kA) 0 ≤ 0 := by simpa [hx0'] using hhi
        linarith
      have hrhs_nn : 0 ≤ B_U * ((kA : ℝ) / (M : ℝ)) ^ n * x ^ (1 - d) :=
        mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (div_nonneg hk_rpos.le hM_rpos.le) n))
          (Real.rpow_nonneg (by positivity) _)
      exact hle0.trans hrhs_nn
    · have hexp_le : 1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x) ≤ x / (M : ℝ) ^ n := by
        have h1 := Real.add_one_le_exp (-(((M : ℝ) ^ n)⁻¹ * x))
        have h2 : -((M : ℝ) ^ n)⁻¹ * x = -(((M : ℝ) ^ n)⁻¹ * x) := by ring
        rw [h2, div_eq_inv_mul]
        linarith
      have hxpow_le : x ^ d ≤ (x + 1) ^ d := Real.rpow_le_rpow hx_pos.le (by linarith) hd0
      have hden_pos : 0 < (x + 1) ^ d := Real.rpow_pos_of_pos (by linarith) d
      have hxpow_pos : 0 < x ^ d := Real.rpow_pos_of_pos hx_pos d
      have hfrac : ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) / (x + 1) ^ d ≤
          ((kA : ℝ) / (M : ℝ)) ^ n * x ^ (1 - d) := by
        have hstep1 : ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) / (x + 1) ^ d ≤
            ((kA : ℝ) ^ n * (x / (M : ℝ) ^ n)) / x ^ d := by
          calc ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) / (x + 1) ^ d
              ≤ ((kA : ℝ) ^ n * (x / (M : ℝ) ^ n)) / (x + 1) ^ d :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hk_rpos.le n)) hden_pos.le
            _ ≤ ((kA : ℝ) ^ n * (x / (M : ℝ) ^ n)) / x ^ d :=
                div_le_div_of_nonneg_left
                  (mul_nonneg (pow_nonneg hk_rpos.le n) (div_nonneg hx_pos.le
                    (pow_nonneg hM_rpos.le n))) hxpow_pos hxpow_le
        refine hstep1.trans_eq ?_
        rw [Real.rpow_sub hx_pos, Real.rpow_one, div_pow]
        field_simp [(pow_pos hM_rpos n).ne', hxpow_pos.ne']
      calc ‖daubechiesCantorOp n R M A‖
          ≤ 2 * cantorEigenvalue n R M (canonicalAlphabet kA) 0 := hnorm
        _ ≤ B_U * (((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) / (x + 1) ^ d) := by
            have : B_U * (((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) / (x + 1) ^ d) =
                2 * (B₀ * ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) / (x + 1) ^ d) :=
              by simp only [B_U]; ring
            linarith
        _ ≤ B_U * (((kA : ℝ) / (M : ℝ)) ^ n * x ^ (1 - d)) :=
            mul_le_mul_of_nonneg_left hfrac (by linarith)
        _ = B_U * ((kA : ℝ) / (M : ℝ)) ^ n * x ^ (1 - d) := by ring
  · intro n R hx1 hR
    set x : ℝ := Real.pi * R ^ 2
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hMn_pos : 0 < (M : ℝ) ^ n := pow_pos hM_rpos n
    have ht_nn : 0 ≤ x / (M : ℝ) ^ n := div_nonneg hx_pos.le hMn_pos.le
    have ht_le : x / (M : ℝ) ^ n ≤ 1 := (div_le_one hMn_pos).mpr hR
    have hexp_ge : c₁ * (x / (M : ℝ) ^ n) ≤ 1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x) := by
      have h1 := one_sub_exp_neg_one_mul_le ht_nn ht_le
      have h2 : -((M : ℝ) ^ n)⁻¹ * x = -(x / (M : ℝ) ^ n) := by ring
      rwa [h2]
    have hden_le : (x + 1) ^ d ≤ 2 * x ^ d := by
      have h1 : (x + 1) ^ d ≤ (2 * x) ^ d := Real.rpow_le_rpow (by linarith) (by linarith) hd0
      have h2 : (2 : ℝ) ^ d ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hd1
      rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le d))
    have hden_pos : 0 < (x + 1) ^ d := Real.rpow_pos_of_pos (by linarith) d
    have hxpow_pos : 0 < x ^ d := Real.rpow_pos_of_pos hx_pos d
    have hfrac : c₁ / 2 * (((kA : ℝ) / (M : ℝ)) ^ n * x ^ (1 - d)) ≤
        ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) / (x + 1) ^ d := by
      have hstep : ((kA : ℝ) ^ n * (c₁ * (x / (M : ℝ) ^ n))) / (2 * x ^ d) ≤
          ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) / (x + 1) ^ d := by
        calc ((kA : ℝ) ^ n * (c₁ * (x / (M : ℝ) ^ n))) / (2 * x ^ d)
            ≤ ((kA : ℝ) ^ n * (c₁ * (x / (M : ℝ) ^ n))) / (x + 1) ^ d :=
              div_le_div_of_nonneg_left
                (mul_nonneg (pow_nonneg hk_rpos.le n) (mul_nonneg hc₁_pos.le ht_nn))
                hden_pos hden_le
          _ ≤ ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) / (x + 1) ^ d :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_ge (pow_nonneg hk_rpos.le n)) hden_pos.le
      refine le_trans ?_ hstep
      rw [Real.rpow_sub hx_pos, Real.rpow_one, div_pow]
      field_simp [hMn_pos.ne', hxpow_pos.ne']
      rfl
    have hlo := (hprop n hR).1
    rw [opNorm_daubechiesCantorOp_canonical n R hMpos hkM]
    calc B_L * ((kA : ℝ) / (M : ℝ)) ^ n * x ^ (1 - d)
        = B₀⁻¹ * (c₁ / 2 * (((kA : ℝ) / (M : ℝ)) ^ n * x ^ (1 - d))) := by
          simp only [B_L]; ring
      _ ≤ B₀⁻¹ * (((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) / (x + 1) ^ d) :=
          mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (by linarith))
      _ = B₀⁻¹ * ((kA : ℝ) ^ n * (1 - Real.exp (-((M : ℝ) ^ n)⁻¹ * x))) / (x + 1) ^ d := by ring
      _ ≤ cantorEigenvalue n R M (canonicalAlphabet kA) 0 := hlo

/-- Standalone radius-condition upper bound for all alphabets of cardinality `kA` on
`π R^2 ≤ M^n`. -/
theorem theorem_radius_condition_upper {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA) (hkM : kA ≤ M) :
    ∃ B_U : ℝ, 0 < B_U ∧ ∀ (A : Finset ℕ), A ⊆ Finset.range M → A.card = kA →
      ∀ (n : ℕ) {R : ℝ}, Real.pi * R ^ 2 ≤ (M : ℝ) ^ n →
        ‖daubechiesCantorOp n R M A‖ ≤
          B_U * ((kA : ℝ) / (M : ℝ)) ^ n *
            (Real.pi * R ^ 2) ^ (1 - Real.log (kA : ℝ) / Real.log (M : ℝ)) := by
  obtain ⟨B_L, B_U, hBL, hle, hupper, _⟩ := theorem_radius_condition_bounds hM hkA hkM
  exact ⟨B_U, lt_of_lt_of_le hBL hle, hupper⟩

/-- Standalone radius-condition lower bound for the canonical alphabet on `1 ≤ π R^2 ≤ M^n`. -/
theorem theorem_radius_condition_lower_of_one_le {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA)
    (hkM : kA ≤ M) :
    ∃ B_L : ℝ, 0 < B_L ∧ ∀ (n : ℕ) {R : ℝ}, 1 ≤ Real.pi * R ^ 2 → Real.pi * R ^ 2 ≤ (M : ℝ) ^ n →
      B_L * ((kA : ℝ) / (M : ℝ)) ^ n *
        (Real.pi * R ^ 2) ^ (1 - Real.log (kA : ℝ) / Real.log (M : ℝ)) ≤
        ‖daubechiesCantorOp n R M (canonicalAlphabet kA)‖ := by
  obtain ⟨B_L, _, hBL, _, _, hlower⟩ := theorem_radius_condition_bounds hM hkA hkM
  exact ⟨B_L, hBL, hlower⟩

/-- Sequence form of the radius-condition upper and eventually-valid canonical lower bounds for
`R(n) → ∞` with `π R(n)^2 ≤ M^n`. -/
theorem theorem_radius_condition_ab_eventually {M kA : ℕ} (hM : 1 < M) (hkA : 0 < kA)
    (hkM : kA ≤ M) :
    ∃ B_L B_U : ℝ, 0 < B_L ∧ B_L ≤ B_U ∧
      ∀ (R : ℕ → ℝ), Filter.Tendsto R Filter.atTop Filter.atTop →
        (∀ n, Real.pi * (R n) ^ 2 ≤ (M : ℝ) ^ n) →
        (∀ (A : Finset ℕ), A ⊆ Finset.range M → A.card = kA → ∀ n : ℕ,
          ‖daubechiesCantorOp n (R n) M A‖ ≤
            B_U * ((kA : ℝ) / (M : ℝ)) ^ n *
              (Real.pi * (R n) ^ 2) ^ (1 - Real.log (kA : ℝ) / Real.log (M : ℝ))) ∧
        (∀ᶠ n in Filter.atTop,
          B_L * ((kA : ℝ) / (M : ℝ)) ^ n *
            (Real.pi * (R n) ^ 2) ^ (1 - Real.log (kA : ℝ) / Real.log (M : ℝ)) ≤
            ‖daubechiesCantorOp n (R n) M (canonicalAlphabet kA)‖) := by
  obtain ⟨B_L, B_U, hBL, hle, hupper, hlower⟩ := theorem_radius_condition_bounds hM hkA hkM
  refine ⟨B_L, B_U, hBL, hle, fun R hRtend hRle ↦
    ⟨fun A hA hcard n ↦ hupper A hA hcard n (hRle n), ?_⟩⟩
  filter_upwards [Filter.tendsto_atTop.mp hRtend 1] with n hn
  have h1 : 1 ≤ Real.pi * (R n) ^ 2 := by
    have hsq : (1 : ℝ) ≤ (R n) ^ 2 := by nlinarith
    have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
    nlinarith
  exact hlower n h1 (hRle n)

/-- Counterexample showing that the canonical lower bound with an `(M, kA)`-only constant cannot
hold uniformly at `n = 0` for arbitrary sequences `R(n) → ∞` with `π R(n)^2 ≤ M^n` when
`2 ≤ kA ≤ M`. -/
theorem errata_theorem_radius_condition_lower_n_zero {M kA : ℕ} (hM : 1 < M) (hkA : 2 ≤ kA)
    (hkM : kA ≤ M) {B_L : ℝ} (hBL : 0 < B_L) :
    ∃ R : ℕ → ℝ, (∀ n, 0 < R n) ∧ Filter.Tendsto R Filter.atTop Filter.atTop ∧
      (∀ n, Real.pi * (R n) ^ 2 ≤ (M : ℝ) ^ n) ∧
      ‖daubechiesCantorOp 0 (R 0) M (canonicalAlphabet kA)‖ <
        B_L * ((kA : ℝ) / (M : ℝ)) ^ 0 *
          (Real.pi * (R 0) ^ 2) ^ (1 - Real.log (kA : ℝ) / Real.log (M : ℝ)) := by
  have hMpos : 0 < M := lt_trans zero_lt_one hM
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have hlogk : 0 < Real.log (kA : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hkA))
  set d : ℝ := Real.log (kA : ℝ) / Real.log (M : ℝ)
  have hd_pos : 0 < d := div_pos hlogk hlogM
  set x₀ : ℝ := min 1 ((B_L / 2) ^ d⁻¹)
  have hx₀_pos : 0 < x₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hBL) d⁻¹)
  have hx₀_le1 : x₀ ≤ 1 := min_le_left _ _
  have hx₀_pow : x₀ ^ d < B_L := by
    have h1 : x₀ ^ d ≤ ((B_L / 2) ^ d⁻¹) ^ d :=
      Real.rpow_le_rpow hx₀_pos.le (min_le_right _ _) hd_pos.le
    rw [← Real.rpow_mul (half_pos hBL).le, inv_mul_cancel₀ hd_pos.ne', Real.rpow_one] at h1
    linarith
  let R : ℕ → ℝ := fun n ↦ match n with
    | 0 => Real.sqrt (x₀ / Real.pi)
    | n + 1 => Real.sqrt ((M : ℝ) ^ (n + 1) / Real.pi)
  have hR_pos : ∀ n, 0 < R n := fun n ↦ by
    cases n with
    | zero => exact Real.sqrt_pos.mpr (div_pos hx₀_pos Real.pi_pos)
    | succ m => exact Real.sqrt_pos.mpr (div_pos (pow_pos (by linarith) _) Real.pi_pos)
  have hR_tend : Filter.Tendsto R Filter.atTop Filter.atTop := by
    have ht_div : Filter.Tendsto (fun n : ℕ ↦ (M : ℝ) ^ n / Real.pi) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hM1).atTop_div_const Real.pi_pos
    have ht_sqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((M : ℝ) ^ n / Real.pi))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [Filter.tendsto_atTop.mp ht_div ((max b 0) ^ 2)] with n hn
      calc b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt ((M : ℝ) ^ n / Real.pi) := Real.sqrt_le_sqrt hn
    refine ht_sqrt.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ m => rfl
  have hR_le : ∀ n, Real.pi * (R n) ^ 2 ≤ (M : ℝ) ^ n := fun n ↦ by
    cases n with
    | zero =>
      simp only [R, Real.sq_sqrt (div_nonneg hx₀_pos.le Real.pi_pos.le),
        mul_div_cancel₀ _ Real.pi_pos.ne', pow_zero]
      exact hx₀_le1
    | succ m =>
      have hnn : 0 ≤ (M : ℝ) ^ (m + 1) / Real.pi :=
        div_nonneg (pow_nonneg (by linarith) _) Real.pi_pos.le
      simp only [R, Real.sq_sqrt hnn, mul_div_cancel₀ _ Real.pi_pos.ne', le_refl]
  refine ⟨R, hR_pos, hR_tend, hR_le, ?_⟩
  have hpiR0 : Real.pi * (R 0) ^ 2 = x₀ := by
    simp only [R, Real.sq_sqrt (div_nonneg hx₀_pos.le Real.pi_pos.le),
      mul_div_cancel₀ _ Real.pi_pos.ne']
  rw [opNorm_daubechiesCantorOp_canonical 0 (R 0) hMpos hkM,
    lemma_first_eigenvalue_formula_div 0 (R 0) hMpos (canonicalAlphabet_subset_range hkM),
    hpiR0, pow_zero, div_one, pow_zero, mul_one]
  have hprod_empty : (∏ j ∈ Finset.Icc 1 0,
      ∑ a ∈ canonicalAlphabet kA, Real.exp (-(a : ℝ) * x₀ / (M : ℝ) ^ j)) = 1 := by simp
  have hIcc_empty : Finset.Icc 1 0 = ∅ := by decide
  rw [hIcc_empty, Finset.prod_empty, mul_one]
  have h1 : 1 - Real.exp (-x₀) ≤ x₀ := by linarith [Real.add_one_le_exp (-x₀)]
  have h2 : x₀ = x₀ ^ d * x₀ ^ (1 - d) := by
    rw [← Real.rpow_add hx₀_pos, add_sub_cancel, Real.rpow_one]
  have h3 : x₀ ^ d * x₀ ^ (1 - d) < B_L * x₀ ^ (1 - d) :=
    mul_lt_mul_of_pos_right hx₀_pow (Real.rpow_pos_of_pos hx₀_pos (1 - d))
  linarith

end

end Papers.arxiv_2104_10976
