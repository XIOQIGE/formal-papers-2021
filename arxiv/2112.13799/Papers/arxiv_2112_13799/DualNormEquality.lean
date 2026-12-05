module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13799.DualNormInequality

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Equality Cases in the Dual Norm Inequality

Formalizes the Section 1 and Section 5 equality characterization in Theorem
`\ref{th:Dual Norm Inequality}` from John J. F. Fournier and Dean Vrecko,
*"Minimal Fourier majorants in $L^p$"* (`arXiv:2112.13799`, 2021-12-24):

* `isExactMajorant_of_isFourierMajorant_of_eLpNorm_eq`: if `G ∈ L^{2j}` (`1 ≤ j`) has
  nonnegative Fourier coefficients, majorizes `k ∈ L^{2j}`, and `‖k‖_{2j} = ‖G‖_{2j}`, then
  `IsExactMajorant k G`.
* `corollary_eqNorm_of_isExactMajorant_conjPowFactor`: if `k ∈ L^{2j}` has exact majorant
  `E_k ∈ L^{2j}` with `‖k‖_{2j} = ‖E_k‖_{2j}`, then `E_k` is a `p`-conjugate of
  `f = conjPowFactor j k`, `conjPowFactor j E_k` is the minimal $L^p$ majorant of `f`, and
  `‖conjPowFactor j E_k‖_p = ‖f‖_p` (fixing the exponent typo `(\|f\|_{2j})^{2j}` at L3677).
* `theorem_dualNormInequality_eq_iff`: in Theorem `\ref{th:Dual Norm Inequality}`, equality
  `‖F‖_p = ‖f‖_p` holds if and only if `f =ᵐ conjPowFactor j k` for some `k ∈ L^{2j}` with
  exact majorant `G` and `‖k‖_{2j} = ‖G‖_{2j}` (L930–953, L3474–3754).
* `theorem_dualNormInequality_eq_isPConjugate`: in the equality case, `G` is a `p`-conjugate of
  `f`, `F` is the minimal $L^p$ majorant of `f`, and `‖\hat f(n)‖ = (\hat F(n)).re` on
  `mathrm{supp} \hat G`.

## Source correspondence

* Section 1 (L930–953)
* Section 5 (L3474–3754)

## Formalization Notes

* Addresses the typo at `main.tex` L3677 (`(\|f\|_{2j})^{2j}` instead of `(\|f\|_p)^p =
  (\|k\|_{2j})^{2j}`); see `Errata.lean`.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

section DualNormEquality

variable {T : ℝ} [Fact (0 < T)]

private lemma eLpNorm_add_sq_ge_of_memLp_two_hasNonneg {u v : AddCircle T → ℂ}
    (hu : MemLp u 2 AddCircle.haarAddCircle) (hv : MemLp v 2 AddCircle.haarAddCircle)
    (hu_nn : HasNonnegFourierCoeff u) (hv_nn : HasNonnegFourierCoeff v) :
    ‖hu.toLp u‖ ^ 2 + ‖hv.toLp v‖ ^ 2 ≤ ‖hu.toLp u + hv.toLp v‖ ^ 2 := by
  let U := hu.toLp u
  let V := hv.toLp v
  change ‖U‖ ^ 2 + ‖V‖ ^ 2 ≤ ‖U + V‖ ^ 2
  rw [← Lp.integral_norm_sq_eq_norm_sq U, ← Lp.integral_norm_sq_eq_norm_sq V,
    ← Lp.integral_norm_sq_eq_norm_sq (U + V),
    ← tsum_sq_fourierCoeff U, ← tsum_sq_fourierCoeff V, ← tsum_sq_fourierCoeff (U + V)]
  have hsum_U : Summable fun n : ℤ ↦ ‖fourierCoeff (⇑U) n‖ ^ 2 :=
    (hasSum_sq_fourierCoeff U).summable
  have hsum_V : Summable fun n : ℤ ↦ ‖fourierCoeff (⇑V) n‖ ^ 2 :=
    (hasSum_sq_fourierCoeff V).summable
  have hsum_UV : Summable fun n : ℤ ↦ ‖fourierCoeff (⇑(U + V)) n‖ ^ 2 :=
    (hasSum_sq_fourierCoeff (U + V)).summable
  rw [← hsum_U.tsum_add hsum_V]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (hsum_U.add hsum_V) hsum_UV
  have hU_n : fourierCoeff (⇑U) n = (((fourierCoeff u n).re : ℝ) : ℂ) := by
    rw [fourierCoeff_congr_ae hu.coeFn_toLp]
    exact Complex.ext rfl (hu_nn n).1
  have hV_n : fourierCoeff (⇑V) n = (((fourierCoeff v n).re : ℝ) : ℂ) := by
    rw [fourierCoeff_congr_ae hv.coeFn_toLp]
    exact Complex.ext rfl (hv_nn n).1
  have hUV_n : fourierCoeff (⇑(U + V)) n =
      ((((fourierCoeff u n).re + (fourierCoeff v n).re : ℝ) : ℂ)) := by
    have hae : (⇑(U + V)) =ᵐ[AddCircle.haarAddCircle] u + v :=
      (Lp.coeFn_add U V).trans (hu.coeFn_toLp.add hv.coeFn_toLp)
    conv_lhs =>
      rw [fourierCoeff_congr_ae hae,
        fourierCoeff.add (hu.integrable one_le_two) (hv.integrable one_le_two), Pi.add_apply,
        ← fourierCoeff_congr_ae hu.coeFn_toLp, ← fourierCoeff_congr_ae hv.coeFn_toLp,
        hU_n, hV_n, ← Complex.ofReal_add]
  rw [hU_n, hV_n, hUV_n, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hu_nn n).2, Real.norm_of_nonneg (hv_nn n).2,
    Real.norm_of_nonneg (add_nonneg (hu_nn n).2 (hv_nn n).2)]
  nlinarith [(hu_nn n).2, (hv_nn n).2]

private lemma hasNonnegFourierCoeff_pow_of_memLp_two_mul {j m : ℕ} (hj : 1 ≤ j) (hm : m ≤ j)
    {u : AddCircle T → ℂ}
    (hu : MemLp u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hu_nn : HasNonnegFourierCoeff u) :
    HasNonnegFourierCoeff (u ^ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · intro n
    have h0 : (u ^ 0 : AddCircle T → ℂ) = fun _ ↦ 1 := rfl
    rw [h0, fourierCoeff_const, Pi.single_apply]
    split_ifs <;> simp
  · have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [show (1 : ℝ) ≤ (j : ℝ) from by exact_mod_cast hj])
    have hu_maj : AddCircle.IsFourierMajorant u u :=
      (isFourierMajorant_self_iff_hasNonnegFourierCoeff u).mpr ⟨hu.integrable h2j1, hu_nn⟩
    have hpow_maj := isFourierMajorant_pow_of_memLp_two_mul hm1 hm hu hu hu_maj
    intro n
    exact ⟨hpow_maj.im_fourierCoeff_eq_zero n,
      (norm_nonneg _).trans (hpow_maj.norm_fourierCoeff_le_re n)⟩

private lemma memLp_pow_mul_pow_two_of_memLp_two_mul {j m : ℕ} (hj : 1 ≤ j) (hm : m ≤ j)
    {u v : AddCircle T → ℂ}
    (hu : MemLp u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hv : MemLp v (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    MemLp (u ^ (j - m) * v ^ m) 2 AddCircle.haarAddCircle := by
  have h1 := memLp_pow_two_of_memLp_two_mul hj (Nat.sub_le j m) hu
  have h2 := memLp_pow_two_of_memLp_two_mul hj hm hv
  have huj := memLp_pow_two_of_memLp_two_mul hj le_rfl hu
  have hvj := memLp_pow_two_of_memLp_two_mul hj le_rfl hv
  have hmeas : AEStronglyMeasurable (u ^ (j - m) * v ^ m) AddCircle.haarAddCircle :=
    h1.aestronglyMeasurable.mul h2.aestronglyMeasurable
  refine (huj.norm.add hvj.norm).mono hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, norm_mul, norm_pow, norm_pow, Pi.add_apply,
    Pi.pow_apply, Pi.pow_apply, norm_pow, norm_pow, Real.norm_of_nonneg (by positivity)]
  have hle_sum : ‖u x‖ ^ (j - m) * ‖v x‖ ^ m ≤ ‖u x‖ ^ j + ‖v x‖ ^ j := by
    rcases le_total ‖u x‖ ‖v x‖ with huv | hvu
    · calc ‖u x‖ ^ (j - m) * ‖v x‖ ^ m
          ≤ ‖v x‖ ^ (j - m) * ‖v x‖ ^ m :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) huv _) (by positivity)
        _ = ‖v x‖ ^ j := by rw [← pow_add, Nat.sub_add_cancel hm]
        _ ≤ ‖u x‖ ^ j + ‖v x‖ ^ j := le_add_of_nonneg_left (by positivity)
    · calc ‖u x‖ ^ (j - m) * ‖v x‖ ^ m
          ≤ ‖u x‖ ^ (j - m) * ‖u x‖ ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvu _) (by positivity)
        _ = ‖u x‖ ^ j := by rw [← pow_add, Nat.sub_add_cancel hm]
        _ ≤ ‖u x‖ ^ j + ‖v x‖ ^ j := le_add_of_nonneg_right (by positivity)
  exact hle_sum

/-- Integral representation `∫ ‖u‖^(2j) = (eLpNorm u (2j)).toReal ^ (2j)` for `1 ≤ j`. -/
theorem integral_norm_rpow_two_mul_eq {j : ℕ} (hj : 1 ≤ j) {u : AddCircle T → ℂ}
    (hu : MemLp u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    ∫ x, ‖u x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle =
      (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^ (2 * j) := by
  have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
  rw [hu.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr h2j_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal h2j_pos.le]
  have hi_nn : 0 ≤ ∫ x, ‖u x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ ↦ by positivity
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi_nn _), ← Real.rpow_natCast _ (2 * j),
    ← Real.rpow_mul hi_nn,
    show (2 * (j : ℝ))⁻¹ * ((2 * j : ℕ) : ℝ) = 1 by push_cast; field_simp,
    Real.rpow_one]

private lemma norm_sq_toLp_pow_eq {j : ℕ} (hj : 1 ≤ j) {u : AddCircle T → ℂ}
    (hu : MemLp u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (huj : MemLp (u ^ j) 2 AddCircle.haarAddCircle) :
    ‖huj.toLp (u ^ j)‖ ^ 2 =
      (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^ (2 * j) := by
  have hint_sq : ‖huj.toLp (u ^ j)‖ ^ 2 =
      ∫ x, ‖u x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (huj.toLp (u ^ j))]
    refine integral_congr_ae ?_
    filter_upwards [huj.coeFn_toLp] with x hx
    rw [hx, Pi.pow_apply, norm_pow, ← pow_mul, mul_comm j 2, ← Real.rpow_natCast,
      Nat.cast_mul, Nat.cast_ofNat]
  exact hint_sq.trans (integral_norm_rpow_two_mul_eq hj hu)

/-- If `G ∈ L^{2j}` (`1 ≤ j`) has nonnegative Fourier coefficients, majorizes `k ∈ L^{2j}`,
and `‖k‖_{2j} = ‖G‖_{2j}`, then `G` is an exact majorant of `k` (Section 5, L3572–3594). -/
theorem isExactMajorant_of_isFourierMajorant_of_eLpNorm_eq {j : ℕ} (hj : 1 ≤ j)
    {k G : AddCircle T → ℂ}
    (hk : MemLp k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hG_nn : HasNonnegFourierCoeff G) (hkG : AddCircle.IsFourierMajorant k G)
    (heq : eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle =
      eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    IsExactMajorant k G := by
  have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [show (1 : ℝ) ≤ (j : ℝ) from by exact_mod_cast hj])
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := one_le_two.trans h2_le
  obtain ⟨E, hE_ex, hE_2, _⟩ := l2_lower_majorant (hk.mono_exponent h2_le)
  have hEG_maj : AddCircle.IsFourierMajorant E G := by
    refine ⟨hE_2.integrable one_le_two, hG.integrable h2j1, fun n ↦ ?_⟩
    rw [hE_ex.2.2 n, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact ⟨(hG_nn n).1, hkG.norm_fourierCoeff_le_re n⟩
  obtain ⟨hE_2j, hE_le_G⟩ := memLp_and_l2j_norm_le_of_isFourierMajorant hj hEG_maj hG
  have hk_le_E := l2j_norm_le_of_isFourierMajorant hj hE_2j hE_ex.isFourierMajorant
  have hE_eq_G : eLpNorm E (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle =
      eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
    le_antisymm hE_le_G (heq.symm ▸ hk_le_E)
  let D : AddCircle T → ℂ := G - E
  have hD_2j : MemLp D (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle := hG.sub hE_2j
  have hD_nn : HasNonnegFourierCoeff D := by
    intro n
    have hcoeff : fourierCoeff D n = fourierCoeff G n - fourierCoeff E n := by
      refine eq_sub_of_add_eq ?_
      rw [← Pi.add_apply (fourierCoeff D) (fourierCoeff E) n,
        ← fourierCoeff.add (hD_2j.integrable h2j1) (hE_2j.integrable h2j1)]
      congr 1
      ext x
      simp [D]
    rw [hcoeff, Complex.sub_im, Complex.sub_re, (hG_nn n).1, hE_ex.2.2 n, Complex.ofReal_im,
      Complex.ofReal_re, sub_zero]
    exact ⟨rfl, sub_nonneg.mpr (hkG.norm_fourierCoeff_le_re n)⟩
  have hD0 : D =ᵐ[AddCircle.haarAddCircle] 0 := by
    by_contra hD_ne0
    let T_term : ℕ → AddCircle T → ℂ := fun m x ↦
      ((Nat.choose j m : ℂ)) * (D x ^ m * E x ^ (j - m))
    have hT_mem : ∀ m ∈ Finset.Ico 1 (j + 1),
        MemLp (T_term m) 2 AddCircle.haarAddCircle := fun m hm ↦ by
      have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
      have hmul := memLp_pow_mul_pow_two_of_memLp_two_mul hj hm_le hE_2j hD_2j
      have hcomm : (fun x ↦ D x ^ m * E x ^ (j - m)) = E ^ (j - m) * D ^ m := by
        ext x; simp [mul_comm]
      exact (hcomm ▸ hmul).const_mul _
    have hT_nn : ∀ m ∈ Finset.Ico 1 (j + 1), HasNonnegFourierCoeff (T_term m) := fun m hm ↦ by
      have hm_le : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
      have hEm := hasNonnegFourierCoeff_pow_of_memLp_two_mul hj (Nat.sub_le j m) hE_2j
        hE_ex.hasNonnegFourierCoeff
      have hDm := hasNonnegFourierCoeff_pow_of_memLp_two_mul hj hm_le hD_2j hD_nn
      have hmul_nn := hEm.mul_of_memLp_two
        (memLp_pow_two_of_memLp_two_mul hj (Nat.sub_le j m) hE_2j)
        (memLp_pow_two_of_memLp_two_mul hj hm_le hD_2j) hDm
      intro n
      have hc : fourierCoeff (T_term m) n =
          ((Nat.choose j m : ℝ) : ℂ) * fourierCoeff (E ^ (j - m) * D ^ m) n := by
        have htm : T_term m = ((Nat.choose j m : ℝ) : ℂ) • (E ^ (j - m) * D ^ m) := by
          ext x; simp [T_term, mul_comm]
        rw [htm]
        exact fourierCoeff.const_mul _ _ n
      rw [hc, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, (hmul_nn n).1]
      simp only [mul_zero, zero_mul, add_zero, sub_zero]
      exact ⟨trivial, mul_nonneg (Nat.cast_nonneg _) (hmul_nn n).2⟩
    let V : AddCircle T → ℂ := G ^ j - E ^ j
    have hV_sum : V = ∑ m ∈ Finset.Ico 1 (j + 1), T_term m := by
      ext x
      dsimp only [V]
      rw [Pi.sub_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply,
        show G x = D x + E x by simp [D, Pi.sub_apply, sub_add_cancel],
        add_pow, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ j)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        add_sub_cancel_left]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [T_term]
      ring
    have hV_mem : MemLp V 2 AddCircle.haarAddCircle := by
      rw [hV_sum]
      exact Finset.sum_induction _ (fun g ↦ MemLp g 2 AddCircle.haarAddCircle)
        (fun _ _ ha hb ↦ ha.add hb) MemLp.zero fun m hm ↦ hT_mem m hm
    have hV_coeff : ∀ n : ℤ, fourierCoeff V n =
        ∑ m ∈ Finset.Ico 1 (j + 1), fourierCoeff (T_term m) n := fun n ↦ by
      rw [hV_sum, fourierCoeff.sum _ _ fun m hm ↦ (hT_mem m hm).integrable one_le_two,
        Finset.sum_apply]
    have hV_nn : HasNonnegFourierCoeff V := fun n ↦ by
      rw [hV_coeff n, Complex.im_sum, Complex.re_sum]
      exact ⟨Finset.sum_eq_zero fun m hm ↦ (hT_nn m hm n).1,
        Finset.sum_nonneg fun m hm ↦ (hT_nn m hm n).2⟩
    have hDj_mem : MemLp (D ^ j) 2 AddCircle.haarAddCircle :=
      memLp_pow_two_of_memLp_two_mul hj le_rfl hD_2j
    have hDj_nn : HasNonnegFourierCoeff (D ^ j) :=
      hasNonnegFourierCoeff_pow_of_memLp_two_mul hj le_rfl hD_2j hD_nn
    have hDj_le_V : ∀ n : ℤ, (fourierCoeff (D ^ j) n).re ≤ (fourierCoeff V n).re := fun n ↦ by
      rw [hV_coeff n, Finset.sum_Ico_succ_top hj, Complex.add_re]
      have hTj_eq : T_term j = D ^ j := by
        ext x; simp [T_term]
      rw [hTj_eq]
      exact le_add_of_nonneg_left (by
        rw [Complex.re_sum]
        exact Finset.sum_nonneg fun m hm ↦
          (hT_nn m (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hm).1,
            Nat.lt_succ_of_lt (Finset.mem_Ico.mp hm).2⟩) n).2)
    have hDj_ne0 : ¬ (D ^ j =ᵐ[AddCircle.haarAddCircle] 0) := fun h0 ↦
      hD_ne0 (h0.mono fun x hx ↦ pow_eq_zero_iff (by omega : j ≠ 0) |>.mp hx)
    have hV_ne0 : ¬ (V =ᵐ[AddCircle.haarAddCircle] 0) := fun hV0 ↦ by
      have hDj_zero : ∀ n : ℤ, fourierCoeff (D ^ j) n = 0 := fun n ↦ by
        have h0V : fourierCoeff V n = 0 := by rw [fourierCoeff_congr_ae hV0]; simp [fourierCoeff]
        have hle0 := hDj_le_V n
        rw [h0V, Complex.zero_re] at hle0
        exact Complex.ext (le_antisymm hle0 (hDj_nn n).2) (hDj_nn n).1
      exact hDj_ne0 ((hDj_mem.integrable one_le_two).ae_eq_zero_of_forall_fourierCoeff_eq_zero
        hDj_zero)
    have hV_norm_pos : 0 < ‖hV_mem.toLp V‖ ^ 2 := by
      have hne : hV_mem.toLp V ≠ 0 := fun h0 ↦ hV_ne0 (by
        filter_upwards [hV_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle (T := T))]
          with x hx h0x
        rw [← hx, h0, h0x])
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hEj_mem : MemLp (E ^ j) 2 AddCircle.haarAddCircle :=
      memLp_pow_two_of_memLp_two_mul hj le_rfl hE_2j
    have hGj_mem : MemLp (G ^ j) 2 AddCircle.haarAddCircle :=
      memLp_pow_two_of_memLp_two_mul hj le_rfl hG
    have hEj_nn := hasNonnegFourierCoeff_pow_of_memLp_two_mul hj le_rfl hE_2j
      hE_ex.hasNonnegFourierCoeff
    have hsum_lp : hEj_mem.toLp (E ^ j) + hV_mem.toLp V = hGj_mem.toLp (G ^ j) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (hEj_mem.toLp (E ^ j)) (hV_mem.toLp V),
        hEj_mem.coeFn_toLp, hV_mem.coeFn_toLp, hGj_mem.coeFn_toLp] with x ha h1 h2 h3
      rw [ha, Pi.add_apply, h1, h2, h3]
      simp [V]
    have hlt_sq : ‖hEj_mem.toLp (E ^ j)‖ ^ 2 < ‖hGj_mem.toLp (G ^ j)‖ ^ 2 := by
      have hge := eLpNorm_add_sq_ge_of_memLp_two_hasNonneg hEj_mem hV_mem hEj_nn hV_nn
      rw [hsum_lp] at hge
      linarith
    rw [norm_sq_toLp_pow_eq hj hE_2j hEj_mem, norm_sq_toLp_pow_eq hj hG hGj_mem,
      hE_eq_G] at hlt_sq
    exact lt_irrefl _ hlt_sq
  have hGE_ae : E =ᵐ[AddCircle.haarAddCircle] G :=
    hD0.mono fun x hx ↦ (sub_eq_zero.mp hx).symm
  refine ⟨hk.integrable h2j1, hG.integrable h2j1, fun n ↦ ?_⟩
  rw [← fourierCoeff_congr_ae hGE_ae, hE_ex.2.2 n]

/-- Converse equality characterization (Section 1 L930–953 & Section 5 L3633–3715, fixing the
exponent typo `(\|f\|_{2j})^{2j}` at L3677): if `k ∈ L^{2j}` (`1 < j`) has exact majorant
`E_k ∈ L^{2j}` with `‖k‖_{2j} = ‖E_k‖_{2j}`, then `E_k` is a `p`-conjugate of
`f = conjPowFactor j k`, `F = conjPowFactor j E_k` is the minimal $L^p$ majorant of `f`,
`‖F‖_p = ‖f‖_p`, and `‖\hat f(n)‖ = (\hat F(n)).re` on `mathrm{supp} \hat E_k`. -/
theorem corollary_eqNorm_of_isExactMajorant_conjPowFactor {j : ℕ} (hj : 1 < j)
    {k E_k : AddCircle T → ℂ}
    (hk : MemLp k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hEk : MemLp E_k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hex : IsExactMajorant k E_k)
    (hnorm : eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle =
      eLpNorm E_k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    let f := conjPowFactor j k
    let F := conjPowFactor j E_k
    eLpNorm F (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle =
      eLpNorm f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ∧
      IsPConjugate j f E_k ∧
      IsMinimalMajorant (specialExponent j) f F ∧
      ∀ n : ℤ, fourierCoeff E_k n ≠ 0 → ‖fourierCoeff f n‖ = (fourierCoeff F n).re := by
  intro f F
  let p := specialExponent j
  have hEk_nn : HasNonnegFourierCoeff E_k := hex.hasNonnegFourierCoeff
  have hf_mem : MemLp f (ENNReal.ofReal p) AddCircle.haarAddCircle := memLp_conjPowFactor hj hk
  have hF_mem : MemLp F (ENNReal.ofReal p) AddCircle.haarAddCircle := memLp_conjPowFactor hj hEk
  have hnorm_p : eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle =
      eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle := by
    rw [← ENNReal.ofReal_toReal hF_mem.eLpNorm_ne_top,
      ← ENNReal.ofReal_toReal hf_mem.eLpNorm_ne_top,
      toReal_eLpNorm_conjPowFactor hj hEk, toReal_eLpNorm_conjPowFactor hj hk, hnorm]
  have hfF_maj : AddCircle.IsFourierMajorant f F :=
    isFourierMajorant_conjPowFactor hj hk hEk hex.isFourierMajorant
  have hEk_maj : ∀ n : ℤ, ‖fourierCoeff E_k n‖ ≤ (fourierCoeff E_k n).re := fun n ↦ by
    have hre : ‖fourierCoeff E_k n‖ = (fourierCoeff E_k n).re := by
      conv_lhs =>
        rw [← Complex.re_add_im (fourierCoeff E_k n), (hEk_nn n).1, Complex.ofReal_zero,
          zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (hEk_nn n).2]
    exact hre.le
  have hk_maj : ∀ n : ℤ, ‖fourierCoeff k n‖ ≤ (fourierCoeff E_k n).re := fun n ↦ by
    rw [hex.2.2 n, Complex.ofReal_re]
  have hpars_f := tsum_fourierCoeff_mul_conj_eq_integral hj hf_mem hk hEk hEk_nn hk_maj
  have hpars_F := tsum_fourierCoeff_mul_conj_eq_integral hj hF_mem hEk hEk hEk_nn hEk_maj
  have hint_eq : ∫ x, f x * starRingEnd ℂ (k x) ∂AddCircle.haarAddCircle =
      ∫ x, F x * starRingEnd ℂ (E_k x) ∂AddCircle.haarAddCircle := by
    rw [integral_conjPowFactor_mul_conj_self hj.le k,
      integral_conjPowFactor_mul_conj_self hj.le E_k,
      integral_norm_rpow_two_mul_eq hj.le hk,
      integral_norm_rpow_two_mul_eq hj.le hEk, hnorm]
  have htsum_re : (∑' n : ℤ, (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re) =
      ∑' n : ℤ, (fourierCoeff F n).re * (fourierCoeff E_k n).re := by
    have hEq_c : (∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)) =
        ∑' n : ℤ, fourierCoeff F n * starRingEnd ℂ (fourierCoeff E_k n) :=
      hpars_f.2.trans (hint_eq.trans hpars_F.2.symm)
    have hF_re : (fun n : ℤ ↦ fourierCoeff F n * starRingEnd ℂ (fourierCoeff E_k n)) =
        fun n ↦ (((fourierCoeff F n).re * (fourierCoeff E_k n).re : ℝ) : ℂ) := by
      ext n
      conv_lhs =>
        rw [show fourierCoeff F n = (((fourierCoeff F n).re : ℝ) : ℂ) from
            Complex.ext rfl (hfF_maj.im_fourierCoeff_eq_zero n),
          show fourierCoeff E_k n = (((fourierCoeff E_k n).re : ℝ) : ℂ) from
            Complex.ext rfl (hEk_nn n).1,
          Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hLHS : (∑' n : ℤ, (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re) =
        (∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re :=
      (Complex.reCLM.hasSum hpars_f.1.hasSum).tsum_eq
    rw [hEq_c, hF_re, ← Complex.ofReal_tsum, Complex.ofReal_re] at hLHS
    exact hLHS
  have hk_norm : ∀ n : ℤ, ‖fourierCoeff k n‖ = (fourierCoeff E_k n).re := fun n ↦ by
    rw [hex.2.2 n, Complex.ofReal_re]
  have hterm_le : ∀ n : ℤ,
      (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re ≤
        (fourierCoeff F n).re * (fourierCoeff E_k n).re := fun n ↦ by
    calc (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re
        ≤ ‖fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)‖ := Complex.re_le_norm _
      _ = ‖fourierCoeff f n‖ * (fourierCoeff E_k n).re := by
          rw [norm_mul, RCLike.norm_conj, hk_norm n]
      _ ≤ (fourierCoeff F n).re * (fourierCoeff E_k n).re :=
          mul_le_mul_of_nonneg_right (hfF_maj.norm_fourierCoeff_le_re n) (hEk_nn n).2
  have hsum_L : Summable fun n : ℤ ↦ (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re :=
    (Complex.reCLM.hasSum hpars_f.1.hasSum).summable
  have hsum_R : Summable fun n : ℤ ↦ (fourierCoeff F n).re * (fourierCoeff E_k n).re := by
    have hF_re_eq : (fun n : ℤ ↦ (fourierCoeff F n).re * (fourierCoeff E_k n).re) =
        fun n ↦ (fourierCoeff F n * starRingEnd ℂ (fourierCoeff E_k n)).re := by
      ext n
      conv_rhs =>
        rw [show fourierCoeff F n = (((fourierCoeff F n).re : ℝ) : ℂ) from
            Complex.ext rfl (hfF_maj.im_fourierCoeff_eq_zero n),
          show fourierCoeff E_k n = (((fourierCoeff E_k n).re : ℝ) : ℂ) from
            Complex.ext rfl (hEk_nn n).1,
          Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hF_re_eq]
    exact (Complex.reCLM.hasSum hpars_F.1.hasSum).summable
  have hterm_eq : ∀ n : ℤ,
      (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re =
        (fourierCoeff F n).re * (fourierCoeff E_k n).re := by
    have hdiff_summ := hsum_R.sub hsum_L
    have hdiff_nn : ∀ n : ℤ, 0 ≤ (fourierCoeff F n).re * (fourierCoeff E_k n).re -
        (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re :=
      fun n ↦ sub_nonneg.mpr (hterm_le n)
    have hdiff_zero : (∑' n : ℤ, ((fourierCoeff F n).re * (fourierCoeff E_k n).re -
        (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re)) = 0 := by
      rw [hsum_R.tsum_sub hsum_L, htsum_re, sub_self]
    intro n
    have hle0 : (fourierCoeff F n).re * (fourierCoeff E_k n).re -
        (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re ≤ 0 := by
      calc (fourierCoeff F n).re * (fourierCoeff E_k n).re -
            (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re
          ≤ ∑' m : ℤ, ((fourierCoeff F m).re * (fourierCoeff E_k m).re -
              (fourierCoeff f m * starRingEnd ℂ (fourierCoeff k m)).re) :=
            hdiff_summ.le_tsum n fun m _ ↦ hdiff_nn m
        _ = 0 := hdiff_zero
    exact (sub_eq_zero.mp (le_antisymm hle0 (hdiff_nn n))).symm
  have hslack : ∀ n : ℤ,
      ‖fourierCoeff f n‖ < (fourierCoeff F n).re → fourierCoeff E_k n = 0 := fun n hlt ↦ by
    have hmul_eq : ‖fourierCoeff f n‖ * (fourierCoeff E_k n).re =
        (fourierCoeff F n).re * (fourierCoeff E_k n).re := by
      have h1 : (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re ≤
          ‖fourierCoeff f n‖ * (fourierCoeff E_k n).re :=
        (Complex.re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj, hk_norm n])
      have h2 : ‖fourierCoeff f n‖ * (fourierCoeff E_k n).re ≤
          (fourierCoeff F n).re * (fourierCoeff E_k n).re :=
        mul_le_mul_of_nonneg_right (hfF_maj.norm_fourierCoeff_le_re n) (hEk_nn n).2
      linarith [hterm_eq n]
    have hre0 : (fourierCoeff E_k n).re = 0 := by
      by_contra hne0
      have hpos : 0 < (fourierCoeff E_k n).re := lt_of_le_of_ne (hEk_nn n).2 (Ne.symm hne0)
      exact lt_irrefl _ (lt_of_lt_of_le hlt (le_of_mul_le_mul_right hmul_eq.ge hpos))
    exact Complex.ext hre0 (hEk_nn n).1
  have hsupp := support_subset_of_slack hj hEk hEk_nn hslack
  have hconj : IsPConjugate j f E_k := ⟨hEk, hEk_nn, hfF_maj, hslack, hsupp⟩
  have hmin := (corollary_minimalConjugate hj hf_mem hconj).1
  refine ⟨hnorm_p, hconj, hmin, fun n hne ↦ ?_⟩
  exact le_antisymm (hfF_maj.norm_fourierCoeff_le_re n) (not_lt.mp fun hlt ↦ hne (hslack n hlt))

/-- **Section 5 Equality Characterization in `\ref{th:Dual Norm Inequality}`** (L930–953,
L3474–3754): under the hypotheses of `theorem_dualNormInequality`, equality
`‖conjPowFactor j G‖_p = ‖f‖_p` holds if and only if `f =ᵐ conjPowFactor j k` for some
`k ∈ L^{2j}` having `G` as its exact majorant and `‖k‖_{2j} = ‖G‖_{2j}`. -/
theorem theorem_dualNormInequality_eq_iff {j : ℕ} (hj : 1 < j) {G f : AddCircle T → ℂ}
    (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hG_nn : HasNonnegFourierCoeff G)
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)
    (hle : ∀ n : ℤ, fourierCoeff G n ≠ 0 →
      (fourierCoeff (conjPowFactor j G) n).re ≤ ‖fourierCoeff f n‖) :
    eLpNorm (conjPowFactor j G) (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle =
        eLpNorm f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ↔
      ∃ k : AddCircle T → ℂ,
        MemLp k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle ∧
        f =ᵐ[AddCircle.haarAddCircle] conjPowFactor j k ∧
        IsExactMajorant k G ∧
        eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle =
          eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle := by
  let p := specialExponent j
  let F := conjPowFactor j G
  have hpq := holderConjugate_specialExponent hj
  have hF_mem : MemLp F (ENNReal.ofReal p) AddCircle.haarAddCircle := memLp_conjPowFactor hj hG
  have hF_nn : HasNonnegFourierCoeff F := hasNonnegFourierCoeff_conjPowFactor hj hG hG_nn
  have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (by omega : 2 ≤ 2 * j))
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := one_le_two.trans h2_le
  constructor
  · intro hnorm_eq
    by_cases hG0 : eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle = 0
    · have hG_ae0 : G =ᵐ[AddCircle.haarAddCircle] 0 :=
        (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (by positivity)).ne').mp hG0
      have hF0 : eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle = 0 := by
        rw [← ENNReal.ofReal_toReal hF_mem.eLpNorm_ne_top, toReal_eLpNorm_conjPowFactor hj hG,
          hG0, ENNReal.toReal_zero, zero_pow (by omega : 2 * j - 1 ≠ 0), ENNReal.ofReal_zero]
      have hf0 : eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle = 0 := hnorm_eq.symm.trans hF0
      have hf_ae0 : f =ᵐ[AddCircle.haarAddCircle] 0 :=
        (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hpq.pos).ne').mp hf0
      refine ⟨0, MemLp.zero, ?_, ?_, by rw [eLpNorm_zero, hG0]⟩
      · refine hf_ae0.trans (EventuallyEq.of_eq ?_)
        ext x
        simp [conjPowFactor_apply, show j ≠ 0 by omega, show j - 1 ≠ 0 by omega]
      · refine ⟨integrable_zero _ _ _, hG.integrable h2j1, fun n ↦ ?_⟩
        rw [fourierCoeff_congr_ae hG_ae0]
        simp [fourierCoeff]
    · have hG_pos : 0 < (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal :=
        ENNReal.toReal_pos hG0 hG.eLpNorm_ne_top
      have hf_ne0 : eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle ≠ 0 := by
        intro hf0
        have hF0 : (eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal = 0 := by
          rw [hnorm_eq, hf0, ENNReal.toReal_zero]
        rw [toReal_eLpNorm_conjPowFactor hj hG] at hF0
        exact (pow_pos hG_pos (2 * j - 1)).ne' hF0
      have hf_pos : 0 < (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal :=
        ENNReal.toReal_pos hf_ne0 hf.eLpNorm_ne_top
      have hG_int_pos : 0 < ∫ x, ‖G x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle := by
        have hnn : 0 ≤ ∫ x, ‖G x‖ ^ (2 * (j - 1)) ∂AddCircle.haarAddCircle :=
          integral_nonneg fun _ ↦ by positivity
        refine lt_of_le_of_ne hnn fun h0 ↦ ?_
        have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
        have h_int_2j : Integrable (fun x ↦ ‖G x‖ ^ (2 * (j : ℝ))) AddCircle.haarAddCircle := by
          simpa [ENNReal.toReal_ofReal h2j_pos.le] using
            hG.integrable_norm_rpow (ENNReal.ofReal_pos.mpr h2j_pos).ne' ENNReal.ofReal_ne_top
        have hle_exp : ((2 * (j - 1) : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
          linarith
        have hm : Integrable (fun x : AddCircle T ↦ ‖G x‖ ^ (2 * (j - 1)))
            AddCircle.haarAddCircle := by
          simpa only [Real.rpow_natCast] using
            integrable_norm_rpow_of_le hG.aestronglyMeasurable (by positivity) h2j_pos.le hle_exp
              h_int_2j
        have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hm).mp h0.symm
        have hG_ae0 : G =ᵐ[AddCircle.haarAddCircle] 0 := hae0.mono fun x hx ↦
          norm_eq_zero.mp ((pow_eq_zero_iff (by omega : 2 * (j - 1) ≠ 0)).mp hx)
        exact hG0 ((eLpNorm_congr_ae hG_ae0).trans (by simp))
      have hf_supp : ∀ n : ℤ, fourierCoeff G n ≠ 0 → fourierCoeff f n ≠ 0 := fun n hGn ↦ by
        have hre_pos : 0 < (fourierCoeff G n).re :=
          lt_of_le_of_ne (hG_nn n).2 fun h0 ↦ hGn (Complex.ext h0.symm (hG_nn n).1)
        have hF_pos := (mul_pos hre_pos hG_int_pos).trans_le
          (fourierCoeff_conjPowFactor_ge hj hG hG_nn n)
        exact norm_pos_iff.mp (hF_pos.trans_le (hle n hGn))
      let ε : ℤ → ℂ := fun n ↦
        if fourierCoeff G n ≠ 0 then
          ((fourierCoeff F n).re : ℂ) / starRingEnd ℂ (fourierCoeff f n)
        else 0
      have hε_norm : ∀ n : ℤ, ‖ε n‖ ≤ 1 := fun n ↦ by
        dsimp only [ε]
        split_ifs with hGn
        · have hfn := hf_supp n hGn
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hF_nn n).2, RCLike.norm_conj]
          exact (div_le_one (norm_pos_iff.mpr hfn)).mpr (hle n hGn)
        · simp
      have hε_eq : ∀ n : ℤ, fourierCoeff G n ≠ 0 →
          ε n * starRingEnd ℂ (fourierCoeff f n) = ((fourierCoeff F n).re : ℂ) := fun n hGn ↦ by
        dsimp only [ε]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hGn h,
          div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr (hf_supp n hGn))]
      have hG_2 : MemLp G 2 AddCircle.haarAddCircle := hG.mono_exponent h2_le
      have hsq_G : Summable fun n : ℤ ↦ ‖fourierCoeff G n‖ ^ (2 : ℝ≥0∞).toReal := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
          fourierCoeff_congr_ae hG_2.coeFn_toLp] using
          (hasSum_sq_fourierCoeff (hG_2.toLp G)).summable
      have hsq_k : Summable fun n : ℤ ↦ ‖ε n * fourierCoeff G n‖ ^ (2 : ℝ≥0∞).toReal := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsq_G
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_left (norm_nonneg _) (hε_norm n)) 2
      let kLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) :=
        (fourierBasis (T := T)).repr.symm ⟨fun n ↦ ε n * fourierCoeff G n, memℓp_gen hsq_k⟩
      let k : AddCircle T → ℂ := ⇑kLp
      have hk_coeff : ∀ n : ℤ, fourierCoeff k n = ε n * fourierCoeff G n := fun n ↦ by
        have hr := fourierBasis_repr (T := T) kLp n
        have hsym : (fourierBasis (T := T)).repr kLp n = ε n * fourierCoeff G n := by
          dsimp only [kLp]; rw [LinearIsometryEquiv.apply_symm_apply]
        exact hr.symm.trans hsym
      have hk_maj : AddCircle.IsFourierMajorant k G := by
        refine ⟨(Lp.memLp kLp).integrable one_le_two, hG.integrable h2j1, fun n ↦ ⟨(hG_nn n).1, ?_⟩⟩
        rw [hk_coeff n, norm_mul]
        have hGn_norm : ‖fourierCoeff G n‖ = (fourierCoeff G n).re := by
          conv_lhs =>
            rw [← Complex.re_add_im (fourierCoeff G n), (hG_nn n).1, Complex.ofReal_zero,
              zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (hG_nn n).2]
        rw [hGn_norm]
        exact mul_le_of_le_one_left (hG_nn n).2 (hε_norm n)
      obtain ⟨hk_mem, hk_le_G⟩ := memLp_and_l2j_norm_le_of_isFourierMajorant hj.le hk_maj hG
      have hk_maj_re : ∀ n : ℤ, ‖fourierCoeff k n‖ ≤ (fourierCoeff G n).re := fun n ↦
        hk_maj.norm_fourierCoeff_le_re n
      have hG_maj_re : ∀ n : ℤ, ‖fourierCoeff G n‖ ≤ (fourierCoeff G n).re := fun n ↦ by
        have hGn_norm : ‖fourierCoeff G n‖ = (fourierCoeff G n).re := by
          conv_lhs =>
            rw [← Complex.re_add_im (fourierCoeff G n), (hG_nn n).1, Complex.ofReal_zero,
              zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (hG_nn n).2]
        exact hGn_norm.le
      have hpars_kf := tsum_fourierCoeff_mul_conj_eq_integral hj hf hk_mem hG hG_nn hk_maj_re
      have hpars_FG := tsum_fourierCoeff_mul_conj_eq_integral hj hF_mem hG hG hG_nn hG_maj_re
      have hterm_kf : (fun n : ℤ ↦ fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)) =
          fun n ↦ starRingEnd ℂ (fourierCoeff F n * starRingEnd ℂ (fourierCoeff G n)) := by
        ext n
        by_cases hGn : fourierCoeff G n = 0
        · simp [hk_coeff n, hGn]
        · have heq_conj : starRingEnd ℂ (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)) =
              fourierCoeff F n * starRingEnd ℂ (fourierCoeff G n) := by
            calc starRingEnd ℂ (fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n))
                = (ε n * starRingEnd ℂ (fourierCoeff f n)) * fourierCoeff G n := by
                  rw [map_mul, Complex.conj_conj, hk_coeff n]; ring
              _ = (((fourierCoeff F n).re : ℝ) : ℂ) * (((fourierCoeff G n).re : ℝ) : ℂ) := by
                  conv_lhs =>
                    rw [hε_eq n hGn,
                      show fourierCoeff G n = (((fourierCoeff G n).re : ℝ) : ℂ) from
                        Complex.ext rfl (hG_nn n).1]
              _ = fourierCoeff F n * starRingEnd ℂ (fourierCoeff G n) := by
                  conv_rhs =>
                    rw [show fourierCoeff F n = (((fourierCoeff F n).re : ℝ) : ℂ) from
                        Complex.ext rfl (hF_nn n).1,
                      show fourierCoeff G n = (((fourierCoeff G n).re : ℝ) : ℂ) from
                        Complex.ext rfl (hG_nn n).1,
                      Complex.conj_ofReal]
          rw [← heq_conj, Complex.conj_conj]
      have hint_FG : ∫ x, F x * starRingEnd ℂ (G x) ∂AddCircle.haarAddCircle =
          (((eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^
            (2 * j) : ℝ) : ℂ) := by
        rw [integral_conjPowFactor_mul_conj_self hj.le G,
          integral_norm_rpow_two_mul_eq hj.le hG]
      have hint_kf : ∫ x, k x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle =
          (((eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^
            (2 * j) : ℝ) : ℂ) := by
        have hsym : (∫ x, k x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle) =
            starRingEnd ℂ (∫ x, f x * starRingEnd ℂ (k x) ∂AddCircle.haarAddCircle) := by
          rw [← integral_conj]
          congr 1 with x
          rw [map_mul, Complex.conj_conj, mul_comm]
        rw [hsym, ← hpars_kf.2, hterm_kf]
        have hconj_sum : (∑' n : ℤ,
              starRingEnd ℂ (fourierCoeff F n * starRingEnd ℂ (fourierCoeff G n))) =
            starRingEnd ℂ (∑' n : ℤ, fourierCoeff F n * starRingEnd ℂ (fourierCoeff G n)) :=
          (Complex.conj_tsum _).symm
        rw [hconj_sum, Complex.conj_conj, hpars_FG.2, hint_FG]
      have : ENNReal.HolderConjugate (ENNReal.ofReal (2 * (j : ℝ))) (ENNReal.ofReal p) :=
        ennreal_holderConjugate_ofReal hpq.symm
      have hholder := TauCeti.enorm_integral_mul_le (μ := AddCircle.haarAddCircle (T := T))
        (p := ENNReal.ofReal (2 * (j : ℝ))) (q := ENNReal.ofReal p)
        (u := k) (v := fun x ↦ starRingEnd ℂ (f x))
      have hstar : eLpNorm (fun x ↦ starRingEnd ℂ (f x)) (ENNReal.ofReal p)
            AddCircle.haarAddCircle = eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle :=
        eLpNorm_star (f := f) (p := ENNReal.ofReal p) (μ := AddCircle.haarAddCircle)
      rw [hstar] at hholder
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hk_mem.eLpNorm_ne_top hf.eLpNorm_ne_top) hholder
      rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, ENNReal.toReal_mul] at htoReal
      have hkf_norm : ‖∫ x, k x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle‖ =
          (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^ (2 * j) := by
        rw [hint_kf, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hG_pos.le _)]
      have hf_toReal_eq : (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal =
          (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^
            (2 * j - 1) := by
        rw [← hnorm_eq, toReal_eLpNorm_conjPowFactor hj hG]
      have hpow_G : (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^
            (2 * j) =
          (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
            (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
        rw [hf_toReal_eq, ← pow_succ', show 2 * j - 1 + 1 = 2 * j by omega]
      have hk_ge_G : (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ≤
          (eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal := by
        rw [hkf_norm, hpow_G] at htoReal
        exact le_of_mul_le_mul_right htoReal hf_pos
      have hk_eq_G : eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle =
          eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle := by
        refine le_antisymm hk_le_G ?_
        rw [← ENNReal.ofReal_toReal hG.eLpNorm_ne_top,
          ← ENNReal.ofReal_toReal hk_mem.eLpNorm_ne_top]
        exact ENNReal.ofReal_le_ofReal hk_ge_G
      have hk_ne0 : eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle ≠ 0 := by
        rw [hk_eq_G]; exact hG0
      have hholder_eq : ‖∫ x, k x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle‖ =
          (eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal *
            (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
        rw [hkf_norm, hpow_G, hk_eq_G]
      obtain ⟨C, hC_ne, hC_ae⟩ :=
        eq_const_smul_LpPowDual_of_integral_eq hpq hk_mem hf hk_ne0 hf_ne0 hholder_eq
      have hf_C : f =ᵐ[AddCircle.haarAddCircle] fun x ↦ C * conjPowFactor j k x := by
        simpa only [← conjPowFactor_eq_LpPowDual hj.le] using hC_ae
      have hC_norm : ‖C‖ = 1 := by
        have hF_k_mem := memLp_conjPowFactor hj hk_mem
        have hnorm_C : (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal =
            ‖C‖ * (eLpNorm (conjPowFactor j k) (ENNReal.ofReal p)
              AddCircle.haarAddCircle).toReal := by
          have hsm : (fun x ↦ C * conjPowFactor j k x) = C • conjPowFactor j k := rfl
          rw [eLpNorm_congr_ae hf_C, hsm, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm,
            ENNReal.coe_toReal, coe_nnNorm]
        rw [toReal_eLpNorm_conjPowFactor hj hk_mem, hk_eq_G, hf_toReal_eq] at hnorm_C
        have hpow_pos : 0 < (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ)))
            AddCircle.haarAddCircle).toReal ^ (2 * j - 1) := pow_pos hG_pos _
        have hmul_eq : ‖C‖ * (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ)))
              AddCircle.haarAddCircle).toReal ^ (2 * j - 1) =
            1 * (eLpNorm G (ENNReal.ofReal (2 * (j : ℝ)))
              AddCircle.haarAddCircle).toReal ^ (2 * j - 1) := by
          linarith
        exact mul_right_cancel₀ hpow_pos.ne' hmul_eq
      have hint_k_conj : ∫ x, k x * starRingEnd ℂ (conjPowFactor j k x)
            ∂AddCircle.haarAddCircle =
          (((eLpNorm G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^
            (2 * j) : ℝ) : ℂ) := by
        have hsym : (∫ x, k x * starRingEnd ℂ (conjPowFactor j k x) ∂AddCircle.haarAddCircle) =
            starRingEnd ℂ (∫ x, conjPowFactor j k x * starRingEnd ℂ (k x)
              ∂AddCircle.haarAddCircle) := by
          rw [← integral_conj]
          congr 1 with x
          rw [map_mul, Complex.conj_conj, mul_comm]
        rw [hsym, integral_conjPowFactor_mul_conj_self hj.le k,
          integral_norm_rpow_two_mul_eq hj.le hk_mem, hk_eq_G, Complex.conj_ofReal]
      have hC_eq_one : C = 1 := by
        have hae_int : (fun x ↦ k x * starRingEnd ℂ (f x)) =ᵐ[AddCircle.haarAddCircle]
            fun x ↦ starRingEnd ℂ C * (k x * starRingEnd ℂ (conjPowFactor j k x)) := by
          filter_upwards [hf_C] with x hx
          rw [hx, map_mul]
          ring
        have hint_C : ∫ x, k x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle =
            starRingEnd ℂ C * ∫ x, k x * starRingEnd ℂ (conjPowFactor j k x)
              ∂AddCircle.haarAddCircle := by
          rw [integral_congr_ae hae_int, integral_const_mul]
        rw [hint_kf, hint_k_conj] at hint_C
        have hG_pow_ne : (((eLpNorm G (ENNReal.ofReal (2 * (j : ℝ)))
              AddCircle.haarAddCircle).toReal ^ (2 * j) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hG_pos.ne')
        have hconjC : starRingEnd ℂ C = 1 := by
          have h1 : 1 * (((eLpNorm G (ENNReal.ofReal (2 * (j : ℝ)))
                AddCircle.haarAddCircle).toReal ^ (2 * j) : ℝ) : ℂ) =
              starRingEnd ℂ C * (((eLpNorm G (ENNReal.ofReal (2 * (j : ℝ)))
                AddCircle.haarAddCircle).toReal ^ (2 * j) : ℝ) : ℂ) := by
            rw [one_mul]
            exact hint_C
          exact (mul_right_cancel₀ hG_pow_ne h1).symm
        calc C = starRingEnd ℂ (starRingEnd ℂ C) := (Complex.conj_conj C).symm
          _ = starRingEnd ℂ 1 := by rw [hconjC]
          _ = 1 := map_one _
      have hf_eq : f =ᵐ[AddCircle.haarAddCircle] conjPowFactor j k := by
        filter_upwards [hf_C] with x hx
        rw [hx, hC_eq_one, one_mul]
      exact ⟨k, hk_mem, hf_eq,
        isExactMajorant_of_isFourierMajorant_of_eLpNorm_eq hj.le hk_mem hG hG_nn hk_maj hk_eq_G,
        hk_eq_G⟩
  · rintro ⟨k, hk_mem, hf_eq, -, hk_eq_G⟩
    rw [← ENNReal.ofReal_toReal hF_mem.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
      toReal_eLpNorm_conjPowFactor hj hG, eLpNorm_congr_ae hf_eq,
      toReal_eLpNorm_conjPowFactor hj hk_mem, hk_eq_G]

/-- In the equality case of `theorem_dualNormInequality`, `G` is a `p`-conjugate of `f`,
`conjPowFactor j G` is the minimal $L^p$ majorant of `f`, and `‖\hat f(n)‖ = (\hat F(n)).re`
on `mathrm{supp} \hat G` (Section 5, L3590–3754). -/
theorem theorem_dualNormInequality_eq_isPConjugate {j : ℕ} (hj : 1 < j) {G f : AddCircle T → ℂ}
    (hG : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (hG_nn : HasNonnegFourierCoeff G)
    (hf : MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle)
    (hle : ∀ n : ℤ, fourierCoeff G n ≠ 0 →
      (fourierCoeff (conjPowFactor j G) n).re ≤ ‖fourierCoeff f n‖)
    (heq : eLpNorm (conjPowFactor j G) (ENNReal.ofReal (specialExponent j))
        AddCircle.haarAddCircle =
      eLpNorm f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle) :
    IsPConjugate j f G ∧
      IsMinimalMajorant (specialExponent j) f (conjPowFactor j G) ∧
      ∀ n : ℤ, fourierCoeff G n ≠ 0 →
        ‖fourierCoeff f n‖ = (fourierCoeff (conjPowFactor j G) n).re := by
  obtain ⟨k, hk_mem, hf_eq, hex, hk_eq_G⟩ :=
    (theorem_dualNormInequality_eq_iff hj hG hG_nn hf hle).mp heq
  obtain ⟨-, hconj_k, hmin_k, heq_k⟩ :=
    corollary_eqNorm_of_isExactMajorant_conjPowFactor hj hk_mem hG hex hk_eq_G
  have hfc : ∀ n : ℤ, fourierCoeff f n = fourierCoeff (conjPowFactor j k) n :=
    fun n ↦ congrFun (fourierCoeff_congr_ae hf_eq) n
  have hf_int : Integrable f AddCircle.haarAddCircle :=
    hf.integrable (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (holderConjugate_specialExponent hj).lt.le)
  have hconj : IsPConjugate j f G := by
    refine ⟨hconj_k.1, hconj_k.2.1, ⟨hf_int, hconj_k.2.2.1.integrable_right, fun n ↦ ?_⟩,
      fun n hlt ↦ hconj_k.2.2.2.1 n (by rwa [← hfc n]),
      fun n h0 ↦ hconj_k.2.2.2.2 n (by rwa [← hfc n])⟩
    rw [hfc n]
    exact ⟨hconj_k.2.2.1.im_fourierCoeff_eq_zero n, hconj_k.2.2.1.norm_fourierCoeff_le_re n⟩
  have hmin : IsMinimalMajorant (specialExponent j) f (conjPowFactor j G) := by
    refine ⟨hconj.2.2.1, hmin_k.2.1, fun E hE hmE ↦ hmin_k.2.2 E ?_ hmE⟩
    refine ⟨(memLp_conjPowFactor hj hk_mem).integrable (by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (holderConjugate_specialExponent hj).lt.le),
      hE.integrable_right, fun n ↦ ?_⟩
    rw [← hfc n]
    exact ⟨hE.im_fourierCoeff_eq_zero n, hE.norm_fourierCoeff_le_re n⟩
  exact ⟨hconj, hmin, fun n hn ↦ by rw [hfc n]; exact heq_k n hn⟩

end DualNormEquality

end Papers.arxiv_2112_13799
