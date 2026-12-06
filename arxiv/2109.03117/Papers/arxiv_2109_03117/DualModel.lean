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

public import Papers.arxiv_2109_03117.BinPackingWalks
public import Papers.arxiv_2109_03117.CubicKernel

import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Explicit Solution and Coefficient Extraction for the Dual Bin-Packing Model

Completes the kernel-method solution and explicit coefficient extraction for Section 3 (the dual
online bin-packing model, where large items of size `2 / 3` arrive twice as often as double-packs
of two small items of size `1 / 3`) of Helmut Prodinger, *"An online bin-packing problem with an
underlying ternary structure"* (`arXiv:2109.03117`).

## Main declarations

* **Kernel-method evaluation (`dualZeroSeriesX`, `dualOneShiftSeriesX`)**:
  `dualZeroSeriesX_eq`, `dualOneShiftSeriesX_eq`, `dualStateSeries_zero_eq_expand`,
  `X_sq_mul_dualStateSeries_one_eq_expand`.
* **Numerator factorization & closed form for `dualRescaled` and `dualBivariate`**:
  `dualKernel_numerator_eq`, `dualKernel_quadFactor_sqrtThree`, `dualKernel_numerator_sqrtThree`,
  `dualKernel_factorization_rat`, `dualRescaled_mul_one_sub_badRoot`, `dualRescaled_eq`,
  `dualRescaled_eq_mul_mk`, `dualBivariate_mul_one_sub_badRoot`, `dualBivariate_eq`,
  `coeff_zero_dualRescaled`, `coeff_dualRescaled_of_pos`, `dualStateSeries_of_pos`,
  `coeff_dualBivariate_of_pos`.
* **Explicit walk probabilities & series representations**:
  `coeff_coeff_dualRescaled_of_pos`, `dualWalkProb_boxes_of_pos`, `coeff_dualZeroSeriesX_eq`,
  `dualWalkProb_boxes_zero`, `dualWalkProb_boxes_one_three_mul_add_one`,
  `dualWalkProb_beta_three_mul_add_two_eq`, `dualWalkProb_beta_three_mul_add_two`,
  `one_third_mul_dualWalkProb_boxes_one_three_mul_add_one`, `dualStateSeries_zero_eq_mk`,
  `dualStateSeries_zero_eq_expand_mk`, `dualStateSeries_one_eq_mk`,
  `dualStateSeries_one_eq_expand_mk`, `dualBeta_eq_mk`, `dualBeta_eq_expand_mk`.
* **Erratum verification**: `dualBeta_printed_index_counterexample`.

## Source correspondence

`main.tex` (`arXiv:2109.03117v1`), Section 3 (lines 427–507).

## Formalization notes

* Lines 477 and 505 of `main.tex` print
  `[z^{3N+1}] g_β = (1/3)[z^{3N}] g_1 = ∑_{i=0}^N (2^{2i} / 3^{2N+i+1}) binom(2N+1+i, i)`.
  Because `boxes 1` is only reachable in `n ≡ 1 (mod 3)` steps and `beta` only in `n ≡ 2 (mod 3)`
  steps, `[z^{3N+1}] g_β` and `(1/3)[z^{3N}] g_1` are both identically `0` for every `N : ℕ`
  (`dualBeta_printed_index_counterexample`). The repaired identity shifts both left-hand indices
  up by `1` to `[z^{3N+2}] g_β = (1/3)[z^{3N+1}] g_1` (`dualWalkProb_beta_three_mul_add_two_eq`,
  `dualWalkProb_beta_three_mul_add_two`, `dualWalkProb_boxes_one_three_mul_add_one`).
-/

@[expose] public section

namespace Papers.arxiv_2109_03117

open scoped Papers.arxiv_2109_03117

open PowerSeries

/-! ### Private Algebraic and Power-Series Helpers -/

section Helpers

private noncomputable def liftSqrtThree : PowerSeries ℚ →+* PowerSeries SqrtThreeField :=
  (expand 2 (Nat.succ_ne_zero 1)).toRingHom.comp (PowerSeries.map (algebraMap ℚ SqrtThreeField))

private lemma liftSqrtThree_X : liftSqrtThree (X : PowerSeries ℚ) = X ^ 2 := by
  simp [liftSqrtThree]

private lemma liftSqrtThree_cubicParam : liftSqrtThree cubicParam = cubicParamS :=
  cubicParamS_def.symm

private lemma liftSqrtThree_injective : Function.Injective liftSqrtThree := by
  refine (expand_injective 2 (Nat.succ_ne_zero 1)).comp fun f g h ↦ PowerSeries.ext fun n ↦ ?_
  have hn := congrArg (coeff n) h
  rw [coeff_map, coeff_map] at hn
  exact (algebraMap ℚ SqrtThreeField).injective hn

private lemma liftSqrtThree_smul (q : ℚ) (f : PowerSeries ℚ) :
    liftSqrtThree (q • f) = (algebraMap ℚ SqrtThreeField q) • liftSqrtThree f := by
  simp [liftSqrtThree, smul_eq_C_mul, expand_C]

private lemma liftSqrtThree_inv {f : PowerSeries ℚ} (hf : constantCoeff f ≠ 0) :
    liftSqrtThree (f⁻¹) = (liftSqrtThree f)⁻¹ := by
  have hcf : constantCoeff (liftSqrtThree f) ≠ 0 := by
    rw [liftSqrtThree, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero (algebraMap ℚ SqrtThreeField)).mpr hf
  refine (PowerSeries.eq_inv_iff_mul_eq_one hcf).mpr ?_
  rw [← map_mul, PowerSeries.inv_mul_cancel _ hf, map_one]

private lemma two_mul_C {K : Type*} [Field K] (q : K) :
    (2 : PowerSeries K) * C q = C (2 * q) := by
  rw [← map_ofNat C 2, ← map_mul]

private lemma three_mul_C {K : Type*} [Field K] (q : K) :
    (3 : PowerSeries K) * C q = C (3 * q) := by
  rw [← map_ofNat C 3, ← map_mul]

private lemma four_mul_C {K : Type*} [Field K] (q : K) :
    (4 : PowerSeries K) * C q = C (4 * q) := by
  rw [← map_ofNat C 4, ← map_mul]

private lemma dualKernel_eval_eq_zero {r : PowerSeries SqrtThreeField}
    (hr : constantCoeff r = 0) (hr_ne : r ≠ 0) (hr_root : 2 * r ^ 3 - 3 * r ^ 2 + X ^ 2 = 0) :
    3 * r * (1 - r) * liftSqrtThree dualZeroSeriesX +
      (1 - r) * liftSqrtThree dualOneShiftSeriesX = 3 * r := by
  have hmap := congrArg (PowerSeries.map liftSqrtThree) dualRescaled_kernel_eq
  have heval := congrArg (evalOuter r hr) hmap
  have hmap_lhs :
      (2 * X ^ 3 - 3 * X ^ 2 + C (X : PowerSeries ℚ)).map liftSqrtThree =
        2 * X ^ 3 - 3 * X ^ 2 + C (X ^ 2 : PowerSeries SqrtThreeField) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_C, PowerSeries.map_X,
      liftSqrtThree_X]
  have hmap_rhs :
      (-X ^ 3 * C dualZeroSeriesX - 3 * X ^ 2 - X ^ 2 * C dualOneShiftSeriesX +
          C (X : PowerSeries ℚ) * C dualZeroSeriesX + X * C dualOneShiftSeriesX).map
          liftSqrtThree =
        -X ^ 3 * C (liftSqrtThree dualZeroSeriesX) - 3 * X ^ 2 -
          X ^ 2 * C (liftSqrtThree dualOneShiftSeriesX) +
          C (X ^ 2 : PowerSeries SqrtThreeField) * C (liftSqrtThree dualZeroSeriesX) +
          X * C (liftSqrtThree dualOneShiftSeriesX) := by
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, PowerSeries.map_C,
      PowerSeries.map_X, liftSqrtThree_X]
  rw [map_mul, hmap_lhs, hmap_rhs] at heval
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, evalOuter_C,
    evalOuter_X] at heval
  rw [hr_root, zero_mul] at heval
  have hxsq : (X ^ 2 : PowerSeries SqrtThreeField) - r ^ 3 = 3 * r ^ 2 * (1 - r) := by
    linear_combination hr_root
  have hprod :
      r * (3 * r * (1 - r) * liftSqrtThree dualZeroSeriesX +
          (1 - r) * liftSqrtThree dualOneShiftSeriesX - 3 * r) = 0 := by
    calc r * (3 * r * (1 - r) * liftSqrtThree dualZeroSeriesX +
            (1 - r) * liftSqrtThree dualOneShiftSeriesX - 3 * r)
        = (3 * r ^ 2 * (1 - r)) * liftSqrtThree dualZeroSeriesX +
            r * (1 - r) * liftSqrtThree dualOneShiftSeriesX - 3 * r ^ 2 := by ring
      _ = (X ^ 2 - r ^ 3) * liftSqrtThree dualZeroSeriesX +
            r * (1 - r) * liftSqrtThree dualOneShiftSeriesX - 3 * r ^ 2 := by rw [hxsq]
      _ = -r ^ 3 * liftSqrtThree dualZeroSeriesX - 3 * r ^ 2 -
            r ^ 2 * liftSqrtThree dualOneShiftSeriesX +
            X ^ 2 * liftSqrtThree dualZeroSeriesX + r * liftSqrtThree dualOneShiftSeriesX := by
          ring
      _ = 0 := heval.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hr_ne)

private lemma four_mul_one_sub_sigma_mul_one_sub_tau :
    4 * ((1 - cubicSigma) * (1 - cubicTau)) = (1 - 3 * cubicParamS) * (4 - 3 * cubicParamS) := by
  have h := one_sub_sigma_mul_one_sub_tau (RingHom.id (PowerSeries SqrtThreeField)) 1
  simp only [RingHom.id_apply, mul_one, one_pow, smul_eq_C_mul] at h
  rw [h]
  calc 4 * (1 - C (3 / 2 : SqrtThreeField) * cubicParamS +
          C (9 / 4 : SqrtThreeField) * (cubicParamS * (cubicParamS - 1)))
      = 4 - 2 * (2 * C (3 / 2 : SqrtThreeField)) * cubicParamS +
          (4 * C (9 / 4 : SqrtThreeField)) * (cubicParamS * (cubicParamS - 1)) := by ring
    _ = 4 - 2 * C (2 * (3 / 2 : SqrtThreeField)) * cubicParamS +
          C (4 * (9 / 4 : SqrtThreeField)) * (cubicParamS * (cubicParamS - 1)) := by
        rw [two_mul_C, four_mul_C]
    _ = 4 - 2 * 3 * cubicParamS + 9 * (cubicParamS * (cubicParamS - 1)) := by
        norm_num [map_ofNat]
    _ = (1 - 3 * cubicParamS) * (4 - 3 * cubicParamS) := by ring

private lemma one_sub_three_mul_four_sub_three_cubicParam_mul_inv :
    (1 - 3 * cubicParam) * (4 - 3 * cubicParam) *
        ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹) = 1 := by
  calc (1 - 3 * cubicParam) * (4 - 3 * cubicParam) *
          ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹)
      = ((1 - 3 * cubicParam) * (1 - 3 * cubicParam)⁻¹) *
          ((4 - 3 * cubicParam) * (4 - 3 * cubicParam)⁻¹) := by ring
    _ = 1 * 1 := by
        rw [PowerSeries.mul_inv_cancel _ (by simp),
          PowerSeries.mul_inv_cancel _
            (by rw [constantCoeff_four_sub_three_mul_cubicParam]; norm_num)]
    _ = 1 := mul_one 1

private lemma expand_three_inv {f : PowerSeries ℚ} (hf : constantCoeff f ≠ 0) :
    expand 3 (Nat.succ_ne_zero 2) (f⁻¹) = (expand 3 (Nat.succ_ne_zero 2) f)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one (by simpa [constantCoeff_expand] using hf)).mpr ?_
  rw [← map_mul, PowerSeries.inv_mul_cancel _ hf, map_one]

private lemma inv_four_sub_three_X_eq :
    (4 - 3 * X : PowerSeries ℚ)⁻¹ = (1 / 4 : ℚ) • (1 - (3 / 4 : ℚ) • X)⁻¹ := by
  have hfac : (4 - 3 * X : PowerSeries ℚ) = (4 : ℚ) • (1 - (3 / 4 : ℚ) • X) := by
    rw [smul_sub, smul_smul, show (4 : ℚ) * (3 / 4) = 3 by norm_num, smul_eq_C_mul, smul_eq_C_mul,
      map_ofNat, map_ofNat, mul_one]
  rw [hfac, PowerSeries.smul_inv]
  norm_num

private lemma subst_cubicParam_inv_four_sub_three_X :
    ((4 - 3 * X : PowerSeries ℚ)⁻¹).subst cubicParam = (4 - 3 * cubicParam)⁻¹ := by
  have h : (4 - 3 * X : PowerSeries ℚ)⁻¹ * (4 - 3 * X) = 1 :=
    PowerSeries.inv_mul_cancel _ (by
      rw [map_sub, map_mul, map_ofNat, map_ofNat, constantCoeff_X, mul_zero, sub_zero]
      norm_num)
  have hs := congrArg (PowerSeries.substAlgHom hasSubst_cubicParam) h
  rw [map_mul, map_one, map_sub, map_mul, map_ofNat, map_ofNat,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X hasSubst_cubicParam] at hs
  exact (PowerSeries.eq_inv_iff_mul_eq_one (by
    rw [constantCoeff_four_sub_three_mul_cubicParam]; norm_num)).mpr hs

private lemma subst_cubicParam_invOneSubPow (m : ℕ) :
    ((PowerSeries.invOneSubPow ℚ m : PowerSeries ℚ)).subst cubicParam =
      ((1 - cubicParam)⁻¹) ^ m := by
  have h : (PowerSeries.invOneSubPow ℚ m : PowerSeries ℚ) * (1 - X) ^ m = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ m]
    exact (PowerSeries.invOneSubPow ℚ m).val_inv
  have hs := congrArg (PowerSeries.substAlgHom hasSubst_cubicParam) h
  rw [map_mul, map_one, map_pow, map_sub, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hasSubst_cubicParam] at hs
  rw [PowerSeries.inv_pow]
  exact (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr hs

private lemma coeff_inv_one_sub_three_fourths_X_mul_invOneSubPow (M N : ℕ) (hM : 1 ≤ M) :
    coeff N ((1 - (3 / 4 : ℚ) • X)⁻¹ * (PowerSeries.invOneSubPow ℚ M : PowerSeries ℚ)) =
      ∑ i ∈ Finset.range (N + 1), (3 / 4 : ℚ) ^ (N - i) * (Nat.choose (M - 1 + i) i : ℚ) := by
  have hgeom : (1 - (3 / 4 : ℚ) • X : PowerSeries ℚ)⁻¹ = mk fun n ↦ (3 / 4 : ℚ) ^ n := by
    refine ((PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr ?_).symm
    rw [smul_eq_C_mul]
    exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (3 / 4 : ℚ)
  rw [hgeom, mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_mk, ← oneSubPow_neg_natCast M, coeff_oneSubPow_neg_natCast hM, mul_comm]

private lemma pow_four_twenty_seven_mul_three_fourths {N i : ℕ} (hi : i ≤ N) :
    (4 / 27 : ℚ) ^ N * (3 / 4 : ℚ) ^ (N - i) = (2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * N + i) := by
  set d : ℕ := N - i
  have hN : N = i + d := (Nat.add_sub_cancel' hi).symm
  rw [hN, div_pow, div_pow, show (4 : ℚ) = 2 ^ 2 by norm_num,
    show (27 : ℚ) = 3 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul,
    show 3 * (i + d) = 3 * i + 2 * d + d by omega,
    show 2 * (i + d) + i = 3 * i + 2 * d by omega,
    Nat.mul_add 2 i d, pow_add (2 : ℚ), pow_add (3 : ℚ) (3 * i + 2 * d) d]
  have h2 : (2 : ℚ) ^ (2 * d) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (3 : ℚ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

private lemma cubicSigma_root : 2 * cubicSigma ^ 3 - 3 * cubicSigma ^ 2 + X ^ 2 = 0 := by
  have hfac := dualKernel_factorization_sqrtThree
    (RingHom.id (PowerSeries SqrtThreeField)) cubicSigma
  simp only [RingHom.id_apply, sub_self, mul_zero, zero_mul] at hfac
  exact hfac.symm

private lemma cubicTau_root : 2 * cubicTau ^ 3 - 3 * cubicTau ^ 2 + X ^ 2 = 0 := by
  have hfac := dualKernel_factorization_sqrtThree
    (RingHom.id (PowerSeries SqrtThreeField)) cubicTau
  simp only [RingHom.id_apply, sub_self, mul_zero] at hfac
  exact hfac.symm

end Helpers

/-! ### Kernel-Method Evaluation at `cubicSigma` and `cubicTau` -/

section KernelEvaluation

/-- Closed form for the `x = z^3` re-indexed zero-bin series `dualZeroSeriesX`:
`4 * (1 - 3 * t)⁻¹ * (4 - 3 * t)⁻¹`. -/
theorem dualZeroSeriesX_eq :
    dualZeroSeriesX = 4 * (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹ := by
  have hσ := dualKernel_eval_eq_zero constantCoeff_cubicSigma cubicSigma_ne_zero cubicSigma_root
  have hτ := dualKernel_eval_eq_zero constantCoeff_cubicTau cubicTau_ne_zero cubicTau_root
  have hcomb :
      3 * (cubicTau - cubicSigma) *
          ((1 - cubicSigma) * (1 - cubicTau) * liftSqrtThree dualZeroSeriesX - 1) = 0 := by
    linear_combination (1 - cubicSigma) * hτ - (1 - cubicTau) * hσ
  have h3_ne : (3 : PowerSeries SqrtThreeField) ≠ 0 := by
    intro h0
    have hc := congrArg constantCoeff h0
    simp only [map_ofNat, map_zero] at hc
    norm_num at hc
  have hdiff_ne : (3 : PowerSeries SqrtThreeField) * (cubicTau - cubicSigma) ≠ 0 :=
    mul_ne_zero h3_ne cubicTau_sub_cubicSigma_ne_zero
  have hprod : (1 - cubicSigma) * (1 - cubicTau) * liftSqrtThree dualZeroSeriesX = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hdiff_ne)
  have hlhs :
      liftSqrtThree ((1 - 3 * cubicParam) * (4 - 3 * cubicParam) * dualZeroSeriesX) =
        liftSqrtThree 4 := by
    have h4 := congrArg (4 * ·) hprod
    rw [mul_one, ← mul_assoc 4, four_mul_one_sub_sigma_mul_one_sub_tau] at h4
    simpa only [map_mul, map_sub, map_one, map_ofNat, liftSqrtThree_cubicParam] using h4
  have hrat := liftSqrtThree_injective hlhs
  calc dualZeroSeriesX
      = ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹) *
          ((1 - 3 * cubicParam) * (4 - 3 * cubicParam) * dualZeroSeriesX) := by
          rw [← mul_assoc, mul_comm ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹),
            one_sub_three_mul_four_sub_three_cubicParam_mul_inv, one_mul]
    _ = ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹) * 4 := by rw [hrat]
    _ = 4 * (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹ := by ring

/-- Closed form for the `x = z^3` re-indexed shifted one-bin series `dualOneShiftSeriesX`:
`27 * t * (1 - t) * (1 - 3 * t)⁻¹ * (4 - 3 * t)⁻¹`. -/
theorem dualOneShiftSeriesX_eq :
    dualOneShiftSeriesX =
      27 * cubicParam * (1 - cubicParam) * (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹ := by
  have hσ := dualKernel_eval_eq_zero constantCoeff_cubicSigma cubicSigma_ne_zero cubicSigma_root
  have hg0 :
      (1 - cubicSigma) * (1 - cubicTau) * liftSqrtThree dualZeroSeriesX = 1 := by
    rw [dualZeroSeriesX_eq]
    have h4 :
        (1 - cubicSigma) * (1 - cubicTau) *
            (4 * (1 - 3 * cubicParamS)⁻¹ * (4 - 3 * cubicParamS)⁻¹) = 1 := by
      have hfac := four_mul_one_sub_sigma_mul_one_sub_tau
      calc (1 - cubicSigma) * (1 - cubicTau) *
              (4 * (1 - 3 * cubicParamS)⁻¹ * (4 - 3 * cubicParamS)⁻¹)
          = (4 * ((1 - cubicSigma) * (1 - cubicTau))) *
              (1 - 3 * cubicParamS)⁻¹ * (4 - 3 * cubicParamS)⁻¹ := by ring
        _ = ((1 - 3 * cubicParamS) * (4 - 3 * cubicParamS)) *
              (1 - 3 * cubicParamS)⁻¹ * (4 - 3 * cubicParamS)⁻¹ := by rw [hfac]
        _ = ((1 - 3 * cubicParamS) * (1 - 3 * cubicParamS)⁻¹) *
              ((4 - 3 * cubicParamS) * (4 - 3 * cubicParamS)⁻¹) := by ring
        _ = 1 * 1 := by
            rw [PowerSeries.mul_inv_cancel _ (by simp),
              PowerSeries.mul_inv_cancel _
                (by rw [constantCoeff_four_sub_three_mul_cubicParamS]; norm_num)]
        _ = 1 := mul_one 1
    simpa only [map_mul, map_sub, map_one, map_ofNat, liftSqrtThree_inv
        (by simp : constantCoeff (1 - 3 * cubicParam) ≠ 0),
      liftSqrtThree_inv (by rw [constantCoeff_four_sub_three_mul_cubicParam]; norm_num),
      liftSqrtThree_cubicParam] using h4
  have hstep := congrArg ((1 - cubicTau) * ·) hσ
  have hprod :
      (1 - cubicSigma) * (1 - cubicTau) * liftSqrtThree dualOneShiftSeriesX =
        -3 * (cubicSigma * cubicTau) := by
    calc (1 - cubicSigma) * (1 - cubicTau) * liftSqrtThree dualOneShiftSeriesX
        = (1 - cubicTau) * (3 * cubicSigma * (1 - cubicSigma) * liftSqrtThree dualZeroSeriesX +
            (1 - cubicSigma) * liftSqrtThree dualOneShiftSeriesX) -
            3 * cubicSigma * ((1 - cubicSigma) * (1 - cubicTau) *
              liftSqrtThree dualZeroSeriesX) := by ring
      _ = (1 - cubicTau) * (3 * cubicSigma) - 3 * cubicSigma * 1 := by rw [hσ, hg0]
      _ = -3 * (cubicSigma * cubicTau) := by ring
  have hlhs :
      liftSqrtThree ((1 - 3 * cubicParam) * (4 - 3 * cubicParam) * dualOneShiftSeriesX) =
        liftSqrtThree (27 * cubicParam * (1 - cubicParam)) := by
    have h4 := congrArg (4 * ·) hprod
    rw [← mul_assoc 4, four_mul_one_sub_sigma_mul_one_sub_tau, cubicSigma_mul_cubicTau,
      smul_eq_C_mul] at h4
    have h27 :
        4 * (-3 * (C (9 / 4 : SqrtThreeField) * (cubicParamS * (cubicParamS - 1)))) =
          27 * cubicParamS * (1 - cubicParamS) := by
      calc 4 * (-3 * (C (9 / 4 : SqrtThreeField) * (cubicParamS * (cubicParamS - 1))))
          = -3 * (4 * C (9 / 4 : SqrtThreeField)) * (cubicParamS * (cubicParamS - 1)) := by ring
        _ = -3 * C (4 * (9 / 4 : SqrtThreeField)) * (cubicParamS * (cubicParamS - 1)) := by
            rw [four_mul_C]
        _ = -3 * 9 * (cubicParamS * (cubicParamS - 1)) := by norm_num [map_ofNat]
        _ = 27 * cubicParamS * (1 - cubicParamS) := by ring
    rw [h27] at h4
    simpa only [map_mul, map_sub, map_one, map_ofNat, liftSqrtThree_cubicParam] using h4
  have hrat := liftSqrtThree_injective hlhs
  calc dualOneShiftSeriesX
      = ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹) *
          ((1 - 3 * cubicParam) * (4 - 3 * cubicParam) * dualOneShiftSeriesX) := by
          rw [← mul_assoc, mul_comm ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹),
            one_sub_three_mul_four_sub_three_cubicParam_mul_inv, one_mul]
    _ = ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹) *
          (27 * cubicParam * (1 - cubicParam)) := by rw [hrat]
    _ = 27 * cubicParam * (1 - cubicParam) *
          (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹ := by ring

/-- Explicit expression for `dualStateSeries 0` via `x = z^3` expansion. -/
theorem dualStateSeries_zero_eq_expand :
    dualStateSeries 0 =
      expand 3 (Nat.succ_ne_zero 2)
        (4 * (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹) := by
  rw [← dualZeroSeriesX_eq, expand_dualZeroSeriesX]

/-- Explicit expression for `z^2 * dualStateSeries 1` via `x = z^3` expansion. -/
theorem X_sq_mul_dualStateSeries_one_eq_expand :
    X ^ 2 * dualStateSeries 1 =
      expand 3 (Nat.succ_ne_zero 2)
        (27 * cubicParam * (1 - cubicParam) * (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹) := by
  rw [← dualOneShiftSeriesX_eq, expand_dualOneShiftSeriesX]

end KernelEvaluation

/-! ### Numerator Factorization and Closed Forms for `dualRescaled` and `dualBivariate` -/

section ClosedForm

/-- Factorization of the numerator of `dualRescaled_kernel_eq` in `(PowerSeries ℚ)⟦X⟧`. -/
theorem dualKernel_numerator_eq :
    -X ^ 3 * C dualZeroSeriesX - 3 * X ^ 2 - X ^ 2 * C dualOneShiftSeriesX +
        C X * C dualZeroSeriesX + X * C dualOneShiftSeriesX =
      (X ^ 2 - C ((3 / 2 : ℚ) • cubicParam) * X +
          C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1)))) *
        (C ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹) *
          (C (12 * (cubicParam - 1)) - 4 * X)) := by
  set D : PowerSeries ℚ := (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹
  have hD : (1 - 3 * cubicParam) * (4 - 3 * cubicParam) * D = 1 :=
    one_sub_three_mul_four_sub_three_cubicParam_mul_inv
  have hx : (X : PowerSeries ℚ) = (27 / 4 : ℚ) • cubicParam * (1 - cubicParam) ^ 2 :=
    cubicParam_defining_eq.symm
  have hc3 : -dualZeroSeriesX = D * (-4) := by
    rw [dualZeroSeriesX_eq]; dsimp [D]; ring
  have h32 : (2 : PowerSeries ℚ) * C (3 / 2 : ℚ) = 3 := by
    rw [two_mul_C]; norm_num [map_ofNat]
  have h94 : (4 : PowerSeries ℚ) * C (9 / 4 : ℚ) = 9 := by
    rw [four_mul_C]; norm_num [map_ofNat]
  have hc2 :
      -3 - dualOneShiftSeriesX =
        (-((3 / 2 : ℚ) • cubicParam)) * (-4 * D) + D * (12 * (cubicParam - 1)) := by
    rw [dualOneShiftSeriesX_eq, mul_assoc _ _ (4 - 3 * cubicParam)⁻¹]
    change -3 - 27 * cubicParam * (1 - cubicParam) * D = _
    simp only [smul_eq_C_mul]
    have h2 : -(C (3 / 2 : ℚ) * cubicParam) * (-4 * D) = 6 * cubicParam * D := by
      rw [show -(C (3 / 2 : ℚ) * cubicParam) * (-4 * D) =
          2 * (2 * C (3 / 2 : ℚ)) * cubicParam * D by ring, h32]; ring
    calc (-3 : PowerSeries ℚ) - 27 * cubicParam * (1 - cubicParam) * D
        = -3 * ((1 - 3 * cubicParam) * (4 - 3 * cubicParam) * D) -
            27 * cubicParam * (1 - cubicParam) * D := by rw [hD, mul_one]
      _ = 6 * cubicParam * D + D * (12 * (cubicParam - 1)) := by ring
      _ = -(C (3 / 2 : ℚ) * cubicParam) * (-4 * D) + D * (12 * (cubicParam - 1)) := by rw [h2]
  have hc1 :
      dualOneShiftSeriesX =
        (-((3 / 2 : ℚ) • cubicParam)) * (D * (12 * (cubicParam - 1))) +
          ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * (-4 * D) := by
    rw [dualOneShiftSeriesX_eq, mul_assoc _ _ (4 - 3 * cubicParam)⁻¹]
    change 27 * cubicParam * (1 - cubicParam) * D = _
    simp only [smul_eq_C_mul]
    have h3 : (C (3 / 2 : ℚ) * cubicParam) * 12 = 18 * cubicParam := by
      rw [show (C (3 / 2 : ℚ) * cubicParam) * 12 = 6 * (2 * C (3 / 2 : ℚ)) * cubicParam by ring,
        h32]; ring
    have h9 : C (9 / 4 : ℚ) * (cubicParam * (cubicParam - 1)) * 4 =
        9 * (cubicParam * (cubicParam - 1)) := by
      rw [show C (9 / 4 : ℚ) * (cubicParam * (cubicParam - 1)) * 4 =
          (4 * C (9 / 4 : ℚ)) * (cubicParam * (cubicParam - 1)) by ring, h94]
    calc 27 * cubicParam * (1 - cubicParam) * D
        = -(18 * cubicParam) * D * (cubicParam - 1) -
            9 * (cubicParam * (cubicParam - 1)) * D := by ring
      _ = -(C (3 / 2 : ℚ) * cubicParam * 12) * D * (cubicParam - 1) -
            C (9 / 4 : ℚ) * (cubicParam * (cubicParam - 1)) * 4 * D := by rw [h3, h9]
      _ = -(C (3 / 2 : ℚ) * cubicParam) * (D * (12 * (cubicParam - 1))) +
            C (9 / 4 : ℚ) * (cubicParam * (cubicParam - 1)) * (-4 * D) := by ring
  have hc0 :
      (X : PowerSeries ℚ) * dualZeroSeriesX =
        ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) * (D * (12 * (cubicParam - 1))) := by
    rw [dualZeroSeriesX_eq, hx, mul_assoc 4]
    change (27 / 4 : ℚ) • cubicParam * (1 - cubicParam) ^ 2 * (4 * D) = _
    simp only [smul_eq_C_mul]
    have h27 : (C (27 / 4 : ℚ) * cubicParam * (1 - cubicParam) ^ 2) * 4 =
        27 * cubicParam * (1 - cubicParam) ^ 2 := by
      rw [show (C (27 / 4 : ℚ) * cubicParam * (1 - cubicParam) ^ 2) * 4 =
          (4 * C (27 / 4 : ℚ)) * cubicParam * (1 - cubicParam) ^ 2 by ring, four_mul_C]
      norm_num [map_ofNat]
    have h9 : C (9 / 4 : ℚ) * (cubicParam * (cubicParam - 1)) * 12 =
        27 * (cubicParam * (cubicParam - 1)) := by
      rw [show C (9 / 4 : ℚ) * (cubicParam * (cubicParam - 1)) * 12 =
          3 * (4 * C (9 / 4 : ℚ)) * (cubicParam * (cubicParam - 1)) by ring, h94]; ring
    calc C (27 / 4 : ℚ) * cubicParam * (1 - cubicParam) ^ 2 * (4 * D)
        = (C (27 / 4 : ℚ) * cubicParam * (1 - cubicParam) ^ 2 * 4) * D := by ring
      _ = 27 * cubicParam * (1 - cubicParam) ^ 2 * D := by rw [h27]
      _ = 27 * (cubicParam * (cubicParam - 1)) * D * (cubicParam - 1) := by ring
      _ = C (9 / 4 : ℚ) * (cubicParam * (cubicParam - 1)) * 12 * D * (cubicParam - 1) := by
          rw [h9]
      _ = C (9 / 4 : ℚ) * (cubicParam * (cubicParam - 1)) * (D * (12 * (cubicParam - 1))) := by
          ring
  have k3 := congrArg (C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ)) hc3
  have k2 := congrArg (C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ)) hc2
  have k1 := congrArg (C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ)) hc1
  have k0 := congrArg (C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ)) hc0
  simp only [map_add, map_sub, map_neg, map_mul, map_ofNat] at k3 k2 k1 k0 ⊢
  linear_combination X ^ 3 * k3 + X ^ 2 * k2 + X * k1 + k0

/-- Quadratic factor identity `(X - C σ) * (X - C τ)` in `(PowerSeries SqrtThreeField)⟦X⟧`. -/
theorem dualKernel_quadFactor_sqrtThree :
    (X - C cubicSigma) * (X - C cubicTau) =
      X ^ 2 - C ((3 / 2 : SqrtThreeField) • cubicParamS) * X +
        C ((9 / 4 : SqrtThreeField) • (cubicParamS * (cubicParamS - 1))) := by
  rw [← cubicSigma_add_cubicTau, ← cubicSigma_mul_cubicTau, map_add, map_mul]
  ring

/-- Factorization of the lifted kernel numerator with `(X - C cubicSigma) * (X - C cubicTau)`. -/
theorem dualKernel_numerator_sqrtThree :
    -X ^ 3 * C (expand 2 (Nat.succ_ne_zero 1)
          (dualZeroSeriesX.map (algebraMap ℚ SqrtThreeField))) -
        3 * X ^ 2 -
        X ^ 2 * C (expand 2 (Nat.succ_ne_zero 1)
          (dualOneShiftSeriesX.map (algebraMap ℚ SqrtThreeField))) +
        C (X ^ 2) * C (expand 2 (Nat.succ_ne_zero 1)
          (dualZeroSeriesX.map (algebraMap ℚ SqrtThreeField))) +
        X * C (expand 2 (Nat.succ_ne_zero 1)
          (dualOneShiftSeriesX.map (algebraMap ℚ SqrtThreeField))) =
      (X - C cubicSigma) * (X - C cubicTau) *
        (C ((1 - 3 * cubicParamS)⁻¹ * (4 - 3 * cubicParamS)⁻¹) *
          (C (12 * (cubicParamS - 1)) - 4 * X)) := by
  have hmap := congrArg (PowerSeries.map liftSqrtThree) dualKernel_numerator_eq
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_X, liftSqrtThree_X, liftSqrtThree_smul, liftSqrtThree_cubicParam,
    liftSqrtThree_inv (by simp : constantCoeff (1 - 3 * cubicParam) ≠ 0),
    liftSqrtThree_inv (by rw [constantCoeff_four_sub_three_mul_cubicParam]; norm_num),
    show algebraMap ℚ SqrtThreeField (3 / 2 : ℚ) = (3 / 2 : SqrtThreeField) by simp,
    show algebraMap ℚ SqrtThreeField (9 / 4 : ℚ) = (9 / 4 : SqrtThreeField) by simp] at hmap
  dsimp only [liftSqrtThree, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at hmap
  simpa only [← dualKernel_quadFactor_sqrtThree, map_mul, map_sub, map_one, map_ofNat,
    map_pow] using hmap

/-- Rational cubic denominator factorization `2 X^3 - 3 X^2 + C X` in `(PowerSeries ℚ)⟦X⟧`. -/
theorem dualKernel_factorization_rat :
    2 * (X - C ((3 / 2 : ℚ) • (1 - cubicParam))) *
        (X ^ 2 - C ((3 / 2 : ℚ) • cubicParam) * X +
          C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1)))) =
      2 * X ^ 3 - 3 * X ^ 2 + C X := by
  have h1 : 2 * ((3 / 2 : ℚ) • (1 - cubicParam)) + 2 * ((3 / 2 : ℚ) • cubicParam) = 3 := by
    simp only [smul_eq_C_mul]
    rw [← mul_assoc 2, ← mul_assoc 2, two_mul_C]
    norm_num [map_ofNat]; ring
  have h2 :
      2 * ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1))) +
          2 * ((3 / 2 : ℚ) • (1 - cubicParam)) * ((3 / 2 : ℚ) • cubicParam) = 0 := by
    simp only [smul_eq_C_mul]
    rw [← mul_assoc 2, two_mul_C,
      show 2 * (C (3 / 2 : ℚ) * (1 - cubicParam)) * (C (3 / 2 : ℚ) * cubicParam) =
        (2 * C (3 / 2 : ℚ)) * C (3 / 2 : ℚ) * ((1 - cubicParam) * cubicParam) by ring,
      two_mul_C, show (2 : ℚ) * (3 / 2) = 3 by norm_num, map_ofNat, three_mul_C]
    norm_num; ring
  have h3 :
      -(2 * ((3 / 2 : ℚ) • (1 - cubicParam)) *
          ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1)))) = X := by
    simp only [smul_eq_C_mul]
    rw [show -(2 * (C (3 / 2 : ℚ) * (1 - cubicParam)) *
          (C (9 / 4 : ℚ) * (cubicParam * (cubicParam - 1)))) =
        -((2 * C (3 / 2 : ℚ)) * C (9 / 4 : ℚ)) *
          (1 - cubicParam) * cubicParam * (cubicParam - 1) by ring,
      two_mul_C, show (2 : ℚ) * (3 / 2) = 3 by norm_num, map_ofNat, three_mul_C,
      show (3 : ℚ) * (9 / 4) = 27 / 4 by norm_num, ← cubicParam_defining_eq, smul_eq_C_mul]
    ring
  have h1' := congrArg (C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ)) h1
  have h2' := congrArg (C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ)) h2
  have h3' := congrArg (C : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ)) h3
  simp only [map_add, map_mul, map_neg, map_ofNat, map_zero] at h1' h2' h3'
  linear_combination -(X ^ 2) * h1' + X * h2' + h3'

/-- Rational linear relation satisfied by `dualRescaled` after cancelling the quadratic kernel
factor. -/
theorem dualRescaled_mul_one_sub_badRoot :
    dualRescaled * (1 - C cubicBadRoot * X) =
      2 * C ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹) * (2 + C cubicBadRoot * X) := by
  set Q : PowerSeries (PowerSeries ℚ) :=
    X ^ 2 - C ((3 / 2 : ℚ) • cubicParam) * X +
      C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1)))
  set D : PowerSeries ℚ := (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹
  have hkern := dualRescaled_kernel_eq
  rw [← dualKernel_factorization_rat, dualKernel_numerator_eq] at hkern
  have hQ_eq :
      Q * (2 * (X - C ((3 / 2 : ℚ) • (1 - cubicParam))) * dualRescaled) =
        Q * (C D * (C (12 * (cubicParam - 1)) - 4 * X)) := by
    calc Q * (2 * (X - C ((3 / 2 : ℚ) • (1 - cubicParam))) * dualRescaled)
        = (2 * (X - C ((3 / 2 : ℚ) • (1 - cubicParam))) * Q) * dualRescaled := by ring
      _ = Q * (C D * (C (12 * (cubicParam - 1)) - 4 * X)) := by rw [hkern]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc2 := congrArg (coeff 2) h0
    simp only [Q, map_add, map_sub, coeff_X_pow, ite_true, map_zero] at hc2
    have hcx : coeff 2 (C ((3 / 2 : ℚ) • cubicParam) * X) = 0 := by
      rw [mul_comm, coeff_succ_X_mul, coeff_C]; simp
    have hcc : coeff 2 (C ((9 / 4 : ℚ) • (cubicParam * (cubicParam - 1)))) = 0 := by
      rw [coeff_C]; simp
    rw [hcx, hcc, sub_zero, add_zero] at hc2
    exact one_ne_zero hc2
  have hlin := mul_left_cancel₀ hQ_ne hQ_eq
  have h3u : 3 * (1 - cubicParam) * cubicBadRoot = 2 := by
    rw [mul_assoc, mul_comm (1 - cubicParam), cubicBadRoot_mul_one_sub_cubicParam, three_mul_C]
    norm_num [map_ofNat]
  have h3_lhs :
      -(C (3 * (1 - cubicParam)) * (1 - C cubicBadRoot * X)) =
        2 * (X - C ((3 / 2 : ℚ) • (1 - cubicParam))) := by
    have h32 : 2 * ((3 / 2 : ℚ) • (1 - cubicParam)) = 3 * (1 - cubicParam) := by
      rw [smul_eq_C_mul, ← mul_assoc 2, two_mul_C]; norm_num [map_ofNat]
    calc -(C (3 * (1 - cubicParam)) * (1 - C cubicBadRoot * X))
        = -(C (3 * (1 - cubicParam))) + C (3 * (1 - cubicParam)) * C cubicBadRoot * X := by ring
      _ = -(C (3 * (1 - cubicParam))) + C (3 * (1 - cubicParam) * cubicBadRoot) * X := by
          rw [← map_mul C (3 * (1 - cubicParam)) cubicBadRoot]
      _ = -C (2 * ((3 / 2 : ℚ) • (1 - cubicParam))) + C 2 * X := by rw [h3u, h32]
      _ = 2 * (X - C ((3 / 2 : ℚ) • (1 - cubicParam))) := by
          rw [map_mul, map_ofNat]; ring
  have h3_rhs :
      -(C (3 * (1 - cubicParam)) * (2 * C D * (2 + C cubicBadRoot * X))) =
        C D * (C (12 * (cubicParam - 1)) - 4 * X) := by
    have h6u : 6 * (1 - cubicParam) * cubicBadRoot = 4 := by
      calc 6 * (1 - cubicParam) * cubicBadRoot
          = 2 * (3 * (1 - cubicParam) * cubicBadRoot) := by ring
        _ = 4 := by rw [h3u]; norm_num
    calc -(C (3 * (1 - cubicParam)) * (2 * C D * (2 + C cubicBadRoot * X)))
        = C D * (-C (12 * (1 - cubicParam)) - C (6 * (1 - cubicParam) * cubicBadRoot) * X) := by
            simp only [map_mul, map_ofNat]; ring
      _ = C D * (C (-(12 * (1 - cubicParam))) - C 4 * X) := by rw [h6u, map_neg]
      _ = C D * (C (12 * (cubicParam - 1)) - 4 * X) := by
          rw [show -(12 * (1 - cubicParam)) = 12 * (cubicParam - 1) by ring, map_ofNat]
  have hcancel :
      -(C (3 * (1 - cubicParam))) * (dualRescaled * (1 - C cubicBadRoot * X)) =
        -(C (3 * (1 - cubicParam))) * (2 * C D * (2 + C cubicBadRoot * X)) := by
    calc -(C (3 * (1 - cubicParam))) * (dualRescaled * (1 - C cubicBadRoot * X))
        = (-(C (3 * (1 - cubicParam)) * (1 - C cubicBadRoot * X))) * dualRescaled := by ring
      _ = 2 * (X - C ((3 / 2 : ℚ) • (1 - cubicParam))) * dualRescaled := by rw [h3_lhs]
      _ = C D * (C (12 * (cubicParam - 1)) - 4 * X) := hlin
      _ = -(C (3 * (1 - cubicParam))) * (2 * C D * (2 + C cubicBadRoot * X)) := by
          rw [← h3_rhs]; ring
  have h3_ne : -(C (3 * (1 - cubicParam)) : PowerSeries (PowerSeries ℚ)) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (constantCoeff ∘ constantCoeff) h0
    simp only [Function.comp_apply, map_neg, constantCoeff_C, map_mul, map_ofNat,
      constantCoeff_one_sub_cubicParam, mul_one, map_zero] at hcoeff
    norm_num at hcoeff
  exact mul_left_cancel₀ h3_ne hcancel

/-- Closed form for `dualRescaled` in `(PowerSeries ℚ)⟦X⟧` via `PowerSeries.invOfUnit`. -/
theorem dualRescaled_eq :
    dualRescaled =
      2 * C ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹) *
        (2 + C cubicBadRoot * X) * PowerSeries.invOfUnit (1 - C cubicBadRoot * X) 1 := by
  have hmul := congrArg (· * PowerSeries.invOfUnit (1 - C cubicBadRoot * X) 1)
    dualRescaled_mul_one_sub_badRoot
  have hinv :
      (1 - C cubicBadRoot * X) * PowerSeries.invOfUnit (1 - C cubicBadRoot * X) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  rw [mul_assoc dualRescaled, hinv, mul_one] at hmul
  exact hmul

/-- Explicit geometric-series closed form for `dualRescaled`. -/
theorem dualRescaled_eq_mul_mk :
    dualRescaled =
      2 * C ((1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹) *
        (2 + C cubicBadRoot * X) * mk fun j ↦ cubicBadRoot ^ j := by
  have hmul := congrArg (· * mk fun j ↦ cubicBadRoot ^ j) dualRescaled_mul_one_sub_badRoot
  have hinv : (1 - C cubicBadRoot * X) * mk (fun j ↦ cubicBadRoot ^ j) = 1 := by
    rw [mul_comm]
    exact TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one cubicBadRoot
  rw [mul_assoc dualRescaled, hinv, mul_one] at hmul
  exact hmul

/-- Linear relation satisfied by the bivariate generating series `dualBivariate`. -/
theorem dualBivariate_mul_one_sub_badRoot :
    dualBivariate * (1 - C (expand 3 (Nat.succ_ne_zero 2) cubicBadRoot) * (C X * X)) =
      2 * C ((1 - 3 * expand 3 (Nat.succ_ne_zero 2) cubicParam)⁻¹ *
          (4 - 3 * expand 3 (Nat.succ_ne_zero 2) cubicParam)⁻¹) *
        (2 + C (expand 3 (Nat.succ_ne_zero 2) cubicBadRoot) * (C X * X)) := by
  let e : PowerSeries ℚ →+* PowerSeries ℚ := (expand 3 (Nat.succ_ne_zero 2)).toRingHom
  have hres := congrArg (fun F ↦ rescale X (F.map e)) dualRescaled_mul_one_sub_badRoot
  simp only [map_mul, map_sub, map_add, map_one, map_ofNat, PowerSeries.map_C, PowerSeries.map_X,
    rescale_C, rescale_X] at hres
  rw [← dualBivariate_eq_rescale_map_expand] at hres
  simpa only [e, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_sub, map_one, map_ofNat,
    expand_three_inv (by simp : constantCoeff (1 - 3 * cubicParam) ≠ 0),
    expand_three_inv (by rw [constantCoeff_four_sub_three_mul_cubicParam]; norm_num)] using hres

/-- Closed form for `dualBivariate` in `(PowerSeries ℚ)⟦X⟧` via `PowerSeries.invOfUnit`. -/
theorem dualBivariate_eq :
    dualBivariate =
      2 * C ((1 - 3 * expand 3 (Nat.succ_ne_zero 2) cubicParam)⁻¹ *
          (4 - 3 * expand 3 (Nat.succ_ne_zero 2) cubicParam)⁻¹) *
        (2 + C (expand 3 (Nat.succ_ne_zero 2) cubicBadRoot) * (C X * X)) *
        PowerSeries.invOfUnit
          (1 - C (expand 3 (Nat.succ_ne_zero 2) cubicBadRoot) * (C X * X)) 1 := by
  have hmul := congrArg
    (· * PowerSeries.invOfUnit
      (1 - C (expand 3 (Nat.succ_ne_zero 2) cubicBadRoot) * (C X * X)) 1)
    dualBivariate_mul_one_sub_badRoot
  have hinv :
      (1 - C (expand 3 (Nat.succ_ne_zero 2) cubicBadRoot) * (C X * X)) *
        PowerSeries.invOfUnit
          (1 - C (expand 3 (Nat.succ_ne_zero 2) cubicBadRoot) * (C X * X)) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  rw [mul_assoc dualBivariate, hinv, mul_one] at hmul
  exact hmul

/-- Constant `V^0`-coefficient of `dualRescaled` (`4` rather than `6` in the numerator). -/
theorem coeff_zero_dualRescaled :
    coeff 0 dualRescaled = 4 * (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹ := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_dualRescaled, dualZeroSeriesX_eq]

/-- Coefficient `[V^j] G` of `dualRescaled` for `1 ≤ j`. -/
theorem coeff_dualRescaled_of_pos {j : ℕ} (hj : 1 ≤ j) :
    coeff j dualRescaled =
      6 * (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹ * cubicBadRoot ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [dualRescaled_eq_mul_mk]
  set D : PowerSeries ℚ := (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹
  set S : PowerSeries (PowerSeries ℚ) := mk fun m ↦ cubicBadRoot ^ m
  have hprod :
      2 * C D * (2 + C cubicBadRoot * X) * S =
        C (2 * D) * (2 * S + C cubicBadRoot * (X * S)) := by
    rw [← map_ofNat C 2, ← map_mul C 2 D]
    ring
  rw [hprod, coeff_C_mul, map_add, coeff_ofNat_mul, coeff_C_mul, coeff_succ_X_mul]
  dsimp [S]
  rw [coeff_mk, coeff_mk, pow_succ']
  dsimp [D]
  ring

/-- Explicit formula for the univariate state series `dualStateSeries j` (`1 ≤ j`). -/
theorem dualStateSeries_of_pos {j : ℕ} (hj : 1 ≤ j) :
    dualStateSeries j =
      X ^ j * expand 3 (Nat.succ_ne_zero 2)
        (6 * (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹ * cubicBadRoot ^ j) := by
  rw [dualStateSeries_eq_X_pow_mul_expand j, coeff_dualRescaled_of_pos hj]

/-- Explicit `[u^j]` coefficient of `dualBivariate` for `1 ≤ j`. -/
theorem coeff_dualBivariate_of_pos {j : ℕ} (hj : 1 ≤ j) :
    coeff j dualBivariate =
      X ^ j * expand 3 (Nat.succ_ne_zero 2)
        (6 * (1 - 3 * cubicParam)⁻¹ * (4 - 3 * cubicParam)⁻¹ * cubicBadRoot ^ j) := by
  rw [coeff_dualBivariate, dualStateSeries_of_pos hj]

end ClosedForm

/-! ### Explicit Walk Probabilities and Series Expansions -/

section WalkProbabilities

/-- Explicit `[x^N V^j]` coefficient of `dualRescaled` for `1 ≤ j`. -/
theorem coeff_coeff_dualRescaled_of_pos {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    coeff N (coeff j dualRescaled) =
      ∑ i ∈ Finset.range (N + 1),
        ((2 : ℚ) ^ (2 * i + j - 1) / (3 : ℚ) ^ (2 * N + i + j - 1)) *
          (Nat.choose (2 * N + j + i) i : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  let ψ : PowerSeries ℚ := (4 - 3 * X)⁻¹ * (PowerSeries.invOneSubPow ℚ k : PowerSeries ℚ)
  have hψ :
      coeff (k + 1) dualRescaled =
        (6 * (2 / 3 : ℚ) ^ (k + 1)) •
          (ψ.subst cubicParam * (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹) := by
    rw [coeff_dualRescaled_of_pos (by omega), cubicBadRoot_def, smul_pow, smul_eq_C_mul,
      smul_eq_C_mul]
    have hmul := map_mul (PowerSeries.substAlgHom hasSubst_cubicParam)
      (4 - 3 * X : PowerSeries ℚ)⁻¹ (PowerSeries.invOneSubPow ℚ k : PowerSeries ℚ)
    simp only [PowerSeries.coe_substAlgHom] at hmul
    dsimp [ψ]
    rw [hmul, subst_cubicParam_inv_four_sub_three_X, subst_cubicParam_invOneSubPow k,
      pow_succ ((1 - cubicParam)⁻¹),
      show C (6 * (2 / 3 : ℚ) ^ (k + 1)) = 6 * C ((2 / 3 : ℚ) ^ (k + 1)) by
        rw [map_mul, map_ofNat]]
    ring
  rw [hψ, map_smul, smul_eq_mul, cubicHermite_coeff ψ N]
  have hprod :
      ψ * (PowerSeries.invOneSubPow ℚ (2 * N + 2) : PowerSeries ℚ) =
        (1 / 4 : ℚ) • ((1 - (3 / 4 : ℚ) • X)⁻¹ *
          (PowerSeries.invOneSubPow ℚ (2 * N + k + 2) : PowerSeries ℚ)) := by
    dsimp [ψ]
    rw [inv_four_sub_three_X_eq, smul_mul_assoc, smul_mul_assoc, mul_assoc, ← Units.val_mul,
      ← PowerSeries.invOneSubPow_add, show k + (2 * N + 2) = 2 * N + k + 2 by omega]
  rw [hprod, map_smul, smul_eq_mul,
    coeff_inv_one_sub_three_fourths_X_mul_invOneSubPow (2 * N + k + 2) N (by omega),
    ← mul_assoc, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show 6 * (2 / 3 : ℚ) ^ (k + 1) * (4 / 27 : ℚ) ^ N * (1 / 4 : ℚ) *
        ((3 / 4 : ℚ) ^ (N - i) * (Nat.choose (2 * N + k + 2 - 1 + i) i : ℚ)) =
      (6 * (2 / 3 : ℚ) ^ (k + 1) * (1 / 4 : ℚ)) * ((4 / 27 : ℚ) ^ N * (3 / 4 : ℚ) ^ (N - i)) *
        (Nat.choose (2 * N + k + 2 - 1 + i) i : ℚ) by ring,
    pow_four_twenty_seven_mul_three_fourths hiN]
  have hpow :
      6 * (2 / 3 : ℚ) ^ (k + 1) * (1 / 4 : ℚ) * ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * N + i)) =
        (2 : ℚ) ^ (2 * i + (k + 1) - 1) / (3 : ℚ) ^ (2 * N + i + (k + 1) - 1) := by
    rw [show 2 * i + (k + 1) - 1 = 2 * i + k by omega,
      show 2 * N + i + (k + 1) - 1 = 2 * N + i + k by omega,
      div_pow, pow_succ (2 : ℚ) k, pow_succ (3 : ℚ) k, pow_add (2 : ℚ), pow_add (3 : ℚ)]
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    have h3 : (3 : ℚ) ≠ 0 := by norm_num
    field_simp
    ring
  rw [hpow, show 2 * N + k + 2 - 1 + i = 2 * N + (k + 1) + i by omega]

/-- Exact `j + 3 * N`-step probability of reaching `boxes j` in the dual model (`1 ≤ j`). -/
theorem dualWalkProb_boxes_of_pos {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) (j + 3 * N) (.boxes j) =
      ∑ i ∈ Finset.range (N + 1),
        ((2 : ℚ) ^ (2 * i + j - 1) / (3 : ℚ) ^ (2 * N + i + j - 1)) *
          (Nat.choose (2 * N + j + i) i : ℚ) := by
  rw [← coeff_dualStateSeries, ← coeff_coeff_dualRescaled, coeff_coeff_dualRescaled_of_pos hj N]

/-- Explicit `[x^N]` coefficient of `dualZeroSeriesX`. -/
theorem coeff_dualZeroSeriesX_eq (N : ℕ) :
    coeff N dualZeroSeriesX =
      ∑ i ∈ Finset.range (N + 1),
        ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * N + i)) * (Nat.choose (2 * N + i) i : ℚ) := by
  let ψ : PowerSeries ℚ := (4 - 3 * X)⁻¹ * (1 - X)
  have hψ :
      dualZeroSeriesX = 4 * (ψ.subst cubicParam * (1 - cubicParam)⁻¹ * (1 - 3 * cubicParam)⁻¹) := by
    rw [dualZeroSeriesX_eq]
    have hmul := map_mul (PowerSeries.substAlgHom hasSubst_cubicParam)
      (4 - 3 * X : PowerSeries ℚ)⁻¹ (1 - X : PowerSeries ℚ)
    simp only [map_sub, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hasSubst_cubicParam] at hmul
    dsimp [ψ]
    rw [hmul, subst_cubicParam_inv_four_sub_three_X, mul_assoc ((4 - 3 * cubicParam)⁻¹),
      PowerSeries.mul_inv_cancel _ (by simp), mul_one]
    ring
  rw [hψ, show (4 : PowerSeries ℚ) * _ = (4 : ℚ) • _ by rw [smul_eq_C_mul, map_ofNat], map_smul,
    smul_eq_mul, cubicHermite_coeff ψ N]
  have hprod :
      ψ * (PowerSeries.invOneSubPow ℚ (2 * N + 2) : PowerSeries ℚ) =
        (1 / 4 : ℚ) • ((1 - (3 / 4 : ℚ) • X)⁻¹ *
          (PowerSeries.invOneSubPow ℚ (2 * N + 1) : PowerSeries ℚ)) := by
    dsimp [ψ]
    have hcancel :
        (1 - X : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (2 * N + 2) : PowerSeries ℚ) =
          (PowerSeries.invOneSubPow ℚ (2 * N + 1) : PowerSeries ℚ) := by
      rw [← pow_one (1 - X : PowerSeries ℚ)]
      exact PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ (2 * N + 1) 1
    rw [mul_assoc, hcancel, inv_four_sub_three_X_eq, smul_mul_assoc]
  rw [hprod, map_smul, smul_eq_mul,
    coeff_inv_one_sub_three_fourths_X_mul_invOneSubPow (2 * N + 1) N (by omega),
    show 4 * ((4 / 27 : ℚ) ^ N * ((1 / 4 : ℚ) * _)) = (4 / 27 : ℚ) ^ N * _ by ring,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← mul_assoc, pow_four_twenty_seven_mul_three_fourths hiN,
    show 2 * N + 1 - 1 + i = 2 * N + i by omega]

/-- Exact `3 * N`-step probability of reaching `boxes 0` in the dual model. -/
theorem dualWalkProb_boxes_zero (N : ℕ) :
    dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) (3 * N) (.boxes 0) =
      ∑ i ∈ Finset.range (N + 1),
        ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * N + i)) * (Nat.choose (2 * N + i) i : ℚ) := by
  rw [← coeff_dualStateSeries, ← coeff_dualZeroSeriesX, coeff_dualZeroSeriesX_eq N]

/-- Exact `3 * N + 1`-step probability of reaching `boxes 1` in the dual model. -/
theorem dualWalkProb_boxes_one_three_mul_add_one (N : ℕ) :
    dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) (3 * N + 1) (.boxes 1) =
      ∑ i ∈ Finset.range (N + 1),
        ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * N + i)) * (Nat.choose (2 * N + 1 + i) i : ℚ) := by
  have h := dualWalkProb_boxes_of_pos (j := 1) le_rfl N
  simpa only [Nat.add_comm 1 (3 * N), Nat.add_sub_cancel] using h

/-- Relation between `[z^{3N+2}] g_β` and `(1/3)[z^{3N+1}] g_1` (repaired index). -/
theorem dualWalkProb_beta_three_mul_add_two_eq (N : ℕ) :
    dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) (3 * N + 2) .beta =
      (1 / 3 : ℚ) * dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) (3 * N + 1) (.boxes 1) :=
  dualWalkProb_succ_beta (2 / 3 : ℚ) (1 / 3 : ℚ) (3 * N + 1)

/-- Explicit formula for `(1/3)[z^{3N+1}] g_1` (repaired index). -/
theorem one_third_mul_dualWalkProb_boxes_one_three_mul_add_one (N : ℕ) :
    (1 / 3 : ℚ) * dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) (3 * N + 1) (.boxes 1) =
      ∑ i ∈ Finset.range (N + 1),
        ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * N + i + 1)) * (Nat.choose (2 * N + 1 + i) i : ℚ) := by
  rw [dualWalkProb_boxes_one_three_mul_add_one N, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ (3 : ℚ)]
  ring

/-- Exact `3 * N + 2`-step probability of reaching `beta` in the dual model (repaired index). -/
theorem dualWalkProb_beta_three_mul_add_two (N : ℕ) :
    dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) (3 * N + 2) .beta =
      ∑ i ∈ Finset.range (N + 1),
        ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * N + i + 1)) * (Nat.choose (2 * N + 1 + i) i : ℚ) := by
  rw [dualWalkProb_beta_three_mul_add_two_eq N,
    one_third_mul_dualWalkProb_boxes_one_three_mul_add_one N]

/-- Full power-series representation of `dualStateSeries 0`. -/
theorem dualStateSeries_zero_eq_mk :
    dualStateSeries 0 =
      mk fun n ↦
        if n % 3 = 0 then
          ∑ i ∈ Finset.range (n / 3 + 1),
            ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * (n / 3) + i)) *
              (Nat.choose (2 * (n / 3) + i) i : ℚ)
        else 0 := by
  ext n
  rw [coeff_dualStateSeries, coeff_mk]
  split_ifs with hmod
  · have hn : n = 3 * (n / 3) := by omega
    nth_rw 1 [hn]
    exact dualWalkProb_boxes_zero (n / 3)
  · exact dualWalkProb_boxes_eq_zero_of_mod_ne (2 / 3) (1 / 3) (by omega)

/-- Expanded `x = z^3` power-series representation of `dualStateSeries 0`. -/
theorem dualStateSeries_zero_eq_expand_mk :
    dualStateSeries 0 =
      expand 3 (Nat.succ_ne_zero 2)
        (mk fun N ↦ ∑ i ∈ Finset.range (N + 1),
          ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * N + i)) * (Nat.choose (2 * N + i) i : ℚ)) := by
  ext n
  rw [dualStateSeries_zero_eq_mk, coeff_mk, coeff_expand]
  by_cases hmod : n % 3 = 0
  · simp [hmod, Nat.dvd_of_mod_eq_zero hmod]
  · have hndvd : ¬ 3 ∣ n := fun h ↦ hmod (Nat.mod_eq_zero_of_dvd h)
    simp [hmod, hndvd]

/-- Full power-series representation of `dualStateSeries 1`. -/
theorem dualStateSeries_one_eq_mk :
    dualStateSeries 1 =
      mk fun n ↦
        if n % 3 = 1 then
          ∑ i ∈ Finset.range (n / 3 + 1),
            ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * (n / 3) + i)) *
              (Nat.choose (2 * (n / 3) + 1 + i) i : ℚ)
        else 0 := by
  ext n
  rw [coeff_dualStateSeries, coeff_mk]
  split_ifs with hmod
  · have hn : n = 3 * (n / 3) + 1 := by omega
    nth_rw 1 [hn]
    exact dualWalkProb_boxes_one_three_mul_add_one (n / 3)
  · exact dualWalkProb_boxes_eq_zero_of_mod_ne (2 / 3) (1 / 3) (by omega)

/-- Expanded `z * f(z^3)` power-series representation of `dualStateSeries 1`. -/
theorem dualStateSeries_one_eq_expand_mk :
    dualStateSeries 1 =
      X * expand 3 (Nat.succ_ne_zero 2)
        (mk fun N ↦ ∑ i ∈ Finset.range (N + 1),
          ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * N + i)) * (Nat.choose (2 * N + 1 + i) i : ℚ)) := by
  ext n
  rw [dualStateSeries_one_eq_mk, coeff_mk, ← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul']
  by_cases hmod : n % 3 = 1
  · have hle : 1 ≤ n := by omega
    have hdvd : 3 ∣ n - 1 := by omega
    simp [hmod, hle, coeff_expand, hdvd, show (n - 1) / 3 = n / 3 by omega]
  · simp only [hmod, ↓reduceIte]
    by_cases hle : 1 ≤ n
    · have hndvd : ¬ 3 ∣ n - 1 := by omega
      simp [hle, coeff_expand, hndvd]
    · simp [hle]

/-- Full power-series representation of `dualBeta`. -/
theorem dualBeta_eq_mk :
    dualBeta =
      mk fun n ↦
        if n % 3 = 2 then
          ∑ i ∈ Finset.range (n / 3 + 1),
            ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * (n / 3) + i + 1)) *
              (Nat.choose (2 * (n / 3) + 1 + i) i : ℚ)
        else 0 := by
  ext n
  rw [coeff_dualBeta, coeff_mk]
  split_ifs with hmod
  · have hn : n = 3 * (n / 3) + 2 := by omega
    nth_rw 1 [hn]
    exact dualWalkProb_beta_three_mul_add_two (n / 3)
  · exact dualWalkProb_beta_eq_zero_of_mod_ne_two (2 / 3) (1 / 3) (by omega)

/-- Expanded `z^2 * f(z^3)` power-series representation of `dualBeta`. -/
theorem dualBeta_eq_expand_mk :
    dualBeta =
      X ^ 2 * expand 3 (Nat.succ_ne_zero 2)
        (mk fun N ↦ ∑ i ∈ Finset.range (N + 1),
          ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * N + i + 1)) *
            (Nat.choose (2 * N + 1 + i) i : ℚ)) := by
  ext n
  rw [dualBeta_eq_mk, coeff_mk, coeff_X_pow_mul']
  by_cases hmod : n % 3 = 2
  · have hle : 2 ≤ n := by omega
    have hdvd : 3 ∣ n - 2 := by omega
    simp [hmod, hle, coeff_expand, hdvd, show (n - 2) / 3 = n / 3 by omega]
  · simp only [hmod, ↓reduceIte]
    by_cases hle : 2 ≤ n
    · have hndvd : ¬ 3 ∣ n - 2 := by omega
      simp [hle, coeff_expand, hndvd]
    · simp [hle]

end WalkProbabilities

/-! ### Section 3 Erratum Counterexample -/

section Erratum

/-- Counterexample to the printed Section 3 identity `[z^{3N+1}] g_β = (1/3)[z^{3N}] g_1 = ...`:
for every `N : ℕ`, both `dualWalkProb (2 / 3) (1 / 3) (3 * N + 1) .beta` and
`(1 / 3) * dualWalkProb (2 / 3) (1 / 3) (3 * N) (.boxes 1)` equal `0`, whereas the right-hand sum
is strictly positive (and equals `1 / 3 ≠ 0` at `N = 0`). -/
theorem dualBeta_printed_index_counterexample :
    (∀ N : ℕ,
      dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) (3 * N + 1) .beta = 0 ∧
        (1 / 3 : ℚ) * dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) (3 * N) (.boxes 1) = 0 ∧
        0 < ∑ i ∈ Finset.range (N + 1),
          ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * N + i + 1)) *
            (Nat.choose (2 * N + 1 + i) i : ℚ)) ∧
      (∑ i ∈ Finset.range (0 + 1),
          ((2 : ℚ) ^ (2 * i) / (3 : ℚ) ^ (2 * 0 + i + 1)) *
            (Nat.choose (2 * 0 + 1 + i) i : ℚ) = (1 / 3 : ℚ) ∧
        (1 / 3 : ℚ) ≠ 0) := by
  refine ⟨fun N ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · exact dualWalkProb_beta_eq_zero_of_mod_ne_two (2 / 3) (1 / 3) (by omega)
  · rw [dualWalkProb_boxes_eq_zero_of_mod_ne (2 / 3) (1 / 3) (by omega), mul_zero]
  · refine Finset.sum_pos' (fun i _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), ?_⟩
    simp only [mul_zero, pow_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    positivity
  · constructor
    · simp
    · norm_num

end Erratum

end Papers.arxiv_2109_03117
