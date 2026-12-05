module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mubariz Garayev, Hocine Guediri, Najla
   Altwaijry, "Reverse inequalities for the Berezin number of operators", arXiv:2109.09012,
   https://arxiv.org/abs/2109.09012. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.Berezin

/-!
# Machine-Checked Counterexamples for Source Discrepancies in `arXiv:2109.09012v1`

This module constructs explicit counterexamples on the Hardy Hilbert space `TauCeti.HardySpace`
over the open unit disk `Metric.ball (0 : ℂ) 1` (a nonvanishing analytic complex reproducing
kernel Hilbert space satisfying every standing assumption of `arXiv:2109.09012v1`) for the
compiled formula discrepancies recorded in `README.md#formalization-notes`:

1. **Proposition 3.1, Eq. (`equ(3.18)`)** (`counterexample_prop_3_1_eq_3_18`): omission of the
   square on `‖N^{n/2}‖_{ber}` (even `n`) and `‖N^{(n-1)/2}‖_{ber}` (odd `n`).
2. **Section 2, Eq. (`equ(2.29)`)** (`counterexample_eq_2_29`): replacement of `|\mu|^2 ber^2(A)`
   by `|\mu|^2 ber(A^2)`.
3. **Section 2, Eq. (`equ(2.35)`)** (`counterexample_eq_2_35`): replacement of
   `‖A‖_{ber}^2 - ber^2(A)` by `‖A‖_{ber}^2 - ber(A^2)`.
4. **Section 2, Eq. (`equ(2.36)`)** (`counterexample_eq_2_36`): replacement of
   `‖A‖_{ber}^2 ‖A‖^2 - ber^2(A^2)` by `‖A‖_{ber}^4 - ber^2(A^2)`.
5. **Section 2, Remark 2.1(b), Eq. (`equ(2.21)`)** (`counterexample_remark_2_1_b_boundary`):
   non-strict boundary `‖A‖ = r / |\mu|` causing `√(‖A‖^2 - (r / |\mu|)^2) = 0`.

## Main declarations

- `Papers.arxiv_2109_09012.counterexample_prop_3_1_eq_3_18`: disproof of the un-squared
  statement of Proposition 3.1 (`equ(3.18)`) for `N = 2 • 1` and `n = 2` (and `n = 3`).
- `Papers.arxiv_2109_09012.counterexample_eq_2_29`: disproof of Eq. (`equ(2.29)`) on
  `TauCeti.HardySpace`.
- `Papers.arxiv_2109_09012.counterexample_eq_2_35`: disproof of Eq. (`equ(2.35)`) on
  `TauCeti.HardySpace`.
- `Papers.arxiv_2109_09012.counterexample_eq_2_36`: disproof of Eq. (`equ(2.36)`) on
  `TauCeti.HardySpace`.
- `Papers.arxiv_2109_09012.counterexample_remark_2_1_b_boundary`: boundary witness
  `‖A‖ = r / |\mu|` for Remark 2.1(b) (`equ(2.21)`).

## Source correspondence

From `main.tex` (`arXiv:2109.09012v1`):
- `\label{pro(3.1)}`, `\label{equ(3.18)}` (lines 537–544): `counterexample_prop_3_1_eq_3_18`.
- `\label{equ(2.29)}` (lines 430–436): `counterexample_eq_2_29`.
- `\label{equ(2.35)}` (lines 499–506): `counterexample_eq_2_35`.
- `\label{equ(2.36)}` (lines 507–515): `counterexample_eq_2_36`.
- `\label{rem(2.1)}` (b), `\label{equ(2.21)}` (lines 361–370):
  `counterexample_remark_2_1_b_boundary`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical explanations and citations, and
`Papers/arxiv_2109_09012/InvertibleInequalities.lean` and
`Papers/arxiv_2109_09012/SpecialOperators.lean` for proofs of the repaired statements.
-/

public section

noncomputable section

open ContinuousLinearMap Metric Set
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2109_09012

open scoped TauCeti.HardySpace

section Counterexamples

private abbrev e0 : TauCeti.HardySpace := TauCeti.hardyBasis 0
private abbrev e1 : TauCeti.HardySpace := TauCeti.hardyBasis 1
private abbrev e4 : TauCeti.HardySpace := TauCeti.hardyBasis 4
private abbrev e10 : TauCeti.HardySpace := TauCeti.hardyBasis 10

private def skew04 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  InnerProductSpace.rankOne ℂ e4 e0 - InnerProductSpace.rankOne ℂ e0 e4

private lemma inner_e0_e0 : ⟪e0, e0⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, TauCeti.hardyBasis.orthonormal.1 0]
  norm_num

private lemma inner_e1_e1 : ⟪e1, e1⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, TauCeti.hardyBasis.orthonormal.1 1]
  norm_num

private lemma inner_e4_e4 : ⟪e4, e4⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, TauCeti.hardyBasis.orthonormal.1 4]
  norm_num

private lemma inner_e10_e10 : ⟪e10, e10⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, TauCeti.hardyBasis.orthonormal.1 10]
  norm_num

private lemma inner_e0_e4 : ⟪e0, e4⟫_ℂ = 0 :=
  TauCeti.hardyBasis.orthonormal.2 (by decide)

private lemma inner_e4_e0 : ⟪e4, e0⟫_ℂ = 0 :=
  TauCeti.hardyBasis.orthonormal.2 (by decide)

private lemma inner_e0_e1 : ⟪e0, e1⟫_ℂ = 0 :=
  TauCeti.hardyBasis.orthonormal.2 (by decide)

private lemma inner_e1_e0 : ⟪e1, e0⟫_ℂ = 0 :=
  TauCeti.hardyBasis.orthonormal.2 (by decide)

private lemma inner_e0_e10 : ⟪e0, e10⟫_ℂ = 0 :=
  TauCeti.hardyBasis.orthonormal.2 (by decide)

private lemma inner_e10_e0 : ⟪e10, e0⟫_ℂ = 0 :=
  TauCeti.hardyBasis.orthonormal.2 (by decide)

private lemma skew04_e0 : skew04 e0 = e4 := by
  simp only [skew04, sub_apply, InnerProductSpace.rankOne_apply, inner_e0_e0, inner_e4_e0,
    one_smul, zero_smul, sub_zero]

private lemma skew04_e4 : skew04 e4 = -e0 := by
  simp only [skew04, sub_apply, InnerProductSpace.rankOne_apply, inner_e0_e4, inner_e4_e4,
    one_smul, zero_smul, zero_sub]

private lemma skew04_sq (x : TauCeti.HardySpace) :
    skew04 (skew04 x) = -(InnerProductSpace.rankOne ℂ e0 e0 x +
      InnerProductSpace.rankOne ℂ e4 e4 x) := by
  simp only [skew04, sub_apply, InnerProductSpace.rankOne_apply, map_sub, map_smul,
    inner_e0_e0, inner_e4_e4, inner_e0_e4, inner_e4_e0]
  module

private lemma norm_skew04_le_one : ‖skew04‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  set a : ℂ := ⟪e0, x⟫_ℂ
  set b : ℂ := ⟪e4, x⟫_ℂ
  have h1 : ⟪skew04 x, skew04 x⟫_ℂ = ⟪a • e4 - b • e0, a • e4 - b • e0⟫_ℂ := by
    simp only [skew04, sub_apply, InnerProductSpace.rankOne_apply, a, b]
  have h2 : ⟪a • e4 - b • e0, a • e4 - b • e0⟫_ℂ =
      ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_e0_e0, inner_e4_e4, inner_e0_e4, inner_e4_e0, mul_one, mul_zero, sub_zero, zero_sub]
    have ha : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hb : b * starRingEnd ℂ b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [mul_neg, ha, hb, Complex.ofReal_add]
    ring
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, h2] at h1
  have hnorm_sq : ‖skew04 x‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Complex.ofReal_injective h1
  have hbessel : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    let u : Fin 2 → TauCeti.HardySpace := ![e0, e4]
    have horth : Orthonormal ℂ u := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> simp [u, TauCeti.hardyBasis.orthonormal.1]
      · fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact inner_e0_e4 | exact inner_e4_e0
    have hb := horth.sum_inner_products_le (s := Finset.univ) x
    simpa [Fin.sum_univ_two, u, a, b] using hb
  have hle := Real.sqrt_le_sqrt (hnorm_sq.le.trans hbessel)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hle

private lemma inner_e0_normKerFun (w : Metric.ball (0 : ℂ) 1) :
    ⟪e0, RKHS.normKerFun TauCeti.HardySpace w⟫_ℂ = (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) := by
  rw [TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
    TauCeti.HardySpace.normalize_reproducingKernel, inner_smul_right,
    ← HilbertBasis.repr_apply_apply, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel,
    pow_zero, mul_one]

private lemma inner_e4_normKerFun (w : Metric.ball (0 : ℂ) 1) :
    ⟪e4, RKHS.normKerFun TauCeti.HardySpace w⟫_ℂ =
      (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) * starRingEnd ℂ (w : ℂ) ^ 4 := by
  rw [TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
    TauCeti.HardySpace.normalize_reproducingKernel, inner_smul_right,
    ← HilbertBasis.repr_apply_apply, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]

private lemma inner_e1_normKerFun (w : Metric.ball (0 : ℂ) 1) :
    ⟪e1, RKHS.normKerFun TauCeti.HardySpace w⟫_ℂ =
      (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) * starRingEnd ℂ (w : ℂ) := by
  rw [TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
    TauCeti.HardySpace.normalize_reproducingKernel, inner_smul_right,
    ← HilbertBasis.repr_apply_apply, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel,
    pow_one]

private lemma inner_e10_normKerFun (w : Metric.ball (0 : ℂ) 1) :
    ⟪e10, RKHS.normKerFun TauCeti.HardySpace w⟫_ℂ =
      (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) * starRingEnd ℂ (w : ℂ) ^ 10 := by
  rw [TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
    TauCeti.HardySpace.normalize_reproducingKernel, inner_smul_right,
    ← HilbertBasis.repr_apply_apply, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]

private lemma normKerFun_zero_eq_e0 :
    RKHS.normKerFun TauCeti.HardySpace ⟨0, Metric.mem_ball_self zero_lt_one⟩ = e0 := by
  refine TauCeti.hardyBasis.repr.injective ?_
  ext n
  rw [HilbertBasis.repr_apply_apply,
    TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel,
    TauCeti.HardySpace.normalize_reproducingKernel, inner_smul_right,
    ← HilbertBasis.repr_apply_apply, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]
  cases n with
  | zero => simp [TauCeti.hardyBasis.repr_self]
  | succ m => simp [TauCeti.hardyBasis.repr_self]

/-- **Counterexample to un-squared Proposition 3.1 (`equ(3.18)`)**: on `TauCeti.HardySpace`, for
the normal operator `N = 2 • 1` and `n = 2` (and `n = 3`), `ber(N^2) = 4 > 2 = ‖N^1‖_{ber}`
(and `ber(N^3) = 8 > 4 = ‖N‖ * ‖N^1‖_{ber}`). -/
theorem counterexample_prop_3_1_eq_3_18 :
    ∃ (N : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace),
      IsStarNormal N ∧
      ¬ (RKHS.berezinNumber (N ^ 2) ≤
          if Even 2 then RKHS.berezinNorm (N ^ (2 / 2))
          else ‖N‖ * RKHS.berezinNorm (N ^ ((2 - 1) / 2))) ∧
      ¬ (RKHS.berezinNumber (N ^ 3) ≤
          if Even 3 then RKHS.berezinNorm (N ^ (3 / 2))
          else ‖N‖ * RKHS.berezinNorm (N ^ ((3 - 1) / 2))) := by
  have : Nontrivial TauCeti.HardySpace := ⟨⟨e0, 0, by
    intro h
    have h0 := TauCeti.hardyBasis.orthonormal.1 0
    simp [h] at h0⟩⟩
  let N : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := (2 : ℂ) • 1
  have hN_norm : IsStarNormal N := ⟨by simp [N]⟩
  refine ⟨N, hN_norm, ?_, ?_⟩
  · have h2 : N ^ 2 = (4 : ℂ) • 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [N, sq, mul_apply_eq_comp, smul_apply, ContinuousLinearMap.one_def, id_apply]
      module
    have h1 : N ^ (2 / 2) = (2 : ℂ) • 1 := by simp [N]
    simp only [Nat.even_iff.mpr (rfl : 2 % 2 = 0), ↓reduceIte, h2, h1, RKHS.berezinNumber_smul,
      RKHS.berezinNumber_one, mul_one, RKHS.berezinNorm_smul, RKHS.berezinNorm_one]
    norm_num
  · have h2 : N ^ 2 = (4 : ℂ) • 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [N, sq, mul_apply_eq_comp, smul_apply, ContinuousLinearMap.one_def, id_apply]
      module
    have h3 : N ^ 3 = (8 : ℂ) • 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [pow_succ, h2]
      simp only [N, mul_apply_eq_comp, smul_apply, ContinuousLinearMap.one_def, id_apply]
      module
    have h1 : N ^ ((3 - 1) / 2) = (2 : ℂ) • 1 := by simp [N]
    have hN_op : ‖N‖ = 2 := by
      rw [show N = (2 : ℂ) • 1 from rfl, norm_smul, ContinuousLinearMap.one_def,
        ContinuousLinearMap.norm_id]
      norm_num
    simp only [Nat.even_iff, show 3 % 2 ≠ 0 by decide, ↓reduceIte, h3, h1, hN_op,
      RKHS.berezinNumber_smul, RKHS.berezinNumber_one, mul_one, RKHS.berezinNorm_smul,
      RKHS.berezinNorm_one]
    norm_num

private lemma eq229_op_sq (α β γ : ℂ) (hα2 : α ^ 2 = 1 / 2) (hγ : γ = β ^ 2) :
    ((β + 1) • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) +
        (-1 + (α - β) • InnerProductSpace.rankOne ℂ e0 e0 +
          (α - β) • InnerProductSpace.rankOne ℂ e10 e10 -
          α • InnerProductSpace.rankOne ℂ e0 e10 +
          α • InnerProductSpace.rankOne ℂ e10 e0)) ^ 2 =
      γ • 1 - γ • InnerProductSpace.rankOne ℂ e0 e0 -
        γ • InnerProductSpace.rankOne ℂ e10 e10 -
        InnerProductSpace.rankOne ℂ e0 e10 +
        InnerProductSpace.rankOne ℂ e10 e0 := by
  let T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
    (β + 1) • 1 + (-1 + (α - β) • InnerProductSpace.rankOne ℂ e0 e0 +
      (α - β) • InnerProductSpace.rankOne ℂ e10 e10 -
      α • InnerProductSpace.rankOne ℂ e0 e10 +
      α • InnerProductSpace.rankOne ℂ e10 e0)
  have hT (y : TauCeti.HardySpace) :
      T y = (β + 1) • y + (-y + (α - β) • (⟪e0, y⟫_ℂ • e0) +
        (α - β) • (⟪e10, y⟫_ℂ • e10) - α • (⟪e10, y⟫_ℂ • e0) + α • (⟪e0, y⟫_ℂ • e10)) := by
    simp only [T, add_apply, sub_apply, neg_apply, smul_apply,
      ContinuousLinearMap.one_def, id_apply, InnerProductSpace.rankOne_apply]
  have hTe0 :
      T e0 = (β + 1) • e0 + (-e0 + (α - β) • ((1 : ℂ) • e0) +
        (α - β) • ((0 : ℂ) • e10) - α • ((0 : ℂ) • e0) + α • ((1 : ℂ) • e10)) := by
    rw [hT, inner_e0_e0, inner_e10_e0]
  have hTe10 :
      T e10 = (β + 1) • e10 + (-e10 + (α - β) • ((0 : ℂ) • e0) +
        (α - β) • ((1 : ℂ) • e10) - α • ((1 : ℂ) • e0) + α • ((0 : ℂ) • e10)) := by
    rw [hT, inner_e0_e10, inner_e10_e10]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hTTx : (T ^ 2) x = T (T x) := rfl
  rw [hTTx, hT x]
  simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub,
    ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul,
    hT x, hTe0, hTe10, hγ, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.one_def, id_apply, InnerProductSpace.rankOne_apply]
  have h1 : (2 : ℂ) * α ^ 2 - 1 = 0 := by linear_combination (2 : ℂ) * hα2
  have hdiff :
      ((β + 1) • ((β + 1) • x + (-x + (α - β) • ⟪e0, x⟫_ℂ • e0 +
          (α - β) • ⟪e10, x⟫_ℂ • e10 - α • ⟪e10, x⟫_ℂ • e0 + α • ⟪e0, x⟫_ℂ • e10)) +
        (-((β + 1) • x + (-x + (α - β) • ⟪e0, x⟫_ℂ • e0 +
          (α - β) • ⟪e10, x⟫_ℂ • e10 - α • ⟪e10, x⟫_ℂ • e0 + α • ⟪e0, x⟫_ℂ • e10)) +
        (α - β) • ⟪e0, x⟫_ℂ • ((β + 1) • e0 + (-e0 + (α - β) • (1 : ℂ) • e0 +
          (α - β) • (0 : ℂ) • e10 - α • (0 : ℂ) • e0 + α • (1 : ℂ) • e10)) +
        (α - β) • ⟪e10, x⟫_ℂ • ((β + 1) • e10 + (-e10 + (α - β) • (0 : ℂ) • e0 +
          (α - β) • (1 : ℂ) • e10 - α • (1 : ℂ) • e0 + α • (0 : ℂ) • e10)) -
        α • ⟪e10, x⟫_ℂ • ((β + 1) • e0 + (-e0 + (α - β) • (1 : ℂ) • e0 +
          (α - β) • (0 : ℂ) • e10 - α • (0 : ℂ) • e0 + α • (1 : ℂ) • e10)) +
        α • ⟪e0, x⟫_ℂ • ((β + 1) • e10 + (-e10 + (α - β) • (0 : ℂ) • e0 +
          (α - β) • (1 : ℂ) • e10 - α • (1 : ℂ) • e0 + α • (0 : ℂ) • e10)))) -
      (β ^ 2 • x - β ^ 2 • ⟪e0, x⟫_ℂ • e0 - β ^ 2 • ⟪e10, x⟫_ℂ • e10 -
        ⟪e10, x⟫_ℂ • e0 + ⟪e0, x⟫_ℂ • e10) =
      -((2 : ℂ) * α ^ 2 - 1) • ⟪e10, x⟫_ℂ • e0 +
        ((2 : ℂ) * α ^ 2 - 1) • ⟪e0, x⟫_ℂ • e10 := by
    module
  calc
    (β + 1) • ((β + 1) • x + (-x + (α - β) • ⟪e0, x⟫_ℂ • e0 +
        (α - β) • ⟪e10, x⟫_ℂ • e10 - α • ⟪e10, x⟫_ℂ • e0 + α • ⟪e0, x⟫_ℂ • e10)) +
      (-((β + 1) • x + (-x + (α - β) • ⟪e0, x⟫_ℂ • e0 +
        (α - β) • ⟪e10, x⟫_ℂ • e10 - α • ⟪e10, x⟫_ℂ • e0 + α • ⟪e0, x⟫_ℂ • e10)) +
      (α - β) • ⟪e0, x⟫_ℂ • ((β + 1) • e0 + (-e0 + (α - β) • (1 : ℂ) • e0 +
        (α - β) • (0 : ℂ) • e10 - α • (0 : ℂ) • e0 + α • (1 : ℂ) • e10)) +
      (α - β) • ⟪e10, x⟫_ℂ • ((β + 1) • e10 + (-e10 + (α - β) • (0 : ℂ) • e0 +
        (α - β) • (1 : ℂ) • e10 - α • (1 : ℂ) • e0 + α • (0 : ℂ) • e10)) -
      α • ⟪e10, x⟫_ℂ • ((β + 1) • e0 + (-e0 + (α - β) • (1 : ℂ) • e0 +
        (α - β) • (0 : ℂ) • e10 - α • (0 : ℂ) • e0 + α • (1 : ℂ) • e10)) +
      α • ⟪e0, x⟫_ℂ • ((β + 1) • e10 + (-e10 + (α - β) • (0 : ℂ) • e0 +
        (α - β) • (1 : ℂ) • e10 - α • (1 : ℂ) • e0 + α • (0 : ℂ) • e10)))
      = (((β + 1) • ((β + 1) • x + (-x + (α - β) • ⟪e0, x⟫_ℂ • e0 +
            (α - β) • ⟪e10, x⟫_ℂ • e10 - α • ⟪e10, x⟫_ℂ • e0 + α • ⟪e0, x⟫_ℂ • e10)) +
          (-((β + 1) • x + (-x + (α - β) • ⟪e0, x⟫_ℂ • e0 +
            (α - β) • ⟪e10, x⟫_ℂ • e10 - α • ⟪e10, x⟫_ℂ • e0 + α • ⟪e0, x⟫_ℂ • e10)) +
          (α - β) • ⟪e0, x⟫_ℂ • ((β + 1) • e0 + (-e0 + (α - β) • (1 : ℂ) • e0 +
            (α - β) • (0 : ℂ) • e10 - α • (0 : ℂ) • e0 + α • (1 : ℂ) • e10)) +
          (α - β) • ⟪e10, x⟫_ℂ • ((β + 1) • e10 + (-e10 + (α - β) • (0 : ℂ) • e0 +
            (α - β) • (1 : ℂ) • e10 - α • (1 : ℂ) • e0 + α • (0 : ℂ) • e10)) -
          α • ⟪e10, x⟫_ℂ • ((β + 1) • e0 + (-e0 + (α - β) • (1 : ℂ) • e0 +
            (α - β) • (0 : ℂ) • e10 - α • (0 : ℂ) • e0 + α • (1 : ℂ) • e10)) +
          α • ⟪e0, x⟫_ℂ • ((β + 1) • e10 + (-e10 + (α - β) • (0 : ℂ) • e0 +
            (α - β) • (1 : ℂ) • e10 - α • (1 : ℂ) • e0 + α • (0 : ℂ) • e10)))) -
        (β ^ 2 • x - β ^ 2 • ⟪e0, x⟫_ℂ • e0 - β ^ 2 • ⟪e10, x⟫_ℂ • e10 -
          ⟪e10, x⟫_ℂ • e0 + ⟪e0, x⟫_ℂ • e10)) +
        (β ^ 2 • x - β ^ 2 • ⟪e0, x⟫_ℂ • e0 - β ^ 2 • ⟪e10, x⟫_ℂ • e10 -
          ⟪e10, x⟫_ℂ • e0 + ⟪e0, x⟫_ℂ • e10) := (sub_add_cancel _ _).symm
    _ = (-((2 : ℂ) * α ^ 2 - 1) • ⟪e10, x⟫_ℂ • e0 +
          ((2 : ℂ) * α ^ 2 - 1) • ⟪e0, x⟫_ℂ • e10) +
        (β ^ 2 • x - β ^ 2 • ⟪e0, x⟫_ℂ • e0 - β ^ 2 • ⟪e10, x⟫_ℂ • e10 -
          ⟪e10, x⟫_ℂ • e0 + ⟪e0, x⟫_ℂ • e10) := by rw [hdiff]
    _ = β ^ 2 • x - β ^ 2 • ⟪e0, x⟫_ℂ • e0 - β ^ 2 • ⟪e10, x⟫_ℂ • e10 -
          ⟪e10, x⟫_ℂ • e0 + ⟪e0, x⟫_ℂ • e10 := by
      simp [h1]

private lemma eq229_A_sq (μ : ℂ) (s2 c : ℝ)
    (hs2c : ((s2 : ℝ) : ℂ) ^ 2 = 1 / 2)
    (hdouble : ((√2 : ℝ) : ℂ) - ((s2 : ℝ) : ℂ) = ((s2 : ℝ) : ℂ))
    (hμ : μ = (√2 : ℝ))
    (hc : ((c : ℝ) : ℂ) = (μ - 1) ^ 2) :
    (μ • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) +
      (-1 + ((1 - s2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e0 e0 +
        ((1 - s2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e10 e10 -
        ((s2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e0 e10 +
        ((s2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e10 e0)) ^ 2 =
      ((c : ℝ) : ℂ) • 1 -
        ((c : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e0 e0 -
        ((c : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e10 e10 -
        InnerProductSpace.rankOne ℂ e0 e10 +
        InnerProductSpace.rankOne ℂ e10 e0 := by
  have hsub_eq : ((1 - s2 : ℝ) : ℂ) = ((s2 : ℝ) : ℂ) - (μ - 1) := by
    rw [hμ]
    push_cast
    linear_combination hdouble
  have hmu_eq : μ = (μ - 1) + 1 := by ring
  have h := eq229_op_sq ((s2 : ℝ) : ℂ) (μ - 1) ((c : ℝ) : ℂ) hs2c hc
  rw [← hsub_eq, ← hmu_eq] at h
  exact h

/-- **Counterexample to Eq. (`equ(2.29)`)**: on `TauCeti.HardySpace`, with `r = 1`, `μ = √2`, and
`A` acting as `(1 / √2) [[1, -1], [1, 1]]` on `span{e_0, e_{10}}` and `(√2 - 1) I` on
`{e_0, e_{10}}^⊥`, all hypotheses `0 < r ≤ ‖μ‖ ≤ √(r^2 + 1)` and `‖A - μ • 1‖ ≤ r` hold, yet
`‖A‖_{ber}^2 ≥ 1 > 11 / 15 ≥ ‖μ‖^2 * ber(A^2) + 2 * ‖μ‖ * (1 - √(‖μ‖^2 - r^2)) * ber(A)`. -/
theorem counterexample_eq_2_29 :
    ∃ (A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (μ : ℂ) (r : ℝ),
      0 < r ∧ r ≤ ‖μ‖ ∧ ‖μ‖ ≤ √(r ^ 2 + 1) ∧ ‖A - μ • 1‖ ≤ r ∧
      ¬ (RKHS.berezinNorm A ^ 2 ≤
          ‖μ‖ ^ 2 * RKHS.berezinNumber (A ^ 2) +
            2 * ‖μ‖ * (1 - √(‖μ‖ ^ 2 - r ^ 2)) * RKHS.berezinNumber A) := by
  let μ : ℂ := (√2 : ℝ)
  let r : ℝ := 1
  let P0 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := InnerProductSpace.rankOne ℂ e0 e0
  let P10 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := InnerProductSpace.rankOne ℂ e10 e10
  let E010 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := InnerProductSpace.rankOne ℂ e0 e10
  let E100 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := InnerProductSpace.rankOne ℂ e10 e0
  let s2 : ℝ := 1 / √2
  let B : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
    -1 + ((1 - s2 : ℝ) : ℂ) • P0 + ((1 - s2 : ℝ) : ℂ) • P10 -
      ((s2 : ℝ) : ℂ) • E010 + ((s2 : ℝ) : ℂ) • E100
  obtain ⟨A, hA_def⟩ :
      ∃ A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace, A = μ • 1 + B := ⟨_, rfl⟩
  have hs2_sq : s2 ^ 2 = 1 / 2 := by
    dsimp [s2]
    rw [div_pow, one_pow, Real.sq_sqrt two_pos.le]
  have hs2c : ((s2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, hs2_sq]
    push_cast
    norm_num
  have hs2_double : (√2 : ℝ) - s2 = s2 := by
    have hmul : s2 * √2 = 1 := by
      dsimp [s2]
      exact div_mul_cancel₀ 1 (ne_of_gt (Real.sqrt_pos.mpr two_pos))
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
    nlinarith [Real.sqrt_pos.mpr two_pos]
  have hμ_norm : ‖μ‖ = √2 := by
    simp [μ, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hμ_sq : ‖μ‖ ^ 2 = 2 := by rw [hμ_norm, Real.sq_sqrt two_pos.le]
  have h1_le_sqrt2 : 1 ≤ √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  refine ⟨A, μ, r, zero_lt_one, by rw [hμ_norm]; exact h1_le_sqrt2,
    by rw [hμ_norm]; norm_num, ?_, ?_⟩
  · have hsub : A - μ • 1 = B := by rw [hA_def]; simp
    rw [hsub]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    set a : ℂ := ⟪e0, x⟫_ℂ
    set b : ℂ := ⟪e10, x⟫_ℂ
    have hBx : B x = -x + (((1 - s2 : ℝ) : ℂ) * a - ((s2 : ℝ) : ℂ) * b) • e0 +
        (((1 - s2 : ℝ) : ℂ) * b + ((s2 : ℝ) : ℂ) * a) • e10 := by
      simp only [B, P0, P10, E010, E100, add_apply, sub_apply, neg_apply, smul_apply,
        ContinuousLinearMap.one_def, id_apply, InnerProductSpace.rankOne_apply, a, b]
      module
    have hpyth : ‖B x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hexp : ⟪B x, B x⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [hBx]
        simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
          inner_smul_left, inner_smul_right, inner_e0_e0, inner_e10_e10,
          inner_e0_e10, inner_e10_e0]
        have ha_l : ⟪e0, x⟫_ℂ = a := rfl
        have hb_l : ⟪e10, x⟫_ℂ = b := rfl
        have ha_r : ⟪x, e0⟫_ℂ = starRingEnd ℂ a := by rw [← inner_conj_symm, ha_l]
        have hb_r : ⟪x, e10⟫_ℂ = starRingEnd ℂ b := by rw [← inner_conj_symm, hb_l]
        rw [ha_l, hb_l, ha_r, hb_r]
        simp only [map_sub, map_add, map_mul, Complex.conj_ofReal]
        push_cast
        linear_combination (2 * (starRingEnd ℂ a * a + starRingEnd ℂ b * b)) * hs2c
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_pow] at hexp
      exact Complex.ofReal_injective hexp
    have hle := Real.sqrt_le_sqrt hpyth.le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hle
  · intro hfalse
    -- Lower bound `‖A‖_{ber}^2 ≥ 1` at `w = 0`.
    let w0 : Metric.ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hAe0 : A e0 = ((s2 : ℝ) : ℂ) • e0 + ((s2 : ℝ) : ℂ) • e10 := by
      rw [hA_def]
      simp only [B, P0, P10, E010, E100, add_apply, sub_apply, neg_apply, smul_apply,
        ContinuousLinearMap.one_def, id_apply, InnerProductSpace.rankOne_apply,
        inner_e0_e0, inner_e10_e0, one_smul, smul_zero, zero_smul]
      have hcoeff : μ + (-1 + ((1 - s2 : ℝ) : ℂ)) = ((s2 : ℝ) : ℂ) := by
        dsimp [μ]
        push_cast
        have h2 : ((√2 : ℝ) : ℂ) - ((s2 : ℝ) : ℂ) = ((s2 : ℝ) : ℂ) := by
          exact_mod_cast hs2_double
        linear_combination h2
      calc μ • e0 + (-e0 + ((1 - s2 : ℝ) : ℂ) • e0 + 0 - 0 + ((s2 : ℝ) : ℂ) • e10)
          = (μ + (-1 + ((1 - s2 : ℝ) : ℂ))) • e0 + ((s2 : ℝ) : ℂ) • e10 := by module
        _ = ((s2 : ℝ) : ℂ) • e0 + ((s2 : ℝ) : ℂ) • e10 := by rw [hcoeff]
    have hnorm_w0 : ‖A (RKHS.normKerFun TauCeti.HardySpace w0)‖ ^ 2 = 1 := by
      rw [normKerFun_zero_eq_e0, hAe0]
      have hexp : ⟪((s2 : ℝ) : ℂ) • e0 + ((s2 : ℝ) : ℂ) • e10,
          ((s2 : ℝ) : ℂ) • e0 + ((s2 : ℝ) : ℂ) • e10⟫_ℂ = ((1 : ℝ) : ℂ) := by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          inner_e0_e0, inner_e10_e10, inner_e0_e10, inner_e10_e0, Complex.conj_ofReal,
          mul_one, mul_zero, add_zero, zero_add]
        rw [← Complex.ofReal_mul, ← sq, hs2_sq]
        push_cast
        norm_num
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hexp
      exact Complex.ofReal_injective hexp
    have hberNorm_ge : 1 ≤ RKHS.berezinNorm A ^ 2 := by
      have h1 := RKHS.norm_apply_normKerFun_le_berezinNorm A w0
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith only [h2, hnorm_w0]
    -- Upper bound `ber(A^2) ≤ 11 / 30`.
    have hberSq_le : RKHS.berezinNumber (A ^ 2) ≤ 11 / 30 := by
      rw [RKHS.berezinNumber_le_iff (by norm_num)]
      intro w
      have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
      set t : ℝ := ‖(w : ℂ)‖
      have ht0 : 0 ≤ t := norm_nonneg _
      have h1t : 0 < 1 - t ^ 2 := by nlinarith only [ht0, hw]
      obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 3 - 2 * √2 := ⟨_, rfl⟩
      have hA2 : A ^ 2 = ((c : ℝ) : ℂ) • 1 - ((c : ℝ) : ℂ) • P0 -
          ((c : ℝ) : ℂ) • P10 - E010 + E100 := by
        have hc_eq : ((c : ℝ) : ℂ) = (μ - 1) ^ 2 := by
          rw [hc_def]
          dsimp [μ]
          push_cast
          have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt two_pos.le
          linear_combination -h2
        have h2 : ((√2 : ℝ) : ℂ) - ((s2 : ℝ) : ℂ) = ((s2 : ℝ) : ℂ) := by
          exact_mod_cast hs2_double
        rw [hA_def]
        exact eq229_A_sq μ s2 c hs2c h2 rfl hc_eq
      set u : TauCeti.HardySpace := RKHS.normKerFun TauCeti.HardySpace w
      have h0_r : ⟪u, e0⟫_ℂ = (√(1 - t ^ 2) : ℂ) := by
        rw [← inner_conj_symm, inner_e0_normKerFun, Complex.conj_ofReal]
      have h10_r : ⟪u, e10⟫_ℂ = (√(1 - t ^ 2) : ℂ) * (w : ℂ) ^ 10 := by
        rw [← inner_conj_symm, inner_e10_normKerFun, map_mul, map_pow, Complex.conj_ofReal,
          Complex.conj_conj]
      have hsq : ((√(1 - t ^ 2) : ℝ) : ℂ) * ((√(1 - t ^ 2) : ℝ) : ℂ) =
          ((1 - t ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1t.le]
      have hw20 : starRingEnd ℂ (w : ℂ) ^ 10 * (w : ℂ) ^ 10 = ((t ^ 20 : ℝ) : ℂ) := by
        calc starRingEnd ℂ (w : ℂ) ^ 10 * (w : ℂ) ^ 10
            = ((w : ℂ) * starRingEnd ℂ (w : ℂ)) ^ 10 := by ring
          _ = (((t ^ 2 : ℝ) : ℂ)) ^ 10 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          _ = ((t ^ 20 : ℝ) : ℂ) := by norm_cast; ring
      have hsym_total : RKHS.berezinSymbol (A ^ 2) w =
          ((c * (1 - (1 - t ^ 2) * (1 + t ^ 20)) : ℝ) : ℂ) +
            ((1 - t ^ 2 : ℝ) : ℂ) * ((w : ℂ) ^ 10 - starRingEnd ℂ (w : ℂ) ^ 10) := by
        rw [RKHS.berezinSymbol_def]
        change ⟪u, (A ^ 2) u⟫_ℂ = _
        rw [hA2, add_apply, sub_apply, sub_apply, sub_apply, smul_apply, smul_apply, smul_apply,
          ContinuousLinearMap.one_def, id_apply, inner_add_right, inner_sub_right,
          inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          inner_smul_right, RKHS.inner_normKerFun_self, mul_one]
        simp only [P0, P10, E010, E100, InnerProductSpace.rankOne_apply, inner_smul_right]
        rw [inner_e0_normKerFun, inner_e10_normKerFun, h0_r, h10_r]
        have ht_eq : (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) = (√(1 - t ^ 2) : ℂ) := rfl
        rw [ht_eq]
        rw [show ((√(1 - t ^ 2) : ℂ) * starRingEnd ℂ (w : ℂ) ^ 10) *
            ((√(1 - t ^ 2) : ℂ) * (w : ℂ) ^ 10) =
            ((√(1 - t ^ 2) : ℂ) * (√(1 - t ^ 2) : ℂ)) *
              (starRingEnd ℂ (w : ℂ) ^ 10 * (w : ℂ) ^ 10) by ring,
          show ((√(1 - t ^ 2) : ℂ) * starRingEnd ℂ (w : ℂ) ^ 10) * (√(1 - t ^ 2) : ℂ) =
            ((√(1 - t ^ 2) : ℂ) * (√(1 - t ^ 2) : ℂ)) * starRingEnd ℂ (w : ℂ) ^ 10 by ring,
          show (√(1 - t ^ 2) : ℂ) * ((√(1 - t ^ 2) : ℂ) * (w : ℂ) ^ 10) =
            ((√(1 - t ^ 2) : ℂ) * (√(1 - t ^ 2) : ℂ)) * (w : ℂ) ^ 10 by ring,
          hsq, hw20]
        push_cast
        ring
      have hc_pos : 0 < c := by
        have hsqrt_lt : √2 < 3 / 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          exact Real.sqrt_lt_sqrt two_pos.le (by norm_num)
        linarith only [hc_def, hsqrt_lt]
      have hc_lt : c < 1 / 5 := by
        have hsqrt_gt : (7 / 5 : ℝ) < √2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith only [hc_def, hsqrt_gt]
      have hterm1 : ‖((c * (1 - (1 - t ^ 2) * (1 + t ^ 20)) : ℝ) : ℂ)‖ ≤ 1 / 5 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
        have ht20 : t ^ 20 ≤ 1 := pow_le_one₀ ht0 hw.le
        have h1t_le : 1 - t ^ 2 ≤ 1 := by nlinarith only [ht0]
        have h020 : 0 ≤ t ^ 20 := pow_nonneg ht0 20
        have hprod_le : (1 - t ^ 2) * (1 + t ^ 20) ≤ 2 := by
          nlinarith only [h1t, h1t_le, h020, ht20]
        have hprod_nonneg : 0 ≤ (1 - t ^ 2) * (1 + t ^ 20) := by positivity
        have habs_le : |1 - (1 - t ^ 2) * (1 + t ^ 20)| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith only [hprod_le, hprod_nonneg]
        nlinarith only [hc_pos, hc_lt, habs_le]
      have hterm2 : ‖((1 - t ^ 2 : ℝ) : ℂ) * ((w : ℂ) ^ 10 - starRingEnd ℂ (w : ℂ) ^ 10)‖ ≤
          1 / 6 := by
        have hdiff_norm : ‖(w : ℂ) ^ 10 - starRingEnd ℂ (w : ℂ) ^ 10‖ ≤ 2 * t ^ 10 := by
          calc ‖(w : ℂ) ^ 10 - starRingEnd ℂ (w : ℂ) ^ 10‖
              ≤ ‖(w : ℂ) ^ 10‖ + ‖starRingEnd ℂ (w : ℂ) ^ 10‖ := norm_sub_le _ _
            _ = 2 * t ^ 10 := by
                simp only [norm_pow, Complex.norm_conj]
                change t ^ 10 + t ^ 10 = 2 * t ^ 10
                ring
        have hfac : 3125 * (1 - 12 * ((1 - t ^ 2) * t ^ 8)) =
            (5 * t ^ 2 - 4) ^ 2 *
              (1500 * t ^ 6 + 900 * t ^ 4 + 480 * t ^ 2 + 192) + 53 := by ring
        have hnonneg : 0 ≤ (5 * t ^ 2 - 4) ^ 2 *
            (1500 * t ^ 6 + 900 * t ^ 4 + 480 * t ^ 2 + 192) + 53 := by positivity
        have ht8 : 12 * ((1 - t ^ 2) * t ^ 8) ≤ 1 := by linarith only [hfac, hnonneg]
        have ht10_le : t ^ 10 ≤ t ^ 8 := pow_le_pow_of_le_one ht0 hw.le (by decide)
        have ht10 : 12 * ((1 - t ^ 2) * t ^ 10) ≤ 1 := by nlinarith only [ht8, ht10_le, h1t]
        calc ‖((1 - t ^ 2 : ℝ) : ℂ) * ((w : ℂ) ^ 10 - starRingEnd ℂ (w : ℂ) ^ 10)‖
            = (1 - t ^ 2) * ‖(w : ℂ) ^ 10 - starRingEnd ℂ (w : ℂ) ^ 10‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t.le]
          _ ≤ (1 - t ^ 2) * (2 * t ^ 10) := mul_le_mul_of_nonneg_left hdiff_norm h1t.le
          _ = (1 / 6) * (12 * ((1 - t ^ 2) * t ^ 10)) := by ring
          _ ≤ (1 / 6) * 1 := mul_le_mul_of_nonneg_left ht10 (by norm_num)
          _ = 1 / 6 := mul_one _
      rw [hsym_total]
      calc ‖((c * (1 - (1 - t ^ 2) * (1 + t ^ 20)) : ℝ) : ℂ) +
              ((1 - t ^ 2 : ℝ) : ℂ) * ((w : ℂ) ^ 10 - starRingEnd ℂ (w : ℂ) ^ 10)‖
          ≤ ‖((c * (1 - (1 - t ^ 2) * (1 + t ^ 20)) : ℝ) : ℂ)‖ +
              ‖((1 - t ^ 2 : ℝ) : ℂ) * ((w : ℂ) ^ 10 - starRingEnd ℂ (w : ℂ) ^ 10)‖ :=
            norm_add_le _ _
        _ ≤ 1 / 5 + 1 / 6 := add_le_add hterm1 hterm2
        _ = 11 / 30 := by norm_num
    have hrad : √(2 - r ^ 2) = 1 := by
      rw [show (2 : ℝ) - r ^ 2 = 1 by norm_num [r], Real.sqrt_one]
    rw [hμ_sq, hμ_norm, hrad, sub_self, mul_zero, zero_mul, add_zero] at hfalse
    linarith only [hberNorm_ge, hberSq_le, hfalse]

private lemma eq235_berezinSymbol (w : Metric.ball (0 : ℂ) 1) :
    RKHS.berezinSymbol
      (((2 / 3 : ℝ) : ℂ) • (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) +
        ((1 / 3 : ℝ) : ℂ) • (InnerProductSpace.rankOne ℂ e0 e0 +
          InnerProductSpace.rankOne ℂ e4 e4) +
        ((1 / 3 : ℝ) : ℂ) • skew04) w =
      ((2 / 3 + (1 / 3) * (1 - ‖(w : ℂ)‖ ^ 2) * (1 + ‖(w : ℂ)‖ ^ 8) : ℝ) : ℂ) +
        ((1 / 3 * (1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ) *
          ((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4) := by
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  set t : ℝ := ‖(w : ℂ)‖
  have h1t : 0 < 1 - t ^ 2 := by nlinarith only [norm_nonneg (w : ℂ), hw]
  have h1 : ⟪RKHS.normKerFun TauCeti.HardySpace w, e0⟫_ℂ = (√(1 - t ^ 2) : ℂ) := by
    rw [← inner_conj_symm, inner_e0_normKerFun, Complex.conj_ofReal]
  have h2 : ⟪RKHS.normKerFun TauCeti.HardySpace w, e4⟫_ℂ =
      (√(1 - t ^ 2) : ℂ) * (w : ℂ) ^ 4 := by
    rw [← inner_conj_symm, inner_e4_normKerFun, map_mul, map_pow, Complex.conj_ofReal,
      Complex.conj_conj]
  have hsq : ((√(1 - t ^ 2) : ℝ) : ℂ) * ((√(1 - t ^ 2) : ℝ) : ℂ) =
      ((1 - t ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1t.le]
  have hw8 : starRingEnd ℂ (w : ℂ) ^ 4 * (w : ℂ) ^ 4 = ((t ^ 8 : ℝ) : ℂ) := by
    calc starRingEnd ℂ (w : ℂ) ^ 4 * (w : ℂ) ^ 4
        = ((w : ℂ) * starRingEnd ℂ (w : ℂ)) ^ 4 := by ring
      _ = (((t ^ 2 : ℝ) : ℂ)) ^ 4 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      _ = ((t ^ 8 : ℝ) : ℂ) := by norm_cast; ring
  rw [RKHS.berezinSymbol_def]
  simp only [skew04, add_apply, sub_apply, smul_apply, ContinuousLinearMap.one_def, id_apply,
    InnerProductSpace.rankOne_apply, inner_add_right, inner_sub_right, inner_smul_right,
    RKHS.inner_normKerFun_self, inner_e0_normKerFun, inner_e4_normKerFun, h1, h2]
  have ht_eq : (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) = (√(1 - t ^ 2) : ℂ) := rfl
  rw [ht_eq]
  rw [show ((√(1 - t ^ 2) : ℂ) * starRingEnd ℂ (w : ℂ) ^ 4) *
      ((√(1 - t ^ 2) : ℂ) * (w : ℂ) ^ 4) =
      ((√(1 - t ^ 2) : ℂ) * (√(1 - t ^ 2) : ℂ)) *
        (starRingEnd ℂ (w : ℂ) ^ 4 * (w : ℂ) ^ 4) by ring,
    show ((√(1 - t ^ 2) : ℂ) * starRingEnd ℂ (w : ℂ) ^ 4) * (√(1 - t ^ 2) : ℂ) =
      ((√(1 - t ^ 2) : ℂ) * (√(1 - t ^ 2) : ℂ)) * starRingEnd ℂ (w : ℂ) ^ 4 by ring,
    show (√(1 - t ^ 2) : ℂ) * ((√(1 - t ^ 2) : ℂ) * (w : ℂ) ^ 4) =
      ((√(1 - t ^ 2) : ℂ) * (√(1 - t ^ 2) : ℂ)) * (w : ℂ) ^ 4 by ring,
    hsq, hw8]
  push_cast
  ring

/-- **Counterexample to Eq. (`equ(2.35)`)**: on `TauCeti.HardySpace`, with `μ = 1`, `r = 1 / 3`, and
`A = (2 / 3) • 1 + (1 / 3) • (P_0 + P_4) + (1 / 3) • skew04`, `0 < r ≤ ‖μ‖` and `‖A - μ • 1‖ ≤ r`,
yet `‖A‖_{ber}^2 - ber(A^2) ≥ 10 / 9 - 26 / 27 = 4 / 27 > 7 / 51` while
`2 * ‖μ‖ * ber(A) * (1 - √(1 - (r / ‖μ‖)^2)) ≤ 7 / 51`. -/
theorem counterexample_eq_2_35 :
    ∃ (A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (μ : ℂ) (r : ℝ),
      0 < r ∧ r ≤ ‖μ‖ ∧ ‖A - μ • 1‖ ≤ r ∧
      ¬ (RKHS.berezinNorm A ^ 2 - RKHS.berezinNumber (A ^ 2) ≤
          2 * ‖μ‖ * RKHS.berezinNumber A * (1 - √(1 - (r / ‖μ‖) ^ 2))) := by
  let μ : ℂ := 1
  let r : ℝ := 1 / 3
  let P0 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := InnerProductSpace.rankOne ℂ e0 e0
  let P4 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := InnerProductSpace.rankOne ℂ e4 e4
  obtain ⟨B0, hB0_def⟩ :
      ∃ B0 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
        B0 = -1 + P0 + P4 + skew04 := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ :
      ∃ A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
        A = 1 + ((1 / 3 : ℝ) : ℂ) • B0 := ⟨_, rfl⟩
  refine ⟨A, μ, r, by norm_num, by simp [μ, r]; norm_num, ?_, ?_⟩
  · have hsub : A - μ • 1 = ((1 / 3 : ℝ) : ℂ) • B0 := by rw [hA_def]; simp [μ]
    have hB0_norm : ‖B0‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      set a : ℂ := ⟪e0, x⟫_ℂ
      set b : ℂ := ⟪e4, x⟫_ℂ
      have hB0x : B0 x = -x + (a - b) • e0 + (b + a) • e4 := by
        rw [hB0_def]
        simp only [P0, P4, skew04, add_apply, sub_apply, neg_apply,
          ContinuousLinearMap.one_def, id_apply, InnerProductSpace.rankOne_apply, a, b]
        module
      have hpyth : ‖B0 x‖ ^ 2 = ‖x‖ ^ 2 := by
        have hexp : ⟪B0 x, B0 x⟫_ℂ = ⟪x, x⟫_ℂ := by
          rw [hB0x]
          simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
            inner_smul_left, inner_smul_right, inner_e0_e0, inner_e4_e4,
            inner_e0_e4, inner_e4_e0]
          have ha_l : ⟪e0, x⟫_ℂ = a := rfl
          have hb_l : ⟪e4, x⟫_ℂ = b := rfl
          have ha_r : ⟪x, e0⟫_ℂ = starRingEnd ℂ a := by rw [← inner_conj_symm, ha_l]
          have hb_r : ⟪x, e4⟫_ℂ = starRingEnd ℂ b := by rw [← inner_conj_symm, hb_l]
          rw [ha_l, hb_l, ha_r, hb_r]
          simp only [map_sub, map_add]
          ring
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hexp
        exact Complex.ofReal_injective (by simpa using hexp)
      have hle := Real.sqrt_le_sqrt hpyth.le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hle
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    nlinarith only [hB0_norm]
  · intro hfalse
    -- Lower bound `‖A‖_{ber}^2 ≥ 10 / 9` at `w = 0`.
    let w0 : Metric.ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hAe0 : A e0 = e0 + ((1 / 3 : ℝ) : ℂ) • e4 := by
      rw [hA_def, hB0_def]
      simp only [P0, P4, skew04, add_apply, sub_apply, neg_apply, smul_apply,
        ContinuousLinearMap.one_def, id_apply, InnerProductSpace.rankOne_apply,
        inner_e0_e0, inner_e4_e0, one_smul, zero_smul]
      module
    have hnorm_w0 : ‖A (RKHS.normKerFun TauCeti.HardySpace w0)‖ ^ 2 = 10 / 9 := by
      rw [normKerFun_zero_eq_e0, hAe0]
      have hexp : ⟪e0 + ((1 / 3 : ℝ) : ℂ) • e4, e0 + ((1 / 3 : ℝ) : ℂ) • e4⟫_ℂ =
          ((10 / 9 : ℝ) : ℂ) := by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          inner_e0_e0, inner_e4_e4, inner_e0_e4, inner_e4_e0, Complex.conj_ofReal,
          mul_one, mul_zero, add_zero, zero_add]
        push_cast
        norm_num
      rw [inner_self_eq_norm_sq_to_K] at hexp
      exact Complex.ofReal_injective (by simpa using hexp)
    have hberNorm_ge : 10 / 9 ≤ RKHS.berezinNorm A ^ 2 := by
      have h1 := RKHS.norm_apply_normKerFun_le_berezinNorm A w0
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith only [h2, hnorm_w0]
    -- Upper bounds `ber(A^2) ≤ 26 / 27` and `ber(A) ≤ 7 / 6`.
    have hber_bounds : RKHS.berezinNumber (A ^ 2) ≤ 26 / 27 ∧ RKHS.berezinNumber A ≤ 7 / 6 := by
      have hsym_sk : ∀ w : Metric.ball (0 : ℂ) 1,
          ⟪RKHS.normKerFun TauCeti.HardySpace w,
            skew04 (RKHS.normKerFun TauCeti.HardySpace w)⟫_ℂ =
          ((1 - ‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) * ((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4) := by
        intro w
        have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
        have h1t : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (w : ℂ)]
        simp only [skew04, sub_apply, InnerProductSpace.rankOne_apply, inner_sub_right,
          inner_smul_right, inner_e0_normKerFun, inner_e4_normKerFun]
        have h1 : ⟪RKHS.normKerFun TauCeti.HardySpace w, e4⟫_ℂ =
            (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) * (w : ℂ) ^ 4 := by
          rw [← inner_conj_symm, inner_e4_normKerFun, map_mul, map_pow, Complex.conj_ofReal,
            Complex.conj_conj]
        have h2 : ⟪RKHS.normKerFun TauCeti.HardySpace w, e0⟫_ℂ = (√(1 - ‖(w : ℂ)‖ ^ 2) : ℂ) := by
          rw [← inner_conj_symm, inner_e0_normKerFun, Complex.conj_ofReal]
        rw [h1, h2]
        have hsq : ((√(1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ) * ((√(1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ) =
            ((1 - ‖(w : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1t.le]
        linear_combination ((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4) * hsq
      have hsym_P04 : ∀ w : Metric.ball (0 : ℂ) 1,
          ⟪RKHS.normKerFun TauCeti.HardySpace w,
            (P0 + P4) (RKHS.normKerFun TauCeti.HardySpace w)⟫_ℂ =
          (((1 - ‖(w : ℂ)‖ ^ 2) * (1 + ‖(w : ℂ)‖ ^ 8) : ℝ) : ℂ) := by
        intro w
        have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
        set t : ℝ := ‖(w : ℂ)‖
        have h1t : 0 < 1 - t ^ 2 := by nlinarith only [norm_nonneg (w : ℂ), hw]
        simp only [P0, P4, add_apply, InnerProductSpace.rankOne_apply, inner_add_right,
          inner_smul_right, inner_e0_normKerFun, inner_e4_normKerFun]
        have h1 : ⟪RKHS.normKerFun TauCeti.HardySpace w, e0⟫_ℂ = (√(1 - t ^ 2) : ℂ) := by
          rw [← inner_conj_symm, inner_e0_normKerFun, Complex.conj_ofReal]
        have h2 : ⟪RKHS.normKerFun TauCeti.HardySpace w, e4⟫_ℂ =
            (√(1 - t ^ 2) : ℂ) * (w : ℂ) ^ 4 := by
          rw [← inner_conj_symm, inner_e4_normKerFun, map_mul, map_pow, Complex.conj_ofReal,
            Complex.conj_conj]
        rw [h1, h2]
        have hsq : ((√(1 - t ^ 2) : ℝ) : ℂ) * ((√(1 - t ^ 2) : ℝ) : ℂ) =
            ((1 - t ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1t.le]
        have hw8 : starRingEnd ℂ (w : ℂ) ^ 4 * (w : ℂ) ^ 4 = ((t ^ 8 : ℝ) : ℂ) := by
          calc starRingEnd ℂ (w : ℂ) ^ 4 * (w : ℂ) ^ 4
              = ((w : ℂ) * starRingEnd ℂ (w : ℂ)) ^ 4 := by ring
            _ = (((t ^ 2 : ℝ) : ℂ)) ^ 4 := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            _ = ((t ^ 8 : ℝ) : ℂ) := by norm_cast; ring
        change (√(1 - t ^ 2) : ℂ) * (√(1 - t ^ 2) : ℂ) +
            ((√(1 - t ^ 2) : ℂ) * starRingEnd ℂ (w : ℂ) ^ 4) *
              ((√(1 - t ^ 2) : ℂ) * (w : ℂ) ^ 4) = _
        rw [show ((√(1 - t ^ 2) : ℂ) * starRingEnd ℂ (w : ℂ) ^ 4) *
            ((√(1 - t ^ 2) : ℂ) * (w : ℂ) ^ 4) =
            ((√(1 - t ^ 2) : ℂ) * (√(1 - t ^ 2) : ℂ)) *
              (starRingEnd ℂ (w : ℂ) ^ 4 * (w : ℂ) ^ 4) by ring, hsq, hw8]
        push_cast
        ring
      refine ⟨(RKHS.berezinNumber_le_iff (by norm_num)).mpr fun w ↦ ?_,
        (RKHS.berezinNumber_le_iff (by norm_num)).mpr fun w ↦ ?_⟩
      · have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
        set t : ℝ := ‖(w : ℂ)‖
        have ht0 : 0 ≤ t := norm_nonneg _
        have h1t : 0 < 1 - t ^ 2 := by nlinarith only [ht0, hw]
        have hB0_sq : B0 ^ 2 = 1 - (2 : ℂ) • (P0 + P4) := by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          rw [hB0_def]
          simp only [sq, mul_apply_eq_comp, P0, P4, skew04, add_apply, sub_apply, neg_apply,
            smul_apply, ContinuousLinearMap.one_def, id_apply, map_add, map_sub, map_neg,
            map_smul, InnerProductSpace.rankOne_apply, inner_e0_e0, inner_e4_e4,
            inner_e0_e4, inner_e4_e0]
          module
        have hA2 : A ^ 2 = ((4 / 9 : ℝ) : ℂ) • 1 + ((4 / 9 : ℝ) : ℂ) • (P0 + P4) +
            ((2 / 3 : ℝ) : ℂ) • skew04 := by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          rw [hA_def]
          have hsqA : (1 + ((1 / 3 : ℝ) : ℂ) • B0) ^ 2 =
              1 + ((2 / 3 : ℝ) : ℂ) • B0 + ((1 / 9 : ℝ) : ℂ) • (B0 ^ 2) := by
            refine ContinuousLinearMap.ext fun y ↦ ?_
            simp only [sq, mul_apply_eq_comp, add_apply, smul_apply,
              ContinuousLinearMap.one_def, id_apply, map_add, map_smul]
            push_cast
            module
          rw [hsqA, hB0_sq, hB0_def]
          simp only [add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.one_def,
            id_apply]
          push_cast
          module
        have hpoly8 : 12 * ((1 - t ^ 2) * t ^ 8) ≤ 1 := by
          have hfac : 3125 * (1 - 12 * ((1 - t ^ 2) * t ^ 8)) =
              (5 * t ^ 2 - 4) ^ 2 *
                (1500 * t ^ 6 + 900 * t ^ 4 + 480 * t ^ 2 + 192) + 53 := by ring
          have hnonneg : 0 ≤ (5 * t ^ 2 - 4) ^ 2 *
              (1500 * t ^ 6 + 900 * t ^ 4 + 480 * t ^ 2 + 192) + 53 := by positivity
          linarith only [hfac, hnonneg]
        have hpoly4 : (1 - t ^ 2) * t ^ 4 ≤ 1 / 6 := by
          have hfac : 1 / 6 - (1 - t ^ 2) * t ^ 4 =
              (t ^ 2 - 2 / 3) ^ 2 * (t ^ 2 + 1 / 3) + 1 / 54 := by ring
          have hnonneg : 0 ≤ (t ^ 2 - 2 / 3) ^ 2 * (t ^ 2 + 1 / 3) + 1 / 54 := by positivity
          linarith only [hfac, hnonneg]
        have hsym_total : RKHS.berezinSymbol (A ^ 2) w =
            ((4 / 9 + (4 / 9) * (1 - t ^ 2) * (1 + t ^ 8) : ℝ) : ℂ) +
              ((2 / 3 * (1 - t ^ 2) : ℝ) : ℂ) * ((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4) := by
          rw [RKHS.berezinSymbol_def, hA2, add_apply, add_apply, smul_apply, smul_apply,
            smul_apply, ContinuousLinearMap.one_def, id_apply, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, inner_smul_right, RKHS.inner_normKerFun_self,
            hsym_P04 w, hsym_sk w]
          push_cast
          ring
        have hre : (RKHS.berezinSymbol (A ^ 2) w).re =
            4 / 9 + (4 / 9) * (1 - t ^ 2) * (1 + t ^ 8) := by
          rw [hsym_total, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          have hdiff_re : ((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4).re = 0 := by
            rw [Complex.sub_re, ← map_pow, Complex.conj_re, sub_self]
          rw [hdiff_re, mul_zero, add_zero]
        have him_A2 : (RKHS.berezinSymbol (A ^ 2) w).im =
            (2 / 3 * (1 - t ^ 2)) * ((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4).im := by
          rw [hsym_total, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        have him_abs : |(RKHS.berezinSymbol (A ^ 2) w).im| ≤ 2 / 9 := by
          rw [him_A2, abs_mul, abs_of_nonneg (by positivity)]
          have hdiff_norm : |((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4).im| ≤ 2 * t ^ 4 := by
            calc |((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4).im|
                ≤ ‖(w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4‖ := Complex.abs_im_le_norm _
              _ ≤ ‖(w : ℂ) ^ 4‖ + ‖starRingEnd ℂ (w : ℂ) ^ 4‖ := norm_sub_le _ _
              _ = 2 * t ^ 4 := by
                  simp only [norm_pow, Complex.norm_conj]
                  change t ^ 4 + t ^ 4 = 2 * t ^ 4
                  ring
          have hmul := mul_le_mul_of_nonneg_left hdiff_norm
            (by positivity : 0 ≤ (2 / 3 : ℝ) * (1 - t ^ 2))
          have hid : (2 / 3 : ℝ) * (1 - t ^ 2) * (2 * t ^ 4) =
              (4 / 3) * ((1 - t ^ 2) * t ^ 4) := by ring
          linarith only [hmul, hid, hpoly4]
        have hre_nonneg : (0 : ℝ) ≤ (RKHS.berezinSymbol (A ^ 2) w).re := by
          have hnonneg_t8 : 0 ≤ t ^ 8 := pow_nonneg ht0 8
          have h1t_ge : 0 ≤ 1 - t ^ 2 := h1t.le
          have hpos : 0 ≤ 4 / 9 + (4 / 9) * (1 - t ^ 2) * (1 + t ^ 8) := by
            nlinarith only [h1t_ge, hnonneg_t8]
          linarith only [hre, hpos]
        have hre_le : (RKHS.berezinSymbol (A ^ 2) w).re ≤ 25 / 27 := by
          have h1t_le : 1 - t ^ 2 ≤ 1 := by nlinarith only [ht0]
          have h1t_ge : 0 ≤ 1 - t ^ 2 := h1t.le
          have hexp : (1 - t ^ 2) * (1 + t ^ 8) = (1 - t ^ 2) + (1 - t ^ 2) * t ^ 8 := by ring
          linarith only [hre, h1t_le, hpoly8, hexp]
        have hnorm_sq : ‖RKHS.berezinSymbol (A ^ 2) w‖ ^ 2 ≤ (26 / 27) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
          have h1 := pow_le_pow_left₀ hre_nonneg hre_le 2
          have h2 := pow_le_pow_left₀ (abs_nonneg _) him_abs 2
          rw [sq_abs] at h2
          linarith only [h1, h2]
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 26 / 27)]
        exact Real.sqrt_le_sqrt hnorm_sq
      · have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
        set t : ℝ := ‖(w : ℂ)‖
        have ht0 : 0 ≤ t := norm_nonneg _
        have h1t : 0 < 1 - t ^ 2 := by nlinarith only [ht0, hw]
        have hpoly8 : 12 * ((1 - t ^ 2) * t ^ 8) ≤ 1 := by
          have hfac : 3125 * (1 - 12 * ((1 - t ^ 2) * t ^ 8)) =
              (5 * t ^ 2 - 4) ^ 2 *
                (1500 * t ^ 6 + 900 * t ^ 4 + 480 * t ^ 2 + 192) + 53 := by ring
          have hnonneg : 0 ≤ (5 * t ^ 2 - 4) ^ 2 *
              (1500 * t ^ 6 + 900 * t ^ 4 + 480 * t ^ 2 + 192) + 53 := by positivity
          linarith only [hfac, hnonneg]
        have hpoly4 : (1 - t ^ 2) * t ^ 4 ≤ 1 / 6 := by
          have hfac : 1 / 6 - (1 - t ^ 2) * t ^ 4 =
              (t ^ 2 - 2 / 3) ^ 2 * (t ^ 2 + 1 / 3) + 1 / 54 := by ring
          have hnonneg : 0 ≤ (t ^ 2 - 2 / 3) ^ 2 * (t ^ 2 + 1 / 3) + 1 / 54 := by positivity
          linarith only [hfac, hnonneg]
        have hA_eq : A = ((2 / 3 : ℝ) : ℂ) • 1 + ((1 / 3 : ℝ) : ℂ) • (P0 + P4) +
            ((1 / 3 : ℝ) : ℂ) • skew04 := by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          rw [hA_def, hB0_def]
          simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.one_def, id_apply]
          push_cast
          module
        have hsym_A : RKHS.berezinSymbol A w =
            ((2 / 3 + (1 / 3) * (1 - t ^ 2) * (1 + t ^ 8) : ℝ) : ℂ) +
              ((1 / 3 * (1 - t ^ 2) : ℝ) : ℂ) * ((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4) := by
          rw [hA_eq]
          exact eq235_berezinSymbol w
        have hterm1 :
            ‖((2 / 3 + (1 / 3) * (1 - t ^ 2) * (1 + t ^ 8) : ℝ) : ℂ)‖ ≤ 37 / 36 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1t_le : 1 - t ^ 2 ≤ 1 := by nlinarith only [ht0]
          have hexp : (1 - t ^ 2) * (1 + t ^ 8) = (1 - t ^ 2) + (1 - t ^ 2) * t ^ 8 := by ring
          linarith only [h1t_le, hpoly8, hexp]
        have hterm2 :
            ‖((1 / 3 * (1 - t ^ 2) : ℝ) : ℂ) * ((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4)‖ ≤
              1 / 9 := by
          have hdiff_norm : ‖(w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4‖ ≤ 2 * t ^ 4 := by
            calc ‖(w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4‖
                ≤ ‖(w : ℂ) ^ 4‖ + ‖starRingEnd ℂ (w : ℂ) ^ 4‖ := norm_sub_le _ _
              _ = 2 * t ^ 4 := by
                  simp only [norm_pow, Complex.norm_conj]
                  change t ^ 4 + t ^ 4 = 2 * t ^ 4
                  ring
          calc ‖((1 / 3 * (1 - t ^ 2) : ℝ) : ℂ) * ((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4)‖
              = (1 / 3 * (1 - t ^ 2)) * ‖(w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4‖ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            _ ≤ (1 / 3 * (1 - t ^ 2)) * (2 * t ^ 4) :=
                  mul_le_mul_of_nonneg_left hdiff_norm (by positivity)
            _ = (2 / 3) * ((1 - t ^ 2) * t ^ 4) := by ring
            _ ≤ (2 / 3) * (1 / 6) := mul_le_mul_of_nonneg_left hpoly4 (by norm_num)
            _ = 1 / 9 := by norm_num
        rw [hsym_A]
        calc ‖((2 / 3 + (1 / 3) * (1 - t ^ 2) * (1 + t ^ 8) : ℝ) : ℂ) +
                ((1 / 3 * (1 - t ^ 2) : ℝ) : ℂ) * ((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4)‖
            ≤ ‖((2 / 3 + (1 / 3) * (1 - t ^ 2) * (1 + t ^ 8) : ℝ) : ℂ)‖ +
                ‖((1 / 3 * (1 - t ^ 2) : ℝ) : ℂ) * ((w : ℂ) ^ 4 - starRingEnd ℂ (w : ℂ) ^ 4)‖ :=
              norm_add_le _ _
          _ ≤ 37 / 36 + 1 / 9 := add_le_add hterm1 hterm2
          _ ≤ 7 / 6 := by norm_num
    have hμ_norm : ‖μ‖ = 1 := by simp [μ]
    rw [hμ_norm] at hfalse
    have hsqrt_gt : (16 / 17 : ℝ) < √(1 - (r / 1) ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16 / 17)]
      refine Real.sqrt_lt_sqrt (by norm_num) ?_
      norm_num [r]
    have hb1 : RKHS.berezinNumber (A ^ 2) ≤ 26 / 27 := hber_bounds.1
    have hb2 : RKHS.berezinNumber A ≤ 7 / 6 := hber_bounds.2
    have hber_nonneg : 0 ≤ RKHS.berezinNumber A := RKHS.berezinNumber_nonneg A
    have hmul_rhs :
        2 * 1 * RKHS.berezinNumber A * (1 - √(1 - (r / 1) ^ 2)) ≤
          2 * 1 * (7 / 6) * (1 / 17) := by
      nlinarith only [hb2, hsqrt_gt, hber_nonneg]
    linarith only [hberNorm_ge, hb1, hmul_rhs, hfalse]

private lemma rankOne_adjoint (u v : TauCeti.HardySpace) :
    (InnerProductSpace.rankOne ℂ u v).adjoint = InnerProductSpace.rankOne ℂ v u := by
  refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right]
  rw [← inner_conj_symm v y, Complex.conj_conj]
  ring

private lemma clm_one_adjoint :
    (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace).adjoint = 1 := by
  refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

private lemma norm_rankOne_e01_sub_e10_le_one :
    ‖InnerProductSpace.rankOne ℂ e0 e1 - InnerProductSpace.rankOne ℂ e1 e0‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  set a : ℂ := ⟪e0, x⟫_ℂ
  set b : ℂ := ⟪e1, x⟫_ℂ
  have h1 : ⟪(InnerProductSpace.rankOne ℂ e0 e1 - InnerProductSpace.rankOne ℂ e1 e0) x,
      (InnerProductSpace.rankOne ℂ e0 e1 - InnerProductSpace.rankOne ℂ e1 e0) x⟫_ℂ =
      ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sub_apply, InnerProductSpace.rankOne_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_e0_e0, inner_e1_e1, inner_e0_e1, inner_e1_e0, mul_one, mul_zero,
      sub_zero, zero_sub]
    have ha_l : ⟪e0, x⟫_ℂ = a := rfl
    have hb_l : ⟪e1, x⟫_ℂ = b := rfl
    rw [ha_l, hb_l]
    have ha : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hb : b * starRingEnd ℂ b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [mul_neg, ha, hb, Complex.ofReal_add]
    ring
  rw [inner_self_eq_norm_sq_to_K] at h1
  have hnorm_sq :
      ‖(InnerProductSpace.rankOne ℂ e0 e1 - InnerProductSpace.rankOne ℂ e1 e0) x‖ ^ 2 =
        ‖a‖ ^ 2 + ‖b‖ ^ 2 := Complex.ofReal_injective (by simpa using h1)
  have hbessel : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    let u : Fin 2 → TauCeti.HardySpace := ![e0, e1]
    have horth : Orthonormal ℂ u := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i <;> simp [u, TauCeti.hardyBasis.orthonormal.1]
      · fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | exact inner_e0_e1 | exact inner_e1_e0
    have hb := horth.sum_inner_products_le (s := Finset.univ) x
    simpa [Fin.sum_univ_two, u, a, b] using hb
  have hle := Real.sqrt_le_sqrt (hnorm_sq.le.trans hbessel)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hle

private lemma eq236_A0_sq :
    ((1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) +
        (2 : ℂ) • InnerProductSpace.rankOne ℂ e0 e1 +
        InnerProductSpace.rankOne ℂ e1 e0 -
        InnerProductSpace.rankOne ℂ e0 e0 -
        InnerProductSpace.rankOne ℂ e1 e1) ^ 2 =
      1 + InnerProductSpace.rankOne ℂ e0 e0 + InnerProductSpace.rankOne ℂ e1 e1 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [sq, mul_apply_eq_comp, add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.one_def, id_apply, InnerProductSpace.rankOne_apply,
    map_add, map_sub, map_smul, inner_e0_e0, inner_e1_e1, inner_e0_e1, inner_e1_e0]
  module

private lemma eq236_A_sq :
    ((3 : ℂ) • ((1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) +
        (2 : ℂ) • InnerProductSpace.rankOne ℂ e0 e1 +
        InnerProductSpace.rankOne ℂ e1 e0 -
        InnerProductSpace.rankOne ℂ e0 e0 -
        InnerProductSpace.rankOne ℂ e1 e1)) ^ 2 =
      (9 : ℂ) • (1 + InnerProductSpace.rankOne ℂ e0 e0 +
        InnerProductSpace.rankOne ℂ e1 e1) := by
  have h0 := eq236_A0_sq
  rw [sq] at h0 ⊢
  erw [smul_mul_assoc, mul_smul_comm, smul_smul, h0]
  norm_num

private lemma eq236_berezinSymbol_zero :
    RKHS.berezinSymbol
      ((9 : ℂ) • ((1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) +
        InnerProductSpace.rankOne ℂ e0 e0 +
        InnerProductSpace.rankOne ℂ e1 e1))
      ⟨0, Metric.mem_ball_self zero_lt_one⟩ = 18 := by
  rw [RKHS.berezinSymbol_def, normKerFun_zero_eq_e0]
  have happ :
      ((9 : ℂ) • ((1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) +
        InnerProductSpace.rankOne ℂ e0 e0 +
        InnerProductSpace.rankOne ℂ e1 e1)) e0 = (18 : ℂ) • e0 := by
    simp only [smul_apply, add_apply, ContinuousLinearMap.one_def, id_apply,
      InnerProductSpace.rankOne_apply, inner_e0_e0, inner_e1_e0]
    module
  rw [happ]
  erw [inner_smul_right]
  rw [inner_e0_e0]
  norm_num

private lemma eq236_berezinNumber_sq_ge
    (A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
    (hA2 : A ^ 2 = (9 : ℂ) • ((1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) +
      InnerProductSpace.rankOne ℂ e0 e0 +
      InnerProductSpace.rankOne ℂ e1 e1)) :
    324 ≤ RKHS.berezinNumber (A ^ 2) ^ 2 := by
  let w0 : Metric.ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hsym : RKHS.berezinSymbol (A ^ 2) w0 = 18 := by
    rw [hA2]
    exact eq236_berezinSymbol_zero
  have h1 := RKHS.norm_berezinSymbol_le_berezinNumber (A ^ 2) w0
  rw [hsym] at h1
  have h18 : ‖(18 : ℂ)‖ = 18 := by norm_num
  rw [h18] at h1
  have h2 := pow_le_pow_left₀ (by norm_num) h1 2
  linarith only [h2]

private lemma eq236_A0_berezinNorm_le
    (A0 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
    (hA0 : A0 = 1 + (2 : ℂ) • InnerProductSpace.rankOne ℂ e0 e1 +
      InnerProductSpace.rankOne ℂ e1 e0 -
      InnerProductSpace.rankOne ℂ e0 e0 -
      InnerProductSpace.rankOne ℂ e1 e1) :
    RKHS.berezinNorm A0 ^ 2 ≤ 7 / 4 := by
  have h1 : RKHS.berezinNorm A0 ≤ √(7 / 4) := by
    rw [RKHS.berezinNorm_le_iff (Real.sqrt_nonneg _)]
    intro w
    have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
    set t : ℝ := ‖(w : ℂ)‖
    have ht0 : 0 ≤ t := norm_nonneg _
    have h1t : 0 < 1 - t ^ 2 := by nlinarith only [ht0, hw]
    set u : TauCeti.HardySpace := RKHS.normKerFun TauCeti.HardySpace w
    have hAu : A0 u = u + ((2 : ℂ) * ⟪e1, u⟫_ℂ - ⟪e0, u⟫_ℂ) • e0 +
        (⟪e0, u⟫_ℂ - ⟪e1, u⟫_ℂ) • e1 := by
      rw [hA0]
      simp only [add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.one_def, id_apply, InnerProductSpace.rankOne_apply]
      module
    have hexp : ⟪A0 u, A0 u⟫_ℂ = ((1 + 3 * t ^ 2 - 3 * t ^ 4 : ℝ) : ℂ) := by
      set c0 : ℂ := (2 : ℂ) * ⟪e1, u⟫_ℂ - ⟪e0, u⟫_ℂ
      set c1 : ℂ := ⟪e0, u⟫_ℂ - ⟪e1, u⟫_ℂ
      have hAu' : A0 u = u + c0 • e0 + c1 • e1 := hAu
      rw [hAu', inner_add_left, inner_add_left, inner_add_right, inner_add_right,
        inner_add_right, inner_add_right, inner_add_right, inner_add_right]
      erw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      rw [inner_e0_e0, inner_e1_e1, inner_e0_e1, inner_e1_e0]
      dsimp only [c0, c1]
      have hu_self : ⟪u, u⟫_ℂ = 1 := RKHS.inner_normKerFun_self TauCeti.HardySpace w
      have he0_u : ⟪e0, u⟫_ℂ = (√(1 - t ^ 2) : ℂ) := inner_e0_normKerFun w
      have he1_u : ⟪e1, u⟫_ℂ = (√(1 - t ^ 2) : ℂ) * starRingEnd ℂ (w : ℂ) :=
        inner_e1_normKerFun w
      have h0_r : ⟪u, e0⟫_ℂ = (√(1 - t ^ 2) : ℂ) := by
        rw [← inner_conj_symm, he0_u, Complex.conj_ofReal]
      have h1_r : ⟪u, e1⟫_ℂ = (√(1 - t ^ 2) : ℂ) * (w : ℂ) := by
        rw [← inner_conj_symm, he1_u, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      rw [hu_self, he0_u, he1_u, h0_r, h1_r]
      push_cast
      have hsq : ((√(1 - t ^ 2) : ℝ) : ℂ) * ((√(1 - t ^ 2) : ℝ) : ℂ) =
          ((1 - t ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1t.le]
      have hww : (w : ℂ) * starRingEnd ℂ (w : ℂ) = ((t ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      push_cast at hsq hww
      simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj, map_ofNat]
      linear_combination (3 * ((w : ℂ) * starRingEnd ℂ (w : ℂ))) * hsq +
        (3 * (1 - (t : ℂ) ^ 2)) * hww
    rw [inner_self_eq_norm_sq_to_K] at hexp
    have hnorm_u : ‖A0 u‖ ^ 2 = 1 + 3 * t ^ 2 - 3 * t ^ 4 := by
      exact Complex.ofReal_injective (by simpa using hexp)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hs1 := sq_nonneg (t ^ 2 - 1 / 2)
    nlinarith only [hnorm_u, hs1]
  have h2 := pow_le_pow_left₀ (RKHS.berezinNorm_nonneg A0) h1 2
  rwa [Real.sq_sqrt (by norm_num)] at h2

private lemma eq236_final_arith (x y : ℝ)
    (h1 : x ^ 2 ≤ 63 / 4) (h2 : 324 ≤ y) (h3 : 0 ≤ x ^ 4 - y) : False := by
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h4 : x ^ 4 ≤ (63 / 4) ^ 2 := by
    have hsq : (x ^ 2) ^ 2 ≤ (63 / 4) ^ 2 := by nlinarith only [h1, hx2]
    linarith only [hsq, show x ^ 4 = (x ^ 2) ^ 2 by ring]
  linarith only [h2, h4, h3]

private lemma eq236_A0inv_norm_le
    (A0inv : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
    (hA0inv_def : A0inv = 1 + InnerProductSpace.rankOne ℂ e0 e1 +
      ((1 / 2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e1 e0 -
      InnerProductSpace.rankOne ℂ e0 e0 -
      InnerProductSpace.rankOne ℂ e1 e1) :
    ‖A0inv‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  set a : ℂ := ⟪e0, x⟫_ℂ
  set b : ℂ := ⟪e1, x⟫_ℂ
  have hdiff : A0inv x = x + (b - a) • e0 + (((1 / 2 : ℝ) : ℂ) * a - b) • e1 := by
    rw [hA0inv_def]
    simp only [add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.one_def, id_apply, InnerProductSpace.rankOne_apply, a, b]
    module
  have hpyth : ‖A0inv x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hexp : ⟪A0inv x, A0inv x⟫_ℂ =
        ⟪x, x⟫_ℂ - ((3 / 4 : ℝ) : ℂ) * ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [hdiff, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
        inner_add_right, inner_add_right, inner_add_right, inner_add_right]
      erw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      rw [inner_e0_e0, inner_e1_e1, inner_e0_e1, inner_e1_e0]
      push_cast
      have ha_l : ⟪e0, x⟫_ℂ = a := rfl
      have hb_l : ⟪e1, x⟫_ℂ = b := rfl
      have ha_r : ⟪x, e0⟫_ℂ = starRingEnd ℂ a := by rw [← inner_conj_symm, ha_l]
      have hb_r : ⟪x, e1⟫_ℂ = starRingEnd ℂ b := by rw [← inner_conj_symm, hb_l]
      erw [ha_l, hb_l, ha_r, hb_r]
      have hcc_a : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hcc_b : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat]
      linear_combination -(3 / 4 : ℂ) * hcc_a - (3 / 4 : ℂ) * (Complex.ofReal_pow ‖a‖ 2)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hexp
    have hreal : ‖A0inv x‖ ^ 2 = ‖x‖ ^ 2 - (3 / 4) * ‖a‖ ^ 2 := by
      exact Complex.ofReal_injective (by simpa using hexp)
    nlinarith only [hreal, sq_nonneg ‖a‖]
  have hle := Real.sqrt_le_sqrt hpyth
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hle

private lemma eq236_sub_adjoint
    (A A0 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
    (hA_def : A = (3 : ℂ) • A0)
    (hA0_def : A0 = 1 + (2 : ℂ) • InnerProductSpace.rankOne ℂ e0 e1 +
      InnerProductSpace.rankOne ℂ e1 e0 -
      InnerProductSpace.rankOne ℂ e0 e0 -
      InnerProductSpace.rankOne ℂ e1 e1) :
    A - (1 : ℂ) • A.adjoint =
      (3 : ℂ) • (InnerProductSpace.rankOne ℂ e0 e1 - InnerProductSpace.rankOne ℂ e1 e0) := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [sub_apply, one_smul, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
    hA_def, smul_apply, smul_apply, smul_apply, inner_smul_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofNat]
  have hA0_inner : ⟪y, A0 x⟫_ℂ - ⟪A0 y, x⟫_ℂ =
      ⟪y, (InnerProductSpace.rankOne ℂ e0 e1 - InnerProductSpace.rankOne ℂ e1 e0) x⟫_ℂ := by
    rw [hA0_def]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.one_def, id_apply,
      InnerProductSpace.rankOne_apply, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right]
    have h1 : ⟪e1, y⟫_ℂ = starRingEnd ℂ ⟪y, e1⟫_ℂ := by rw [inner_conj_symm]
    have h2 : ⟪e0, y⟫_ℂ = starRingEnd ℂ ⟪y, e0⟫_ℂ := by rw [inner_conj_symm]
    rw [h1, h2]
    simp only [Complex.conj_conj, Complex.conj_ofNat]
    ring
  linear_combination (3 : ℂ) * hA0_inner

/-- **Counterexample to Eq. (`equ(2.36)`)**: on `TauCeti.HardySpace`, for the invertible operator
`A` acting as `[[0, 6], [3, 0]]` on `span{e_0, e_1}` and `3 I` on `{e_0, e_1}^⊥`, with `μ = 1` and
`r = 3`, all hypotheses `IsUnit A`, `‖A - μ • A.adjoint‖ ≤ r`, and `‖A⁻¹‖ ≤ ‖μ‖ / r` hold, yet
`‖A‖_{ber}^4 - ber^2(A^2) ≤ (63 / 4)^2 - 324 < 0`. -/
theorem counterexample_eq_2_36 :
    ∃ (A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (hA : IsUnit A) (μ : ℂ) (r : ℝ),
      0 < r ∧ μ ≠ 0 ∧ ‖A - μ • A.adjoint‖ ≤ r ∧
      ‖(↑(hA.unit⁻¹) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ ≤ ‖μ‖ / r ∧
      ¬ (0 ≤ RKHS.berezinNorm A ^ 4 - RKHS.berezinNumber (A ^ 2) ^ 2) := by
  let P0 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := InnerProductSpace.rankOne ℂ e0 e0
  let P1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := InnerProductSpace.rankOne ℂ e1 e1
  let E01 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := InnerProductSpace.rankOne ℂ e0 e1
  let E10 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := InnerProductSpace.rankOne ℂ e1 e0
  obtain ⟨A0, hA0_def⟩ :
      ∃ A0 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
        A0 = 1 + (2 : ℂ) • E01 + E10 - P0 - P1 := ⟨_, rfl⟩
  obtain ⟨A0inv, hA0inv_def⟩ :
      ∃ A0inv : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
        A0inv = 1 + E01 + ((1 / 2 : ℝ) : ℂ) • E10 - P0 - P1 := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ :
      ∃ A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace, A = (3 : ℂ) • A0 := ⟨_, rfl⟩
  obtain ⟨Ainv, hAinv_def⟩ :
      ∃ Ainv : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace,
        Ainv = ((1 / 3 : ℝ) : ℂ) • A0inv := ⟨_, rfl⟩
  have hA0A0inv : A0 * A0inv = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [hA0_def, hA0inv_def]
    simp only [mul_apply_eq_comp, P0, P1, E01, E10, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.one_def, id_apply, InnerProductSpace.rankOne_apply,
      map_add, map_sub, map_smul, inner_e0_e0, inner_e1_e1, inner_e0_e1, inner_e1_e0]
    module
  have hA0invA0 : A0inv * A0 = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [hA0_def, hA0inv_def]
    simp only [mul_apply_eq_comp, P0, P1, E01, E10, add_apply, sub_apply,
      smul_apply, ContinuousLinearMap.one_def, id_apply, InnerProductSpace.rankOne_apply,
      map_add, map_sub, map_smul, inner_e0_e0, inner_e1_e1, inner_e0_e1, inner_e1_e0]
    module
  have hAAinv : A * Ainv = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [mul_apply_eq_comp, hA_def, hAinv_def, smul_apply, smul_apply, map_smul]
    have h1 := DFunLike.congr_fun hA0A0inv x
    rw [mul_apply_eq_comp, ContinuousLinearMap.one_def, id_apply] at h1
    rw [h1, smul_smul, ContinuousLinearMap.one_def, id_apply]
    push_cast
    norm_num
  have hAinvA : Ainv * A = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [mul_apply_eq_comp, hA_def, hAinv_def, smul_apply, smul_apply, map_smul]
    have h1 := DFunLike.congr_fun hA0invA0 x
    rw [mul_apply_eq_comp, ContinuousLinearMap.one_def, id_apply] at h1
    rw [h1, smul_smul, ContinuousLinearMap.one_def, id_apply]
    push_cast
    norm_num
  let uA : (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)ˣ := ⟨A, Ainv, hAAinv, hAinvA⟩
  have hA : IsUnit A := ⟨uA, rfl⟩
  have hAinv_eq : (↑(hA.unit⁻¹) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) = Ainv := by
    have h2 : (↑(hA.unit⁻¹) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) *
        (hA.unit : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hA.unit_spec] at h2
    calc (↑(hA.unit⁻¹) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
        = (↑(hA.unit⁻¹) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) * (A * Ainv) := by
            rw [hAAinv, mul_one]
      _ = ((↑(hA.unit⁻¹) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) * A) * Ainv := by
            rw [mul_assoc]
      _ = Ainv := by rw [h2, one_mul]
  have hA0inv_norm : ‖A0inv‖ ≤ 1 := eq236_A0inv_norm_le A0inv hA0inv_def
  refine ⟨A, hA, 1, 3, by norm_num, one_ne_zero, ?_, ?_, ?_⟩
  · have hadj : A - (1 : ℂ) • A.adjoint = (3 : ℂ) • (E01 - E10) :=
      eq236_sub_adjoint A A0 hA_def hA0_def
    rw [hadj, norm_smul, Complex.norm_ofNat]
    have hE := norm_rankOne_e01_sub_e10_le_one
    nlinarith only [hE]
  · rw [hAinv_eq, hAinv_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hnorm1 : ‖(1 : ℂ)‖ / 3 = 1 / 3 := by norm_num
    rw [hnorm1]
    nlinarith only [hA0inv_norm]
  · intro hfalse
    have hA2 : A ^ 2 = (9 : ℂ) • (1 + P0 + P1) := by
      rw [hA_def, hA0_def]
      exact eq236_A_sq
    have hberSq_ge : 324 ≤ RKHS.berezinNumber (A ^ 2) ^ 2 :=
      eq236_berezinNumber_sq_ge A hA2
    have hberNorm_A0_le : RKHS.berezinNorm A0 ^ 2 ≤ 7 / 4 :=
      eq236_A0_berezinNorm_le A0 hA0_def
    have hberNorm_le : RKHS.berezinNorm A ^ 2 ≤ 63 / 4 := by
      rw [hA_def, RKHS.berezinNorm_smul, Complex.norm_ofNat]
      nlinarith only [hberNorm_A0_le]
    exact eq236_final_arith (RKHS.berezinNorm A) (RKHS.berezinNumber (A ^ 2) ^ 2)
      hberNorm_le hberSq_ge hfalse

/-- **Boundary witness for Remark 2.1(b) (`rem(2.1)`, `equ(2.21)`)**: when `‖A‖ = r / ‖μ‖`
(here `A = 1`, `μ = 1`, `r = 1`), the denominator `√(‖A‖^2 - (r / ‖μ‖)^2)` in Eq. (`equ(2.21)`)
vanishes (`= 0`) while `RKHS.berezinNorm A = 1 > 0`. -/
theorem counterexample_remark_2_1_b_boundary :
    ∃ (A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (μ : ℂ) (r : ℝ),
      IsUnit A ∧ μ ≠ 0 ∧ 0 < r ∧ r / ‖μ‖ ≤ ‖A‖ ∧ ‖A - μ • A.adjoint‖ ≤ r ∧
      √(‖A‖ ^ 2 - (r / ‖μ‖) ^ 2) = 0 ∧ 0 < RKHS.berezinNorm A := by
  have : Nontrivial TauCeti.HardySpace := ⟨⟨e0, 0, by
    intro h
    have h0 := TauCeti.hardyBasis.orthonormal.1 0
    simp [h] at h0⟩⟩
  have hadj_one : (1 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace).adjoint = 1 := by
    refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  refine ⟨1, 1, 1, isUnit_one, one_ne_zero, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · simp [ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id]
  · simp [hadj_one]
  · simp [ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id]
  · simp

end Counterexamples

end Papers.arxiv_2109_09012

end
