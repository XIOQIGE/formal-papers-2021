module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zhou, "Block sparse signal recovery
   via minimizing the block $q$-ratio sparsity", arXiv:2103.07145 (v1),
   https://arxiv.org/abs/2103.07145. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07145.UnconstrainedRecovery

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 3.2 Proof-Step Discrepancies and Repaired KKT Conditions

This module formalizes the counterexamples and repaired optimality conditions corresponding to
`Papers/arxiv_2103_07145/README.md` (Formalization Notes) for Section 3.2 (Proof of Theorem 3)
of `arXiv:2103.07145v1`:

1. **Unconstrained auxiliary reformulation**: In `arXiv:2103.07145v1` (Section 3.2, eq.
   `constained_modelNew`), the reformulated problem over `α ∈ ℝ^N, β ∈ ℝ^+` omits the sphere
   normalization constraint `‖α‖_{2,q} = 1`, making the objective unbounded below with infimum `0`
   along `(t • y, t⁻¹)` as `t → 0⁺` (`errata_auxObj_tendsto_zero`).
2. **Omitted constraint multiplier in the KKT equation and intermediate norm inequalities**: Even
   with `‖α‖_{2,q} = 1` enforced, the KKT equation `KKT` (`βHat Aᵀ (A xHat - y) = -λ ∂‖αHat‖_{2,1}`)
   omits the Lagrange multiplier `+λ ‖αHat‖_{2,1} ∂‖αHat‖_{2,q}`. On the concrete `17`-block
   identity system `errataMatrix = I_{17}` with `q = 2`, `λ = 1 / 20`, `k = 17`, `κ = 1 / 2`,
   `x = y = errataMeas`, and global minimizer `xHat = errataMinimizer`:
   - all hypotheses of `unconstrained_recovery_exact` hold (`errata_all_theorem3_hypotheses`,
     `isUnconstrainedMin_errataMinimizer`),
   - the KKT equality `βHat Aᵀ (A xHat - y) = -λ ∇‖αHat‖_{2,1}` fails (`errata_kkt_eq_false`),
   - the intermediate upper bound `βHat ‖Aᵀ (A xHat - y)‖_{2,∞} ≤ λ` fails since `8 / 125 > 1 / 20`
     (`errata_kkt_top_bound_false`), and
   - the intermediate lower bound `βHat ‖Aᵀ (A xHat - y)‖₂ ≥ λ √‖αHat‖_{2,0} ≥ λ` fails since
     `2 / 25 < √17 / 20` (`errata_kkt_l2_bound_false`, and `0 < 1` on
     `unconstrainedRecovery_underdetermined_witness` in `errata_noiseless_kkt_l2_bound_false`).
3. **Repaired first-order KKT optimality conditions**: `repaired_unconstrained_kkt_of_ne` and
   `repaired_unconstrained_kkt_of_eq` establish the exact necessary KKT conditions including the
   `+λ ‖αHat‖_{2,1} ∇‖αHat‖_{2,q}` multiplier term, verified on `errataMinimizer` in
   `errata_satisfies_repaired_kkt`.

The main recovery theorems (`unconstrained_recovery_exact`, `unconstrained_recovery_compressible`)
themselves hold unconditionally as stated and are proved in `UnconstrainedRecovery.lean` without
relying on these intermediate proof steps.

## Main declarations

- `Papers.arxiv_2103_07145.errataMatrix`,
  `Papers.arxiv_2103_07145.errataMinimizer`,
  `Papers.arxiv_2103_07145.errataMeas`
- `Papers.arxiv_2103_07145.isUnconstrainedMin_errataMinimizer`,
  `Papers.arxiv_2103_07145.errata_all_theorem3_hypotheses`
- `Papers.arxiv_2103_07145.errata_kkt_eq_false`,
  `Papers.arxiv_2103_07145.errata_kkt_top_bound_false`,
  `Papers.arxiv_2103_07145.errata_kkt_l2_bound_false`,
  `Papers.arxiv_2103_07145.errata_noiseless_kkt_l2_bound_false`,
  `Papers.arxiv_2103_07145.errata_auxObj_tendsto_zero`
- `Papers.arxiv_2103_07145.repaired_unconstrained_kkt_of_ne`,
  `Papers.arxiv_2103_07145.repaired_unconstrained_kkt_of_eq`,
  `Papers.arxiv_2103_07145.errata_satisfies_repaired_kkt`

## Source correspondence

- `arXiv:2103.07145`
  `Block_sparse_signal_recovery_via_minimizing_block_q-ratio_sparsity.tex`, Section 3.2
  (Proof of Theorem 3, eqs. `` and ``).

## Formalization Notes

See `Papers/arxiv_2103_07145/README.md` (Formalization Notes).
-/

@[expose] public section

open EuclideanSpace Filter Finset Real
open scoped ENNReal Topology

namespace Papers.arxiv_2103_07145

/-! ### Concrete 17-Block Counterexample to the Section 3.2 Proof Steps -/

section Counterexample

/-- Identity measurement matrix `I_{17}` on `17` scalar blocks `Σ _ : Fin 17, Fin 1`. -/
def errataMatrix : Matrix (Fin 17) (Σ _ : Fin 17, Fin 1) ℝ :=
  Matrix.of fun i p ↦ if i = p.1 then 1 else 0

/-- Measurement vector `y = (67/125, 53/250, ..., 53/250)ᵀ ∈ ℝ^{17}`. -/
noncomputable def errataMeas : EuclideanSpace ℝ (Fin 17) :=
  WithLp.toLp 2 fun i : Fin 17 ↦ if i = 0 then (67 / 125 : ℝ) else 53 / 250

/-- Exact signal `x ∈ ℝ^{17}` satisfying `errataMatrix x = errataMeas` (noiseless `ε = 0`). -/
noncomputable def errataSignal : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1) :=
  WithLp.toLp 2 fun p : Σ _ : Fin 17, Fin 1 ↦ errataMeas.ofLp p.1

/-- Global minimizer `xHat = (3/5, 1/5, ..., 1/5)ᵀ` of `unconstrainedObj errataMatrix errataMeas 2
(1 / 20)`. -/
noncomputable def errataMinimizer : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1) :=
  WithLp.toLp 2 fun p : Σ _ : Fin 17, Fin 1 ↦ if p.1 = 0 then (3 / 5 : ℝ) else 1 / 5

private lemma toEuclideanLin_errataMatrix_apply
    (z : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1)) (i : Fin 17) :
    (Matrix.toEuclideanLin errataMatrix z).ofLp i = z.ofLp ⟨i, 0⟩ := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [Finset.sum_eq_single i]
  · simp [errataMatrix]
  · intro j _ hj
    simp [errataMatrix, hj.symm]
  · intro hnot
    exact (hnot (Finset.mem_univ i)).elim

private lemma toEuclideanLin_errataMatrix_transpose_apply
    (w : EuclideanSpace ℝ (Fin 17)) (p : Σ _ : Fin 17, Fin 1) :
    (Matrix.toEuclideanLin errataMatrix.transpose w).ofLp p = w.ofLp p.1 := by
  rcases p with ⟨j, k⟩
  fin_cases k
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [errataMatrix]
  · intro i _ hi
    simp [errataMatrix, hi]
  · intro hnot
    exact (hnot (Finset.mem_univ j)).elim

private lemma toEuclideanLin_errataMatrix_signal :
    Matrix.toEuclideanLin errataMatrix errataSignal = errataMeas := by
  ext i
  rw [toEuclideanLin_errataMatrix_apply]
  rfl

private lemma norm_toEuclideanLin_errataMatrix
    (z : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1)) :
    ‖Matrix.toEuclideanLin errataMatrix z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_errataMatrix_apply]

/-- For `errataMatrix = I_{17}`, `Matrix.bcmsv errataMatrix 2 s = 1` for every `1 ≤ s`. -/
theorem errata_bcmsv_eq_one {s : ℝ} (hs : 1 ≤ s) :
    Matrix.bcmsv errataMatrix 2 s = 1 := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  let p₀ : Σ _ : Fin 17, Fin 1 := ⟨0, 0⟩
  let e : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1) := WithLp.toLp 2 (Pi.single p₀ 1)
  have he_ne : e ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1) ↦ z.ofLp p₀) h
    simp [e, p₀] at h0
  have he_norm : ‖e‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    simp [e, Pi.single_apply]
  have he_2 : blockLpNorm e 2 = 1 := (blockLpNorm_two_eq_norm e).trans he_norm
  have he_1 : blockLpNorm e 1 = 1 := by
    rw [blockLpNorm_one_eq_sum, Finset.sum_eq_single 0]
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, one_pow]
      simp [e, p₀]
    · intro j _ hj
      refine norm_eq_zero.mpr ?_
      ext k
      have hne : (⟨j, k⟩ : Σ _ : Fin 17, Fin 1) ≠ p₀ := fun h ↦ hj (congrArg Sigma.fst h)
      simp [e, hne]
    · intro hnot
      exact (hnot (Finset.mem_univ 0)).elim
  have he_supp : blockQRatioSparsity e 2 ≤ s := by
    rw [blockQRatioSparsity_le_iff (q := 2) (by norm_num) he_ne hs0, he_2, he_1, mul_one]
    exact Real.one_le_rpow hs (by norm_num)
  have hS_ne : {r : ℝ | ∃ z : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1),
      z ≠ 0 ∧ blockQRatioSparsity z 2 ≤ s ∧
        r = ‖(WithLp.toLp 2 (Matrix.mulVec errataMatrix z.ofLp) : EuclideanSpace ℝ (Fin 17))‖ /
          blockLpNorm z 2}.Nonempty :=
    ⟨‖Matrix.toEuclideanLin errataMatrix e‖ / blockLpNorm e 2, e, he_ne, he_supp, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ z : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1),
      z ≠ 0 ∧ blockQRatioSparsity z 2 ≤ s ∧
        r = ‖(WithLp.toLp 2 (Matrix.mulVec errataMatrix z.ofLp) : EuclideanSpace ℝ (Fin 17))‖ /
          blockLpNorm z 2} :=
    ⟨0, fun _ ⟨z, _, _, hr⟩ ↦ hr ▸ div_nonneg (norm_nonneg _) (blockLpNorm_nonneg z 2)⟩
  refine le_antisymm ?_ ?_
  · have hmem : (1 : ℝ) =
        ‖(WithLp.toLp 2 (Matrix.mulVec errataMatrix e.ofLp) : EuclideanSpace ℝ (Fin 17))‖ /
          blockLpNorm e 2 := by
      change (1 : ℝ) = ‖Matrix.toEuclideanLin errataMatrix e‖ / blockLpNorm e 2
      rw [norm_toEuclideanLin_errataMatrix, he_norm, he_2, div_one]
    exact csInf_le hbdd ⟨e, he_ne, he_supp, hmem⟩
  · refine le_csInf hS_ne ?_
    rintro r ⟨z, hz, _, rfl⟩
    change (1 : ℝ) ≤ ‖Matrix.toEuclideanLin errataMatrix z‖ / blockLpNorm z 2
    rw [norm_toEuclideanLin_errataMatrix, blockLpNorm_two_eq_norm,
      div_self (norm_ne_zero_iff.mpr hz)]

private lemma norm_blockSlice_errata_scalar
    (z : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1)) (j : Fin 17) :
    ‖blockSlice z j‖ = |z.ofLp ⟨j, 0⟩| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, blockSlice_apply,
    sq_abs]

private lemma errataMinimizer_norm_sq : ‖errataMinimizer‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [Fin.sum_univ_succ]
  have h0 : ‖errataMinimizer.ofLp ⟨0, 0⟩‖ ^ 2 = (3 / 5 : ℝ) ^ 2 := by
    simp [errataMinimizer]
  have hs : ∀ i : Fin 16, ‖errataMinimizer.ofLp ⟨i.succ, 0⟩‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := fun i ↦ by
    simp [errataMinimizer, Fin.succ_ne_zero]
  rw [h0]
  simp_rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma errataMinimizer_norm : ‖errataMinimizer‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [errataMinimizer_norm_sq, one_pow]

private lemma errataMinimizer_blockLpNorm_two : blockLpNorm errataMinimizer 2 = 1 :=
  (blockLpNorm_two_eq_norm errataMinimizer).trans errataMinimizer_norm

private lemma errataMinimizer_blockLpNorm_one : blockLpNorm errataMinimizer 1 = 19 / 5 := by
  rw [blockLpNorm_one_eq_sum]
  simp_rw [norm_blockSlice_errata_scalar]
  rw [Fin.sum_univ_succ]
  have h0 : |errataMinimizer.ofLp ⟨0, 0⟩| = 3 / 5 := by
    simp [errataMinimizer]
    norm_num
  have hs : ∀ i : Fin 16, |errataMinimizer.ofLp ⟨i.succ, 0⟩| = 1 / 5 := fun i ↦ by
    simp [errataMinimizer, Fin.succ_ne_zero]
  rw [h0]
  simp_rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma inner_errataMeas_errataMinimizer :
    inner ℝ errataMeas (Matrix.toEuclideanLin errataMatrix errataMinimizer) = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [RCLike.inner_apply, conj_trivial, toEuclideanLin_errataMatrix_apply]
  have h0 : errataMinimizer.ofLp ⟨0, 0⟩ * errataMeas.ofLp 0 = (3 / 5 : ℝ) * (67 / 125) := by
    simp [errataMinimizer, errataMeas]
  have hs : ∀ i : Fin 16,
      errataMinimizer.ofLp ⟨i.succ, 0⟩ * errataMeas.ofLp i.succ = (1 / 5 : ℝ) * (53 / 250) :=
    fun i ↦ by simp [errataMinimizer, errataMeas, Fin.succ_ne_zero]
  change errataMinimizer.ofLp ⟨0, 0⟩ * errataMeas.ofLp 0 +
    (∑ i : Fin 16, errataMinimizer.ofLp ⟨i.succ, 0⟩ * errataMeas.ofLp i.succ) = 1
  rw [h0]
  simp_rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma unconstrainedObj_errataMinimizer :
    unconstrainedObj errataMatrix errataMeas 2 (1 / 20) errataMinimizer =
      (1 / 2 : ℝ) * ‖errataMeas‖ ^ 2 - 31 / 100 := by
  rw [unconstrainedObj_def, errataMinimizer_blockLpNorm_one, errataMinimizer_blockLpNorm_two]
  have hcomm : inner ℝ (Matrix.toEuclideanLin errataMatrix errataMinimizer) errataMeas = 1 := by
    rw [real_inner_comm]
    exact inner_errataMeas_errataMinimizer
  have hnorm : ‖errataMeas - Matrix.toEuclideanLin errataMatrix errataMinimizer‖ ^ 2 =
      ‖errataMeas‖ ^ 2 - 1 := by
    rw [← real_inner_self_eq_norm_sq
        (errataMeas - Matrix.toEuclideanLin errataMatrix errataMinimizer),
      ← real_inner_self_eq_norm_sq errataMeas, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq (Matrix.toEuclideanLin errataMatrix errataMinimizer),
      norm_toEuclideanLin_errataMatrix, errataMinimizer_norm_sq,
      inner_errataMeas_errataMinimizer, hcomm]
    ring
  rw [hnorm]
  ring

private lemma errata_quad_nonneg {s w : ℝ} (hsw : s ^ 2 + w ^ 2 ≤ 1)
    (hpos : 0 < s - (2 / 25 : ℝ) * w) :
    0 ≤ (1 / 2 : ℝ) * (1 - (s - (2 / 25 : ℝ) * w) ^ 2) +
      (1 / 20 : ℝ) * ((19 / 5 : ℝ) * s - (8 / 5 : ℝ) * w - 19 / 5) := by
  have hs_le : s ≤ 1 := by nlinarith [sq_nonneg w, sq_nonneg (1 - s)]
  have hw_le : w ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (1 - w)]
  have hw_ge : -1 ≤ w := by nlinarith [sq_nonneg s, sq_nonneg (1 + w)]
  have hs_ge : -(2 / 25 : ℝ) ≤ s := by linarith
  have hbr_nonneg :
      0 ≤ (31 / 100 : ℝ) + s / 2 - (2 / 25 : ℝ) * w - (2 / 625 : ℝ) * (1 + s) := by
    linarith
  have hprod_nonneg :
      0 ≤ (1 - s) * ((31 / 100 : ℝ) + s / 2 - (2 / 25 : ℝ) * w - (2 / 625 : ℝ) * (1 + s)) :=
    mul_nonneg (sub_nonneg.mpr hs_le) hbr_nonneg
  have hw_sq_le : w ^ 2 ≤ (1 - s) * (1 + s) := by nlinarith
  linarith

/-- `errataMinimizer` is a genuine global minimizer of
`unconstrainedObj errataMatrix errataMeas 2 (1 / 20)`. -/
theorem isUnconstrainedMin_errataMinimizer :
    IsUnconstrainedMin errataMatrix errataMeas 2 (1 / 20) errataMinimizer := by
  rw [isUnconstrainedMin_iff]
  refine ⟨fun h ↦ by have hn := errataMinimizer_norm; simp [h] at hn, fun z hz ↦ ?_⟩
  rw [unconstrainedObj_errataMinimizer, unconstrainedObj_def]
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz
  set v : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1) := r⁻¹ • z
  have hv_norm : ‖v‖ = 1 := by
    simp [v, r, norm_smul, inv_mul_cancel₀ hr_pos.ne']
  have hv_norm_sq : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
  have hv_two : blockLpNorm v 2 = 1 := (blockLpNorm_two_eq_norm v).trans hv_norm
  have hz_two : blockLpNorm z 2 = r := blockLpNorm_two_eq_norm z
  have hratio : blockLpNorm z 1 / blockLpNorm z 2 = blockLpNorm v 1 := by
    dsimp only [v]
    rw [blockLpNorm_smul zero_lt_one, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le,
      hz_two, inv_mul_eq_div]
  set Av : EuclideanSpace ℝ (Fin 17) := Matrix.toEuclideanLin errataMatrix v
  have hAz : Matrix.toEuclideanLin errataMatrix z = r • Av := by
    dsimp only [Av, v]
    rw [map_smul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  rw [hratio, hAz]
  have hcomm : inner ℝ Av errataMeas = inner ℝ errataMeas Av := real_inner_comm _ _
  by_cases hinner : inner ℝ errataMeas Av ≤ 0
  · have hres_ge : ‖errataMeas‖ ^ 2 ≤ ‖errataMeas - r • Av‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (errataMeas - r • Av),
        ← real_inner_self_eq_norm_sq errataMeas, inner_sub_left]
      simp_rw [inner_sub_right, real_inner_smul_left, real_inner_smul_right, hcomm]
      have h1 : 0 ≤ -(2 * (r * inner ℝ errataMeas Av)) := by nlinarith
      have h2 : 0 ≤ r * (r * inner ℝ Av Av) :=
        mul_nonneg hr_pos.le (mul_nonneg hr_pos.le real_inner_self_nonneg)
      linarith
    have h1_ge : 1 ≤ blockLpNorm v 1 :=
      hv_two ▸ blockLpNorm_le_of_exponent_le zero_lt_one one_le_two v
    linarith
  · push Not at hinner
    have hres_ge : ‖errataMeas‖ ^ 2 - inner ℝ errataMeas Av ^ 2 ≤ ‖errataMeas - r • Av‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (errataMeas - r • Av),
        ← real_inner_self_eq_norm_sq errataMeas, inner_sub_left]
      simp_rw [inner_sub_right, real_inner_smul_left, real_inner_smul_right, hcomm]
      rw [real_inner_self_eq_norm_sq Av, norm_toEuclideanLin_errataMatrix, hv_norm_sq]
      nlinarith [sq_nonneg (r - inner ℝ errataMeas Av)]
    set v0 : ℝ := v.ofLp ⟨0, 0⟩
    set S : ℝ := ∑ i : Fin 16, v.ofLp ⟨i.succ, 0⟩
    set s : ℝ := (3 / 5 : ℝ) * v0 + (1 / 5 : ℝ) * S
    set w : ℝ := (4 / 5 : ℝ) * v0 - (3 / 20 : ℝ) * S
    have hS_sq : S ^ 2 ≤ 16 * ∑ i : Fin 16, v.ofLp ⟨i.succ, 0⟩ ^ 2 := by
      let u : EuclideanSpace ℝ (Fin 16) := WithLp.toLp 2 fun i : Fin 16 ↦ v.ofLp ⟨i.succ, 0⟩
      let ones : EuclideanSpace ℝ (Fin 16) := WithLp.toLp 2 fun _ : Fin 16 ↦ (1 : ℝ)
      have hin : inner ℝ ones u = S := by
        simp [PiLp.inner_apply, ones, u, S]
      have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin 16, v.ofLp ⟨i.succ, 0⟩ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, u]
      have hones_sq : ‖ones‖ ^ 2 = 16 := by
        simp [EuclideanSpace.norm_sq_eq, ones]
      have hcs_sq : inner ℝ ones u ^ 2 ≤ (‖ones‖ * ‖u‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ones u) 2
      rw [hin, mul_pow, hu_sq, hones_sq] at hcs_sq
      exact hcs_sq
    have hv_sum_sq : v0 ^ 2 + ∑ i : Fin 16, v.ofLp ⟨i.succ, 0⟩ ^ 2 = 1 := by
      have hsq := hv_norm_sq
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma] at hsq
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs] at hsq
      rw [Fin.sum_univ_succ] at hsq
      exact hsq
    have hsw_le : s ^ 2 + w ^ 2 ≤ 1 := by
      have hid : s ^ 2 + w ^ 2 = v0 ^ 2 + (1 / 16 : ℝ) * S ^ 2 := by
        dsimp only [s, w]
        ring
      linarith
    have hinner_eq : inner ℝ errataMeas Av = s - (2 / 25 : ℝ) * w := by
      rw [PiLp.inner_apply, Fin.sum_univ_succ]
      simp only [RCLike.inner_apply, conj_trivial, Av, toEuclideanLin_errataMatrix_apply]
      have h0 : v0 * errataMeas.ofLp 0 = (67 / 125 : ℝ) * v0 := by
        dsimp only [v0]
        rw [mul_comm]
        rfl
      have hs_sum :
          (∑ i : Fin 16, v.ofLp ⟨i.succ, 0⟩ * errataMeas.ofLp i.succ) = (53 / 250 : ℝ) * S := by
        have hterm : ∀ i : Fin 16,
            v.ofLp ⟨i.succ, 0⟩ * errataMeas.ofLp i.succ =
              (53 / 250 : ℝ) * v.ofLp ⟨i.succ, 0⟩ := fun i ↦ by
          have hi : errataMeas.ofLp i.succ = 53 / 250 := by
            simp [errataMeas, Fin.succ_ne_zero]
          rw [hi, mul_comm]
        dsimp only [S]
        simp_rw [hterm, ← Finset.mul_sum]
      change v0 * errataMeas.ofLp 0 +
        (∑ i : Fin 16, v.ofLp ⟨i.succ, 0⟩ * errataMeas.ofLp i.succ) = s - (2 / 25 : ℝ) * w
      rw [h0, hs_sum]
      dsimp only [s, w]
      ring
    have hl1_ge : (19 / 5 : ℝ) * s - (8 / 5 : ℝ) * w ≤ blockLpNorm v 1 := by
      rw [blockLpNorm_one_eq_sum]
      simp_rw [norm_blockSlice_errata_scalar]
      rw [Fin.sum_univ_succ]
      have hle0 : v0 ≤ |v.ofLp ⟨0, 0⟩| := le_abs_self v0
      have hleS : S ≤ ∑ i : Fin 16, |v.ofLp ⟨i.succ, 0⟩| :=
        Finset.sum_le_sum fun i _ ↦ le_abs_self _
      have hid : (19 / 5 : ℝ) * s - (8 / 5 : ℝ) * w = v0 + S := by
        dsimp only [s, w]
        ring
      linarith
    have hquad_nonneg := errata_quad_nonneg hsw_le (hinner_eq ▸ hinner)
    rw [hinner_eq] at hres_ge
    linarith

/-- Joint verification that all hypotheses of `unconstrained_recovery_exact` hold on the
`17`-block counterexample `(errataMatrix, errataMeas, 2, errataSignal, errataMinimizer, 17, 1/2, 0,
1/20)`. -/
theorem errata_all_theorem3_hypotheses :
    let q : ℝ≥0∞ := 2
    let k : ℕ := 17
    let κ : ℝ := 1 / 2
    let ε : EuclideanSpace ℝ (Fin 17) := 0
    let lam : ℝ := 1 / 20
    1 < q ∧
      errataSignal ≠ 0 ∧
      blockL0Norm errataSignal ≤ k ∧
      0 < κ ∧
      κ < 1 ∧
      0 < Matrix.bcmsv errataMatrix q ((3 / (1 - κ)) ^ Real.qRatioExponent q * k) ∧
      errataMeas = Matrix.toEuclideanLin errataMatrix errataSignal + ε ∧
      max ((1 - κ) / (2 * (κ + 2)) * ‖ε‖ ^ 2 * (k : ℝ) ^ negBlockRatioExponent q)
        (blockLpNorm (Matrix.toEuclideanLin errataMatrix.transpose ε) ⊤ / κ *
          (‖errataMeas‖ /
            Matrix.bcmsv errataMatrix q ((3 / (1 - κ)) ^ Real.qRatioExponent q * k))) <
        lam ∧
      IsUnconstrainedMin errataMatrix errataMeas q lam errataMinimizer := by
  intro q k κ ε lam
  have hq : (1 : ℝ≥0∞) < q := by norm_num [q]
  have hx : errataSignal ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1) ↦ z.ofLp ⟨0, 0⟩) h
    simp [errataSignal, errataMeas] at h0
  have hxk : blockL0Norm errataSignal ≤ k :=
    (blockL0Norm_le_card errataSignal).trans (by norm_num [k])
  have hqexp : Real.qRatioExponent q = 2 := by
    rw [Real.qRatioExponent_of_ne_top (by norm_num [q])]
    norm_num [q]
  have hs_ge : 1 ≤ (3 / (1 - κ)) ^ Real.qRatioExponent q * (k : ℝ) := by
    rw [hqexp]
    norm_num [κ, k]
  have hbcmsv : 0 < Matrix.bcmsv errataMatrix q ((3 / (1 - κ)) ^ Real.qRatioExponent q * k) := by
    simp only [q]
    rw [errata_bcmsv_eq_one hs_ge]
    exact zero_lt_one
  have hy : errataMeas = Matrix.toEuclideanLin errataMatrix errataSignal + ε := by
    simp [ε, toEuclideanLin_errataMatrix_signal]
  have hlam :
      max ((1 - κ) / (2 * (κ + 2)) * ‖ε‖ ^ 2 * (k : ℝ) ^ negBlockRatioExponent q)
        (blockLpNorm (Matrix.toEuclideanLin errataMatrix.transpose ε) ⊤ / κ *
          (‖errataMeas‖ /
            Matrix.bcmsv errataMatrix q ((3 / (1 - κ)) ^ Real.qRatioExponent q * k))) <
        lam := by
    simp only [ε, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, map_zero, blockLpNorm_zero, zero_div]
    norm_num [lam]
  exact ⟨hq, hx, hxk, by norm_num [κ], by norm_num [κ], hbcmsv, hy, hlam,
    isUnconstrainedMin_errataMinimizer⟩

private lemma norm_blockSlice_errataMinimizer_zero :
    ‖blockSlice errataMinimizer 0‖ = 3 / 5 := by
  rw [norm_blockSlice_errata_scalar]
  simp [errataMinimizer]
  norm_num

private lemma blockSlice_errataMinimizer_grad_zero :
    (Matrix.toEuclideanLin errataMatrix.transpose
      (Matrix.toEuclideanLin errataMatrix errataMinimizer - errataMeas)).ofLp ⟨0, 0⟩ =
      8 / 125 := by
  rw [toEuclideanLin_errataMatrix_transpose_apply, PiLp.sub_apply,
    toEuclideanLin_errataMatrix_apply]
  simp [errataMinimizer, errataMeas]
  norm_num

private lemma blockSlice_errataMinimizer_grad_succ (i : Fin 16) :
    (Matrix.toEuclideanLin errataMatrix.transpose
      (Matrix.toEuclideanLin errataMatrix errataMinimizer - errataMeas)).ofLp ⟨i.succ, 0⟩ =
      -(3 / 250) := by
  rw [toEuclideanLin_errataMatrix_transpose_apply, PiLp.sub_apply,
    toEuclideanLin_errataMatrix_apply]
  simp [errataMinimizer, errataMeas, Fin.succ_ne_zero]
  norm_num

/-- Disproof of the unmultiplied KKT equation (``) in Section 3.2 of
`arXiv:2103.07145v1`: for `βHat = ‖xHat‖_{2,2}` and `αHat = (1 / βHat) • xHat` at
`xHat = errataMinimizer`, `βHat • Aᵀ (A xHat - y)` does not equal `-(λ • g)` for any
subgradient `g` matching `∂‖αHat‖_{2,1}` on block `0`. -/
theorem errata_kkt_eq_false :
    let βHat := blockLpNorm errataMinimizer 2
    let αHat := (1 / βHat) • errataMinimizer
    ∀ g : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1),
      blockSlice g 0 = (1 / ‖blockSlice αHat 0‖) • blockSlice αHat 0 →
      βHat • Matrix.toEuclideanLin errataMatrix.transpose
        (Matrix.toEuclideanLin errataMatrix errataMinimizer - errataMeas) ≠
        -((1 / 20 : ℝ) • g) := by
  intro βHat αHat g hg heq
  have hβ : βHat = 1 := errataMinimizer_blockLpNorm_two
  have hα : αHat = errataMinimizer := by simp [αHat, hβ]
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Σ _ : Fin 17, Fin 1) ↦ z.ofLp ⟨0, 0⟩) heq
  have hg0 : g.ofLp ⟨0, 0⟩ = 1 := by
    have hslice := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) hg
    rw [blockSlice_apply, PiLp.smul_apply, smul_eq_mul, blockSlice_apply, hα,
      norm_blockSlice_errataMinimizer_zero] at hslice
    have herr0 : errataMinimizer.ofLp ⟨0, 0⟩ = 3 / 5 := by simp [errataMinimizer]
    rw [herr0] at hslice
    linarith
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, hβ, one_mul,
    blockSlice_errataMinimizer_grad_zero, hg0] at h0
  norm_num at h0

/-- Disproof of the intermediate KKT $\ell_{2,\infty}$ upper bound
`βHat ‖Aᵀ (A xHat - y)‖_{2,∞} ≤ λ` in Section 3.2 (line 428) of `arXiv:2103.07145v1`:
at `errataMinimizer` with `λ = 1 / 20`, `βHat ‖Aᵀ (A xHat - y)‖_{2,∞} = 8 / 125 > 1 / 20`. -/
theorem errata_kkt_top_bound_false :
    let βHat := blockLpNorm errataMinimizer 2
    (1 / 20 : ℝ) < βHat * blockLpNorm (Matrix.toEuclideanLin errataMatrix.transpose
      (Matrix.toEuclideanLin errataMatrix errataMinimizer - errataMeas)) ⊤ := by
  intro βHat
  have hβ : βHat = 1 := errataMinimizer_blockLpNorm_two
  set w := Matrix.toEuclideanLin errataMatrix.transpose
    (Matrix.toEuclideanLin errataMatrix errataMinimizer - errataMeas)
  have hw0 : ‖blockSlice w 0‖ = 8 / 125 := by
    rw [norm_blockSlice_errata_scalar, blockSlice_errataMinimizer_grad_zero]
    norm_num
  have hle : 8 / 125 ≤ blockLpNorm w ⊤ :=
    hw0 ▸ norm_blockSlice_le_blockLpNorm (by simp) w 0
  rw [hβ, one_mul]
  linarith

/-- Disproof of the intermediate KKT $\ell_2$ lower bound
`βHat ‖Aᵀ (A xHat - y)‖₂ ≥ λ √‖αHat‖_{2,0} ≥ λ` in Section 3.2 (line 442) of
`arXiv:2103.07145v1`: at `errataMinimizer` with `λ = 1 / 20`,
`βHat ‖Aᵀ (A xHat - y)‖₂ = 2 / 25 < √17 / 20`. -/
theorem errata_kkt_l2_bound_false :
    let βHat := blockLpNorm errataMinimizer 2
    let αHat := (1 / βHat) • errataMinimizer
    βHat * ‖Matrix.toEuclideanLin errataMatrix.transpose
      (Matrix.toEuclideanLin errataMatrix errataMinimizer - errataMeas)‖ <
      (1 / 20 : ℝ) * Real.sqrt (blockL0Norm αHat) := by
  intro βHat αHat
  have hβ : βHat = 1 := errataMinimizer_blockLpNorm_two
  have hα : αHat = errataMinimizer := by simp [αHat, hβ]
  set w := Matrix.toEuclideanLin errataMatrix.transpose
    (Matrix.toEuclideanLin errataMatrix errataMinimizer - errataMeas)
  have hw_sq : ‖w‖ ^ 2 = (2 / 25 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs]
    rw [Fin.sum_univ_succ, blockSlice_errataMinimizer_grad_zero]
    have hs : ∀ i : Fin 16, w.ofLp ⟨i.succ, 0⟩ ^ 2 = (-(3 / 250 : ℝ)) ^ 2 := fun i ↦ by
      rw [blockSlice_errataMinimizer_grad_succ i]
    simp_rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hw_norm : ‖w‖ = 2 / 25 :=
    (sq_eq_sq₀ (norm_nonneg w) (by norm_num)).mp hw_sq
  have hl0 : blockL0Norm errataMinimizer = 17 := by
    rw [blockL0Norm_def]
    have huniv : blockSupport errataMinimizer = Finset.univ := by
      ext j
      simp only [mem_blockSupport_iff, Finset.mem_univ, iff_true]
      intro h0
      have hsc := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) h0
      rw [blockSlice_apply] at hsc
      by_cases hj : j = 0
      · subst hj; simp [errataMinimizer] at hsc
      · simp [errataMinimizer, hj] at hsc
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hsqrt_gt : (2 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hβ, hα, one_mul, hw_norm, hl0]
  norm_num
  linarith

/-- Even stronger refutation of both inequalities in line 442
(`βHat ‖Aᵀ (A xHat - y)‖₂ ≥ λ √‖αHat‖_{2,0} ≥ λ`) on the `3600 × 3601` underdetermined witness
`unconstrainedRecovery_underdetermined_witness`: when `ε = 0` and `xHat = x`, the LHS is `0` while
`λ = 1 ≤ √‖αHat‖_{2,0}`. -/
theorem errata_noiseless_kkt_l2_bound_false :
    let A := Matrix.underdeterminedBlockMatrix 3600 (1 / 60)
    let x : EuclideanSpace ℝ (Σ _ : Fin 3601, Fin 1) := WithLp.toLp 2 (Pi.single ⟨0, 0⟩ 1)
    let y : EuclideanSpace ℝ (Fin 3600) := Matrix.toEuclideanLin A x
    let lam : ℝ := 1
    let βHat := blockLpNorm x 2
    let αHat := (1 / βHat) • x
    IsUnconstrainedMin A y 2 lam x ∧
      βHat * ‖Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A x - y)‖ = 0 ∧
      lam ≤ lam * Real.sqrt (blockL0Norm αHat) := by
  intro A x y lam βHat αHat
  obtain ⟨hx, _, _, _, _, _, _, _, hmin⟩ := unconstrainedRecovery_underdetermined_witness
  have hzero : βHat * ‖Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A x - y)‖ = 0 := by
    simp [y]
  have hα_ne : αHat ≠ 0 := by
    have hβ0 : 1 / βHat ≠ 0 := one_div_ne_zero ((blockLpNorm_pos_iff (by norm_num) x).mpr hx).ne'
    exact smul_ne_zero hβ0 hx
  have hl0_ge : (1 : ℝ) ≤ Real.sqrt (blockL0Norm αHat) := by
    have h1 : (1 : ℝ) ≤ blockL0Norm αHat := by
      exact_mod_cast (blockL0Norm_pos_iff αHat).mpr hα_ne
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  have hy0 : y = Matrix.toEuclideanLin A x + 0 := (add_zero y).symm
  refine ⟨?_, hzero, ?_⟩
  · rw [hy0]
    exact hmin
  · have hlam1 : lam = 1 := rfl
    rw [hlam1, one_mul]
    exact hl0_ge

/-- Disproof of the unnormalized auxiliary problem (``) in Section 3.2
of `arXiv:2103.07145v1`: without the constraint `‖α‖_{2,q} = 1`, the objective
`(1 / 2) ‖y - β A α‖₂² + λ ‖α‖_{2,1}` tends to `0` along `α(t) = t • x`, `β(t) = t⁻¹` as `t → 0⁺`,
so no `(αHat, βHat)` with `0 < βHat` can minimize it. -/
theorem errata_auxObj_tendsto_zero :
    Tendsto
      (fun t : ℝ ↦
        (1 / 2 : ℝ) *
            ‖errataMeas - t⁻¹ • Matrix.toEuclideanLin errataMatrix (t • errataSignal)‖ ^ 2 +
          (1 / 20 : ℝ) * blockLpNorm (t • errataSignal) 1)
      (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 / 2 : ℝ) * ‖errataMeas - t⁻¹ • Matrix.toEuclideanLin errataMatrix (t • errataSignal)‖ ^ 2 +
        (1 / 20 : ℝ) * blockLpNorm (t • errataSignal) 1 =
      (1 / 20 : ℝ) * (t * blockLpNorm errataSignal 1) := by
    refine eventually_mem_nhdsWithin.mono fun t ht ↦ ?_
    rw [Set.mem_Ioi] at ht
    rw [map_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, toEuclideanLin_errataMatrix_signal,
      sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add,
      blockLpNorm_smul zero_lt_one, Real.norm_of_nonneg ht.le]
  rw [tendsto_congr' hev]
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 / 20 : ℝ) * (t * blockLpNorm errataSignal 1)) 0 := by
    fun_prop
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

end Counterexample

/-! ### Repaired First-Order KKT Optimality Conditions -/

section RepairedKKT

private def singleBlockVec {α : Type*} {ι : α → Type*} [DecidableEq α]
    (j₀ : α) (w : EuclideanSpace ℝ (ι j₀)) : EuclideanSpace ℝ (Σ j : α, ι j) :=
  WithLp.toLp 2 fun p : Σ j : α, ι j ↦ if h : p.1 = j₀ then w.ofLp (h ▸ p.2) else 0

@[simp]
private lemma blockSlice_singleBlockVec_same {α : Type*} {ι : α → Type*} [DecidableEq α]
    (j₀ : α) (w : EuclideanSpace ℝ (ι j₀)) :
    blockSlice (singleBlockVec j₀ w) j₀ = w := by
  ext i
  simp [blockSlice_apply, singleBlockVec]

@[simp]
private lemma blockSlice_singleBlockVec_ne {α : Type*} {ι : α → Type*} [DecidableEq α]
    {j₀ j : α} (hj : j ≠ j₀) (w : EuclideanSpace ℝ (ι j₀)) :
    blockSlice (singleBlockVec j₀ w) j = 0 := by
  ext i
  simp [blockSlice_apply, singleBlockVec, hj]

private lemma inner_singleBlockVec {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α]
    (j₀ : α) (x : EuclideanSpace ℝ (Σ j : α, ι j)) (w : EuclideanSpace ℝ (ι j₀)) :
    inner ℝ x (singleBlockVec j₀ w) = inner ℝ (blockSlice x j₀) w := by
  rw [inner_eq_sum_inner_blockSlice, Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hnot
    exact (hnot (Finset.mem_univ j₀)).elim

private lemma inner_singleBlockVec_left {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α]
    (j₀ : α) (w : EuclideanSpace ℝ (ι j₀)) (x : EuclideanSpace ℝ (Σ j : α, ι j)) :
    inner ℝ (singleBlockVec j₀ w) x = inner ℝ w (blockSlice x j₀) := by
  rw [real_inner_comm, inner_singleBlockVec, real_inner_comm]

private noncomputable def toEuclideanLinCLM
    {m α : Type*} {ι : α → Type*} [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
    [DecidableEq α] [∀ j, DecidableEq (ι j)]
    (A : Matrix m (Σ j : α, ι j) ℝ) :
    EuclideanSpace ℝ (Σ j : α, ι j) →L[ℝ] EuclideanSpace ℝ m :=
  { toLinearMap := Matrix.toEuclideanLin A
    cont := LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin A) }

@[simp]
private lemma toEuclideanLinCLM_apply
    {m α : Type*} {ι : α → Type*} [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
    [DecidableEq α] [∀ j, DecidableEq (ι j)]
    (A : Matrix m (Σ j : α, ι j) ℝ) (z : EuclideanSpace ℝ (Σ j : α, ι j)) :
    toEuclideanLinCLM A z = Matrix.toEuclideanLin A z := rfl

private lemma hasDerivAt_norm_blockSlice_add_singleBlock {α : Type*} {ι : α → Type*}
    [∀ j, Fintype (ι j)] [DecidableEq α]
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) {j₀ : α} (hj₀ : blockSlice x j₀ ≠ 0)
    (w : EuclideanSpace ℝ (ι j₀)) :
    HasDerivAt (fun t : ℝ ↦ ‖blockSlice (x + t • singleBlockVec j₀ w) j₀‖)
      ((1 / ‖blockSlice x j₀‖) * inner ℝ (blockSlice x j₀) w) 0 := by
  let u : ℝ → EuclideanSpace ℝ (ι j₀) := fun t ↦ blockSlice x j₀ + t • w
  have hu : HasDerivAt u w 0 := by
    simpa [u] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (blockSlice x j₀)
  have hsq : HasDerivAt (fun t : ℝ ↦ ‖u t‖ ^ 2) (2 * inner ℝ (blockSlice x j₀) w) 0 := by
    have hin : HasDerivAt (fun t : ℝ ↦ inner ℝ (u t) (u t))
        (inner ℝ (u 0) w + inner ℝ w (u 0)) 0 := hu.inner ℝ hu
    have hfun : (fun t : ℝ ↦ ‖u t‖ ^ 2) = fun t : ℝ ↦ inner ℝ (u t) (u t) := by
      ext t; rw [real_inner_self_eq_norm_sq]
    rw [hfun]
    refine hin.congr_deriv ?_
    have hu0 : u 0 = blockSlice x j₀ := by simp [u]
    rw [hu0, real_inner_comm w (blockSlice x j₀)]
    ring
  have hpos : 0 < ‖u 0‖ ^ 2 := by
    have hu0 : u 0 = blockSlice x j₀ := by simp [u]
    rw [hu0]
    exact sq_pos_of_pos (norm_pos_iff.mpr hj₀)
  have hsqrt := (Real.hasStrictDerivAt_sqrt hpos.ne').hasDerivAt.comp 0 hsq
  have hfun2 : (fun t : ℝ ↦ ‖blockSlice (x + t • singleBlockVec j₀ w) j₀‖) =
      (fun s : ℝ ↦ Real.sqrt s) ∘ (fun t : ℝ ↦ ‖u t‖ ^ 2) := by
    ext t
    simp only [Function.comp_apply, blockSlice_add, blockSlice_smul, blockSlice_singleBlockVec_same,
      u]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  rw [hfun2]
  refine hsqrt.congr_deriv ?_
  have hu0 : u 0 = blockSlice x j₀ := by simp [u]
  rw [hu0, Real.sqrt_sq (norm_nonneg _)]
  ring

private lemma hasDerivAt_blockLpNorm_one_add_singleBlock {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α]
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) {j₀ : α} (hj₀ : blockSlice x j₀ ≠ 0)
    (w : EuclideanSpace ℝ (ι j₀)) :
    HasDerivAt (fun t : ℝ ↦ blockLpNorm (x + t • singleBlockVec j₀ w) 1)
      ((1 / ‖blockSlice x j₀‖) * inner ℝ (blockSlice x j₀) w) 0 := by
  have heq : (fun t : ℝ ↦ blockLpNorm (x + t • singleBlockVec j₀ w) 1) =
      fun t : ℝ ↦ ‖blockSlice (x + t • singleBlockVec j₀ w) j₀‖ +
        ∑ j ∈ Finset.univ.erase j₀, ‖blockSlice x j‖ := by
    ext t
    rw [blockLpNorm_one_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_erase] at hj
    simp [hj.1]
  rw [heq]
  simpa using (hasDerivAt_norm_blockSlice_add_singleBlock x hj₀ w).add_const
    (∑ j ∈ Finset.univ.erase j₀, ‖blockSlice x j‖)

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
  [DecidableEq m] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Repaired first-order KKT condition on active blocks (`blockSlice xHat j₀ ≠ 0`) for any
global minimizer `xHat` of `unconstrainedObj A y (ENNReal.ofReal q) lam` with finite `1 < q`:
with `βHat = ‖xHat‖_{2,q}` and `αHat = (1 / βHat) • xHat`,
`βHat • (Aᵀ (A xHat - y))[j₀] =`
`-λ • ((1 / ‖αHat[j₀]‖₂) • αHat[j₀] - ‖αHat‖_{2,1} • (∇‖αHat‖_{2,q})[j₀])`. -/
theorem repaired_unconstrained_kkt_of_ne
    (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    {q : ℝ} (hq : 1 < q) (lam : ℝ)
    {xHat : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hmin : IsUnconstrainedMin A y (ENNReal.ofReal q) lam xHat)
    {j₀ : α} (hj₀ : blockSlice xHat j₀ ≠ 0) :
    let βHat := blockLpNorm xHat (ENNReal.ofReal q)
    let αHat := (1 / βHat) • xHat
    βHat • blockSlice (Matrix.toEuclideanLin A.transpose
      (Matrix.toEuclideanLin A xHat - y)) j₀ =
      -(lam • ((1 / ‖blockSlice αHat j₀‖) • blockSlice αHat j₀ -
        blockLpNorm αHat 1 • blockSlice (blockLpNormGrad αHat q) j₀)) := by
  intro βHat αHat
  rw [isUnconstrainedMin_iff] at hmin
  rcases hmin with ⟨hxHat_ne, hmin_le⟩
  have hq0 : 0 < q := by linarith
  have hqpos : (0 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq0
  have hβ_pos : 0 < βHat := (blockLpNorm_pos_iff hqpos xHat).mpr hxHat_ne
  have hα_ne : αHat ≠ 0 := smul_ne_zero (one_div_ne_zero hβ_pos.ne') hxHat_ne
  have hj₀_α : blockSlice αHat j₀ ≠ 0 := by
    rw [blockSlice_smul]
    exact smul_ne_zero (one_div_ne_zero hβ_pos.ne') hj₀
  have hα_q : blockLpNorm αHat (ENNReal.ofReal q) = 1 := by
    rw [blockLpNorm_smul hqpos, Real.norm_of_nonneg (one_div_pos.mpr hβ_pos).le,
      one_div_mul_cancel hβ_pos.ne']
  have hx_eq : βHat • αHat = xHat := by
    simp only [αHat, smul_smul, mul_one_div_cancel hβ_pos.ne', one_smul]
  ext i
  let w : EuclideanSpace ℝ (ι j₀) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  let dir : EuclideanSpace ℝ (Σ j : α, ι j) := singleBlockVec j₀ w
  let γ : ℝ → EuclideanSpace ℝ (Σ j : α, ι j) := fun t ↦ αHat + t • dir
  have hγ_deriv : HasDerivAt γ dir 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add αHat
  have hγ_cont : ContinuousAt γ 0 := hγ_deriv.continuousAt
  have hγ_ne : ∀ᶠ t : ℝ in 𝓝 0, γ t ≠ 0 := by
    have h0 : γ 0 ≠ 0 := by simpa [γ] using hα_ne
    exact hγ_cont.eventually_ne h0
  have hloc :
      IsLocalMin (fun t : ℝ ↦ unconstrainedObj A y (ENNReal.ofReal q) lam (βHat • γ t)) 0 := by
    refine hγ_ne.mono fun t ht ↦ ?_
    dsimp only
    rw [show γ 0 = αHat by simp [γ], hx_eq]
    exact hmin_le (βHat • γ t) (smul_ne_zero hβ_pos.ne' ht)
  let r : ℝ → EuclideanSpace ℝ m := fun t ↦ Matrix.toEuclideanLin A (βHat • γ t) - y
  have hr_deriv : HasDerivAt r (βHat • Matrix.toEuclideanLin A dir) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Matrix.toEuclideanLin A (βHat • γ t))
        (βHat • Matrix.toEuclideanLin A dir) 0 := by
      simpa [Function.comp_def, map_smul] using
        (toEuclideanLinCLM A).hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv.const_smul βHat)
    exact hlin.sub_const y
  have hquad_deriv :
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A (βHat • γ t)‖ ^ 2)
        (βHat * inner ℝ (blockSlice (Matrix.toEuclideanLin A.transpose
          (Matrix.toEuclideanLin A xHat - y)) j₀) w) 0 := by
    have hin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * inner ℝ (r t) (r t))
        ((1 / 2 : ℝ) * (inner ℝ (r 0) (βHat • Matrix.toEuclideanLin A dir) +
          inner ℝ (βHat • Matrix.toEuclideanLin A dir) (r 0))) 0 :=
      (hr_deriv.inner ℝ hr_deriv).const_mul (1 / 2 : ℝ)
    have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A (βHat • γ t)‖ ^ 2) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * inner ℝ (r t) (r t) := by
      ext t
      rw [norm_sub_rev, real_inner_self_eq_norm_sq]
    rw [hfun]
    refine hin.congr_deriv ?_
    have hr0 : r 0 = Matrix.toEuclideanLin A xHat - y := by
      simp [r, γ, hx_eq]
    have hcomm : inner ℝ (βHat • Matrix.toEuclideanLin A dir) (r 0) =
        inner ℝ (r 0) (βHat • Matrix.toEuclideanLin A dir) := real_inner_comm _ _
    have hadj : inner ℝ (Matrix.toEuclideanLin A xHat - y) (Matrix.toEuclideanLin A dir) =
        inner ℝ (blockSlice (Matrix.toEuclideanLin A.transpose
          (Matrix.toEuclideanLin A xHat - y)) j₀) w := by
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose A
        (Matrix.toEuclideanLin A xHat - y) dir, real_inner_comm, inner_singleBlockVec_left,
        real_inner_comm]
    rw [hcomm, hr0, real_inner_smul_right, hadj]
    ring
  have h1_deriv : HasDerivAt (fun t : ℝ ↦ blockLpNorm (γ t) 1)
      (inner ℝ ((1 / ‖blockSlice αHat j₀‖) • blockSlice αHat j₀) w) 0 := by
    have hd := hasDerivAt_blockLpNorm_one_add_singleBlock αHat hj₀_α w
    refine hd.congr_deriv ?_
    rw [real_inner_smul_left]
  have hq_deriv : HasDerivAt (fun t : ℝ ↦ blockLpNorm (γ t) (ENNReal.ofReal q))
      (inner ℝ (blockSlice (blockLpNormGrad αHat q) j₀) w) 0 := by
    have hfd : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Σ j : α, ι j) ↦ blockLpNorm z (ENNReal.ofReal q))
        (innerSL ℝ (blockLpNormGrad αHat q)) (γ 0) := by
      simpa [γ] using hasFDerivAt_blockLpNorm hq hα_ne
    have hd := hfd.comp_hasDerivAt 0 hγ_deriv
    refine hd.congr_deriv ?_
    rw [innerSL_apply_apply, inner_singleBlockVec]
  have hratio_deriv :
      HasDerivAt (fun t : ℝ ↦ blockLpNorm (γ t) 1 / blockLpNorm (γ t) (ENNReal.ofReal q))
        (inner ℝ ((1 / ‖blockSlice αHat j₀‖) • blockSlice αHat j₀ -
          blockLpNorm αHat 1 • blockSlice (blockLpNormGrad αHat q) j₀) w) 0 := by
    have hdiv := h1_deriv.div hq_deriv
      (by rw [show γ 0 = αHat by simp [γ], hα_q]; exact one_ne_zero)
    refine hdiv.congr_deriv ?_
    have hγ0 : γ 0 = αHat := by simp [γ]
    rw [hγ0, hα_q, one_pow, div_one, mul_one, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left]
  have hobj_deriv :
      HasDerivAt (fun t : ℝ ↦ unconstrainedObj A y (ENNReal.ofReal q) lam (βHat • γ t))
        (inner ℝ (βHat • blockSlice (Matrix.toEuclideanLin A.transpose
          (Matrix.toEuclideanLin A xHat - y)) j₀ +
          lam • ((1 / ‖blockSlice αHat j₀‖) • blockSlice αHat j₀ -
            blockLpNorm αHat 1 • blockSlice (blockLpNormGrad αHat q) j₀)) w) 0 := by
    have hfun : (fun t : ℝ ↦ unconstrainedObj A y (ENNReal.ofReal q) lam (βHat • γ t)) =
        (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A (βHat • γ t)‖ ^ 2) +
          (fun t : ℝ ↦ lam * (blockLpNorm (γ t) 1 / blockLpNorm (γ t) (ENNReal.ofReal q))) := by
      ext t
      rw [Pi.add_apply, unconstrainedObj_def, blockLpNorm_smul zero_lt_one, blockLpNorm_smul hqpos,
        Real.norm_of_nonneg hβ_pos.le, mul_div_mul_left _ _ hβ_pos.ne']
    rw [hfun]
    refine (hquad_deriv.add (hratio_deriv.const_mul lam)).congr_deriv ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hfermat := hloc.hasDerivAt_eq_zero hobj_deriv
  have hcoord : ∀ u : EuclideanSpace ℝ (ι j₀), inner ℝ u w = u.ofLp i := fun u ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [w]
    · intro k _ hk
      simp [w, hk]
    · intro hnot
      exact (hnot (Finset.mem_univ i)).elim
  rw [hcoord, PiLp.add_apply] at hfermat
  rw [PiLp.neg_apply]
  linarith

/-- Repaired first-order KKT condition on zero blocks (`blockSlice xHat j₀ = 0`) for any
global minimizer `xHat` of `unconstrainedObj A y (ENNReal.ofReal q) lam` with finite `1 < q` and
`0 ≤ lam`: `βHat ‖(Aᵀ (A xHat - y))[j₀]‖₂ ≤ lam`. -/
theorem repaired_unconstrained_kkt_of_eq
    (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    {q : ℝ} (hq : 1 < q) {lam : ℝ} (hlam : 0 ≤ lam)
    {xHat : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hmin : IsUnconstrainedMin A y (ENNReal.ofReal q) lam xHat)
    {j₀ : α} (hj₀ : blockSlice xHat j₀ = 0) :
    let βHat := blockLpNorm xHat (ENNReal.ofReal q)
    βHat * ‖blockSlice (Matrix.toEuclideanLin A.transpose
      (Matrix.toEuclideanLin A xHat - y)) j₀‖ ≤ lam := by
  intro βHat
  rw [isUnconstrainedMin_iff] at hmin
  rcases hmin with ⟨hxHat_ne, hmin_le⟩
  have hq0 : 0 < q := by linarith
  have hqpos : (0 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq0
  have hβ_pos : 0 < βHat := (blockLpNorm_pos_iff hqpos xHat).mpr hxHat_ne
  let αHat := (1 / βHat) • xHat
  have hα_ne : αHat ≠ 0 := smul_ne_zero (one_div_ne_zero hβ_pos.ne') hxHat_ne
  have hj₀_α : blockSlice αHat j₀ = 0 := by simp [αHat, hj₀]
  have hα_q : blockLpNorm αHat (ENNReal.ofReal q) = 1 := by
    rw [blockLpNorm_smul hqpos, Real.norm_of_nonneg (one_div_pos.mpr hβ_pos).le,
      one_div_mul_cancel hβ_pos.ne']
  have hx_eq : βHat • αHat = xHat := by
    simp only [αHat, smul_smul, mul_one_div_cancel hβ_pos.ne', one_smul]
  let g : EuclideanSpace ℝ (ι j₀) :=
    blockSlice (Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A xHat - y)) j₀
  by_cases hg0 : g = 0
  · change βHat * ‖g‖ ≤ lam
    rw [hg0, norm_zero, mul_zero]
    exact hlam
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  let w : EuclideanSpace ℝ (ι j₀) := -((1 / ‖g‖) • g)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hg_pos).le,
      one_div_mul_cancel hg_pos.ne']
  have hinner_gw : inner ℝ g w = -‖g‖ := by
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      one_div_mul_cancel hg_pos.ne', one_mul]
  let dir : EuclideanSpace ℝ (Σ j : α, ι j) := singleBlockVec j₀ w
  let γ : ℝ → EuclideanSpace ℝ (Σ j : α, ι j) := fun t ↦ αHat + t • dir
  have hγ_deriv : HasDerivAt γ dir 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add αHat
  have hγ_cont : ContinuousAt γ 0 := hγ_deriv.continuousAt
  have hγ_ne : ∀ᶠ t : ℝ in 𝓝 0, γ t ≠ 0 :=
    hγ_cont.eventually_ne (by simpa [γ] using hα_ne)
  let r : ℝ → EuclideanSpace ℝ m := fun t ↦ Matrix.toEuclideanLin A (βHat • γ t) - y
  have hr_deriv : HasDerivAt r (βHat • Matrix.toEuclideanLin A dir) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Matrix.toEuclideanLin A (βHat • γ t))
        (βHat • Matrix.toEuclideanLin A dir) 0 := by
      simpa [Function.comp_def, map_smul] using
        (toEuclideanLinCLM A).hasFDerivAt.comp_hasDerivAt 0 (hγ_deriv.const_smul βHat)
    exact hlin.sub_const y
  have hquad_deriv :
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A (βHat • γ t)‖ ^ 2)
        (-(βHat * ‖g‖)) 0 := by
    have hin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * inner ℝ (r t) (r t))
        ((1 / 2 : ℝ) * (inner ℝ (r 0) (βHat • Matrix.toEuclideanLin A dir) +
          inner ℝ (βHat • Matrix.toEuclideanLin A dir) (r 0))) 0 :=
      (hr_deriv.inner ℝ hr_deriv).const_mul (1 / 2 : ℝ)
    have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A (βHat • γ t)‖ ^ 2) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * inner ℝ (r t) (r t) := by
      ext t
      rw [norm_sub_rev, real_inner_self_eq_norm_sq]
    rw [hfun]
    refine hin.congr_deriv ?_
    have hr0 : r 0 = Matrix.toEuclideanLin A xHat - y := by simp [r, γ, hx_eq]
    have hcomm : inner ℝ (βHat • Matrix.toEuclideanLin A dir) (r 0) =
        inner ℝ (r 0) (βHat • Matrix.toEuclideanLin A dir) := real_inner_comm _ _
    have hadj : inner ℝ (Matrix.toEuclideanLin A xHat - y) (Matrix.toEuclideanLin A dir) =
        -(‖g‖) := by
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose A
        (Matrix.toEuclideanLin A xHat - y) dir, real_inner_comm, inner_singleBlockVec_left,
        real_inner_comm]
      exact hinner_gw
    rw [hcomm, hr0, real_inner_smul_right, hadj]
    ring
  have hq_grad0 : blockSlice (blockLpNormGrad αHat q) j₀ = 0 := by
    ext k
    have hk0 : αHat.ofLp ⟨j₀, k⟩ = 0 := by
      simpa [blockSlice_apply] using congrArg (fun u : EuclideanSpace ℝ (ι j₀) ↦ u.ofLp k) hj₀_α
    simp [blockSlice_apply, blockLpNormGrad_apply, hk0]
  have hq_deriv : HasDerivAt (fun t : ℝ ↦ blockLpNorm (γ t) (ENNReal.ofReal q)) 0 0 := by
    have hfd : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Σ j : α, ι j) ↦ blockLpNorm z (ENNReal.ofReal q))
        (innerSL ℝ (blockLpNormGrad αHat q)) (γ 0) := by
      simpa [γ] using hasFDerivAt_blockLpNorm hq hα_ne
    have hd := hfd.comp_hasDerivAt 0 hγ_deriv
    refine hd.congr_deriv ?_
    rw [innerSL_apply_apply, inner_singleBlockVec, hq_grad0, inner_zero_left]
  have hinvq_deriv :
      HasDerivAt (fun t : ℝ ↦ (blockLpNorm (γ t) (ENNReal.ofReal q))⁻¹) 0 0 := by
    have hne : blockLpNorm (γ 0) (ENNReal.ofReal q) ≠ 0 := by
      rw [show γ 0 = αHat by simp [γ], hα_q]
      exact one_ne_zero
    convert hq_deriv.inv hne using 1
    simp
  let φ : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A (βHat • γ t)‖ ^ 2 +
      lam * (blockLpNorm αHat 1 * (blockLpNorm (γ t) (ENNReal.ofReal q))⁻¹)
  have hφ_deriv : HasDerivAt φ (-(βHat * ‖g‖)) 0 := by
    have hfun : φ =
        (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A (βHat • γ t)‖ ^ 2) +
          (fun t : ℝ ↦ lam * (blockLpNorm αHat 1 * (blockLpNorm (γ t) (ENNReal.ofReal q))⁻¹)) :=
      rfl
    rw [hfun]
    simpa using hquad_deriv.add ((hinvq_deriv.const_mul (blockLpNorm αHat 1)).const_mul lam)
  have hφ_tend : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[>] 0) (𝓝 (-(βHat * ‖g‖))) := by
    simpa [slope_def_field, div_eq_inv_mul] using hφ_deriv.tendsto_slope_zero_right
  have hslope_le : ∀ᶠ t : ℝ in 𝓝[>] 0,
      -(t⁻¹ * (φ t - φ 0)) ≤ lam := by
    refine (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hγ_ne)).mono
      fun t ⟨ht0, ht_ne⟩ ↦ ?_
    rw [Set.mem_Ioi] at ht0
    have h1_γ : blockLpNorm (γ t) 1 = blockLpNorm αHat 1 + t := by
      rw [blockLpNorm_one_eq_sum, blockLpNorm_one_eq_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ ‖blockSlice αHat j‖) (Finset.mem_univ j₀)]
      have hslice_0 : ‖blockSlice (γ t) j₀‖ = t := by
        simp [γ, dir, hj₀_α, norm_smul, Real.norm_of_nonneg ht0.le, hw_norm]
      have hsum_eq : (∑ j ∈ Finset.univ.erase j₀, ‖blockSlice (γ t) j‖) =
          ∑ j ∈ Finset.univ.erase j₀, ‖blockSlice αHat j‖ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_erase] at hj
        simp [γ, dir, hj.1]
      rw [hslice_0, hsum_eq, hj₀_α, norm_zero, zero_add]
      ring
    have hq_ge_one : 1 ≤ blockLpNorm (γ t) (ENNReal.ofReal q) := by
      have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
      rw [← hα_q, blockLpNorm_eq_sum (by simpa [hqr] using hq0),
        blockLpNorm_eq_sum (by simpa [hqr] using hq0), hqr]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.sum_le_sum fun j _ ↦ ?_) (one_div_pos.mpr hq0).le
      by_cases hj : j = j₀
      · subst hj
        simp only [γ, dir, blockSlice_add, blockSlice_smul, blockSlice_singleBlockVec_same,
          hj₀_α, zero_add, norm_smul, Real.norm_of_nonneg ht0.le, hw_norm, mul_one, norm_zero,
          Real.zero_rpow hq0.ne']
        exact Real.rpow_nonneg ht0.le _
      · simp [γ, dir, hj]
    have hinv_le : (blockLpNorm (γ t) (ENNReal.ofReal q))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hq_ge_one
    have hmin_t : unconstrainedObj A y (ENNReal.ofReal q) lam xHat ≤
        unconstrainedObj A y (ENNReal.ofReal q) lam (βHat • γ t) :=
      hmin_le (βHat • γ t) (smul_ne_zero hβ_pos.ne' ht_ne)
    have hα_ratio : blockLpNorm αHat 1 = blockLpNorm xHat 1 / βHat := by
      rw [blockLpNorm_smul zero_lt_one, Real.norm_of_nonneg (one_div_pos.mpr hβ_pos).le,
        one_div_mul_eq_div]
    have hφ0 : φ 0 = unconstrainedObj A y (ENNReal.ofReal q) lam xHat := by
      dsimp only [φ, γ]
      rw [zero_smul, add_zero, hx_eq, hα_q, inv_one, mul_one, hα_ratio,
        unconstrainedObj_def, div_eq_mul_inv]
    have hφt : unconstrainedObj A y (ENNReal.ofReal q) lam (βHat • γ t) =
        φ t + lam * (t * (blockLpNorm (γ t) (ENNReal.ofReal q))⁻¹) := by
      rw [unconstrainedObj_def, blockLpNorm_smul zero_lt_one, blockLpNorm_smul hqpos,
        Real.norm_of_nonneg hβ_pos.le, mul_div_mul_left _ _ hβ_pos.ne', h1_γ]
      dsimp only [φ]
      ring
    have hdiff : -(φ t - φ 0) ≤ lam * (t * (blockLpNorm (γ t) (ENNReal.ofReal q))⁻¹) := by
      linarith
    have hmul_inv : -(t⁻¹ * (φ t - φ 0)) ≤
        t⁻¹ * (lam * (t * (blockLpNorm (γ t) (ENNReal.ofReal q))⁻¹)) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr ht0).le
    have hcancel : t⁻¹ * (lam * (t * (blockLpNorm (γ t) (ENNReal.ofReal q))⁻¹)) =
        lam * (blockLpNorm (γ t) (ENNReal.ofReal q))⁻¹ := by
      field_simp [ht0.ne']
    rw [hcancel] at hmul_inv
    exact hmul_inv.trans ((mul_le_mul_of_nonneg_left hinv_le hlam).trans_eq (mul_one lam))
  have hlim := le_of_tendsto hφ_tend.neg hslope_le
  change βHat * ‖g‖ ≤ lam
  linarith

/-- Verification that the repaired KKT optimality condition `repaired_unconstrained_kkt_of_ne`
holds on the `17`-block counterexample `errataMinimizer`. -/
theorem errata_satisfies_repaired_kkt (j₀ : Fin 17) :
    let βHat := blockLpNorm errataMinimizer (ENNReal.ofReal 2)
    let αHat := (1 / βHat) • errataMinimizer
    βHat • blockSlice (Matrix.toEuclideanLin errataMatrix.transpose
      (Matrix.toEuclideanLin errataMatrix errataMinimizer - errataMeas)) j₀ =
      -((1 / 20 : ℝ) • ((1 / ‖blockSlice αHat j₀‖) • blockSlice αHat j₀ -
        blockLpNorm αHat 1 • blockSlice (blockLpNormGrad αHat 2) j₀)) := by
  have hmin : IsUnconstrainedMin errataMatrix errataMeas (ENNReal.ofReal 2) (1 / 20)
      errataMinimizer := by
    simpa using isUnconstrainedMin_errataMinimizer
  have hj₀ : blockSlice errataMinimizer j₀ ≠ 0 := by
    intro h0
    have hsc := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) h0
    rw [blockSlice_apply] at hsc
    by_cases hj : j₀ = 0
    · subst hj; simp [errataMinimizer] at hsc
    · simp [errataMinimizer, hj] at hsc
  exact repaired_unconstrained_kkt_of_ne errataMatrix errataMeas (by norm_num) (1 / 20) hmin hj₀

end RepairedKKT

end Papers.arxiv_2103_07145
