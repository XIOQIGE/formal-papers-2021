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

public import Papers.arxiv_2103_07145.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Unconstrained Block $q$-Ratio Sparsity Recovery Analysis

This module establishes the global recovery guarantees for the unconstrained
$\ell_{2,1}/\ell_{2,q}$ minimization model (`1 < q ≤ ∞`) in terms of the $q$-ratio block
constrained minimal singular value (`Matrix.bcmsv`):

- **Radial optimality bound**: any nonzero minimizer `xHat` of `unconstrainedObj A y q lam` with
  `blockQRatioSparsity xHat q ≤ s` and `0 < Matrix.bcmsv A q s` obeys
  `‖xHat‖_{2,q} ≤ ‖y‖₂ / β_{q,s}(A)` (`blockLpNorm_le_norm_div_bcmsv_of_isUnconstrainedMin`).
- **Residual and cone bounds**: shared residual $\ell_2$ bound and block-splitting cone bound
  (`unconstrained_cone_and_residual`).
- **Exact block $k$-sparse recovery**: reconstruction error bounds in `‖·‖_{2,q}` and `‖·‖_{2,1}`
  for exact block $k$-sparse signals (`unconstrained_recovery_exact`).
- **Block compressible recovery**: reconstruction error bounds in `‖·‖_{2,q}` and `‖·‖_{2,1}`
  relative to best block $k$-sparse approximations (`unconstrained_recovery_compressible`).
- **Joint underdetermined witness**: concrete `3600 × 3601` underdetermined compressed-sensing
  instantiation verifying joint satisfiability of all hypotheses
  (`unconstrainedRecovery_underdetermined_witness`).

## Main declarations

- `Papers.arxiv_2103_07145.blockLpNorm_le_norm_div_bcmsv_of_isUnconstrainedMin`
- `Papers.arxiv_2103_07145.unconstrained_cone_and_residual`
- `Papers.arxiv_2103_07145.unconstrained_recovery_exact`
- `Papers.arxiv_2103_07145.unconstrained_recovery_compressible`
- `Papers.arxiv_2103_07145.unconstrainedRecovery_underdetermined_witness`

## Source correspondence

- `arXiv:2103.07145`
  `Block_sparse_signal_recovery_via_minimizing_block_q-ratio_sparsity.tex`, Section 3.2
  (Unconstrained Model, ``):
  - Radial optimality bound and cone inequality:
    `blockLpNorm_le_norm_div_bcmsv_of_isUnconstrainedMin`, `unconstrained_cone_and_residual`.
  - Exact block $k$-sparse recovery guarantee: `unconstrained_recovery_exact`.
  - Block compressible recovery guarantee: `unconstrained_recovery_compressible`.

## Formalization Notes

The main recovery statements (`unconstrained_recovery_exact`, `unconstrained_recovery_compressible`)
hold unconditionally as stated. Intermediate KKT proof equations in Section 3.2
(`constained_modelNew` and `KKT`) are analyzed and repaired in `Papers/arxiv_2103_07145/README.md`
(under Formalization Notes) and `Papers.arxiv_2103_07145.Errata`.
-/

@[expose] public section

open EuclideanSpace Filter Finset Real
open scoped ENNReal Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2103_07145

section Helpers

private lemma rpow_blockRatioExponent_qRatioExponent {q : ℝ≥0∞} (hq : 1 < q) {s : ℝ}
    (hs : 0 ≤ s) :
    (s ^ blockRatioExponent q) ^ Real.qRatioExponent q = s := by
  rw [← Real.rpow_mul hs, blockRatioExponent_mul_qRatioExponent hq, Real.rpow_one]

private lemma rpow_qRatioExponent_blockRatioExponent {q : ℝ≥0∞} (hq : 1 < q) {s : ℝ}
    (hs : 0 ≤ s) :
    (s ^ Real.qRatioExponent q) ^ blockRatioExponent q = s := by
  rw [← Real.rpow_mul hs, qRatioExponent_mul_blockRatioExponent hq, Real.rpow_one]

private lemma nonempty_sigma_of_ne_zero {α : Type*} {ι : α → Type*}
    {x : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) :
    Nonempty (Σ j : α, ι j) := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  exact hx (by ext p; exact (hemp.false p).elim)

private lemma norm_toEuclideanLin_sub_le_two_mul_sqrt
    {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]
    {A : Matrix m (Σ j : α, ι j) ℝ} {y ε : EuclideanSpace ℝ m}
    {x xHat : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hy : y = Matrix.toEuclideanLin A x + ε)
    {r : ℝ} (hr : 0 ≤ r)
    (hres : ‖Matrix.toEuclideanLin A xHat - y‖ ≤ Real.sqrt (‖ε‖ ^ 2 + r)) :
    ‖Matrix.toEuclideanLin A (xHat - x)‖ ≤ 2 * Real.sqrt (‖ε‖ ^ 2 + r) := by
  have hsub :
      Matrix.toEuclideanLin A (xHat - x) = (Matrix.toEuclideanLin A xHat - y) + ε := by
    rw [map_sub, hy]
    abel
  have heps : ‖ε‖ ≤ Real.sqrt (‖ε‖ ^ 2 + r) :=
    calc ‖ε‖ = Real.sqrt (‖ε‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ε)).symm
      _ ≤ Real.sqrt (‖ε‖ ^ 2 + r) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hr)
  calc ‖Matrix.toEuclideanLin A (xHat - x)‖
      = ‖(Matrix.toEuclideanLin A xHat - y) + ε‖ := by rw [hsub]
    _ ≤ ‖Matrix.toEuclideanLin A xHat - y‖ + ‖ε‖ := norm_add_le _ _
    _ ≤ Real.sqrt (‖ε‖ ^ 2 + r) + Real.sqrt (‖ε‖ ^ 2 + r) := add_le_add hres heps
    _ = 2 * Real.sqrt (‖ε‖ ^ 2 + r) := by ring

private lemma two_div_le_mul_opNorm_div_sq {β normA a b : ℝ} (hβ : 0 < β) (hβA : β ≤ normA)
    (ha : 1 ≤ a) (hb : 2 ≤ b) :
    2 / β ≤ a * normA / β ^ 2 * b := by
  have h1_le_A : 1 ≤ normA / β := (one_le_div hβ).mpr hβA
  have hprod : 1 * 1 * 2 ≤ a * (normA / β) * b :=
    mul_le_mul (mul_le_mul ha h1_le_A zero_le_one (zero_le_one.trans ha)) hb (by norm_num)
      (mul_nonneg (zero_le_one.trans ha) (div_nonneg (hβ.le.trans hβA) hβ.le))
  have hdiv := div_le_div_of_nonneg_right hprod hβ.le
  have hLHS : 1 * 1 * 2 / β = 2 / β := by ring
  have hRHS : a * (normA / β) * b / β = a * normA / β ^ 2 * b := by field_simp [hβ.ne']
  rwa [hLHS, hRHS] at hdiv

end Helpers

section RadialAndCone

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Radial optimality bound for the unconstrained $\ell_{2,1}/\ell_{2,q}$ minimization problem:
if `1 < q`, `xHat` minimizes `unconstrainedObj A y q lam`, and
`blockQRatioSparsity xHat q ≤ s` with `0 < Matrix.bcmsv A q s`, then
`blockLpNorm xHat q ≤ ‖y‖ / Matrix.bcmsv A q s`. -/
theorem blockLpNorm_le_norm_div_bcmsv_of_isUnconstrainedMin
    {A : Matrix m (Σ j : α, ι j) ℝ} {y : EuclideanSpace ℝ m} {q : ℝ≥0∞} (hq : 1 < q)
    {lam : ℝ} {xHat : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hmin : IsUnconstrainedMin A y q lam xHat) {s : ℝ}
    (hs : blockQRatioSparsity xHat q ≤ s) (hβ : 0 < Matrix.bcmsv A q s) :
    blockLpNorm xHat q ≤ ‖y‖ / Matrix.bcmsv A q s := by
  rw [isUnconstrainedMin_iff] at hmin
  rcases hmin with ⟨hxHat_ne, hmin_le⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  let t₀ : ℝ := blockLpNorm xHat q
  have ht₀_pos : 0 < t₀ := (blockLpNorm_pos_iff hq0 xHat).mpr hxHat_ne
  let αv : EuclideanSpace ℝ (Σ j : α, ι j) := t₀⁻¹ • xHat
  have hα_ne : αv ≠ 0 := smul_ne_zero (inv_ne_zero ht₀_pos.ne') hxHat_ne
  have ht₀α : t₀ • αv = xHat := by
    dsimp only [αv]
    rw [smul_smul, mul_inv_cancel₀ ht₀_pos.ne', one_smul]
  have hα_q : blockLpNorm αv q = 1 := by
    dsimp only [αv]
    rw [blockLpNorm_smul hq0, Real.norm_of_nonneg (inv_nonneg.mpr ht₀_pos.le),
      inv_mul_cancel₀ ht₀_pos.ne']
  let u : EuclideanSpace ℝ m := Matrix.toEuclideanLin A αv
  let c : ℝ := (1 / 2 : ℝ) * ‖y‖ ^ 2 + lam * (blockLpNorm αv 1 / blockLpNorm αv q)
  let g : ℝ → ℝ := fun t ↦ ((1 / 2 : ℝ) * ‖u‖ ^ 2) * t ^ 2 - inner ℝ u y * t + c
  have hnorm_poly : ∀ t : ℝ,
      ‖y - t • u‖ ^ 2 = ‖u‖ ^ 2 * t ^ 2 - 2 * inner ℝ u y * t + ‖y‖ ^ 2 := fun t ↦ by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm y u]
    ring
  have hg_eq : ∀ t : ℝ, 0 < t → unconstrainedObj A y q lam (t • αv) = g t := fun t ht ↦ by
    rw [unconstrainedObj_def, map_smul]
    have hratio : blockLpNorm (t • αv) 1 / blockLpNorm (t • αv) q =
        blockLpNorm αv 1 / blockLpNorm αv q := by
      rw [blockLpNorm_smul zero_lt_one, blockLpNorm_smul hq0, Real.norm_of_nonneg ht.le,
        mul_div_mul_left _ _ ht.ne']
    rw [hratio, hnorm_poly t]
    dsimp only [g, c, u]
    ring
  have hloc : IsLocalMin g t₀ := by
    refine IsMinOn.isLocalMin ?_ (Ioi_mem_nhds ht₀_pos)
    intro t ht
    rw [Set.mem_Ioi] at ht
    rw [Set.mem_ofPred_eq, ← hg_eq t₀ ht₀_pos, ht₀α, ← hg_eq t ht]
    exact hmin_le (t • αv) (smul_ne_zero ht.ne' hα_ne)
  have hderiv : HasDerivAt g (‖u‖ ^ 2 * t₀ - inner ℝ u y) t₀ := by
    have hd := (((hasDerivAt_pow 2 t₀).const_mul ((1 / 2 : ℝ) * ‖u‖ ^ 2)).sub
      ((hasDerivAt_id t₀).const_mul (inner ℝ u y))).add_const c
    refine hd.congr_deriv ?_
    change 1 / 2 * ‖u‖ ^ 2 * (2 * t₀ ^ 1) - inner ℝ u y * 1 = ‖u‖ ^ 2 * t₀ - inner ℝ u y
    ring
  have hfermat : ‖u‖ ^ 2 * t₀ - inner ℝ u y = 0 := hloc.hasDerivAt_eq_zero hderiv
  have hinner_eq : t₀ * ‖u‖ ^ 2 = inner ℝ u y := by linarith
  have hα_supp : blockQRatioSparsity αv q ≤ s := by
    dsimp only [αv]
    rwa [blockQRatioSparsity_smul (inv_ne_zero ht₀_pos.ne') xHat q]
  have hbcmsv_le : Matrix.bcmsv A q s ≤ ‖u‖ := by
    have hcone := Matrix.bcmsv_mul_blockLpNorm_le hq A hα_ne hα_supp
    rwa [hα_q, mul_one] at hcone
  have hu_pos : 0 < ‖u‖ := hβ.trans_le hbcmsv_le
  have ht₀_le_u : t₀ ≤ ‖y‖ / ‖u‖ := by
    rw [le_div_iff₀ hu_pos]
    have hcs : t₀ * ‖u‖ ^ 2 ≤ ‖u‖ * ‖y‖ := hinner_eq.trans_le (real_inner_le_norm u y)
    have hle : (t₀ * ‖u‖) * ‖u‖ ≤ ‖y‖ * ‖u‖ := by linarith
    exact le_of_mul_le_mul_right hle hu_pos
  exact ht₀_le_u.trans (div_le_div_of_nonneg_left (norm_nonneg y) hβ hbcmsv_le)

/-- Shared residual $\ell_2$ bound and block-splitting cone inequality for minimizers `xHat` of
`unconstrainedObj A y q lam`. -/
theorem unconstrained_cone_and_residual [DecidableEq m]
    {A : Matrix m (Σ j : α, ι j) ℝ} {y ε : EuclideanSpace ℝ m} {q : ℝ≥0∞} (hq : 1 < q)
    {x xHat xK : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0)
    {s₀ : ℝ} (hs₀ : 1 ≤ s₀) (hxs₀ : blockQRatioSparsity x q ≤ s₀)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {lam : ℝ} (hlam : 0 < lam)
    (hβ₁ : 0 < Matrix.bcmsv A q ((3 / (1 - κ)) ^ Real.qRatioExponent q * s₀))
    (hy : y = Matrix.toEuclideanLin A x + ε)
    (hlam_ge :
      max ((1 - κ) / (2 * (κ + 2)) * ‖ε‖ ^ 2 * s₀ ^ negBlockRatioExponent q)
        (blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ / κ *
          (‖y‖ / Matrix.bcmsv A q ((3 / (1 - κ)) ^ Real.qRatioExponent q * s₀))) ≤ lam)
    (hmin : IsUnconstrainedMin A y q lam xHat)
    {S : Finset α} {k : ℕ} (hS : S.card ≤ k)
    (hSc : blockLpNorm (blockRestrict Sᶜ x) 1 = blockLpNorm (x - xK) 1) :
    ‖Matrix.toEuclideanLin A xHat - y‖ ≤
        Real.sqrt (‖ε‖ ^ 2 + 2 * s₀ ^ blockRatioExponent q * lam) ∧
      (1 - κ) * blockLpNorm (xHat - x) 1 ≤
        (2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q) *
          blockLpNorm (xHat - x) q + 2 * blockLpNorm (x - xK) 1 := by
  have hmin_copy := hmin
  rw [isUnconstrainedMin_iff] at hmin
  rcases hmin with ⟨hxHat_ne, hmin_le⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hexp_pos : 0 < blockRatioExponent q := blockRatioExponent_pos hq
  have hs₀_pos : 0 < s₀ := zero_lt_one.trans_le hs₀
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
  have hκ2 : 0 < κ + 2 := by linarith
  have hs₀_rpow_pos : 0 < s₀ ^ blockRatioExponent q := Real.rpow_pos_of_pos hs₀_pos _
  have hxHat_q_pos : 0 < blockLpNorm xHat q := (blockLpNorm_pos_iff hq0 xHat).mpr hxHat_ne
  have hobj_raw := hmin_le x hx
  rw [unconstrainedObj_def, unconstrainedObj_def] at hobj_raw
  have hyx : y - Matrix.toEuclideanLin A x = ε := by rw [hy, add_sub_cancel_left]
  rw [hyx, norm_sub_rev y (Matrix.toEuclideanLin A xHat)] at hobj_raw
  have hxk_rpow : blockLpNorm x 1 / blockLpNorm x q ≤ s₀ ^ blockRatioExponent q := by
    rw [blockRatioExponent_eq, blockLpNorm_one_div_eq_blockQRatioSparsity_rpow hq x,
      ← blockRatioExponent_eq]
    exact Real.rpow_le_rpow (blockQRatioSparsity_nonneg x q) hxs₀ hexp_pos.le
  have hobj_le :
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A xHat - y‖ ^ 2 +
        lam * (blockLpNorm xHat 1 / blockLpNorm xHat q) ≤
      (1 / 2 : ℝ) * ‖ε‖ ^ 2 + lam * s₀ ^ blockRatioExponent q := by
    have hmul : lam * (blockLpNorm x 1 / blockLpNorm x q) ≤ lam * s₀ ^ blockRatioExponent q :=
      mul_le_mul_of_nonneg_left hxk_rpow hlam.le
    linarith
  have hpen_nonneg : 0 ≤ lam * (blockLpNorm xHat 1 / blockLpNorm xHat q) :=
    mul_nonneg hlam.le (div_nonneg (blockLpNorm_nonneg xHat 1) (blockLpNorm_nonneg xHat q))
  have hres : ‖Matrix.toEuclideanLin A xHat - y‖ ≤
      Real.sqrt (‖ε‖ ^ 2 + 2 * s₀ ^ blockRatioExponent q * lam) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨hres, ?_⟩
  set s₁ : ℝ := (3 / (1 - κ)) ^ Real.qRatioExponent q * s₀
  have hxHat_s₁ : blockQRatioSparsity xHat q ≤ s₁ := by
    have hlam_eps : (1 - κ) / (2 * (κ + 2)) * ‖ε‖ ^ 2 * s₀ ^ negBlockRatioExponent q ≤ lam :=
      (le_max_left _ _).trans hlam_ge
    have hcoeff_nonneg : 0 ≤ ((κ + 2) / (1 - κ)) * s₀ ^ blockRatioExponent q :=
      mul_nonneg (div_nonneg hκ2.le h1κ.le) hs₀_rpow_pos.le
    have heps_bound :
        (1 / 2 : ℝ) * ‖ε‖ ^ 2 ≤ lam * (((κ + 2) / (1 - κ)) * s₀ ^ blockRatioExponent q) := by
      have hmul := mul_le_mul_of_nonneg_right hlam_eps hcoeff_nonneg
      have hsimp :
          ((1 - κ) / (2 * (κ + 2)) * ‖ε‖ ^ 2 * s₀ ^ negBlockRatioExponent q) *
            (((κ + 2) / (1 - κ)) * s₀ ^ blockRatioExponent q) =
          (1 / 2 : ℝ) * ‖ε‖ ^ 2 := by
        rw [rpow_negBlockRatioExponent hs₀_pos.le q]
        have h1 : s₀ ^ blockRatioExponent q ≠ 0 := hs₀_rpow_pos.ne'
        field_simp [h1κ.ne', hκ2.ne', h1]
      rwa [hsimp] at hmul
    have hsum_bound :
        lam * (blockLpNorm xHat 1 / blockLpNorm xHat q) ≤
          lam * ((3 / (1 - κ)) * s₀ ^ blockRatioExponent q) := by
      have h3 : (κ + 2) / (1 - κ) + 1 = 3 / (1 - κ) := by
        field_simp [h1κ.ne']
        ring
      have hquad_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A xHat - y‖ ^ 2 := by
        positivity
      calc lam * (blockLpNorm xHat 1 / blockLpNorm xHat q)
          ≤ (1 / 2 : ℝ) * ‖ε‖ ^ 2 + lam * s₀ ^ blockRatioExponent q := by linarith
        _ ≤ lam * (((κ + 2) / (1 - κ)) * s₀ ^ blockRatioExponent q) +
              lam * s₀ ^ blockRatioExponent q := by linarith
        _ = lam * (((κ + 2) / (1 - κ) + 1) * s₀ ^ blockRatioExponent q) := by ring
        _ = lam * ((3 / (1 - κ)) * s₀ ^ blockRatioExponent q) := by rw [h3]
    have hratio_xHat :
        blockQRatioSparsity xHat q ^ blockRatioExponent q ≤
          (3 / (1 - κ)) * s₀ ^ blockRatioExponent q := by
      have hdiv := le_of_mul_le_mul_left hsum_bound hlam
      rw [blockRatioExponent_eq, blockLpNorm_one_div_eq_blockQRatioSparsity_rpow hq xHat] at hdiv
      rw [blockRatioExponent_eq]
      exact hdiv
    have hrpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (blockQRatioSparsity_nonneg xHat q) _)
      hratio_xHat (Real.qRatioExponent_pos hq).le
    rw [rpow_blockRatioExponent_qRatioExponent hq (blockQRatioSparsity_nonneg xHat q),
      Real.mul_rpow (div_nonneg (by norm_num) h1κ.le) hs₀_rpow_pos.le,
      rpow_blockRatioExponent_qRatioExponent hq hs₀_pos.le] at hrpow
    exact hrpow
  have hxHat_norm_le : blockLpNorm xHat q ≤ ‖y‖ / Matrix.bcmsv A q s₁ :=
    blockLpNorm_le_norm_div_bcmsv_of_isUnconstrainedMin hq hmin_copy hxHat_s₁ hβ₁
  have h_top_mul :
      blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ * blockLpNorm xHat q ≤ lam * κ := by
    have hlam_top :
        blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ / κ *
          (‖y‖ / Matrix.bcmsv A q s₁) ≤ lam :=
      (le_max_right _ _).trans hlam_ge
    have hmul1 :
        blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ / κ * blockLpNorm xHat q ≤
          blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ / κ *
            (‖y‖ / Matrix.bcmsv A q s₁) :=
      mul_le_mul_of_nonneg_left hxHat_norm_le
        (div_nonneg (blockLpNorm_nonneg _ ⊤) hκ0.le)
    have hmul2 := mul_le_mul_of_nonneg_right (hmul1.trans hlam_top) hκ0.le
    have hcancel :
        blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ / κ * blockLpNorm xHat q * κ =
          blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ * blockLpNorm xHat q := by
      field_simp [hκ0.ne']
    rwa [hcancel] at hmul2
  let h : EuclideanSpace ℝ (Σ j : α, ι j) := xHat - x
  have hxh : x + h = xHat := add_sub_cancel x xHat
  have hxh_ne : x + h ≠ 0 := hxh ▸ hxHat_ne
  have hratio :
      blockLpNorm (x + h) 1 / blockLpNorm (x + h) q ≤
        κ * (blockLpNorm h 1 / blockLpNorm (x + h) q) + blockLpNorm x 1 / blockLpNorm x q := by
    rw [hxh]
    refine le_of_mul_le_mul_left ?_ hlam
    have hquad_id :
        (1 / 2 : ℝ) * ‖ε‖ ^ 2 - (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A xHat - y‖ ^ 2 ≤
          inner ℝ (Matrix.toEuclideanLin A h) ε := by
      have hres_eq : Matrix.toEuclideanLin A xHat - y = Matrix.toEuclideanLin A h - ε := by
        dsimp only [h]
        rw [map_sub, hy]
        abel
      rw [hres_eq, ← real_inner_self_eq_norm_sq ε,
        ← real_inner_self_eq_norm_sq (Matrix.toEuclideanLin A h - ε),
        inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm ε (Matrix.toEuclideanLin A h)]
      have hAh_nonneg : 0 ≤ (1 / 2 : ℝ) * inner ℝ (Matrix.toEuclideanLin A h)
          (Matrix.toEuclideanLin A h) := by
        rw [real_inner_self_eq_norm_sq]
        positivity
      linarith
    have hinner_bound :
        inner ℝ (Matrix.toEuclideanLin A h) ε ≤
          lam * (κ * (blockLpNorm h 1 / blockLpNorm xHat q)) := by
      rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose A ε h,
        real_inner_comm]
      have hholder := inner_le_blockLpNorm_one_mul_top h (Matrix.toEuclideanLin A.transpose ε)
      have htop_le : blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ ≤
          (lam * κ) / blockLpNorm xHat q :=
        (le_div_iff₀ hxHat_q_pos).mpr h_top_mul
      calc inner ℝ h (Matrix.toEuclideanLin A.transpose ε)
          ≤ blockLpNorm h 1 * blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ := hholder
        _ ≤ blockLpNorm h 1 * ((lam * κ) / blockLpNorm xHat q) :=
            mul_le_mul_of_nonneg_left htop_le (blockLpNorm_nonneg h 1)
        _ = lam * (κ * (blockLpNorm h 1 / blockLpNorm xHat q)) := by ring
    linarith
  exact blockLpNorm_sub_le_cone_of_ratio_le hq hx hxh_ne hS hSc hratio

end RadialAndCone

section MainTheorems

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
  [DecidableEq m] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Unconstrained recovery error bounds for exact block `k`-sparse signals under
`1 < q ≤ ∞`. -/
theorem unconstrained_recovery_exact
    {A : Matrix m (Σ j : α, ι j) ℝ} {y ε : EuclideanSpace ℝ m} {q : ℝ≥0∞} (hq : 1 < q)
    {x xHat : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) {k : ℕ} (hxk : blockL0Norm x ≤ k)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hβ : 0 < Matrix.bcmsv A q ((3 / (1 - κ)) ^ Real.qRatioExponent q * k))
    (hy : y = Matrix.toEuclideanLin A x + ε)
    {lam : ℝ}
    (hlam_lt :
      max ((1 - κ) / (2 * (κ + 2)) * ‖ε‖ ^ 2 * (k : ℝ) ^ negBlockRatioExponent q)
        (blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ / κ *
          (‖y‖ / Matrix.bcmsv A q ((3 / (1 - κ)) ^ Real.qRatioExponent q * k))) < lam)
    (hmin : IsUnconstrainedMin A y q lam xHat) :
    blockLpNorm (xHat - x) q ≤
        (k : ℝ) ^ blockRatioExponent q * ‖A‖ /
          Matrix.bcmsv A q ((3 / (1 - κ)) ^ Real.qRatioExponent q * k) ^ 2 *
          (3 * (κ + 1) / (1 - κ)) *
          Real.sqrt (‖ε‖ ^ 2 + 2 * (k : ℝ) ^ blockRatioExponent q * lam) ∧
      blockLpNorm (xHat - x) 1 ≤
        (k : ℝ) ^ (2 * blockRatioExponent q) * ‖A‖ /
          Matrix.bcmsv A q ((3 / (1 - κ)) ^ Real.qRatioExponent q * k) ^ 2 *
          (9 * (κ + 1) / (1 - κ) ^ 2) *
          Real.sqrt (‖ε‖ ^ 2 + 2 * (k : ℝ) ^ blockRatioExponent q * lam) := by
  have hk0 : 0 < k := ((blockL0Norm_pos_iff x).mpr hx).trans_le hxk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
  have hexp_pos : 0 < blockRatioExponent q := blockRatioExponent_pos hq
  have hlam_pos : 0 < lam :=
    lt_of_le_of_lt (le_trans (by positivity) (le_max_left _ _)) hlam_lt
  have hxk_q : blockQRatioSparsity x q ≤ (k : ℝ) :=
    (blockQRatioSparsity_le_blockL0Norm hx q).trans (by exact_mod_cast hxk)
  have hS : (blockSupport x).card ≤ k := by rwa [← blockL0Norm_def]
  have hSc : blockLpNorm (blockRestrict (blockSupport x)ᶜ x) 1 = blockLpNorm (x - x) 1 := by
    rw [blockRestrict_compl_eq_zero_of_blockSupport_subset Finset.Subset.rfl, sub_self]
  obtain ⟨hres, hcone⟩ := unconstrained_cone_and_residual hq hx hk1 hxk_q hκ0 hκ1 hlam_pos
    hβ hy hlam_lt.le hmin hS hSc
  rw [sub_self, blockLpNorm_zero, mul_zero, add_zero] at hcone
  have hkx_rpow : blockQRatioSparsity x q ^ blockRatioExponent q ≤ (k : ℝ) ^ blockRatioExponent q :=
    Real.rpow_le_rpow (blockQRatioSparsity_nonneg x q) hxk_q hexp_pos.le
  have hcone_1 :
      blockLpNorm (xHat - x) 1 ≤
        (3 / (1 - κ)) * (k : ℝ) ^ blockRatioExponent q * blockLpNorm (xHat - x) q := by
    have hmul :
        (2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q) *
          blockLpNorm (xHat - x) q ≤
        (3 * (k : ℝ) ^ blockRatioExponent q) * blockLpNorm (xHat - x) q :=
      mul_le_mul_of_nonneg_right (by linarith) (blockLpNorm_nonneg (xHat - x) q)
    have hle : (1 - κ) * blockLpNorm (xHat - x) 1 ≤
        (3 * (k : ℝ) ^ blockRatioExponent q) * blockLpNorm (xHat - x) q := hcone.trans hmul
    have hdiv := div_le_div_of_nonneg_right hle h1κ.le
    rw [mul_div_cancel_left₀ _ h1κ.ne'] at hdiv
    exact hdiv.trans_eq (by ring)
  let s : ℝ := (3 / (1 - κ)) ^ Real.qRatioExponent q * k
  let β : ℝ := Matrix.bcmsv A q s
  let R : ℝ := Real.sqrt (‖ε‖ ^ 2 + 2 * (k : ℝ) ^ blockRatioExponent q * lam)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hk_rpow_ge_one : 1 ≤ (k : ℝ) ^ blockRatioExponent q :=
    Real.one_le_rpow hk1 hexp_pos.le
  have hs_ge_one : 1 ≤ s := by
    have h3 : 1 ≤ 3 / (1 - κ) := (le_div_iff₀ h1κ).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow h3 (Real.qRatioExponent_pos hq).le) hk1
  have : Nonempty (Σ j : α, ι j) := nonempty_sigma_of_ne_zero hx
  have hβ_le_norm : β ≤ ‖A‖ := Matrix.bcmsv_le_opNorm hq A hs_ge_one
  have hq_bound :
      blockLpNorm (xHat - x) q ≤
        (k : ℝ) ^ blockRatioExponent q * ‖A‖ / β ^ 2 * (3 * (κ + 1) / (1 - κ)) * R := by
    have h2_le_coeff :
        2 / β ≤ (k : ℝ) ^ blockRatioExponent q * ‖A‖ / β ^ 2 * (3 * (κ + 1) / (1 - κ)) :=
      two_div_le_mul_opNorm_div_sq hβ hβ_le_norm hk_rpow_ge_one
        ((le_div_iff₀ h1κ).mpr (by linarith))
    by_cases hh : xHat - x = 0
    · rw [hh, blockLpNorm_zero]
      exact mul_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
          (norm_nonneg A)) (sq_nonneg β)) (div_nonneg (by linarith) h1κ.le)) hR_nonneg
    · have hh_supp : blockQRatioSparsity (xHat - x) q ≤ s := by
        rw [blockQRatioSparsity_le_iff hq hh (zero_le_one.trans hs_ge_one),
          ← blockRatioExponent_eq q]
        dsimp only [s]
        rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg (by norm_num) h1κ.le) _)
            (Nat.cast_nonneg k),
          rpow_qRatioExponent_blockRatioExponent hq (div_nonneg (by norm_num) h1κ.le)]
        exact hcone_1
      have hAh : ‖Matrix.toEuclideanLin A (xHat - x)‖ ≤ 2 * R :=
        norm_toEuclideanLin_sub_le_two_mul_sqrt hy
          (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg k) _))
            hlam_pos.le) hres
      have hcone_A : β * blockLpNorm (xHat - x) q ≤ 2 * R :=
        (Matrix.bcmsv_mul_blockLpNorm_le hq A hh hh_supp).trans hAh
      have hq_le_2 : blockLpNorm (xHat - x) q ≤ (2 / β) * R := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
        linarith
      exact hq_le_2.trans (mul_le_mul_of_nonneg_right h2_le_coeff hR_nonneg)
  refine ⟨hq_bound, ?_⟩
  calc blockLpNorm (xHat - x) 1
      ≤ (3 / (1 - κ)) * (k : ℝ) ^ blockRatioExponent q * blockLpNorm (xHat - x) q := hcone_1
    _ ≤ (3 / (1 - κ)) * (k : ℝ) ^ blockRatioExponent q *
          ((k : ℝ) ^ blockRatioExponent q * ‖A‖ / β ^ 2 * (3 * (κ + 1) / (1 - κ)) * R) :=
        mul_le_mul_of_nonneg_left hq_bound
          (mul_nonneg (div_nonneg (by norm_num) h1κ.le) (Real.rpow_nonneg (Nat.cast_nonneg k) _))
    _ = (k : ℝ) ^ (2 * blockRatioExponent q) * ‖A‖ / β ^ 2 * (9 * (κ + 1) / (1 - κ) ^ 2) * R := by
        have hk2 : (k : ℝ) ^ (2 * blockRatioExponent q) =
            (k : ℝ) ^ blockRatioExponent q * (k : ℝ) ^ blockRatioExponent q := by
          rw [two_mul, Real.rpow_add (Nat.cast_pos.mpr hk0)]
        rw [hk2]
        field_simp [hβ.ne', h1κ.ne']
        ring

/-- Unconstrained recovery error bounds for block compressible signals under
`1 < q ≤ ∞`. -/
theorem unconstrained_recovery_compressible
    {A : Matrix m (Σ j : α, ι j) ℝ} {y ε : EuclideanSpace ℝ m} {q : ℝ≥0∞} (hq : 1 < q)
    {x xHat xK : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) {k : ℕ} (hk : 0 < k)
    (hxK : IsBestBlockSparseApprox x xK k)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {lam : ℝ} (hlam : 0 < lam)
    (hβ₁ : 0 < Matrix.bcmsv A q ((3 / (1 - κ)) ^ Real.qRatioExponent q * blockQRatioSparsity x q))
    (hβ₂ : 0 < Matrix.bcmsv A q
      (unconstrainedCompressibleThreshold κ q k x / (1 - κ) ^ Real.qRatioExponent q))
    (hy : y = Matrix.toEuclideanLin A x + ε)
    (hlam_ge :
      max ((1 - κ) / (2 * (κ + 2)) * ‖ε‖ ^ 2 *
          blockQRatioSparsity x q ^ negBlockRatioExponent q)
        (blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ / κ *
          (‖y‖ / Matrix.bcmsv A q
            ((3 / (1 - κ)) ^ Real.qRatioExponent q * blockQRatioSparsity x q))) ≤ lam)
    (hmin : IsUnconstrainedMin A y q lam xHat) :
    blockLpNorm (xHat - x) q ≤
        (κ + 1) * ‖A‖ /
          Matrix.bcmsv A q
            (unconstrainedCompressibleThreshold κ q k x / (1 - κ) ^ Real.qRatioExponent q) ^ 2 *
          (unconstrainedCompressibleThreshold κ q k x ^ blockRatioExponent q / (1 - κ)) *
          Real.sqrt (‖ε‖ ^ 2 + 2 * blockQRatioSparsity x q ^ blockRatioExponent q * lam) +
        (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 ∧
      blockLpNorm (xHat - x) 1 ≤
        (κ + 1) *
          (2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
            blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ)) * ‖A‖ /
          Matrix.bcmsv A q
            (unconstrainedCompressibleThreshold κ q k x / (1 - κ) ^ Real.qRatioExponent q) ^ 2 *
          (unconstrainedCompressibleThreshold κ q k x ^ blockRatioExponent q / (1 - κ)) *
          Real.sqrt (‖ε‖ ^ 2 + 2 * blockQRatioSparsity x q ^ blockRatioExponent q * lam) +
        (4 / (1 - κ) + (blockQRatioSparsity x q / k) ^ blockRatioExponent q / (1 - κ)) *
          blockLpNorm (x - xK) 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
  have hexp_pos : 0 < blockRatioExponent q := blockRatioExponent_pos hq
  have hkq_ge_one : 1 ≤ blockQRatioSparsity x q := one_le_blockQRatioSparsity hx q
  obtain ⟨S, hS, hSc⟩ := exists_finset_card_le_blockRestrict_compl_eq hxK
  obtain ⟨hres, hcone⟩ := unconstrained_cone_and_residual hq hx hkq_ge_one le_rfl hκ0 hκ1 hlam
    hβ₁ hy hlam_ge hmin hS hSc
  let h : EuclideanSpace ℝ (Σ j : α, ι j) := xHat - x
  have hcone_1 :
      blockLpNorm h 1 ≤
        (2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
          blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ)) * blockLpNorm h q +
        (2 / (1 - κ)) * blockLpNorm (x - xK) 1 := by
    have hdiv := div_le_div_of_nonneg_right hcone h1κ.le
    rw [mul_div_cancel_left₀ _ h1κ.ne'] at hdiv
    have hrw :
        ((2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q) *
            blockLpNorm h q + 2 * blockLpNorm (x - xK) 1) / (1 - κ) =
          (2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
            blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ)) * blockLpNorm h q +
          (2 / (1 - κ)) * blockLpNorm (x - xK) 1 := by
      ring
    rwa [hrw] at hdiv
  let B : ℝ := unconstrainedCompressibleThreshold κ q k x
  let s₂ : ℝ := B / (1 - κ) ^ Real.qRatioExponent q
  let β₂ : ℝ := Matrix.bcmsv A q s₂
  let R : ℝ := Real.sqrt (‖ε‖ ^ 2 + 2 * blockQRatioSparsity x q ^ blockRatioExponent q * lam)
  let T : ℝ := (κ + 1) * ‖A‖ / β₂ ^ 2 * (B ^ blockRatioExponent q / (1 - κ)) * R
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hB_rpow :
      B ^ blockRatioExponent q =
        4 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
          blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ) :=
    unconstrainedCompressibleThreshold_rpow hκ1 hq k x
  have hB_ge_4 : 4 ≤ B ^ blockRatioExponent q := by
    rw [hB_rpow]
    have hk_rpow : 1 ≤ (k : ℝ) ^ blockRatioExponent q := Real.one_le_rpow hk1 hexp_pos.le
    have h4_le : 4 ≤ 4 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) :=
      (le_div_iff₀ h1κ).mpr (by nlinarith)
    have hkq_nonneg : 0 ≤ blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ) :=
      div_nonneg (Real.rpow_nonneg (blockQRatioSparsity_nonneg x q) _) h1κ.le
    linarith
  have hs₂_nonneg : 0 ≤ s₂ :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg h1κ.le _)
  have hs₂_rpow : s₂ ^ blockRatioExponent q = B ^ blockRatioExponent q / (1 - κ) := by
    have hB_nonneg : 0 ≤ B := Real.rpow_nonneg (by positivity) _
    dsimp only [s₂]
    rw [Real.div_rpow hB_nonneg (Real.rpow_nonneg h1κ.le _),
      rpow_qRatioExponent_blockRatioExponent hq h1κ.le]
  have hs₂_ge_one : 1 ≤ s₂ := by
    by_contra hs₂_lt
    push Not at hs₂_lt
    have hrpow_le : s₂ ^ blockRatioExponent q ≤ 1 := by
      simpa using Real.rpow_le_rpow hs₂_nonneg hs₂_lt.le hexp_pos.le
    rw [hs₂_rpow, div_le_one h1κ] at hrpow_le
    linarith
  have : Nonempty (Σ j : α, ι j) := nonempty_sigma_of_ne_zero hx
  have hβ₂_le_norm : β₂ ≤ ‖A‖ := Matrix.bcmsv_le_opNorm hq A hs₂_ge_one
  have hq_bound :
      blockLpNorm h q ≤ T + (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 := by
    by_contra hlt
    push Not at hlt
    have htail_nonneg : 0 ≤ (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (blockLpNorm_nonneg _ 1)
    have hT_nonneg : 0 ≤ T :=
      mul_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg (by linarith) (norm_nonneg A)) (sq_nonneg β₂))
          (div_nonneg (by linarith) h1κ.le)) hR_nonneg
    have hh_q_pos : 0 < blockLpNorm h q := by linarith
    have hh_ne : h ≠ 0 := by
      intro h0
      rw [h0, blockLpNorm_zero] at hh_q_pos
      exact lt_irrefl 0 hh_q_pos
    have h2_le_coeff :
        2 / β₂ ≤ (κ + 1) * ‖A‖ / β₂ ^ 2 * (B ^ blockRatioExponent q / (1 - κ)) := by
      have h2_le_B : 2 ≤ B ^ blockRatioExponent q / (1 - κ) := (le_div_iff₀ h1κ).mpr (by linarith)
      exact two_div_le_mul_opNorm_div_sq hβ₂ hβ₂_le_norm (by linarith) h2_le_B
    have hAh : ‖Matrix.toEuclideanLin A h‖ ≤ 2 * R :=
      norm_toEuclideanLin_sub_le_two_mul_sqrt hy
        (mul_nonneg (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (blockQRatioSparsity_nonneg x q) _)) hlam.le) hres
    have hAh_lt : ‖Matrix.toEuclideanLin A h‖ < β₂ * blockLpNorm h q := by
      have h2R_le : 2 * R ≤ β₂ * T := by
        have hmul := mul_le_mul_of_nonneg_right h2_le_coeff hR_nonneg
        have hmul2 := mul_le_mul_of_nonneg_left hmul hβ₂.le
        have hcancel : β₂ * (2 / β₂ * R) = 2 * R := by
          rw [← mul_assoc, mul_div_cancel₀ _ hβ₂.ne']
        rw [hcancel] at hmul2
        simpa [T, mul_assoc] using hmul2
      have hT_lt : β₂ * T < β₂ * blockLpNorm h q :=
        mul_lt_mul_of_pos_left (by linarith) hβ₂
      linarith
    have hs₂_lt : s₂ < blockQRatioSparsity h q := by
      by_contra hle
      push Not at hle
      have hcone_A := Matrix.bcmsv_mul_blockLpNorm_le hq A hh_ne hle
      linarith
    have h1_gt : s₂ ^ blockRatioExponent q * blockLpNorm h q < blockLpNorm h 1 := by
      rw [blockRatioExponent_eq]
      exact (lt_blockQRatioSparsity_iff hq hh_ne hs₂_nonneg).mp hs₂_lt
    have hB_le_s₂ : B ^ blockRatioExponent q ≤ s₂ ^ blockRatioExponent q := by
      rw [hs₂_rpow]
      exact le_div_self (by linarith) h1κ (sub_le_self 1 hκ0.le)
    have hB_gt :
        (4 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
          blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ)) * blockLpNorm h q <
        blockLpNorm h 1 := by
      rw [← hB_rpow]
      exact (mul_le_mul_of_nonneg_right hB_le_s₂ hh_q_pos.le).trans_lt h1_gt
    have hk_q_lt : (k : ℝ) ^ blockRatioExponent q * blockLpNorm h q < blockLpNorm (x - xK) 1 := by
      have hdiff :
          (2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ)) * blockLpNorm h q <
            (2 / (1 - κ)) * blockLpNorm (x - xK) 1 := by
        rw [add_mul] at hB_gt hcone_1
        have h42 :
            4 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) * blockLpNorm h q =
              2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) * blockLpNorm h q +
              2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) * blockLpNorm h q := by
          ring
        linarith
      have hfactor_pos : 0 < 2 / (1 - κ) := div_pos (by norm_num) h1κ
      have hmul :
          (2 / (1 - κ)) * ((k : ℝ) ^ blockRatioExponent q * blockLpNorm h q) <
            (2 / (1 - κ)) * blockLpNorm (x - xK) 1 := by
        have heq :
            (2 / (1 - κ)) * ((k : ℝ) ^ blockRatioExponent q * blockLpNorm h q) =
              (2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ)) * blockLpNorm h q := by ring
        rwa [heq]
      exact lt_of_mul_lt_mul_left hmul hfactor_pos.le
    have hk_rpow_pos : 0 < (k : ℝ) ^ blockRatioExponent q := Real.rpow_pos_of_pos hk_pos _
    have hq_lt_tail :
        blockLpNorm h q < (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 := by
      rw [rpow_negBlockRatioExponent hk_pos.le q, inv_mul_eq_div, lt_div_iff₀' hk_rpow_pos]
      exact hk_q_lt
    linarith
  refine ⟨hq_bound, ?_⟩
  have hcoeff_nonneg :
      0 ≤ 2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
        blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ) :=
    add_nonneg
      (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hk_pos.le _)) h1κ.le)
      (div_nonneg (Real.rpow_nonneg (blockQRatioSparsity_nonneg x q) _) h1κ.le)
  have hmul_q := mul_le_mul_of_nonneg_left hq_bound hcoeff_nonneg
  have h1_bound := hcone_1.trans (add_le_add_left hmul_q _)
  have htail_id :
      (2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
        blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ)) *
        ((k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1) +
        (2 / (1 - κ)) * blockLpNorm (x - xK) 1 =
      (4 / (1 - κ) + (blockQRatioSparsity x q / k) ^ blockRatioExponent q / (1 - κ)) *
        blockLpNorm (x - xK) 1 := by
    have hk_cancel : (k : ℝ) ^ blockRatioExponent q * (k : ℝ) ^ negBlockRatioExponent q = 1 := by
      rw [rpow_negBlockRatioExponent hk_pos.le q,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hk_pos _).ne']
    have hkq_div :
        blockQRatioSparsity x q ^ blockRatioExponent q * (k : ℝ) ^ negBlockRatioExponent q =
          (blockQRatioSparsity x q / k) ^ blockRatioExponent q := by
      rw [rpow_negBlockRatioExponent hk_pos.le q,
        Real.div_rpow (blockQRatioSparsity_nonneg x q) hk_pos.le, div_eq_mul_inv]
    calc (2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
            blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ)) *
            ((k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1) +
            (2 / (1 - κ)) * blockLpNorm (x - xK) 1
        = (2 * ((k : ℝ) ^ blockRatioExponent q * (k : ℝ) ^ negBlockRatioExponent q) / (1 - κ) +
            (blockQRatioSparsity x q ^ blockRatioExponent q *
              (k : ℝ) ^ negBlockRatioExponent q) / (1 - κ) + 2 / (1 - κ)) *
            blockLpNorm (x - xK) 1 := by ring
      _ = (4 / (1 - κ) + (blockQRatioSparsity x q / k) ^ blockRatioExponent q / (1 - κ)) *
            blockLpNorm (x - xK) 1 := by
          rw [hk_cancel, hkq_div]
          ring
  have hmain_id :
      (2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
        blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ)) * T =
      (κ + 1) *
        (2 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
          blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ)) * ‖A‖ / β₂ ^ 2 *
        (B ^ blockRatioExponent q / (1 - κ)) * R := by
    simp only [T]
    ring
  rw [mul_add, hmain_id, add_assoc, htail_id] at h1_bound
  exact h1_bound

end MainTheorems

section JointWitness

/-- Concrete underdetermined `3600 × 3601` compressed-sensing witness demonstrating that all
hypotheses of `unconstrained_recovery_exact` and `unconstrained_recovery_compressible` hold
jointly on a non-degenerate underdetermined system. -/
theorem unconstrainedRecovery_underdetermined_witness :
    let A := Matrix.underdeterminedBlockMatrix 3600 (1 / 60)
    let q : ℝ≥0∞ := 2
    let k : ℕ := 1
    let κ : ℝ := 1 / 2
    let x : EuclideanSpace ℝ (Σ _ : Fin 3601, Fin 1) := WithLp.toLp 2 (Pi.single ⟨0, 0⟩ 1)
    let ε : EuclideanSpace ℝ (Fin 3600) := 0
    let y : EuclideanSpace ℝ (Fin 3600) := Matrix.toEuclideanLin A x + ε
    let lam : ℝ := 1
    let s₁ := (3 / (1 - κ)) ^ Real.qRatioExponent q * k
    let s₂ := unconstrainedCompressibleThreshold κ q k x / (1 - κ) ^ Real.qRatioExponent q
    x ≠ 0 ∧
      blockL0Norm x ≤ k ∧
      IsBestBlockSparseApprox x x k ∧
      0 < Matrix.bcmsv A q s₁ ∧
      0 < Matrix.bcmsv A q ((3 / (1 - κ)) ^ Real.qRatioExponent q * blockQRatioSparsity x q) ∧
      0 < Matrix.bcmsv A q s₂ ∧
      max ((1 - κ) / (2 * (κ + 2)) * ‖ε‖ ^ 2 * (k : ℝ) ^ negBlockRatioExponent q)
        (blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ / κ *
          (‖y‖ / Matrix.bcmsv A q s₁)) < lam ∧
      max ((1 - κ) / (2 * (κ + 2)) * ‖ε‖ ^ 2 *
          blockQRatioSparsity x q ^ negBlockRatioExponent q)
        (blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ / κ *
          (‖y‖ / Matrix.bcmsv A q ((3 / (1 - κ)) ^ Real.qRatioExponent q *
            blockQRatioSparsity x q))) ≤ lam ∧
      IsUnconstrainedMin A y q lam x := by
  intro A q k κ x ε y lam s₁ s₂
  have hq : (1 : ℝ≥0∞) < q := by norm_num [q]
  have hx : x ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Σ _ : Fin 3601, Fin 1) ↦ v.ofLp ⟨0, 0⟩) h
    simp [x] at h0
  have hsupp_sub : blockSupport x ⊆ ({0} : Finset (Fin 3601)) := by
    intro j hj
    rw [mem_blockSupport_iff] at hj
    rw [Finset.mem_singleton]
    by_contra hj0
    apply hj
    ext i
    have hne : (⟨j, i⟩ : Σ _ : Fin 3601, Fin 1) ≠ ⟨0, 0⟩ :=
      fun heq ↦ hj0 (congrArg Sigma.fst heq)
    simp [x, hne]
  have hxk : blockL0Norm x ≤ k := by
    rw [blockL0Norm_def]
    exact (Finset.card_le_card hsupp_sub).trans (by norm_num [k])
  have hxK : IsBestBlockSparseApprox x x k :=
    ⟨hxk, fun v _ ↦ by rw [sub_self, blockLpNorm_zero]; exact blockLpNorm_nonneg _ 1⟩
  have hkq_x : blockQRatioSparsity x q = 1 :=
    le_antisymm ((blockQRatioSparsity_le_blockL0Norm hx q).trans (by exact_mod_cast hxk))
      (one_le_blockQRatioSparsity hx q)
  have hq_exp : Real.qRatioExponent q = 2 := by
    rw [Real.qRatioExponent_of_ne_top (by norm_num [q])]
    norm_num [q]
  have hb_exp : blockRatioExponent q = 1 / 2 := by
    rw [blockRatioExponent_eq]
    norm_num [q]
  have hs₁_eq : s₁ = 36 := by
    simp only [s₁, hq_exp]
    norm_num [k, κ]
  have hs₂_eq : s₂ = 400 := by
    have hB : unconstrainedCompressibleThreshold κ q k x = 100 := by
      rw [unconstrainedCompressibleThreshold_def, hkq_x, hb_exp, hq_exp]
      norm_num [k, κ]
    simp only [s₂, hB, hq_exp]
    norm_num [κ]
  have hβ₁ : 0 < Matrix.bcmsv A q s₁ := by
    rw [hs₁_eq]
    exact Matrix.bcmsv_underdeterminedBlockMatrix_pos (K := 3600) (c := 1 / 60)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hβ₁' : 0 < Matrix.bcmsv A q ((3 / (1 - κ)) ^ Real.qRatioExponent q *
      blockQRatioSparsity x q) := by
    simpa [s₁, hkq_x, k] using hβ₁
  have hβ₂ : 0 < Matrix.bcmsv A q s₂ := by
    rw [hs₂_eq]
    exact Matrix.bcmsv_underdeterminedBlockMatrix_pos (K := 3600) (c := 1 / 60)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hε0 : ‖ε‖ = 0 := by simp [ε]
  have hAε0 : blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ = 0 := by
    simp [ε]
  have hlam1 :
      max ((1 - κ) / (2 * (κ + 2)) * ‖ε‖ ^ 2 * (k : ℝ) ^ negBlockRatioExponent q)
        (blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ / κ *
          (‖y‖ / Matrix.bcmsv A q s₁)) < lam := by
    rw [hε0, hAε0]
    norm_num [lam]
  have hlam2 :
      max ((1 - κ) / (2 * (κ + 2)) * ‖ε‖ ^ 2 *
          blockQRatioSparsity x q ^ negBlockRatioExponent q)
        (blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ / κ *
          (‖y‖ / Matrix.bcmsv A q ((3 / (1 - κ)) ^ Real.qRatioExponent q *
            blockQRatioSparsity x q))) ≤ lam := by
    rw [hε0, hAε0]
    norm_num [lam]
  have hmin : IsUnconstrainedMin A y q lam x := by
    rw [isUnconstrainedMin_iff]
    refine ⟨hx, fun z hz ↦ ?_⟩
    rw [unconstrainedObj_def, unconstrainedObj_def]
    have hyx : y - Matrix.toEuclideanLin A x = 0 := by simp [y, ε]
    have hx_ratio : blockLpNorm x 1 / blockLpNorm x q = 1 := by
      rw [blockLpNorm_one_div_eq_blockQRatioSparsity_rpow hq x, hkq_x, Real.one_rpow]
    have hz_ratio : 1 ≤ blockLpNorm z 1 / blockLpNorm z q := by
      rw [blockLpNorm_one_div_eq_blockQRatioSparsity_rpow hq z]
      exact Real.one_le_rpow (one_le_blockQRatioSparsity hz q) (Real.one_sub_inv_pos hq).le
    have hres_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A z‖ ^ 2 := by positivity
    rw [hyx, hx_ratio]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add, lam, one_mul]
    linarith
  exact ⟨hx, hxk, hxK, hβ₁, hβ₁', hβ₂, hlam1, hlam2, hmin⟩

end JointWitness

end Papers.arxiv_2103_07145
