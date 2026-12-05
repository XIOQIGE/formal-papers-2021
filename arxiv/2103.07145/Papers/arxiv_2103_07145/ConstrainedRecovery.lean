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

/-!
# Recovery Analysis for Constrained Block $q$-Ratio Sparsity Minimization

This module formalizes the exact and stable/robust recovery guarantees for noiseless and
constrained $\ell_{2,1}/\ell_{2,q}$ minimization ($1 < q \le \infty$) via block $q$-ratio
sparsity and $q$-ratio block constrained minimal singular values (BCMSV).

## Main declarations

- `Papers.arxiv_2103_07145.add_ne_zero_of_kernel_qRatioSparsity_gt`,
  `Papers.arxiv_2103_07145.exact_recovery_of_kernel_qRatioSparsity_gt`,
  `Papers.arxiv_2103_07145.exact_recovery_of_lt_sInf_kernel_qRatioSparsity`:
  kernel $q$-ratio sparsity sufficient conditions for unique noiseless recovery.
- `Papers.arxiv_2103_07145.two_mul_blockRatioExponent_eq`,
  `Papers.arxiv_2103_07145.rpow_two_mul_blockRatioExponent`:
  exponent algebraic identities for $2(1 - 1/q)$.
- `Papers.arxiv_2103_07145.constrained_l2_recovery_exact`,
  `Papers.arxiv_2103_07145.constrained_l2Top_recovery_exact`:
  BCMSV-based $\ell_{2,q}$ and $\ell_{2,1}$ reconstruction error bounds for exact block
  $k$-sparse signals under $\ell_2$-bounded and $\ell_{2,\infty}$-bounded measurement noise.
- `Papers.arxiv_2103_07145.isL2TopConstrainedMin_zero_iff_isNoiselessMin`,
  `Papers.arxiv_2103_07145.noiseless_recovery_of_bcmsv_pos`:
  uniqueness of noiseless recovery under positive $q$-ratio BCMSV.
- `Papers.arxiv_2103_07145.constrained_l2_recovery_compressible`,
  `Papers.arxiv_2103_07145.constrained_l2Top_recovery_compressible`:
  stable and robust reconstruction error bounds for general block-compressible signals under
  $\ell_2$-bounded and $\ell_{2,\infty}$-bounded noise.
- `Papers.arxiv_2103_07145.constrainedRecovery_underdetermined_witness`,
  `Papers.arxiv_2103_07145.constrainedRecovery_underdetermined_witness_recovery`,
  `Papers.arxiv_2103_07145.kernel_qRatioSparsity_underdetermined_witness`:
  concrete $225 \times 226$ underdetermined joint non-vacuity witnesses verifying all hypotheses
  and conclusions simultaneously.

## Source correspondence

- `arXiv:2103.07145`
  `Block_sparse_signal_recovery_via_minimizing_block_q-ratio_sparsity.tex`:
  - Section 3 (``): `exact_recovery_of_kernel_qRatioSparsity_gt`,
    `exact_recovery_of_lt_sInf_kernel_qRatioSparsity`.
  - Section 3.1 exact recovery: `constrained_l2_recovery_exact`,
    `constrained_l2Top_recovery_exact`, `noiseless_recovery_of_bcmsv_pos`.
  - Section 3.1 compressible recovery (``, ``, ``,
    ``): `constrained_l2_recovery_compressible`,
    `constrained_l2Top_recovery_compressible`.

## Formalization Notes

None.
-/

@[expose] public section

open EuclideanSpace Filter Finset Real
open scoped ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_07145

/-! ### Exponent and Residual Helpers -/

section Helpers

/-- Exponent identity `2 * blockRatioExponent q = 2 - 2 / q.toReal` for all `q : ℝ≥0∞`. -/
theorem two_mul_blockRatioExponent_eq (q : ℝ≥0∞) :
    2 * blockRatioExponent q = 2 - 2 / q.toReal := by
  rw [blockRatioExponent_eq]
  ring

/-- Power identity `x ^ (2 * blockRatioExponent q) = x ^ (2 - 2 / q.toReal)` for all `x : ℝ` and
`q : ℝ≥0∞`. -/
theorem rpow_two_mul_blockRatioExponent (x : ℝ) (q : ℝ≥0∞) :
    x ^ (2 * blockRatioExponent q) = x ^ (2 - 2 / q.toReal) := by
  rw [two_mul_blockRatioExponent_eq]

private lemma three_rpow_mul_rpow_blockRatioExponent {q : ℝ≥0∞} (hq : 1 < q) (k : ℕ) :
    (3 ^ Real.qRatioExponent q * (k : ℝ)) ^ blockRatioExponent q =
      3 * (k : ℝ) ^ blockRatioExponent q := by
  rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg k),
    ← Real.rpow_mul (by norm_num), qRatioExponent_mul_blockRatioExponent hq, Real.rpow_one]

private lemma exact_cone_l1_le {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)]
    {q : ℝ≥0∞} (hq : 1 < q) {x h : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hx : x ≠ 0) (hxh : x + h ≠ 0) {k : ℕ} (hxk : blockL0Norm x ≤ k)
    (hratio : blockLpNorm (x + h) 1 / blockLpNorm (x + h) q ≤
      blockLpNorm x 1 / blockLpNorm x q) :
    blockLpNorm h 1 ≤ 3 * (k : ℝ) ^ blockRatioExponent q * blockLpNorm h q := by
  classical
  have hSc : blockLpNorm (blockRestrict (blockSupport x)ᶜ x) 1 = blockLpNorm (x - x) 1 := by
    rw [blockRestrict_compl_eq_zero_of_blockSupport_subset Finset.Subset.rfl, sub_self,
      blockLpNorm_zero]
  have hcone := blockLpNorm_sub_le_cone_of_ratio_le hq hx hxh hxk hSc (κ := 0)
    (by simpa only [zero_mul, zero_add] using hratio)
  simp only [sub_zero, one_mul, sub_self, blockLpNorm_zero, mul_zero, add_zero] at hcone
  have hkq : blockQRatioSparsity x q ≤ k :=
    (blockQRatioSparsity_le_blockL0Norm hx q).trans (Nat.cast_le.mpr hxk)
  have hkq_rpow : blockQRatioSparsity x q ^ blockRatioExponent q ≤ (k : ℝ) ^ blockRatioExponent q :=
    Real.rpow_le_rpow (blockQRatioSparsity_nonneg x q) hkq (blockRatioExponent_pos hq).le
  have h0q : 0 ≤ blockLpNorm h q := blockLpNorm_nonneg h q
  calc blockLpNorm h 1
      ≤ (2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q) *
          blockLpNorm h q := hcone
    _ ≤ (2 * (k : ℝ) ^ blockRatioExponent q + (k : ℝ) ^ blockRatioExponent q) *
          blockLpNorm h q := by gcongr
    _ = 3 * (k : ℝ) ^ blockRatioExponent q * blockLpNorm h q := by ring

private lemma exact_bcmsv_mul_blockLpNorm_le {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]
    (A : Matrix m (Σ j : α, ι j) ℝ) {q : ℝ≥0∞} (hq : 1 < q)
    {x h : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) (hxh : x + h ≠ 0)
    {k : ℕ} (hxk : blockL0Norm x ≤ k)
    (hratio : blockLpNorm (x + h) 1 / blockLpNorm (x + h) q ≤
      blockLpNorm x 1 / blockLpNorm x q) :
    Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) * blockLpNorm h q ≤
      ‖Matrix.toEuclideanLin A h‖ := by
  by_cases hh : h = 0
  · subst hh
    rw [blockLpNorm_zero, mul_zero, map_zero, norm_zero]
  · have hl1 := exact_cone_l1_le hq hx hxh hxk hratio
    have h3k_nonneg : 0 ≤ 3 ^ Real.qRatioExponent q * (k : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg k)
    have hsupp : blockQRatioSparsity h q ≤ 3 ^ Real.qRatioExponent q * k := by
      rw [blockQRatioSparsity_le_iff hq hh h3k_nonneg, ← blockRatioExponent_eq q,
        three_rpow_mul_rpow_blockRatioExponent hq k]
      exact hl1
    exact Matrix.bcmsv_mul_blockLpNorm_le hq A hh hsupp

private lemma l2_residual_norm_le {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]
    (A : Matrix m (Σ j : α, ι j) ℝ) {y ε : EuclideanSpace ℝ m}
    (x xHat : EuclideanSpace ℝ (Σ j : α, ι j)) {η : ℝ}
    (hy : y = Matrix.toEuclideanLin A x + ε) (hε : ‖ε‖ ≤ η)
    (hhat : ‖y - Matrix.toEuclideanLin A xHat‖ ≤ η) :
    ‖Matrix.toEuclideanLin A (xHat - x)‖ ≤ 2 * η := by
  have hAh :
      Matrix.toEuclideanLin A (xHat - x) =
        (y - Matrix.toEuclideanLin A x) - (y - Matrix.toEuclideanLin A xHat) := by
    simp only [map_sub]
    abel
  calc ‖Matrix.toEuclideanLin A (xHat - x)‖
      = ‖(y - Matrix.toEuclideanLin A x) - (y - Matrix.toEuclideanLin A xHat)‖ := by rw [hAh]
    _ ≤ ‖y - Matrix.toEuclideanLin A x‖ + ‖y - Matrix.toEuclideanLin A xHat‖ := norm_sub_le _ _
    _ = ‖ε‖ + ‖y - Matrix.toEuclideanLin A xHat‖ := by rw [hy, add_sub_cancel_left]
    _ ≤ η + η := add_le_add hε hhat
    _ = 2 * η := by ring

private lemma l2Top_residual_norm_sq_le {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
    [DecidableEq m] [DecidableEq α] [∀ j, DecidableEq (ι j)]
    (A : Matrix m (Σ j : α, ι j) ℝ) {y ε : EuclideanSpace ℝ m}
    (x xHat : EuclideanSpace ℝ (Σ j : α, ι j)) {μ : ℝ}
    (hy : y = Matrix.toEuclideanLin A x + ε)
    (hε : blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ ≤ μ)
    (hhat : blockLpNorm (Matrix.toEuclideanLin A.transpose (y - Matrix.toEuclideanLin A xHat)) ⊤ ≤
      μ) :
    ‖Matrix.toEuclideanLin A (xHat - x)‖ ^ 2 ≤ 2 * μ * blockLpNorm (xHat - x) 1 := by
  let h := xHat - x
  have hAh :
      Matrix.toEuclideanLin A h =
        (y - Matrix.toEuclideanLin A x) - (y - Matrix.toEuclideanLin A xHat) := by
    simp only [h, map_sub]
    abel
  let u := Matrix.toEuclideanLin A.transpose ε
  let v := Matrix.toEuclideanLin A.transpose (y - Matrix.toEuclideanLin A xHat)
  have hAtAh :
      Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A h) = u - v := by
    dsimp only [u, v]
    rw [hAh, map_sub, hy, add_sub_cancel_left]
  have htop :
      blockLpNorm (Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A h)) ⊤ ≤ 2 * μ := by
    rw [hAtAh, sub_eq_add_neg]
    calc blockLpNorm (u + -v) ⊤
        ≤ blockLpNorm u ⊤ + blockLpNorm (-v) ⊤ := blockLpNorm_add_le le_top _ _
      _ = blockLpNorm u ⊤ + blockLpNorm v ⊤ := by rw [blockLpNorm_neg]
      _ ≤ μ + μ := add_le_add hε hhat
      _ = 2 * μ := by ring
  calc ‖Matrix.toEuclideanLin A h‖ ^ 2
      = inner ℝ (Matrix.toEuclideanLin A h) (Matrix.toEuclideanLin A h) :=
        (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ h (Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A h)) := by
        rw [Matrix.inner_toEuclideanLin_eq_inner_transpose A (Matrix.toEuclideanLin A h) h,
          real_inner_comm]
    _ ≤ blockLpNorm h 1 *
          blockLpNorm (Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A h)) ⊤ :=
        inner_le_blockLpNorm_one_mul_top h _
    _ ≤ blockLpNorm h 1 * (2 * μ) :=
        mul_le_mul_of_nonneg_left htop (blockLpNorm_nonneg h 1)
    _ = 2 * μ * blockLpNorm h 1 := by ring

private lemma isL2ConstrainedMin_ratio_le {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]
    {A : Matrix m (Σ j : α, ι j) ℝ} {y ε : EuclideanSpace ℝ m} {q : ℝ≥0∞} {η : ℝ}
    {x xHat : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0)
    (hy : y = Matrix.toEuclideanLin A x + ε) (hε : ‖ε‖ ≤ η)
    (hmin : IsL2ConstrainedMin A y q η xHat) :
    blockLpNorm xHat 1 / blockLpNorm xHat q ≤ blockLpNorm x 1 / blockLpNorm x q :=
  hmin.2.2 x hx (by rwa [hy, add_sub_cancel_left])

private lemma isL2TopConstrainedMin_ratio_le {m α : Type*} {ι : α → Type*}
    [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
    [DecidableEq m] [DecidableEq α] [∀ j, DecidableEq (ι j)]
    {A : Matrix m (Σ j : α, ι j) ℝ} {y ε : EuclideanSpace ℝ m} {q : ℝ≥0∞} {μ : ℝ}
    {x xHat : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0)
    (hy : y = Matrix.toEuclideanLin A x + ε)
    (hε : blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ ≤ μ)
    (hmin : IsL2TopConstrainedMin A y q μ xHat) :
    blockLpNorm xHat 1 / blockLpNorm xHat q ≤ blockLpNorm x 1 / blockLpNorm x q :=
  hmin.2.2 x hx (by rwa [hy, add_sub_cancel_left])

private lemma compressible_cone_le {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)]
    {q : ℝ≥0∞} (hq : 1 < q) {k : ℕ} {x xK h : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hx : x ≠ 0) (hxh : x + h ≠ 0) (hxK : IsBestBlockSparseApprox x xK k)
    (hratio : blockLpNorm (x + h) 1 / blockLpNorm (x + h) q ≤
      blockLpNorm x 1 / blockLpNorm x q) :
    blockLpNorm h 1 ≤
      (2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q) *
        blockLpNorm h q + 2 * blockLpNorm (x - xK) 1 := by
  classical
  obtain ⟨S, hS, hSc⟩ := exists_finset_card_le_blockRestrict_compl_eq hxK
  have hcone := blockLpNorm_sub_le_cone_of_ratio_le hq hx hxh hS hSc (κ := 0)
    (by simpa only [zero_mul, zero_add] using hratio)
  simpa only [sub_zero, one_mul] using hcone

private lemma compressible_l1_of_lq_le {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)] {q : ℝ≥0∞} {k : ℕ} (hk : 0 < k)
    (x xK h : EuclideanSpace ℝ (Σ j : α, ι j)) (E : ℝ)
    (hcone : blockLpNorm h 1 ≤
      (2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q) *
        blockLpNorm h q + 2 * blockLpNorm (x - xK) 1)
    (hlq : blockLpNorm h q ≤ E + (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1) :
    blockLpNorm h 1 ≤
      (2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q) * E +
        (4 + (blockQRatioSparsity x q / k) ^ blockRatioExponent q) * blockLpNorm (x - xK) 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkr_pos : 0 < (k : ℝ) ^ blockRatioExponent q := Real.rpow_pos_of_pos hk_pos _
  have hcoeff_nonneg :
      0 ≤ 2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q :=
    add_nonneg (mul_nonneg (by norm_num) hkr_pos.le)
      (Real.rpow_nonneg (blockQRatioSparsity_nonneg x q) _)
  have hcancel : (k : ℝ) ^ blockRatioExponent q * (k : ℝ) ^ negBlockRatioExponent q = 1 := by
    rw [rpow_negBlockRatioExponent hk_pos.le, mul_inv_cancel₀ hkr_pos.ne']
  have hdiv_rpow :
      blockQRatioSparsity x q ^ blockRatioExponent q * (k : ℝ) ^ negBlockRatioExponent q =
        (blockQRatioSparsity x q / k) ^ blockRatioExponent q := by
    rw [rpow_negBlockRatioExponent hk_pos.le, ← div_eq_mul_inv,
      Real.div_rpow (blockQRatioSparsity_nonneg x q) hk_pos.le]
  let c := 2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q
  calc blockLpNorm h 1
      ≤ c * blockLpNorm h q + 2 * blockLpNorm (x - xK) 1 := hcone
    _ ≤ c * (E + (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1) +
          2 * blockLpNorm (x - xK) 1 := by gcongr
    _ = c * E + (2 * ((k : ℝ) ^ blockRatioExponent q * (k : ℝ) ^ negBlockRatioExponent q) +
          blockQRatioSparsity x q ^ blockRatioExponent q * (k : ℝ) ^ negBlockRatioExponent q + 2) *
          blockLpNorm (x - xK) 1 := by simp only [c]; ring
    _ = c * E + (4 + (blockQRatioSparsity x q / k) ^ blockRatioExponent q) *
          blockLpNorm (x - xK) 1 := by
        rw [hcancel, hdiv_rpow]
        ring

private lemma compressible_qRatioSparsity_le_of_lt {α : Type*} {ι : α → Type*}
    [Fintype α] [∀ j, Fintype (ι j)]
    {q : ℝ≥0∞} (hq : 1 < q) {k : ℕ} (hk : 0 < k)
    {x xK h : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) (hxh : x + h ≠ 0)
    (hxK : IsBestBlockSparseApprox x xK k)
    (hratio : blockLpNorm (x + h) 1 / blockLpNorm (x + h) q ≤
      blockLpNorm x 1 / blockLpNorm x q)
    {E : ℝ} (hE : 0 ≤ E)
    (hlt : E + (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 < blockLpNorm h q) :
    h ≠ 0 ∧ 0 < blockLpNorm h q ∧ blockQRatioSparsity h q ≤ compressibleThreshold q k x := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkr_pos : 0 < (k : ℝ) ^ blockRatioExponent q := Real.rpow_pos_of_pos hk_pos _
  have hterm_nonneg : 0 ≤ (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 :=
    mul_nonneg (Real.rpow_nonneg hk_pos.le _) (blockLpNorm_nonneg _ 1)
  have hq_pos : 0 < blockLpNorm h q := by linarith
  have hh_ne : h ≠ 0 := (blockLpNorm_pos_iff (zero_lt_one.trans hq) h).mp hq_pos
  have htail_lt : (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 < blockLpNorm h q := by
    linarith
  have htail_mul : blockLpNorm (x - xK) 1 < (k : ℝ) ^ blockRatioExponent q * blockLpNorm h q := by
    have hmul := mul_lt_mul_of_pos_left htail_lt hkr_pos
    rw [← mul_assoc, rpow_negBlockRatioExponent hk_pos.le,
      mul_inv_cancel₀ hkr_pos.ne', one_mul] at hmul
    exact hmul
  have hcone := compressible_cone_le hq hx hxh hxK hratio
  have hl1_lt : blockLpNorm h 1 ≤ compressibleThreshold q k x ^ blockRatioExponent q *
      blockLpNorm h q := by
    rw [compressibleThreshold_rpow hq k x]
    linarith
  have hsupp : blockQRatioSparsity h q ≤ compressibleThreshold q k x := by
    rw [blockQRatioSparsity_le_iff hq hh_ne (compressibleThreshold_nonneg q k x),
      ← blockRatioExponent_eq q]
    exact hl1_lt
  exact ⟨hh_ne, hq_pos, hsupp⟩

end Helpers

/-! ### Kernel Condition for Exact Noiseless Recovery -/

section KernelCondition

variable {m α : Type*} {ι : α → Type*}
  [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Under the kernel $q$-ratio sparsity condition, `x + h ≠ 0` holds automatically for every
nonzero `h ∈ ker A` whenever `x ≠ 0` and `‖x‖_{2,0} ≤ k`. -/
theorem add_ne_zero_of_kernel_qRatioSparsity_gt
    {A : Matrix m (Σ j : α, ι j) ℝ} {q : ℝ≥0∞} (hq : 1 < q)
    {k : ℕ} {x h : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hx : x ≠ 0) (hxk : blockL0Norm x ≤ k)
    (hker : ∀ w ∈ LinearMap.ker (Matrix.toEuclideanLin A), w ≠ 0 →
      (k : ℝ) < 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity w q)
    (hh_ker : h ∈ LinearMap.ker (Matrix.toEuclideanLin A)) (hh0 : h ≠ 0) :
    x + h ≠ 0 := by
  intro hxh0
  have hh_eq : h = -x := eq_neg_of_add_eq_zero_right hxh0
  have hkq_le : blockQRatioSparsity h q ≤ k := by
    rw [hh_eq, blockQRatioSparsity_neg]
    exact (blockQRatioSparsity_le_blockL0Norm hx q).trans (Nat.cast_le.mpr hxk)
  have hexp_neg : -Real.qRatioExponent q < 0 := neg_lt_zero.mpr (Real.qRatioExponent_pos hq)
  have hpow_le : (3 : ℝ) ^ (-Real.qRatioExponent q) ≤ 1 := by
    simpa using (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hexp_neg).le
  have hscaled : 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q ≤ k := by
    calc 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q
        ≤ 1 * blockQRatioSparsity h q :=
          mul_le_mul_of_nonneg_right hpow_le (blockQRatioSparsity_nonneg h q)
      _ = blockQRatioSparsity h q := one_mul _
      _ ≤ k := hkq_le
  exact absurd (hker h hh_ker hh0) (not_lt.mpr hscaled)

/-- Kernel $q$-ratio sparsity sufficient condition for exact noiseless recovery: if `1 < q`,
`x ≠ 0`, `‖x‖_{2,0} ≤ k`, and `k < 3 ^ (-q / (q - 1)) * k_q(h)` for every nonzero `h ∈ ker A`,
then `x` is the unique global minimizer of the noiseless $\ell_{2,1}/\ell_{2,q}$ model. -/
theorem exact_recovery_of_kernel_qRatioSparsity_gt
    {A : Matrix m (Σ j : α, ι j) ℝ} {q : ℝ≥0∞} (hq : 1 < q)
    {k : ℕ} {x : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hx : x ≠ 0) (hxk : blockL0Norm x ≤ k)
    (hker : ∀ h ∈ LinearMap.ker (Matrix.toEuclideanLin A), h ≠ 0 →
      (k : ℝ) < 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q) :
    IsUniqueNoiselessMin A q x x := by
  rw [isUniqueNoiselessMin_self_iff_blockNullSpaceProp A q hx, blockNullSpaceProp_iff]
  intro h hker_mem hh0 hxh0
  by_contra! hle
  have hl1 := exact_cone_l1_le hq hx hxh0 hxk hle
  have h3k_nonneg : 0 ≤ 3 ^ Real.qRatioExponent q * (k : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg k)
  have hsupp : blockQRatioSparsity h q ≤ 3 ^ Real.qRatioExponent q * k := by
    rw [blockQRatioSparsity_le_iff hq hh0 h3k_nonneg, ← blockRatioExponent_eq q,
      three_rpow_mul_rpow_blockRatioExponent hq k]
    exact hl1
  have hscaled : 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q ≤ k := by
    calc 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q
        ≤ 3 ^ (-Real.qRatioExponent q) * (3 ^ Real.qRatioExponent q * k) :=
          mul_le_mul_of_nonneg_left hsupp (Real.rpow_nonneg (by norm_num) _)
      _ = (3 ^ (-Real.qRatioExponent q) * 3 ^ Real.qRatioExponent q) * k := by ring
      _ = (k : ℝ) := by
          rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
  exact absurd (hker h hker_mem hh0) (not_lt.mpr hscaled)

/-- Infimum form of the kernel $q$-ratio sparsity sufficient condition for exact noiseless
recovery when `ker A` is nontrivial. -/
theorem exact_recovery_of_lt_sInf_kernel_qRatioSparsity
    {A : Matrix m (Σ j : α, ι j) ℝ} {q : ℝ≥0∞} (hq : 1 < q)
    {k : ℕ} {x : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hx : x ≠ 0) (hxk : blockL0Norm x ≤ k)
    (hne : ∃ h₀ ∈ LinearMap.ker (Matrix.toEuclideanLin A), h₀ ≠ 0)
    (hsInf : (k : ℝ) < sInf {r : ℝ | ∃ h ∈ LinearMap.ker (Matrix.toEuclideanLin A),
      h ≠ 0 ∧ r = 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q}) :
    IsUniqueNoiselessMin A q x x := by
  let S : Set ℝ := {r : ℝ | ∃ h ∈ LinearMap.ker (Matrix.toEuclideanLin A),
    h ≠ 0 ∧ r = 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q}
  have hbdd : BddBelow S :=
    ⟨0, fun _ ⟨h, _, _, hr⟩ ↦
      hr ▸ mul_nonneg (Real.rpow_nonneg (by norm_num) _) (blockQRatioSparsity_nonneg h q)⟩
  obtain ⟨h₀, hh₀_ker, hh₀_ne⟩ := hne
  have hS_ne : S.Nonempty := ⟨_, h₀, hh₀_ker, hh₀_ne, rfl⟩
  have hle : ∀ r ∈ S, sInf S ≤ r := (le_csInf_iff hbdd hS_ne).mp le_rfl
  refine exact_recovery_of_kernel_qRatioSparsity_gt hq hx hxk fun h hker_mem hh0 ↦ ?_
  exact lt_of_lt_of_le hsInf (hle _ ⟨h, hker_mem, hh0, rfl⟩)

end KernelCondition

/-! ### Exact Block Sparse Constrained Recovery and Noiseless Uniqueness -/

section ExactConstrained

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Reconstruction error bounds for exact block `k`-sparse signals in the $\ell_2$-constrained
$\ell_{2,1}/\ell_{2,q}$ model (`1 < q ≤ ∞`) under positive $q$-ratio BCMSV. -/
theorem constrained_l2_recovery_exact
    {A : Matrix m (Σ j : α, ι j) ℝ} {y : EuclideanSpace ℝ m} {q : ℝ≥0∞} (hq : 1 < q)
    {k : ℕ} {x xHat : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hx : x ≠ 0) (hxk : blockL0Norm x ≤ k)
    (hbcmsv : 0 < Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k))
    {ε : EuclideanSpace ℝ m} {η : ℝ}
    (hy : y = Matrix.toEuclideanLin A x + ε) (hε : ‖ε‖ ≤ η)
    (hmin : IsL2ConstrainedMin A y q η xHat) :
    blockLpNorm (xHat - x) q ≤
        2 * η / Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) ∧
      blockLpNorm (xHat - x) 1 ≤
        6 * (k : ℝ) ^ blockRatioExponent q * η /
          Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) := by
  let h := xHat - x
  have hxh : x + h = xHat := add_sub_cancel x xHat
  have hxh_ne : x + h ≠ 0 := hxh ▸ hmin.1
  have hratio := isL2ConstrainedMin_ratio_le hx hy hε hmin
  rw [← hxh] at hratio
  have hl1 := exact_cone_l1_le hq hx hxh_ne hxk hratio
  have hcone := exact_bcmsv_mul_blockLpNorm_le A hq hx hxh_ne hxk hratio
  have hAh := l2_residual_norm_le A x xHat hy hε hmin.2.1
  have hlq : blockLpNorm h q ≤ 2 * η / Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) := by
    rw [le_div_iff₀ hbcmsv, mul_comm]
    exact hcone.trans hAh
  refine ⟨hlq, ?_⟩
  calc blockLpNorm h 1
      ≤ 3 * (k : ℝ) ^ blockRatioExponent q * blockLpNorm h q := hl1
    _ ≤ 3 * (k : ℝ) ^ blockRatioExponent q *
          (2 * η / Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k)) := by
        gcongr
    _ = 6 * (k : ℝ) ^ blockRatioExponent q * η /
          Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) := by ring

/-- Exact noiseless recovery via positive $q$-ratio BCMSV: if `1 < q`, `x ≠ 0`, `‖x‖_{2,0} ≤ k`,
and `0 < β_{q, 3^(q/(q-1)) k}(A)`, then `x` is the unique global minimizer of the noiseless
$\ell_{2,1}/\ell_{2,q}$ model. -/
theorem noiseless_recovery_of_bcmsv_pos
    {A : Matrix m (Σ j : α, ι j) ℝ} {q : ℝ≥0∞} (hq : 1 < q)
    {k : ℕ} {x : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hx : x ≠ 0) (hxk : blockL0Norm x ≤ k)
    (hbcmsv : 0 < Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k)) :
    IsUniqueNoiselessMin A q x x := by
  refine ⟨hx, rfl, fun z hz0 hAz hzx ↦ ?_⟩
  by_contra! hle
  let h := z - x
  have hxh : x + h = z := add_sub_cancel x z
  have hxh_ne : x + h ≠ 0 := hxh ▸ hz0
  rw [← hxh] at hle
  have hcone := exact_bcmsv_mul_blockLpNorm_le A hq hx hxh_ne hxk hle
  have hAh0 : Matrix.toEuclideanLin A h = 0 := by
    simp only [h, map_sub, hAz, sub_self]
  rw [hAh0, norm_zero] at hcone
  have hq_nonneg : 0 ≤ blockLpNorm h q := blockLpNorm_nonneg h q
  have hq0 : blockLpNorm h q = 0 := by nlinarith
  have hh0 : h = 0 := (blockLpNorm_eq_zero_iff (zero_lt_one.trans hq) h).mp hq0
  exact hzx (sub_eq_zero.mp hh0)

end ExactConstrained

section ExactL2TopConstrained

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
  [DecidableEq m] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Noiseless recovery with `μ = 0` in `IsL2TopConstrainedMin` coincides with
`IsNoiselessMin`. -/
theorem isL2TopConstrainedMin_zero_iff_isNoiselessMin (A : Matrix m (Σ j : α, ι j) ℝ)
    (q : ℝ≥0∞) (x xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2TopConstrainedMin A (Matrix.toEuclideanLin A x) q 0 xHat ↔
      IsNoiselessMin A q x xHat := by
  have hfeas : ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
      blockLpNorm (Matrix.toEuclideanLin A.transpose
        (Matrix.toEuclideanLin A x - Matrix.toEuclideanLin A z)) ⊤ ≤ 0 ↔
      Matrix.toEuclideanLin A z = Matrix.toEuclideanLin A x := fun z ↦ by
    constructor
    · intro hle
      have h0 :
          blockLpNorm (Matrix.toEuclideanLin A.transpose
            (Matrix.toEuclideanLin A x - Matrix.toEuclideanLin A z)) ⊤ = 0 :=
        le_antisymm hle (blockLpNorm_nonneg _ ⊤)
      rw [blockLpNorm_eq_zero_iff (by simp)] at h0
      have hsq : ‖Matrix.toEuclideanLin A (x - z)‖ ^ 2 = 0 := by
        calc ‖Matrix.toEuclideanLin A (x - z)‖ ^ 2
            = inner ℝ (Matrix.toEuclideanLin A (x - z)) (Matrix.toEuclideanLin A (x - z)) :=
              (real_inner_self_eq_norm_sq _).symm
          _ = inner ℝ (x - z)
                (Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A (x - z))) := by
              rw [Matrix.inner_toEuclideanLin_eq_inner_transpose A
                (Matrix.toEuclideanLin A (x - z)) (x - z), real_inner_comm]
          _ = inner ℝ (x - z) 0 := by rw [map_sub, h0]
          _ = 0 := inner_zero_right _
      have hAz0 : Matrix.toEuclideanLin A (x - z) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [map_sub, sub_eq_zero] at hAz0
      exact hAz0.symm
    · intro hAz
      rw [hAz, sub_self, map_zero, blockLpNorm_zero]
  simp only [isL2TopConstrainedMin_iff, isNoiselessMin_iff, hfeas]

/-- Reconstruction error bounds for exact block `k`-sparse signals in the
$\ell_{2,\infty}$-constrained (Dantzig-selector type) $\ell_{2,1}/\ell_{2,q}$ model
(`1 < q ≤ ∞`) under positive $q$-ratio BCMSV. -/
theorem constrained_l2Top_recovery_exact
    {A : Matrix m (Σ j : α, ι j) ℝ} {y : EuclideanSpace ℝ m} {q : ℝ≥0∞} (hq : 1 < q)
    {k : ℕ} {x xHat : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hx : x ≠ 0) (hxk : blockL0Norm x ≤ k)
    (hbcmsv : 0 < Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k))
    {ε : EuclideanSpace ℝ m} {μ : ℝ}
    (hy : y = Matrix.toEuclideanLin A x + ε)
    (hε : blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ ≤ μ)
    (hmin : IsL2TopConstrainedMin A y q μ xHat) :
    blockLpNorm (xHat - x) q ≤
        6 * (k : ℝ) ^ blockRatioExponent q * μ /
          Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) ^ 2 ∧
      blockLpNorm (xHat - x) 1 ≤
        18 * (k : ℝ) ^ (2 * blockRatioExponent q) * μ /
          Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) ^ 2 := by
  let h := xHat - x
  let β := Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k)
  have hxh : x + h = xHat := add_sub_cancel x xHat
  have hxh_ne : x + h ≠ 0 := hxh ▸ hmin.1
  have hratio := isL2TopConstrainedMin_ratio_le hx hy hε hmin
  rw [← hxh] at hratio
  have hl1 := exact_cone_l1_le hq hx hxh_ne hxk hratio
  have hcone := exact_bcmsv_mul_blockLpNorm_le A hq hx hxh_ne hxk hratio
  have hAh2 := l2Top_residual_norm_sq_le A x xHat hy hε hmin.2.1
  have hμ_nonneg : 0 ≤ μ := (blockLpNorm_nonneg _ ⊤).trans hε
  have hquad : β ^ 2 * blockLpNorm h q ^ 2 ≤
      6 * (k : ℝ) ^ blockRatioExponent q * μ * blockLpNorm h q := by
    calc β ^ 2 * blockLpNorm h q ^ 2
        = (β * blockLpNorm h q) ^ 2 := by ring
      _ ≤ ‖Matrix.toEuclideanLin A h‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hbcmsv.le (blockLpNorm_nonneg h q)) hcone 2
      _ ≤ 2 * μ * blockLpNorm h 1 := hAh2
      _ ≤ 2 * μ * (3 * (k : ℝ) ^ blockRatioExponent q * blockLpNorm h q) := by gcongr
      _ = 6 * (k : ℝ) ^ blockRatioExponent q * μ * blockLpNorm h q := by ring
  have hmul_le : β ^ 2 * blockLpNorm h q ≤ 6 * (k : ℝ) ^ blockRatioExponent q * μ := by
    by_cases hq0 : blockLpNorm h q = 0
    · rw [hq0, mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg k) _)) hμ_nonneg
    · have hq_pos : 0 < blockLpNorm h q :=
        lt_of_le_of_ne (blockLpNorm_nonneg h q) (Ne.symm hq0)
      have hquad' : (β ^ 2 * blockLpNorm h q) * blockLpNorm h q ≤
          (6 * (k : ℝ) ^ blockRatioExponent q * μ) * blockLpNorm h q := by
        linarith
      exact le_of_mul_le_mul_right hquad' hq_pos
  have hlq : blockLpNorm h q ≤ 6 * (k : ℝ) ^ blockRatioExponent q * μ / β ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hbcmsv), mul_comm]
    exact hmul_le
  refine ⟨hlq, ?_⟩
  have hk_sq :
      (k : ℝ) ^ blockRatioExponent q * (k : ℝ) ^ blockRatioExponent q =
        (k : ℝ) ^ (2 * blockRatioExponent q) := by
    rw [← sq, ← Real.rpow_natCast ((k : ℝ) ^ blockRatioExponent q) 2,
      ← Real.rpow_mul (Nat.cast_nonneg k), Nat.cast_ofNat, mul_comm]
  calc blockLpNorm h 1
      ≤ 3 * (k : ℝ) ^ blockRatioExponent q * blockLpNorm h q := hl1
    _ ≤ 3 * (k : ℝ) ^ blockRatioExponent q *
          (6 * (k : ℝ) ^ blockRatioExponent q * μ / β ^ 2) := by gcongr
    _ = 18 * ((k : ℝ) ^ blockRatioExponent q * (k : ℝ) ^ blockRatioExponent q) * μ / β ^ 2 := by
        ring
    _ = 18 * (k : ℝ) ^ (2 * blockRatioExponent q) * μ / β ^ 2 := by rw [hk_sq]

end ExactL2TopConstrained

/-! ### Compressible Block Signal Constrained Recovery -/

section CompressibleConstrained

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Stable and robust reconstruction error bounds for block-compressible signals in the
$\ell_2$-constrained $\ell_{2,1}/\ell_{2,q}$ model (`1 < q ≤ ∞`) under positive $q$-ratio
BCMSV at `compressibleThreshold q k x`. -/
theorem constrained_l2_recovery_compressible
    {A : Matrix m (Σ j : α, ι j) ℝ} {y : EuclideanSpace ℝ m} {q : ℝ≥0∞} (hq : 1 < q)
    {k : ℕ} (hk : 0 < k) {x xK xHat : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hx : x ≠ 0) (hxK : IsBestBlockSparseApprox x xK k)
    (hbcmsv : 0 < Matrix.bcmsv A q (compressibleThreshold q k x))
    {ε : EuclideanSpace ℝ m} {η : ℝ}
    (hy : y = Matrix.toEuclideanLin A x + ε) (hε : ‖ε‖ ≤ η)
    (hmin : IsL2ConstrainedMin A y q η xHat) :
    blockLpNorm (xHat - x) q ≤
        2 * η / Matrix.bcmsv A q (compressibleThreshold q k x) +
          (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 ∧
      blockLpNorm (xHat - x) 1 ≤
        (4 * (k : ℝ) ^ blockRatioExponent q + 2 * blockQRatioSparsity x q ^ blockRatioExponent q) *
            η / Matrix.bcmsv A q (compressibleThreshold q k x) +
          (4 + (blockQRatioSparsity x q / k) ^ blockRatioExponent q) *
            blockLpNorm (x - xK) 1 := by
  let h := xHat - x
  let β := Matrix.bcmsv A q (compressibleThreshold q k x)
  have hxh : x + h = xHat := add_sub_cancel x xHat
  have hxh_ne : x + h ≠ 0 := hxh ▸ hmin.1
  have hratio := isL2ConstrainedMin_ratio_le hx hy hε hmin
  rw [← hxh] at hratio
  have hcone := compressible_cone_le hq hx hxh_ne hxK hratio
  have hAh := l2_residual_norm_le A x xHat hy hε hmin.2.1
  have hη_nonneg : 0 ≤ η := (norm_nonneg ε).trans hε
  have hE_nonneg : 0 ≤ 2 * η / β := div_nonneg (mul_nonneg (by norm_num) hη_nonneg) hbcmsv.le
  have hlq : blockLpNorm h q ≤
      2 * η / β + (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 := by
    by_contra! hlt
    obtain ⟨hh_ne, _, hsupp⟩ :=
      compressible_qRatioSparsity_le_of_lt hq hk hx hxh_ne hxK hratio hE_nonneg hlt
    have hbcmsv_le := Matrix.bcmsv_mul_blockLpNorm_le hq A hh_ne hsupp
    have hlt_main : 2 * η / β < blockLpNorm h q := by
      have hterm : 0 ≤ (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (blockLpNorm_nonneg _ 1)
      linarith
    have hlt_mul : 2 * η < β * blockLpNorm h q := by
      have hmul := mul_lt_mul_of_pos_right hlt_main hbcmsv
      rwa [div_mul_cancel₀ _ hbcmsv.ne', mul_comm (blockLpNorm h q)] at hmul
    linarith
  refine ⟨hlq, ?_⟩
  have hl1 := compressible_l1_of_lq_le hk x xK h (2 * η / β) hcone hlq
  calc blockLpNorm h 1
      ≤ (2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q) *
          (2 * η / β) +
          (4 + (blockQRatioSparsity x q / k) ^ blockRatioExponent q) * blockLpNorm (x - xK) 1 := hl1
    _ = (4 * (k : ℝ) ^ blockRatioExponent q + 2 * blockQRatioSparsity x q ^ blockRatioExponent q) *
          η / β +
          (4 + (blockQRatioSparsity x q / k) ^ blockRatioExponent q) * blockLpNorm (x - xK) 1 := by
        ring

end CompressibleConstrained

section CompressibleL2TopConstrained

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
  [DecidableEq m] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Stable and robust reconstruction error bounds for block-compressible signals in the
$\ell_{2,\infty}$-constrained (Dantzig-selector type) $\ell_{2,1}/\ell_{2,q}$ model
(`1 < q ≤ ∞`) under positive $q$-ratio BCMSV at `compressibleThreshold q k x`. -/
theorem constrained_l2Top_recovery_compressible
    {A : Matrix m (Σ j : α, ι j) ℝ} {y : EuclideanSpace ℝ m} {q : ℝ≥0∞} (hq : 1 < q)
    {k : ℕ} (hk : 0 < k) {x xK xHat : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hx : x ≠ 0) (hxK : IsBestBlockSparseApprox x xK k)
    (hbcmsv : 0 < Matrix.bcmsv A q (compressibleThreshold q k x))
    {ε : EuclideanSpace ℝ m} {μ : ℝ}
    (hy : y = Matrix.toEuclideanLin A x + ε)
    (hε : blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ ≤ μ)
    (hmin : IsL2TopConstrainedMin A y q μ xHat) :
    blockLpNorm (xHat - x) q ≤
        2 * compressibleThreshold q k x ^ blockRatioExponent q * μ /
          Matrix.bcmsv A q (compressibleThreshold q k x) ^ 2 +
          (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 ∧
      blockLpNorm (xHat - x) 1 ≤
        (4 * (k : ℝ) ^ blockRatioExponent q + 2 * blockQRatioSparsity x q ^ blockRatioExponent q) *
            compressibleThreshold q k x ^ blockRatioExponent q * μ /
          Matrix.bcmsv A q (compressibleThreshold q k x) ^ 2 +
          (4 + (blockQRatioSparsity x q / k) ^ blockRatioExponent q) *
            blockLpNorm (x - xK) 1 := by
  let h := xHat - x
  let B := compressibleThreshold q k x
  let β := Matrix.bcmsv A q B
  have hxh : x + h = xHat := add_sub_cancel x xHat
  have hxh_ne : x + h ≠ 0 := hxh ▸ hmin.1
  have hratio := isL2TopConstrainedMin_ratio_le hx hy hε hmin
  rw [← hxh] at hratio
  have hcone := compressible_cone_le hq hx hxh_ne hxK hratio
  have hAh2 := l2Top_residual_norm_sq_le A x xHat hy hε hmin.2.1
  have hμ_nonneg : 0 ≤ μ := (blockLpNorm_nonneg _ ⊤).trans hε
  have hBr_nonneg : 0 ≤ B ^ blockRatioExponent q :=
    Real.rpow_nonneg (compressibleThreshold_nonneg q k x) _
  let E := 2 * B ^ blockRatioExponent q * μ / β ^ 2
  have hE_nonneg : 0 ≤ E :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBr_nonneg) hμ_nonneg) (sq_nonneg β)
  have hlq : blockLpNorm h q ≤
      E + (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 := by
    by_contra! hlt
    obtain ⟨hh_ne, hq_pos, hsupp⟩ :=
      compressible_qRatioSparsity_le_of_lt hq hk hx hxh_ne hxK hratio hE_nonneg hlt
    have hbcmsv_le := Matrix.bcmsv_mul_blockLpNorm_le hq A hh_ne hsupp
    have hl1_le : blockLpNorm h 1 ≤ B ^ blockRatioExponent q * blockLpNorm h q := by
      rw [blockRatioExponent_eq q]
      exact (blockQRatioSparsity_le_iff hq hh_ne (compressibleThreshold_nonneg q k x)).mp hsupp
    have hAh2_bound : ‖Matrix.toEuclideanLin A h‖ ^ 2 ≤
        (2 * B ^ blockRatioExponent q * μ) * blockLpNorm h q := by
      calc ‖Matrix.toEuclideanLin A h‖ ^ 2
          ≤ 2 * μ * blockLpNorm h 1 := hAh2
        _ ≤ 2 * μ * (B ^ blockRatioExponent q * blockLpNorm h q) := by gcongr
        _ = (2 * B ^ blockRatioExponent q * μ) * blockLpNorm h q := by ring
    have hlt_main : E < blockLpNorm h q := by
      have hterm : 0 ≤ (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - xK) 1 :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (blockLpNorm_nonneg _ 1)
      linarith
    have hlt_num : 2 * B ^ blockRatioExponent q * μ < β ^ 2 * blockLpNorm h q := by
      have hmul := mul_lt_mul_of_pos_right hlt_main (sq_pos_of_pos hbcmsv)
      rwa [div_mul_cancel₀ _ (sq_pos_of_pos hbcmsv).ne', mul_comm (blockLpNorm h q)] at hmul
    have hlt_sq : (2 * B ^ blockRatioExponent q * μ) * blockLpNorm h q <
        (β * blockLpNorm h q) ^ 2 := by
      calc (2 * B ^ blockRatioExponent q * μ) * blockLpNorm h q
          < (β ^ 2 * blockLpNorm h q) * blockLpNorm h q :=
            mul_lt_mul_of_pos_right hlt_num hq_pos
        _ = (β * blockLpNorm h q) ^ 2 := by ring
    have hpow_le : (β * blockLpNorm h q) ^ 2 ≤ ‖Matrix.toEuclideanLin A h‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hbcmsv.le hq_pos.le) hbcmsv_le 2
    linarith
  refine ⟨hlq, ?_⟩
  have hl1 := compressible_l1_of_lq_le hk x xK h E hcone hlq
  calc blockLpNorm h 1
      ≤ (2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q) * E +
          (4 + (blockQRatioSparsity x q / k) ^ blockRatioExponent q) * blockLpNorm (x - xK) 1 := hl1
    _ = (4 * (k : ℝ) ^ blockRatioExponent q + 2 * blockQRatioSparsity x q ^ blockRatioExponent q) *
          B ^ blockRatioExponent q * μ / β ^ 2 +
          (4 + (blockQRatioSparsity x q / k) ^ blockRatioExponent q) * blockLpNorm (x - xK) 1 := by
        simp only [E]
        ring

end CompressibleL2TopConstrained

/-! ### Concrete Underdetermined Joint Non-Vacuity Witness -/

section Witness

/-- Concrete $225 \times 226$ underdetermined compressed-sensing witness
(`A = [I_{225} | (1/15) 1]`, `q = 2`, `k = 1`, single-block unit signal `x`, noiseless observation
`y = A x` with `ε = 0`, `η = 0`, `μ = 0`, `xHat = x`) jointly satisfying all hypotheses of the
exact and compressible $\ell_2$-constrained, $\ell_{2,\infty}$-constrained, and noiseless recovery
theorems. -/
theorem constrainedRecovery_underdetermined_witness :
    let A : Matrix (Fin 225) (Σ _ : Fin 226, Fin 1) ℝ :=
      Matrix.underdeterminedBlockMatrix 225 (1 / 15)
    let q : ℝ≥0∞ := 2
    let k : ℕ := 1
    let x : EuclideanSpace ℝ (Σ _ : Fin 226, Fin 1) :=
      WithLp.toLp 2 (Pi.single ⟨0, 0⟩ 1)
    let y : EuclideanSpace ℝ (Fin 225) := Matrix.toEuclideanLin A x
    let ε : EuclideanSpace ℝ (Fin 225) := 0
    let η : ℝ := 0
    let μ : ℝ := 0
    let xHat : EuclideanSpace ℝ (Σ _ : Fin 226, Fin 1) := x
    1 < q ∧
      x ≠ 0 ∧
      0 < k ∧
      blockL0Norm x ≤ k ∧
      IsBestBlockSparseApprox x x k ∧
      0 < Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) ∧
      0 < Matrix.bcmsv A q (compressibleThreshold q k x) ∧
      y = Matrix.toEuclideanLin A x + ε ∧
      ‖ε‖ ≤ η ∧
      IsL2ConstrainedMin A y q η xHat ∧
      blockLpNorm (Matrix.toEuclideanLin A.transpose ε) ⊤ ≤ μ ∧
      IsL2TopConstrainedMin A y q μ xHat := by
  intro A q k x y ε η μ xHat
  let p₀ : Σ _ : Fin 226, Fin 1 := ⟨0, 0⟩
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Σ _ : Fin 226, Fin 1) ↦ z.ofLp p₀) h
    simp [x, p₀] at h0
  have hslice0 : blockSlice x 0 = WithLp.toLp 2 (Pi.single (0 : Fin 1) (1 : ℝ)) := by
    ext i
    fin_cases i
    simp [x]
  have hslice_ne : ∀ j : Fin 226, j ≠ 0 → blockSlice x j = 0 := fun j hj ↦ by
    ext i
    fin_cases i
    have hne : (⟨j, 0⟩ : Σ _ : Fin 226, Fin 1) ≠ p₀ := fun h ↦ hj (congrArg Sigma.fst h)
    change x.ofLp ⟨j, 0⟩ = (0 : ℝ)
    rw [WithLp.ofLp_toLp, Pi.single_eq_of_ne hne]
  have hnorm0 : ‖blockSlice x 0‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [hslice0, EuclideanSpace.norm_sq_eq]
    simp
  have hx_L0 : blockL0Norm x ≤ k := by
    rw [blockL0Norm_def]
    have hsub : blockSupport x ⊆ {0} := fun j hj ↦ by
      rw [mem_blockSupport_iff] at hj
      by_contra h0
      exact hj (hslice_ne j (Finset.notMem_singleton.mp h0))
    exact (Finset.card_le_card hsub).trans (by simp [k])
  have hx_L1 : blockLpNorm x 1 = 1 := by
    rw [blockLpNorm_one_eq_sum, Finset.sum_eq_single 0]
    · exact hnorm0
    · intro j _ hj; simp [hslice_ne j hj]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  have hx_L2 : blockLpNorm x 2 = 1 := by
    rw [blockLpNorm_eq_sum (by norm_num), Finset.sum_eq_single 0]
    · simp [hnorm0]
    · intro j _ hj; simp [hslice_ne j hj]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  have hkq_val : blockQRatioSparsity x 2 = 1 := by
    rw [blockQRatioSparsity_of_one_lt (by norm_num), hx_L1, hx_L2, div_one, Real.one_rpow]
  have hqexp2 : Real.qRatioExponent 2 = 2 := by
    rw [Real.qRatioExponent_of_ne_top (by norm_num)]
    norm_num
  have hbrexp2 : blockRatioExponent 2 = 1 / 2 := by
    rw [blockRatioExponent_eq]
    norm_num
  have h3q_val : (3 : ℝ) ^ Real.qRatioExponent 2 * (1 : ℕ) = 9 := by
    rw [hqexp2]
    norm_num
  have hB_val : compressibleThreshold 2 1 x = 25 := by
    rw [compressibleThreshold_def, hkq_val, hqexp2, hbrexp2]
    norm_num
  have hbcmsv_exact : 0 < Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) := by
    simp only [q, k, h3q_val]
    exact Matrix.bcmsv_underdeterminedBlockMatrix_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hbcmsv_comp : 0 < Matrix.bcmsv A q (compressibleThreshold q k x) := by
    simp only [q, k, hB_val]
    exact Matrix.bcmsv_underdeterminedBlockMatrix_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have huniq : IsUniqueNoiselessMin A q x x :=
    noiseless_recovery_of_bcmsv_pos (by norm_num) hx_ne hx_L0 hbcmsv_exact
  have hl2min : IsL2ConstrainedMin A y q η xHat := by
    simp only [y, η, xHat]
    exact (isL2ConstrainedMin_zero_iff_isNoiselessMin A q x x).mpr huniq.isNoiselessMin
  have hl2Topmin : IsL2TopConstrainedMin A y q μ xHat := by
    simp only [y, μ, xHat]
    exact (isL2TopConstrainedMin_zero_iff_isNoiselessMin A q x x).mpr huniq.isNoiselessMin
  have hxK : IsBestBlockSparseApprox x x k :=
    ⟨hx_L0, fun v _ ↦ by rw [sub_self, blockLpNorm_zero]; exact blockLpNorm_nonneg _ 1⟩
  refine ⟨by norm_num, hx_ne, by norm_num, hx_L0, hxK, hbcmsv_exact, hbcmsv_comp, ?_, ?_,
    hl2min, ?_, hl2Topmin⟩
  · simp [y, ε]
  · simp [ε, η]
  · simp [ε, μ]

/-- Verification that all five recovery guarantees instantiate jointly on
`constrainedRecovery_underdetermined_witness`. -/
theorem constrainedRecovery_underdetermined_witness_recovery :
    let A : Matrix (Fin 225) (Σ _ : Fin 226, Fin 1) ℝ :=
      Matrix.underdeterminedBlockMatrix 225 (1 / 15)
    let q : ℝ≥0∞ := 2
    let k : ℕ := 1
    let x : EuclideanSpace ℝ (Σ _ : Fin 226, Fin 1) :=
      WithLp.toLp 2 (Pi.single ⟨0, 0⟩ 1)
    let η : ℝ := 0
    let μ : ℝ := 0
    let xHat : EuclideanSpace ℝ (Σ _ : Fin 226, Fin 1) := x
    IsUniqueNoiselessMin A q x x ∧
      (blockLpNorm (xHat - x) q ≤ 2 * η / Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) ∧
        blockLpNorm (xHat - x) 1 ≤
          6 * (k : ℝ) ^ blockRatioExponent q * η /
            Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k)) ∧
      (blockLpNorm (xHat - x) q ≤
          6 * (k : ℝ) ^ blockRatioExponent q * μ /
            Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) ^ 2 ∧
        blockLpNorm (xHat - x) 1 ≤
          18 * (k : ℝ) ^ (2 * blockRatioExponent q) * μ /
            Matrix.bcmsv A q (3 ^ Real.qRatioExponent q * k) ^ 2) ∧
      (blockLpNorm (xHat - x) q ≤
          2 * η / Matrix.bcmsv A q (compressibleThreshold q k x) +
            (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - x) 1 ∧
        blockLpNorm (xHat - x) 1 ≤
          (4 * (k : ℝ) ^ blockRatioExponent q +
              2 * blockQRatioSparsity x q ^ blockRatioExponent q) *
              η / Matrix.bcmsv A q (compressibleThreshold q k x) +
            (4 + (blockQRatioSparsity x q / k) ^ blockRatioExponent q) *
              blockLpNorm (x - x) 1) ∧
      (blockLpNorm (xHat - x) q ≤
          2 * compressibleThreshold q k x ^ blockRatioExponent q * μ /
            Matrix.bcmsv A q (compressibleThreshold q k x) ^ 2 +
            (k : ℝ) ^ negBlockRatioExponent q * blockLpNorm (x - x) 1 ∧
        blockLpNorm (xHat - x) 1 ≤
          (4 * (k : ℝ) ^ blockRatioExponent q +
              2 * blockQRatioSparsity x q ^ blockRatioExponent q) *
              compressibleThreshold q k x ^ blockRatioExponent q * μ /
            Matrix.bcmsv A q (compressibleThreshold q k x) ^ 2 +
          (4 + (blockQRatioSparsity x q / k) ^ blockRatioExponent q) *
            blockLpNorm (x - x) 1) := by
  obtain ⟨hq, hx, hk, hxk, hxK, hbcmsv_ex, hbcmsv_comp, hy, hε, hl2, hεTop, hl2Top⟩ :=
    constrainedRecovery_underdetermined_witness
  exact ⟨noiseless_recovery_of_bcmsv_pos hq hx hxk hbcmsv_ex,
    constrained_l2_recovery_exact hq hx hxk hbcmsv_ex hy hε hl2,
    constrained_l2Top_recovery_exact hq hx hxk hbcmsv_ex hy hεTop hl2Top,
    constrained_l2_recovery_compressible hq hk hx hxK hbcmsv_comp hy hε hl2,
    constrained_l2Top_recovery_compressible hq hk hx hxK hbcmsv_comp hy hεTop hl2Top⟩

/-- Verification of the kernel $q$-ratio sparsity sufficient conditions (pointwise and `sInf`)
on the $225 \times 226$ underdetermined matrix `Matrix.underdeterminedBlockMatrix 225 (1 / 15)`
with `q = 2` and `k = 1`, where every nonzero kernel vector has `k_2(h) = 128` and
`3 ^ (-2) * k_2(h) = 128 / 9 > 1`. -/
theorem kernel_qRatioSparsity_underdetermined_witness :
    let A : Matrix (Fin 225) (Σ _ : Fin 226, Fin 1) ℝ :=
      Matrix.underdeterminedBlockMatrix 225 (1 / 15)
    let q : ℝ≥0∞ := 2
    let k : ℕ := 1
    (∃ h₀ ∈ LinearMap.ker (Matrix.toEuclideanLin A), h₀ ≠ 0) ∧
      (∀ h ∈ LinearMap.ker (Matrix.toEuclideanLin A), h ≠ 0 →
        (k : ℝ) < 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q) ∧
      ((k : ℝ) < sInf {r : ℝ | ∃ h ∈ LinearMap.ker (Matrix.toEuclideanLin A),
        h ≠ 0 ∧ r = 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q}) := by
  intro A q k
  let h₀ : EuclideanSpace ℝ (Σ _ : Fin 226, Fin 1) :=
    WithLp.toLp 2 fun p ↦ if p.1.val < 225 then (-1 / 15 : ℝ) else 1
  have hh₀_cast : ∀ i : Fin 225, h₀.ofLp ⟨i.castSucc, 0⟩ = -1 / 15 := fun i ↦
    ite_eq_left i.isLt
  have hh₀_last : h₀.ofLp ⟨Fin.last 225, 0⟩ = 1 :=
    ite_eq_right (t := (-1 / 15 : ℝ)) (lt_irrefl 225)
  have hh₀_ne : h₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg
      (fun z : EuclideanSpace ℝ (Σ _ : Fin 226, Fin 1) ↦ z.ofLp ⟨Fin.last 225, 0⟩) h
    rw [hh₀_last] at h1
    exact one_ne_zero h1
  have hh₀_ker : h₀ ∈ LinearMap.ker (Matrix.toEuclideanLin A) := by
    rw [LinearMap.mem_ker]
    ext i
    rw [Matrix.underdeterminedBlockMatrix_mulVec_apply, hh₀_cast i, hh₀_last]
    change (-1 / 15 : ℝ) + (1 / 15) * 1 = 0
    norm_num
  have hker_smul :
      ∀ h ∈ LinearMap.ker (Matrix.toEuclideanLin A), h = h.ofLp ⟨Fin.last 225, 0⟩ • h₀ := by
    intro h hh
    rw [LinearMap.mem_ker] at hh
    ext ⟨j, i⟩
    fin_cases i
    by_cases hj : j.val < 225
    · have hrow := congrArg (fun z : EuclideanSpace ℝ (Fin 225) ↦ z.ofLp ⟨j.val, hj⟩) hh
      rw [Matrix.underdeterminedBlockMatrix_mulVec_apply] at hrow
      have hj_eq : (⟨j.val, hj⟩ : Fin 225).castSucc = j := Fin.ext rfl
      rw [hj_eq] at hrow
      have h0j : h₀.ofLp ⟨j, 0⟩ = -1 / 15 := ite_eq_left hj
      change h.ofLp ⟨j, 0⟩ = h.ofLp ⟨Fin.last 225, 0⟩ * h₀.ofLp ⟨j, 0⟩
      change h.ofLp ⟨j, 0⟩ + (1 / 15) * h.ofLp ⟨Fin.last 225, 0⟩ = 0 at hrow
      rw [h0j]
      linarith
    · have hj_last : j = Fin.last 225 := Fin.ext (by rw [Fin.val_last]; omega)
      subst hj_last
      change h.ofLp ⟨Fin.last 225, 0⟩ = h.ofLp ⟨Fin.last 225, 0⟩ * h₀.ofLp ⟨Fin.last 225, 0⟩
      rw [hh₀_last, mul_one]
  have hslice_cast : ∀ i : Fin 225, ‖blockSlice h₀ i.castSucc‖ = 1 / 15 := fun i ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Fin.default_eq_zero]
    change ‖h₀.ofLp ⟨i.castSucc, 0⟩‖ ^ 2 = (1 / 15 : ℝ) ^ 2
    rw [hh₀_cast i]
    norm_num
  have hslice_last : ‖blockSlice h₀ (Fin.last 225)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Fin.default_eq_zero]
    change ‖h₀.ofLp ⟨Fin.last 225, 0⟩‖ ^ 2 = 1 ^ 2
    rw [hh₀_last]
    norm_num
  have hh₀_L1 : blockLpNorm h₀ 1 = 16 := by
    rw [blockLpNorm_one_eq_sum, Fin.sum_univ_castSucc]
    simp_rw [hslice_cast, hslice_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hh₀_L2 : blockLpNorm h₀ 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [blockLpNorm_eq_sum (by norm_num), Fin.sum_univ_castSucc]
    simp_rw [hslice_cast, hslice_last, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hq2 : Real.qRatioExponent 2 = 2 := by
    rw [Real.qRatioExponent_of_ne_top (by norm_num)]
    norm_num
  have hh₀_kq : blockQRatioSparsity h₀ 2 = 128 := by
    rw [blockQRatioSparsity_of_one_lt (by norm_num), hh₀_L1, hh₀_L2, hq2,
      Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
    norm_num
  have hconst : ∀ h ∈ LinearMap.ker (Matrix.toEuclideanLin A), h ≠ 0 →
      3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q = 128 / 9 := by
    intro h hh hh0
    have hsmul := hker_smul h hh
    have hc0 : h.ofLp ⟨Fin.last 225, 0⟩ ≠ 0 := fun hc ↦ hh0 (by rw [hsmul, hc, zero_smul])
    have hkq_h : blockQRatioSparsity h q = 128 := by
      simp only [q]
      rw [hsmul, blockQRatioSparsity_smul hc0, hh₀_kq]
    simp only [q, hkq_h, hq2]
    norm_num
  refine ⟨⟨h₀, hh₀_ker, hh₀_ne⟩, fun h hh hh0 ↦ ?_, ?_⟩
  · rw [hconst h hh hh0]
    norm_num [k]
  · have hS_ne : {r : ℝ | ∃ h ∈ LinearMap.ker (Matrix.toEuclideanLin A),
        h ≠ 0 ∧ r = 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q}.Nonempty :=
      ⟨_, h₀, hh₀_ker, hh₀_ne, rfl⟩
    have hle : (128 / 9 : ℝ) ≤ sInf {r : ℝ | ∃ h ∈ LinearMap.ker (Matrix.toEuclideanLin A),
        h ≠ 0 ∧ r = 3 ^ (-Real.qRatioExponent q) * blockQRatioSparsity h q} :=
      le_csInf hS_ne fun r ⟨h, hh, hh0, hr⟩ ↦ by rw [hr, hconst h hh hh0]
    have hk1 : (k : ℝ) = 1 := by norm_num [k]
    linarith

end Witness

end Papers.arxiv_2103_07145
