/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Anthony Man-Cho So,
   "Linear Convergence of a Proximal Alternating Minimization Method with Extrapolation for
   $\ell_1$-Norm Principal Component Analysis", arXiv:2107.07107,
   https://arxiv.org/abs/2107.07107. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07107.LOOCBasic
public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Local Error Bound for Linear Optimization over the Stiefel Manifold

This module formalizes the local error bound for linear optimization over the Stiefel manifold
(`arXiv:2107.07107`, Section 3.1.2 and Appendix A), including Proposition 4 (`prop:blk2-4`),
Lemma 1 (`prop:bound-R(Q)`), Proposition 5 (`prop:blk1`), and Theorem 4 (`lem:EB`).
-/

public section

noncomputable section

open Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace Papers.arxiv_2107_07107

/-! ### 1. Error-Bound Constants and Spectral/Frobenius Block Helpers -/

/-- Minimum squared relative singular-value gap $\min_{i \neq j} (a_{s_i}/a_{s_j} -
a_{s_j}/a_{s_i})^2$ associated with `P` (defaulting to `0` when `P.p = 1`). -/
def minDeltaSq {r : ℕ} (P : SingValPartition r) : ℝ :=
  if hp : 2 ≤ P.p then
    Finset.univ.inf'
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩, Finset.mem_univ _⟩
      fun x : {x : Fin P.p × Fin P.p // x.1 ≠ x.2} ↦
        (P.val x.1.1 / P.val x.1.2 - P.val x.1.2 / P.val x.1.1) ^ 2
  else 0

theorem minDeltaSq_def {r : ℕ} (P : SingValPartition r) :
    minDeltaSq P =
      if hp : 2 ≤ P.p then
        Finset.univ.inf'
          ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩, Finset.mem_univ _⟩
          fun x : {x : Fin P.p × Fin P.p // x.1 ≠ x.2} ↦
            (P.val x.1.1 / P.val x.1.2 - P.val x.1.2 / P.val x.1.1) ^ 2
      else 0 := by rfl

theorem minDeltaSq_eq_zero_of_not_two_le {r : ℕ} {P : SingValPartition r} (hp : ¬ 2 ≤ P.p) :
    minDeltaSq P = 0 := by
  rw [minDeltaSq_def]; simp only [hp, ↓reduceDIte]

theorem minDeltaSq_pos {r : ℕ} {P : SingValPartition r} (hp : 2 ≤ P.p) : 0 < minDeltaSq P := by
  rw [minDeltaSq_def]; simp only [hp, ↓reduceDIte]
  refine (Finset.lt_inf'_iff _).mpr fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
  refine sq_pos_iff.mpr (sub_ne_zero.mpr ?_)
  have hi := P.val_pos i; have hj := P.val_pos j
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hval := P.val_strictAnti hlt
    linarith [(div_lt_one hi).mpr hval, (one_lt_div hj).mpr hval]
  · have hval := P.val_strictAnti hgt
    linarith [(div_lt_one hj).mpr hval, (one_lt_div hi).mpr hval]

theorem minDeltaSq_le {r : ℕ} (P : SingValPartition r) {i j : Fin P.p} (hij : i ≠ j) :
    minDeltaSq P ≤ (P.val i / P.val j - P.val j / P.val i) ^ 2 := by
  have hp : 2 ≤ P.p := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    simp only [ne_eq, Fin.ext_iff] at hij; omega
  rw [minDeltaSq_def]; simp only [hp, ↓reduceDIte]
  exact Finset.inf'_le _
    (Finset.mem_univ (⟨(i, j), hij⟩ : {x : Fin P.p × Fin P.p // x.1 ≠ x.2}))

/-- Error-bound constant $\kappa$ from Theorem 4 (`lem:EB`). -/
def ebKappa {r : ℕ} (P : SingValPartition r) : ℝ :=
  (1 / P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩) *
    Real.sqrt (13 + if 2 ≤ P.p then 6 * (6 * (P.p : ℝ) - 5) * (minDeltaSq P)⁻¹ else 0)

theorem ebKappa_def {r : ℕ} (P : SingValPartition r) :
    ebKappa P =
      (1 / P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩) *
        Real.sqrt (13 + if 2 ≤ P.p then 6 * (6 * (P.p : ℝ) - 5) * (minDeltaSq P)⁻¹ else 0) := by
  rfl

private lemma radicand_nonneg {r : ℕ} (P : SingValPartition r) :
    0 ≤ 13 + if 2 ≤ P.p then 6 * (6 * (P.p : ℝ) - 5) * (minDeltaSq P)⁻¹ else 0 := by
  split_ifs with hp
  · have hP : (2 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp
    have h6 : 0 < 6 * (P.p : ℝ) - 5 := by linarith
    have hmin : 0 < minDeltaSq P := minDeltaSq_pos hp
    positivity
  · norm_num

theorem ebKappa_pos {r : ℕ} (P : SingValPartition r) : 0 < ebKappa P := by
  rw [ebKappa_def]
  have h1 : 0 < 1 / P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ := one_div_pos.mpr P.lastVal_pos
  have h2 : 0 < 13 + if 2 ≤ P.p then 6 * (6 * (P.p : ℝ) - 5) * (minDeltaSq P)⁻¹ else 0 := by
    split_ifs with hp
    · have hP : (2 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp
      have h6 : 0 < 6 * (P.p : ℝ) - 5 := by linarith
      have hmin : 0 < minDeltaSq P := minDeltaSq_pos hp
      positivity
    · norm_num
  exact mul_pos h1 (Real.sqrt_pos.mpr h2)

theorem ebKappa_sq {r : ℕ} (P : SingValPartition r) :
    ebKappa P ^ 2 =
      (1 / P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ ^ 2) *
        (13 + if 2 ≤ P.p then 6 * (6 * (P.p : ℝ) - 5) * (minDeltaSq P)⁻¹ else 0) := by
  rw [ebKappa_def, mul_pow, one_div_pow, Real.sq_sqrt (radicand_nonneg P)]

private lemma lastVal_le_of_matches {r : ℕ} {P : SingValPartition r} {a : Fin r → ℝ}
    (hP : P.Matches a) (k : Fin r) :
    P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ ≤ a k := by
  have hk := P.matches_apply hP (P.indexEquiv.symm k).1 (P.indexEquiv.symm k).2
  simp only [Sigma.eta, Equiv.apply_symm_apply] at hk
  exact hk ▸ P.lastVal_le _

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_sq_sub_transpose {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    ‖B - Bᵀ‖ ^ 2 = 2 * (‖B‖ ^ 2 - ⟪Bᵀ, B⟫_ℝ) := by
  rw [norm_sub_sq_real, Matrix.frobenius_norm_transpose, real_inner_comm B Bᵀ]; ring

private lemma inner_transpose_self_le_norm_sq {n : Type*} [Fintype n] (B : Matrix n n ℝ) :
    ⟪Bᵀ, B⟫_ℝ ≤ ‖B‖ ^ 2 := by
  linarith [sq_nonneg ‖B - Bᵀ‖, frobenius_norm_sq_sub_transpose B]

private lemma norm_sq_add_le_two {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [norm_add_le x y, norm_nonneg x, norm_nonneg y, norm_nonneg (x + y),
    sq_nonneg (‖x‖ - ‖y‖)]

private lemma norm_sq_sub_le_two {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_sq_add_le_two x (-y)

private lemma norm_sq_add_three_le {E : Type*} [SeminormedAddCommGroup E] (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  nlinarith [norm_add_le (x + y) z, norm_add_le x y, norm_nonneg (x + y + z),
    norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, norm_nonneg z,
    sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]

private lemma spectralNorm_submatrix_le {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (Q : Matrix ι κ ℝ) (f : ι' ↪ ι) (g : κ' ↪ κ) :
    Matrix.spectralNorm (Q.submatrix f g) ≤ Matrix.spectralNorm Q := by
  classical
  refine (Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg Q)).mpr fun x ↦ ?_
  let yFun : κ → ℝ := fun k ↦ if h : ∃ b : κ', g b = k then x.ofLp h.choose else 0
  let y : EuclideanSpace ℝ κ := WithLp.toLp 2 yFun
  have hy_apply : ∀ b : κ', yFun (g b) = x.ofLp b := fun b ↦ by
    dsimp only [yFun]
    split_ifs with h
    · exact congrArg x.ofLp (g.injective h.choose_spec)
    · exact absurd ⟨b, rfl⟩ h
  have hy_zero : ∀ k : κ, k ∉ Finset.univ.image g → yFun k = 0 := fun k hk ↦ by
    dsimp only [yFun]
    split_ifs with h
    · exact absurd (Finset.mem_image.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩) hk
    · rfl
  have hy_norm : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))
        (fun k _ hk ↦ by
          change ‖yFun k‖ ^ 2 = 0
          rw [hy_zero k hk, norm_zero, zero_pow two_ne_zero]),
      Finset.sum_image (fun a _ b _ hab ↦ g.injective hab)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change ‖yFun (g b)‖ ^ 2 = ‖x.ofLp b‖ ^ 2
    rw [hy_apply b]
  have hmul : ∀ a : ι', ((Q.submatrix f g).mulVec x.ofLp) a = (Q.mulVec yFun) (f a) := fun a ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))
        (fun k _ hk ↦ by rw [hy_zero k hk, mul_zero]),
      Finset.sum_image (fun b₁ _ b₂ _ hb ↦ g.injective hb)]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hy_apply b]
  have hlin_sq : ‖(Q.submatrix f g).toEuclideanLin x‖ ^ 2 ≤ ‖Q.toEuclideanLin y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ a : ι', ‖(Q.submatrix f g).toEuclideanLin x a‖ ^ 2
        = ∑ a : ι', ‖Q.toEuclideanLin y (f a)‖ ^ 2 := Finset.sum_congr rfl fun a _ ↦ by
            change ‖((Q.submatrix f g).mulVec x.ofLp) a‖ ^ 2 = ‖(Q.mulVec yFun) (f a)‖ ^ 2
            rw [hmul a]
      _ = ∑ i ∈ Finset.univ.image f, ‖Q.toEuclideanLin y i‖ ^ 2 :=
          (Finset.sum_image (f := fun i ↦ ‖Q.toEuclideanLin y i‖ ^ 2)
            (fun a₁ _ a₂ _ ha ↦ f.injective ha)).symm
      _ ≤ ∑ i : ι, ‖Q.toEuclideanLin y i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Matrix.spectralNorm_nonneg Q) (norm_nonneg x))).mp
    (hlin_sq.trans (pow_le_pow_left₀ (norm_nonneg _)
      (hy_norm ▸ Matrix.norm_toEuclideanLin_le_spectralNorm Q y) 2))

private lemma spectralNorm_topLeftBlock_le {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    Matrix.spectralNorm (topLeftBlock hr_d hr_K Q) ≤ Matrix.spectralNorm Q := by
  let f : Fin r ↪ Fin d := ⟨Fin.castLE hr_d, fun _ _ h ↦ Fin.castLE_inj.mp h⟩
  let g : Fin r ↪ Fin K := ⟨Fin.castLE hr_K, fun _ _ h ↦ Fin.castLE_inj.mp h⟩
  rw [show topLeftBlock hr_d hr_K Q = Q.submatrix f g from
    Matrix.ext fun i j ↦ topLeftBlock_apply hr_d hr_K Q i j]
  exact spectralNorm_submatrix_le Q f g

private lemma spectralNorm_topRightBlock_le {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    Matrix.spectralNorm (topRightBlock hr_d hr_K Q) ≤ Matrix.spectralNorm Q := by
  let f : Fin r ↪ Fin d := ⟨Fin.castLE hr_d, fun _ _ h ↦ Fin.castLE_inj.mp h⟩
  let g : Fin (K - r) ↪ Fin K :=
    ⟨fun j ↦ ⟨r + j.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  rw [show topRightBlock hr_d hr_K Q = Q.submatrix f g from
    Matrix.ext fun i j ↦ topRightBlock_apply hr_d hr_K Q i j]
  exact spectralNorm_submatrix_le Q f g

private lemma spectralNorm_botLeftBlock_le {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    Matrix.spectralNorm (botLeftBlock hr_d hr_K Q) ≤ Matrix.spectralNorm Q := by
  let f : Fin (d - r) ↪ Fin d :=
    ⟨fun i ↦ ⟨r + i.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  let g : Fin r ↪ Fin K := ⟨Fin.castLE hr_K, fun _ _ h ↦ Fin.castLE_inj.mp h⟩
  rw [show botLeftBlock hr_d hr_K Q = Q.submatrix f g from
    Matrix.ext fun i j ↦ botLeftBlock_apply hr_d hr_K Q i j]
  exact spectralNorm_submatrix_le Q f g

private lemma spectralNorm_diagSubBlock_le {r : ℕ} (P : SingValPartition r)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) (i j : Fin P.p) :
    Matrix.spectralNorm (diagSubBlock P Q₁ i j) ≤ Matrix.spectralNorm Q₁ := by
  let f : Fin (P.h i) ↪ Fin r := ⟨fun a ↦ P.indexEquiv ⟨i, a⟩, fun a b h ↦ Fin.ext (by
    simpa using congrArg (fun x : (k : Fin P.p) × Fin (P.h k) ↦ x.2.1)
      (P.indexEquiv.injective h))⟩
  let g : Fin (P.h j) ↪ Fin r := ⟨fun b ↦ P.indexEquiv ⟨j, b⟩, fun a b h ↦ Fin.ext (by
    simpa using congrArg (fun x : (k : Fin P.p) × Fin (P.h k) ↦ x.2.1)
      (P.indexEquiv.injective h))⟩
  rw [show diagSubBlock P Q₁ i j = Q₁.submatrix f g from
    Matrix.ext fun a b ↦ diagSubBlock_apply P Q₁ i j a b]
  exact spectralNorm_submatrix_le Q₁ f g

private lemma stiefel_block_eqs {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    (topLeftBlock hr_d hr_K Q)ᵀ * topLeftBlock hr_d hr_K Q +
        (botLeftBlock hr_d hr_K Q)ᵀ * botLeftBlock hr_d hr_K Q = 1 ∧
      (topRightBlock hr_d hr_K Q)ᵀ * topRightBlock hr_d hr_K Q +
        (botRightBlock hr_d hr_K Q)ᵀ * botRightBlock hr_d hr_K Q = 1 := by
  have hQtQ : Qᵀ * Q = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hQ)
  let Q₁ := topLeftBlock hr_d hr_K Q; let Q₂ := topRightBlock hr_d hr_K Q
  let Q₃ := botLeftBlock hr_d hr_K Q; let Q₄ := botRightBlock hr_d hr_K Q
  have hblk :
      blkMatrix hr_K hr_K (Q₁ᵀ * Q₁ + Q₃ᵀ * Q₃) (Q₁ᵀ * Q₂ + Q₃ᵀ * Q₄)
          (Q₂ᵀ * Q₁ + Q₄ᵀ * Q₃) (Q₂ᵀ * Q₂ + Q₄ᵀ * Q₄) = blkMatrix hr_K hr_K 1 0 0 1 := by
    calc _ = (blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄)ᵀ * blkMatrix hr_d hr_K Q₁ Q₂ Q₃ Q₄ := by
          rw [blkMatrix_transpose, blkMatrix_mul]
      _ = Qᵀ * Q := by rw [blkMatrix_blocks hr_d hr_K Q]
      _ = _ := by rw [hQtQ, blkMatrix_one]
  obtain ⟨h11, _, _, h22⟩ := (blkMatrix_inj hr_K hr_K).mp hblk
  exact ⟨h11, h22⟩

private lemma col_block_norm_sq_sum {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K))
    {m : ℕ} (M : Matrix (Fin r) (Fin m) ℝ) :
    ‖topLeftBlock hr_d hr_K Q * M‖ ^ 2 + ‖botLeftBlock hr_d hr_K Q * M‖ ^ 2 = ‖M‖ ^ 2 := by
  have h11 := (stiefel_block_eqs hr_d hr_K hQ).1
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace,
    ← Matrix.trace_add]
  have hexp :
      (topLeftBlock hr_d hr_K Q * M)ᵀ * (topLeftBlock hr_d hr_K Q * M) +
        (botLeftBlock hr_d hr_K Q * M)ᵀ * (botLeftBlock hr_d hr_K Q * M) = Mᵀ * M := by
    calc _ = Mᵀ * ((topLeftBlock hr_d hr_K Q)ᵀ * topLeftBlock hr_d hr_K Q +
          (botLeftBlock hr_d hr_K Q)ᵀ * botLeftBlock hr_d hr_K Q) * M := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
      _ = Mᵀ * M := by rw [h11, Matrix.mul_one]
  rw [hexp]

private lemma norm_stiefelCanonicalGrad_blockDiag_sq {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (a : Fin r → ℝ) {Q : Matrix (Fin d) (Fin K) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    let Q₁ := topLeftBlock hr_d hr_K Q
    let Q₂ := topRightBlock hr_d hr_K Q
    let Q₃ := botLeftBlock hr_d hr_K Q
    let D := Matrix.diagonal a
    ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 =
      ‖D - Q₁ * D * Q₁‖ ^ 2 + ‖Q₃ * D * Q₁‖ ^ 2 + ‖D * Q₂‖ ^ 2 := by
  let Q₁ := topLeftBlock hr_d hr_K Q; let Q₂ := topRightBlock hr_d hr_K Q
  let Q₃ := botLeftBlock hr_d hr_K Q; let D := Matrix.diagonal a
  have hgrad :
      Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a) =
        blkMatrix hr_d hr_K (D - Q₁ * D * Q₁) (-(Q₁ * D * Q₂)) (-(Q₃ * D * Q₁))
          (-(Q₃ * D * Q₂)) := by
    rw [Matrix.stiefelCanonicalGrad_def]
    conv_lhs =>
      rw [← blkMatrix_blocks hr_d hr_K Q, blockDiagA_def, blkMatrix_transpose,
        Matrix.diagonal_transpose]
      simp only [Matrix.transpose_zero, blkMatrix_mul, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add]
      rw [blkMatrix_sub]
    simp only [zero_sub, D, Q₁, Q₂, Q₃]
  rw [hgrad, blkMatrix_norm_sq, norm_neg, norm_neg, norm_neg]
  have h2 := col_block_norm_sq_sum hr_d hr_K hQ (D * Q₂)
  simp only [← Matrix.mul_assoc] at h2 ⊢
  linarith

private lemma frobenius_norm_diagonal_mul_ge {r m : ℕ} {P : SingValPartition r} {a : Fin r → ℝ}
    (hP : P.Matches a) (M : Matrix (Fin r) (Fin m) ℝ) :
    P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ ^ 2 * ‖M‖ ^ 2 ≤
      ‖Matrix.diagonal a * M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.diagonal_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ P.lastVal_pos.le (lastVal_le_of_matches hP i) 2) (sq_nonneg _)

private lemma frobenius_norm_mul_diagonal_ge {m r : ℕ} {P : SingValPartition r} {a : Fin r → ℝ}
    (hP : P.Matches a) (M : Matrix (Fin m) (Fin r) ℝ) :
    P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ ^ 2 * ‖M‖ ^ 2 ≤
      ‖M * Matrix.diagonal a‖ ^ 2 := by
  rw [← Matrix.frobenius_norm_transpose M,
    ← Matrix.frobenius_norm_transpose (M * Matrix.diagonal a),
    Matrix.transpose_mul, Matrix.diagonal_transpose]
  exact frobenius_norm_diagonal_mul_ge hP Mᵀ

private lemma inner_diag_conj_eq {r : ℕ} (a : Fin r → ℝ) (Q₁ : Matrix (Fin r) (Fin r) ℝ) :
    ⟪Matrix.diagonal a, Q₁ * Matrix.diagonal a * Q₁⟫_ℝ =
      ⟪Q₁ᵀ * Matrix.diagonal a, Matrix.diagonal a * Q₁⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

private lemma inner_mul_diag_transpose_eq {r : ℕ} (a : Fin r → ℝ)
    (Q₁ : Matrix (Fin r) (Fin r) ℝ) :
    ⟪Q₁ * Matrix.diagonal a, Matrix.diagonal a * Q₁ᵀ⟫_ℝ =
      ⟪Q₁ᵀ * Matrix.diagonal a, Matrix.diagonal a * Q₁⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.trace_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Q₁]
  simp only [Matrix.mul_assoc]

private lemma canonicalGrad_diag_inner_le {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (a : Fin r → ℝ) {Q : Matrix (Fin d) (Fin K) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    let Q₁ := topLeftBlock hr_d hr_K Q
    let D := Matrix.diagonal a
    ‖D‖ ^ 2 - ⟪Q₁ᵀ * D, D * Q₁⟫_ℝ ≤
      ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
  let Q₁ := topLeftBlock hr_d hr_K Q
  let D := Matrix.diagonal a
  have hR := norm_stiefelCanonicalGrad_blockDiag_sq hr_d hr_K a hQ
  have hsum := col_block_norm_sq_sum hr_d hr_K hQ (D * Q₁)
  simp only [← Matrix.mul_assoc] at hsum
  have h1 : ‖D - Q₁ * D * Q₁‖ ^ 2 + ‖botLeftBlock hr_d hr_K Q * D * Q₁‖ ^ 2 =
      ‖D‖ ^ 2 - 2 * ⟪Q₁ᵀ * D, D * Q₁⟫_ℝ + ‖D * Q₁‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_diag_conj_eq]; linarith [hsum]
  have h2 : ⟪Q₁ᵀ * D, D * Q₁⟫_ℝ ≤ ‖D * Q₁‖ ^ 2 := by
    have := inner_transpose_self_le_norm_sq (D * Q₁)
    rwa [Matrix.transpose_mul, Matrix.diagonal_transpose] at this
  linarith [hR, sq_nonneg ‖D * topRightBlock hr_d hr_K Q‖]

/-! ### 2. Proposition 4 (`prop:blk2-4`): Off-Diagonal and Bottom-Right Block Bounds -/

/-- Proposition 4 (`prop:blk2-4`), Part 1a:
$a_r^2 \|\mathbf{Q}_2\|_F^2 \le \|R(\mathbf{Q})\|_F^2$. -/
theorem lastVal_sq_mul_topRightBlock_sq_le {d K r : ℕ} {P : SingValPartition r}
    (hr_d : r ≤ d) (hr_K : r ≤ K) {a : Fin r → ℝ} (hP : P.Matches a)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ ^ 2 * ‖topRightBlock hr_d hr_K Q‖ ^ 2 ≤
      ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
  have hR := norm_stiefelCanonicalGrad_blockDiag_sq hr_d hr_K a hQ
  have hdiag := frobenius_norm_diagonal_mul_ge hP (topRightBlock hr_d hr_K Q)
  linarith [sq_nonneg ‖Matrix.diagonal a - topLeftBlock hr_d hr_K Q * Matrix.diagonal a *
      topLeftBlock hr_d hr_K Q‖,
    sq_nonneg ‖botLeftBlock hr_d hr_K Q * Matrix.diagonal a * topLeftBlock hr_d hr_K Q‖]

/-- Proposition 4 (`prop:blk2-4`), Part 1b:
$a_r^2 \|\mathbf{Q}_3\|_F^2 \le \|R(\mathbf{Q})\|_F^2$. -/
theorem lastVal_sq_mul_botLeftBlock_sq_le {d K r : ℕ} {P : SingValPartition r}
    (hr_d : r ≤ d) (hr_K : r ≤ K) {a : Fin r → ℝ} (hP : P.Matches a)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ ^ 2 * ‖botLeftBlock hr_d hr_K Q‖ ^ 2 ≤
      ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
  let Q₁ := topLeftBlock hr_d hr_K Q
  let Q₃ := botLeftBlock hr_d hr_K Q
  let D := Matrix.diagonal a
  have h11 := (stiefel_block_eqs hr_d hr_K hQ).1
  have hQ₃D : ‖Q₃ * D‖ ^ 2 = ‖D‖ ^ 2 - ‖Q₁ * D‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace,
      eq_sub_iff_add_eq, ← Matrix.trace_add]
    have hexp : (Q₃ * D)ᵀ * (Q₃ * D) + (Q₁ * D)ᵀ * (Q₁ * D) = Dᵀ * D := by
      calc _ = Dᵀ * (Q₁ᵀ * Q₁ + Q₃ᵀ * Q₃) * D := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
            abel
        _ = Dᵀ * D := by rw [h11, Matrix.mul_one]
    rw [hexp]
  have hinner_le : ⟪Q₁ * D, D * Q₁ᵀ⟫_ℝ ≤ ‖Q₁ * D‖ ^ 2 := by
    have := inner_transpose_self_le_norm_sq (Q₁ * D)
    rwa [real_inner_comm, Matrix.transpose_mul, Matrix.diagonal_transpose] at this
  have hinner_eq := inner_mul_diag_transpose_eq a Q₁
  have hgrad := canonicalGrad_diag_inner_le hr_d hr_K a hQ
  have hge := frobenius_norm_mul_diagonal_ge hP Q₃
  linarith

/-- Proposition 4 (`prop:blk2-4`), Part 2: $\min_{\mathbf{V} \in \mathrm{St}(d-r, K-r)}
\|\mathbf{Q}_4 - \mathbf{V}\|_F^2 \le \|\mathbf{Q}_2\|_F^2$. -/
theorem exists_stiefel_botRightBlock_dist_sq_le {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    ∃ V ∈ Matrix.stiefelMatrixSet (Fin (d - r)) (Fin (K - r)),
      ‖botRightBlock hr_d hr_K Q - V‖ ^ 2 ≤ ‖topRightBlock hr_d hr_K Q‖ ^ 2 := by
  let Q₂ := topRightBlock hr_d hr_K Q; let Q₄ := botRightBlock hr_d hr_K Q
  have hKd : K ≤ d := by
    simpa [Fintype.card_fin] using (Matrix.mem_stiefelMatrixSet_iff.mp hQ).card_le
  have hcard : Fintype.card (Fin (K - r)) ≤ Fintype.card (Fin (d - r)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨U₄, V₄, hU₄, hV₄, hV₄Vt, hQ₄_svd, _⟩ := Matrix.exists_thinSVD_of_card_le hcard Q₄
  let σ : Fin (Fintype.card (Fin (K - r))) → ℝ := fun k ↦ Q₄.toEuclideanLin.singularValues k
  let V := U₄ * V₄ᵀ
  have hV_mem : V ∈ Matrix.stiefelMatrixSet (Fin (d - r)) (Fin (K - r)) :=
    (Matrix.mul_transpose_mem_metricProjSet_stiefelMatrixSet hU₄ hV₄ hV₄Vt
      (fun k ↦ Q₄.toEuclideanLin.singularValues_nonneg k) hQ₄_svd).1
  have hQ₄_norm_sq : ‖Q₄‖ ^ 2 = ∑ k, σ k ^ 2 := by
    rw [hQ₄_svd, hV₄.frobenius_norm_mul_transpose_right, hU₄.frobenius_norm_mul_left_eq,
      frobenius_norm_sq_eq_sum_sq]
    simp [Matrix.diagonal_apply, ite_pow]; rfl
  have htr : Matrix.trace (Vᵀ * Q₄) = ∑ k, σ k := by
    have hprod : Vᵀ * Q₄ = V₄ * Matrix.diagonal σ * V₄ᵀ := by
      rw [hQ₄_svd]
      simp only [V, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U₄ᵀ U₄, Matrix.isOrthonormalCols_iff.mp hU₄, Matrix.one_mul]
    rw [hprod, Matrix.trace_mul_comm (V₄ * Matrix.diagonal σ) V₄ᵀ, ← Matrix.mul_assoc V₄ᵀ V₄,
      Matrix.isOrthonormalCols_iff.mp hV₄, Matrix.one_mul, Matrix.trace_diagonal]
  have hdist_sq : ‖Q₄ - V‖ ^ 2 = ∑ k, (1 - σ k) ^ 2 := by
    rw [Matrix.frobenius_dist_sq_eq_of_stiefelMatrixSet Q₄ hV_mem, hQ₄_norm_sq, htr]
    have hcard_eq :
        (Fintype.card (Fin (K - r)) : ℝ) = ∑ _k : Fin (Fintype.card (Fin (K - r))), 1 := by simp
    rw [hcard_eq]
    simp_rw [sub_sq, one_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hsum_le : ∑ k, (1 - σ k) ^ 2 ≤ ∑ k, (1 - σ k ^ 2) ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : (1 : ℝ) ≤ (1 + σ k) ^ 2 := by
      nlinarith [Q₄.toEuclideanLin.singularValues_nonneg k]
    have h2 : (1 - σ k) ^ 2 * 1 ≤ (1 - σ k) ^ 2 * (1 + σ k) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    nlinarith
  have hQ₄tQ₄ : 1 - Q₄ᵀ * Q₄ = V₄ * Matrix.diagonal (fun k ↦ 1 - σ k ^ 2) * V₄ᵀ := by
    have h1 : (1 : Matrix (Fin (K - r)) (Fin (K - r)) ℝ) = V₄ * Matrix.diagonal 1 * V₄ᵀ := by
      simpa using hV₄Vt.symm
    have h2 : Q₄ᵀ * Q₄ = V₄ * Matrix.diagonal (fun k ↦ σ k ^ 2) * V₄ᵀ := by
      rw [hQ₄_svd]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U₄ᵀ U₄, Matrix.isOrthonormalCols_iff.mp hU₄, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal σ) (Matrix.diagonal σ) V₄ᵀ,
        Matrix.diagonal_mul_diagonal,
        show (fun k ↦ σ k * σ k) = (fun k ↦ σ k ^ 2) from funext fun k ↦ (sq (σ k)).symm]
    rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]; rfl
  have hgram_sq : ‖1 - Q₄ᵀ * Q₄‖ ^ 2 = ∑ k, (1 - σ k ^ 2) ^ 2 := by
    rw [hQ₄tQ₄, hV₄.frobenius_norm_mul_transpose_right, hV₄.frobenius_norm_mul_left_eq,
      frobenius_norm_sq_eq_sum_sq]
    simp [Matrix.diagonal_apply, ite_pow]
  have hQ₂_eq : 1 - Q₄ᵀ * Q₄ = Q₂ᵀ * Q₂ := by
    rw [← (stiefel_block_eqs hr_d hr_K hQ).2]; abel
  have hspec_Q₂ : Matrix.spectralNorm Q₂ ≤ 1 :=
    (spectralNorm_topRightBlock_le hr_d hr_K Q).trans
      ((Matrix.mem_stiefelMatrixSet_iff.mp hQ).spectralNorm_le_one)
  have hprod_le : ‖Q₂ᵀ * Q₂‖ ≤ ‖Q₂‖ := by
    have h1 := Matrix.frobenius_norm_mul_le_spectralNorm_mul Q₂ᵀ Q₂
    rw [Matrix.spectralNorm_transpose] at h1
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hspec_Q₂)
  refine ⟨V, hV_mem, ?_⟩
  rw [hdist_sq]
  exact hsum_le.trans (hgram_sq.symm.trans_le
    (by rw [hQ₂_eq]; exact pow_le_pow_left₀ (norm_nonneg _) hprod_le 2))

/-! ### 3. Lemma 1 (`prop:bound-R(Q)` and Appendix A): Block Bounds -/

private lemma norm_diag_mul_sub_transpose_mul_sq_le {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (a : Fin r → ℝ) {Q : Matrix (Fin d) (Fin K) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    ‖Matrix.diagonal a * topLeftBlock hr_d hr_K Q -
        (topLeftBlock hr_d hr_K Q)ᵀ * Matrix.diagonal a‖ ^ 2 ≤
      ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
  let Q₁ := topLeftBlock hr_d hr_K Q; let D := Matrix.diagonal a
  have hcomm : ‖D * Q₁ - Q₁ᵀ * D‖ ^ 2 = 2 * (‖D * Q₁‖ ^ 2 - ⟪Q₁ᵀ * D, D * Q₁⟫_ℝ) := by
    have := frobenius_norm_sq_sub_transpose (D * Q₁)
    rwa [Matrix.transpose_mul, Matrix.diagonal_transpose] at this
  have hspec : Matrix.spectralNorm Q₁ ≤ 1 :=
    (spectralNorm_topLeftBlock_le hr_d hr_K Q).trans
      ((Matrix.mem_stiefelMatrixSet_iff.mp hQ).spectralNorm_le_one)
  have hD : ‖D * Q₁‖ ^ 2 ≤ ‖D‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    ((Matrix.frobenius_norm_mul_le_mul_spectralNorm D Q₁).trans
      (mul_le_of_le_one_right (norm_nonneg _) hspec)) 2
  have hR := norm_stiefelCanonicalGrad_blockDiag_sq hr_d hr_K a hQ
  have hsum := col_block_norm_sq_sum hr_d hr_K hQ (D * Q₁)
  simp only [← Matrix.mul_assoc] at hsum
  have h1 : ‖D - Q₁ * D * Q₁‖ ^ 2 + ‖botLeftBlock hr_d hr_K Q * D * Q₁‖ ^ 2 =
      ‖D‖ ^ 2 - 2 * ⟪Q₁ᵀ * D, D * Q₁⟫_ℝ + ‖D * Q₁‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_diag_conj_eq]; linarith [hsum]
  linarith [hR, sq_nonneg ‖D * topRightBlock hr_d hr_K Q‖]

private lemma norm_diag_mul_transpose_sub_mul_sq_le {d K r : ℕ} (hr_d : r ≤ d) (hr_K : r ≤ K)
    (a : Fin r → ℝ) {Q : Matrix (Fin d) (Fin K) ℝ}
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    ‖Matrix.diagonal a * (topLeftBlock hr_d hr_K Q)ᵀ -
        topLeftBlock hr_d hr_K Q * Matrix.diagonal a‖ ^ 2 ≤
      2 * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
  let Q₁ := topLeftBlock hr_d hr_K Q; let D := Matrix.diagonal a
  have hcomm : ‖D * Q₁ᵀ - Q₁ * D‖ ^ 2 = 2 * (‖Q₁ * D‖ ^ 2 - ⟪Q₁ * D, D * Q₁ᵀ⟫_ℝ) := by
    have := frobenius_norm_sq_sub_transpose (Q₁ * D)
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, norm_sub_rev] at this
    simpa only [real_inner_comm] using this
  have hspec : Matrix.spectralNorm Q₁ ≤ 1 :=
    (spectralNorm_topLeftBlock_le hr_d hr_K Q).trans
      ((Matrix.mem_stiefelMatrixSet_iff.mp hQ).spectralNorm_le_one)
  have hD : ‖Q₁ * D‖ ^ 2 ≤ ‖D‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
    ((Matrix.frobenius_norm_mul_le_spectralNorm_mul Q₁ D).trans
      (mul_le_of_le_one_left (norm_nonneg _) hspec)) 2
  have hinner_eq := inner_mul_diag_transpose_eq a Q₁
  have hgrad := canonicalGrad_diag_inner_le hr_d hr_K a hQ
  linarith

private lemma diagSubBlock_diag_mul {r : ℕ} {P : SingValPartition r} {a : Fin r → ℝ}
    (hP : P.Matches a) (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin P.p) :
    diagSubBlock P (Matrix.diagonal a * M) i j = P.val i • diagSubBlock P M i j := by
  rw [diagonal_eq_blkDiagonalBlock_of_matches hP, diagSubBlock_mul,
    Finset.sum_eq_single i (fun k _ hki ↦ by
      rw [diagSubBlock_blkDiagonalBlock_ne P _ hki.symm, Matrix.zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    diagSubBlock_blkDiagonalBlock_self, Matrix.smul_mul, Matrix.one_mul]

private lemma diagSubBlock_mul_diag {r : ℕ} {P : SingValPartition r} {a : Fin r → ℝ}
    (hP : P.Matches a) (M : Matrix (Fin r) (Fin r) ℝ) (i j : Fin P.p) :
    diagSubBlock P (M * Matrix.diagonal a) i j = P.val j • diagSubBlock P M i j := by
  rw [diagonal_eq_blkDiagonalBlock_of_matches hP, diagSubBlock_mul,
    Finset.sum_eq_single j (fun k _ hkj ↦ by
      rw [diagSubBlock_blkDiagonalBlock_ne P _ hkj, Matrix.mul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
    diagSubBlock_blkDiagonalBlock_self, Matrix.mul_smul, Matrix.mul_one]

/-- Lemma 1 (`prop:bound-R(Q)`), Part 1: diagonal block symmetry bound
$a_r^2 \sum_{i=1}^p \|\mathbf{Q}_{h_i h_i} - \mathbf{Q}_{h_i h_i}^T\|_F^2 \le
\|R(\mathbf{Q})\|_F^2$. -/
theorem bound_diag_subBlocks {d K r : ℕ} {P : SingValPartition r}
    (hr_d : r ≤ d) (hr_K : r ≤ K) {a : Fin r → ℝ} (hP : P.Matches a)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ ^ 2 *
        ∑ i : Fin P.p,
          ‖diagSubBlock P (topLeftBlock hr_d hr_K Q) i i -
            (diagSubBlock P (topLeftBlock hr_d hr_K Q) i i)ᵀ‖ ^ 2 ≤
      ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
  let Q₁ := topLeftBlock hr_d hr_K Q; let D := Matrix.diagonal a
  let a_r := P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩
  have hdiag_le :
      a_r ^ 2 * ∑ i : Fin P.p, ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2 ≤
        ‖D * Q₁ - Q₁ᵀ * D‖ ^ 2 := by
    rw [norm_sq_eq_sum_diagSubBlock P (D * Q₁ - Q₁ᵀ * D), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j ↦ ‖diagSubBlock P (D * Q₁ - Q₁ᵀ * D) i j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    rw [diagSubBlock_sub, diagSubBlock_diag_mul hP Q₁ i i,
      show diagSubBlock P (Q₁ᵀ * D) i i = P.val i • (diagSubBlock P Q₁ i i)ᵀ by
        rw [diagSubBlock_mul_diag hP Q₁ᵀ i i, diagSubBlock_transpose],
      ← smul_sub, norm_smul, Real.norm_of_nonneg (P.val_pos i).le, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ P.lastVal_pos.le (P.lastVal_le i) 2) (sq_nonneg _)
  exact hdiag_le.trans (norm_diag_mul_sub_transpose_mul_sq_le hr_d hr_K a hQ)

/-- Lemma 1 (`prop:bound-R(Q)`), Part 2: off-diagonal block bound
$a_r^2 \left(\min_{i \neq j} \delta_{ij}^2\right) \sum_{i=1}^p \sum_{j \neq i}
\|\mathbf{Q}_{h_i h_j}\|_F^2 \le 6 \|R(\mathbf{Q})\|_F^2$. -/
theorem bound_offDiag_subBlocks {d K r : ℕ} {P : SingValPartition r}
    (hr_d : r ≤ d) (hr_K : r ≤ K) {a : Fin r → ℝ} (hP : P.Matches a)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ ^ 2 * minDeltaSq P *
        ∑ i : Fin P.p, ∑ j ∈ Finset.univ.erase i,
          ‖diagSubBlock P (topLeftBlock hr_d hr_K Q) i j‖ ^ 2 ≤
      6 * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
  by_cases hp : 2 ≤ P.p
  · let Q₁ := topLeftBlock hr_d hr_K Q; let D := Matrix.diagonal a
    let a_r := P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩
    have ha_r_sq : 0 ≤ a_r ^ 2 := sq_nonneg _
    have hterm : ∀ i : Fin P.p, ∀ j ∈ Finset.univ.erase i,
        a_r ^ 2 * minDeltaSq P * ‖diagSubBlock P Q₁ i j‖ ^ 2 ≤
          2 * (‖diagSubBlock P (D * Q₁ - Q₁ᵀ * D) i j‖ ^ 2 +
            ‖diagSubBlock P (D * Q₁ᵀ - Q₁ * D) i j‖ ^ 2) := fun i j hj ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hi_pos := P.val_pos i; have hj_pos := P.val_pos j
      have hmin := mul_le_mul_of_nonneg_right (minDeltaSq_le P hij)
        (sq_nonneg ‖diagSubBlock P Q₁ i j‖)
      let X := (P.val i / P.val j) • diagSubBlock P Q₁ i j - (diagSubBlock P Q₁ j i)ᵀ
      let Y := (P.val j / P.val i) • diagSubBlock P Q₁ i j - (diagSubBlock P Q₁ j i)ᵀ
      have hδ : (P.val i / P.val j - P.val j / P.val i) ^ 2 * ‖diagSubBlock P Q₁ i j‖ ^ 2 =
          ‖X - Y‖ ^ 2 := by
        rw [show X - Y = (P.val i / P.val j - P.val j / P.val i) • diagSubBlock P Q₁ i j by
            dsimp [X, Y]; rw [sub_smul]; abel,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsub1 : a_r ^ 2 * ‖X‖ ^ 2 ≤ ‖diagSubBlock P (D * Q₁ - Q₁ᵀ * D) i j‖ ^ 2 := by
        have hblk : diagSubBlock P (D * Q₁ - Q₁ᵀ * D) i j = P.val j • X := by
          rw [diagSubBlock_sub, diagSubBlock_diag_mul hP Q₁ i j, diagSubBlock_mul_diag hP Q₁ᵀ i j,
            diagSubBlock_transpose]; dsimp [X]
          rw [smul_sub, smul_smul, mul_div_cancel₀ _ hj_pos.ne']
        rw [hblk, norm_smul, Real.norm_of_nonneg hj_pos.le, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ P.lastVal_pos.le (P.lastVal_le j) 2) (sq_nonneg _)
      have hsub2 : a_r ^ 2 * ‖Y‖ ^ 2 ≤ ‖diagSubBlock P (D * Q₁ᵀ - Q₁ * D) i j‖ ^ 2 := by
        have hblk : diagSubBlock P (D * Q₁ᵀ - Q₁ * D) i j = (-P.val i) • Y := by
          rw [diagSubBlock_sub, diagSubBlock_diag_mul hP Q₁ᵀ i j, diagSubBlock_transpose,
            diagSubBlock_mul_diag hP Q₁ i j]; dsimp [Y]
          rw [neg_smul, smul_sub, smul_smul, mul_div_cancel₀ _ hi_pos.ne']; abel
        rw [hblk, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hi_pos, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ P.lastVal_pos.le (P.lastVal_le i) 2) (sq_nonneg _)
      calc a_r ^ 2 * minDeltaSq P * ‖diagSubBlock P Q₁ i j‖ ^ 2
          = a_r ^ 2 * (minDeltaSq P * ‖diagSubBlock P Q₁ i j‖ ^ 2) := by ring
        _ ≤ a_r ^ 2 * ‖X - Y‖ ^ 2 := mul_le_mul_of_nonneg_left (hmin.trans_eq hδ) ha_r_sq
        _ ≤ 2 * (a_r ^ 2 * ‖X‖ ^ 2 + a_r ^ 2 * ‖Y‖ ^ 2) := by
            linarith [mul_le_mul_of_nonneg_left (norm_sq_sub_le_two X Y) ha_r_sq]
        _ ≤ 2 * (‖diagSubBlock P (D * Q₁ - Q₁ᵀ * D) i j‖ ^ 2 +
            ‖diagSubBlock P (D * Q₁ᵀ - Q₁ * D) i j‖ ^ 2) := by linarith [hsub1, hsub2]
    have hsum_le : a_r ^ 2 * minDeltaSq P *
          ∑ i : Fin P.p, ∑ j ∈ Finset.univ.erase i, ‖diagSubBlock P Q₁ i j‖ ^ 2 ≤
        2 * (‖D * Q₁ - Q₁ᵀ * D‖ ^ 2 + ‖D * Q₁ᵀ - Q₁ * D‖ ^ 2) := by
      rw [Finset.mul_sum]
      have hstep : ∑ i : Fin P.p, ∑ j ∈ Finset.univ.erase i,
            a_r ^ 2 * minDeltaSq P * ‖diagSubBlock P Q₁ i j‖ ^ 2 ≤
          2 * (∑ i : Fin P.p, ∑ j ∈ Finset.univ.erase i,
              ‖diagSubBlock P (D * Q₁ - Q₁ᵀ * D) i j‖ ^ 2 +
            ∑ i : Fin P.p, ∑ j ∈ Finset.univ.erase i,
              ‖diagSubBlock P (D * Q₁ᵀ - Q₁ * D) i j‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj ↦ hterm i j hj
      simp_rw [Finset.mul_sum] at hstep ⊢
      have hle_M : ∀ M : Matrix (Fin r) (Fin r) ℝ,
          ∑ i : Fin P.p, ∑ j ∈ Finset.univ.erase i, ‖diagSubBlock P M i j‖ ^ 2 ≤ ‖M‖ ^ 2 :=
        fun M ↦ by
          rw [norm_sq_eq_sum_diagSubBlock P M]
          exact Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
              fun _ _ _ ↦ sq_nonneg _
      linarith [hle_M (D * Q₁ - Q₁ᵀ * D), hle_M (D * Q₁ᵀ - Q₁ * D)]
    exact hsum_le.trans (by
      linarith [norm_diag_mul_sub_transpose_mul_sq_le hr_d hr_K a hQ,
        norm_diag_mul_transpose_sub_mul_sq_le hr_d hr_K a hQ])
  · rw [minDeltaSq_eq_zero_of_not_two_le hp, mul_zero, zero_mul]; positivity

/-! ### 4. Proposition 5 (`prop:blk1`): Top-Left Block Error Bound -/

private def negCount {m : ℕ} (v : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun a : Fin m ↦ v a = -1).card

private lemma negCount_le {m : ℕ} (v : Fin m → ℝ) : negCount v ≤ m :=
  (Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun a ↦ v a = -1)).trans_eq
    (Fintype.card_fin m)

private lemma exists_perm_sort_pm_one {m : ℕ} (v : Fin m → ℝ) (hv : ∀ a, v a = 1 ∨ v a = -1) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, v (σ i) = if i.1 < negCount v then -1 else 1 := by
  classical
  let k := negCount v; have hk : k ≤ m := negCount_le v
  have hcard_in : Fintype.card {i : Fin m // i.1 < k} = Fintype.card {a : Fin m // v a = -1} := by
    simp only [Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hk]; rfl
  have hcard_out : Fintype.card {i : Fin m // ¬ i.1 < k} =
      Fintype.card {a : Fin m // ¬ v a = -1} := by
    have := Fintype.card_subtype_compl (fun i : Fin m ↦ i.1 < k)
    have := Fintype.card_subtype_compl (fun a : Fin m ↦ v a = -1); omega
  let eIn := Fintype.equivOfCardEq hcard_in; let eOut := Fintype.equivOfCardEq hcard_out
  let σ : Equiv.Perm (Fin m) := (Equiv.sumCompl (fun i : Fin m ↦ i.1 < k)).symm.trans
    ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (fun a : Fin m ↦ v a = -1)))
  refine ⟨σ, fun i ↦ ?_⟩
  by_cases hi : i.1 < k
  · simp only [show i.1 < negCount v from hi, ↓reduceIte, σ, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos (p := fun j : Fin m ↦ j.1 < k) hi,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (eIn ⟨i, hi⟩).2
  · simp only [show ¬ i.1 < negCount v from hi, ↓reduceIte, σ, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_neg (p := fun j : Fin m ↦ j.1 < k) hi,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact (hv (eOut ⟨i, hi⟩).1).resolve_right (eOut ⟨i, hi⟩).2

private lemma permMatrix_mem_orthogonalGroup {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

private lemma permMatrix_mul_diagonal_mul_transpose {m : ℕ} (σ : Equiv.Perm (Fin m))
    (f : Fin m → ℝ) :
    σ.permMatrix ℝ * Matrix.diagonal f * (σ.permMatrix ℝ)ᵀ = Matrix.diagonal (f ∘ σ) := by
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hrow : ∀ x, (σ.permMatrix ℝ) i x = if x = σ i then 1 else 0 := fun x ↦ by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma exists_orthogonal_conj_eigenvaluesInc {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) :
    ∃ U₀ ∈ Matrix.orthogonalGroup (Fin m) ℝ,
      B = U₀ * Matrix.diagonal
        (fun a : Fin m ↦ hB.eigenvaluesInc ((finCongr (Fintype.card_fin m)).symm a)) * U₀ᵀ := by
  let U_eig : Matrix (Fin m) (Fin m) ℝ := hB.eigenvectorUnitary
  have hU_eig : U_eig ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mpr <| by
      simpa only [U_eig, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
        using Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
  have hspec : B = U_eig * Matrix.diagonal hB.eigenvalues * U_eigᵀ := by
    simpa only [U_eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp, Matrix.mul_assoc] using hB.spectral_theorem
  let e₀ : Fin m ≃ Fin (Fintype.card (Fin m)) := (finCongr (Fintype.card_fin m)).symm
  let e₁ : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let τ : Equiv.Perm (Fin m) := e₀.trans (Fin.revPerm.trans e₁)
  refine ⟨U_eig * τ⁻¹.permMatrix ℝ,
    Submonoid.mul_mem _ hU_eig (permMatrix_mem_orthogonalGroup τ⁻¹), ?_⟩
  have hperm : τ⁻¹.permMatrix ℝ * Matrix.diagonal
        (fun a : Fin m ↦ hB.eigenvaluesInc (e₀ a)) * (τ⁻¹.permMatrix ℝ)ᵀ =
      Matrix.diagonal hB.eigenvalues := by
    rw [permMatrix_mul_diagonal_mul_transpose τ⁻¹]
    congr 1; ext a
    have hτ : τ⁻¹ a = e₀.symm (Fin.revPerm.symm (e₁.symm a)) := rfl
    rw [Function.comp_apply, hτ, e₀.apply_symm_apply, Matrix.IsHermitian.eigenvaluesInc_def,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev]; rfl
  calc B = U_eig * Matrix.diagonal hB.eigenvalues * U_eigᵀ := hspec
    _ = U_eig * (τ⁻¹.permMatrix ℝ * Matrix.diagonal
          (fun a : Fin m ↦ hB.eigenvaluesInc (e₀ a)) * (τ⁻¹.permMatrix ℝ)ᵀ) * U_eigᵀ := by
        rw [hperm]
    _ = (U_eig * τ⁻¹.permMatrix ℝ) * Matrix.diagonal
          (fun a : Fin m ↦ hB.eigenvaluesInc ((finCongr (Fintype.card_fin m)).symm a)) *
          (U_eig * τ⁻¹.permMatrix ℝ)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]; rfl

private lemma inner_skew_symm_eq_zero {m : ℕ} {K S : Matrix (Fin m) (Fin m) ℝ}
    (hK : Kᵀ = -K) (hS : Sᵀ = S) : ⟪K, S⟫_ℝ = 0 := by
  have h1 : ⟪K, S⟫_ℝ = -(K * S).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hK, Matrix.neg_mul, Matrix.trace_neg]
  have h2 : ⟪K, S⟫_ℝ = (K * S).trace := by
    rw [real_inner_comm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hS, Matrix.trace_mul_comm]
  linarith

private lemma frobenius_norm_sq_symmetrize_sub_symm {m : ℕ} {M S : Matrix (Fin m) (Fin m) ℝ}
    (hS : Sᵀ = S) :
    ‖M - S‖ ^ 2 = (1 / 4 : ℝ) * ‖M - Mᵀ‖ ^ 2 + ‖(1 / 2 : ℝ) • (M + Mᵀ) - S‖ ^ 2 := by
  let Msym := (1 / 2 : ℝ) • (M + Mᵀ); let Mskew := M - Msym
  have hK : Mskewᵀ = -Mskew := by
    ext i j; simp only [Mskew, Msym, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_transpose, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]; ring
  have hS' : (Msym - S)ᵀ = Msym - S := by
    rw [Matrix.transpose_sub, hS, show Msymᵀ = Msym by
      ext i j; simp only [Msym, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.transpose_transpose, add_comm]]
  have hskew_eq : Mskew = (1 / 2 : ℝ) • (M - Mᵀ) := by
    ext i j; simp only [Mskew, Msym, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]; ring
  rw [show M - S = Mskew + (Msym - S) by simp [Mskew], norm_add_sq_real,
    inner_skew_symm_eq_zero hK hS', mul_zero, add_zero, hskew_eq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), mul_pow,
    show (1 / 2 : ℝ) ^ 2 = (1 / 4 : ℝ) by norm_num]

private lemma frobenius_norm_orth_conj {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    ‖U * M * Uᵀ‖ = ‖M‖ := by
  have hU' : Uᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr <| by
      simpa using (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU
  simpa only [Matrix.transpose_transpose] using frobenius_norm_orthogonal_conj hU' hU' M

private lemma sign_eigenvaluesInc_of_close {m : ℕ} {M B_W : Matrix (Fin m) (Fin m) ℝ}
    {U_W : Matrix (Fin m) (Fin m) ℝ} (hUW : U_W ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {v : Fin m → ℝ} (hv : ∀ b, v b = 1 ∨ v b = -1)
    (hBW_def : B_W = U_W * Matrix.diagonal v * U_Wᵀ)
    (hM_herm : M.IsHermitian) (hBW_herm : B_W.IsHermitian)
    (hlt : ‖M - B_W‖ < 1) (k : Fin (Fintype.card (Fin m))) :
    (k.1 < negCount v → hM_herm.eigenvaluesInc k < 0) ∧
      (¬ k.1 < negCount v → 0 < hM_herm.eigenvaluesInc k) := by
  have hweyl := (abs_eigenvaluesInc_sub_le_spectralNorm hM_herm hBW_herm k).trans_lt
    ((Matrix.spectralNorm_le_frobenius_norm _).trans_lt hlt)
  have heig_BW := eigenvaluesInc_orthogonal_conj_diagonal_of_pm_one hUW hv
    (hBW_def ▸ hBW_herm) k
  change (hBW_def ▸ hBW_herm).eigenvaluesInc k =
    if k.1 < negCount v then -1 else 1 at heig_BW
  have heig_eq : hBW_herm.eigenvaluesInc k = (hBW_def ▸ hBW_herm).eigenvaluesInc k := by
    subst hBW_def; rfl
  rw [heig_eq, heig_BW] at hweyl
  constructor <;> intro hk
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hweyl; linarith [(abs_lt.mp hweyl).2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk] at hweyl; linarith [(abs_lt.mp hweyl).1]

private lemma exists_orth_diag_close_of_sign_match {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM_symm : Mᵀ = M) (hM_herm : M.IsHermitian) {v : Fin m → ℝ} (hv : ∀ b, v b = 1 ∨ v b = -1)
    (hsign : ∀ k : Fin (Fintype.card (Fin m)),
      (k.1 < negCount v → hM_herm.eigenvaluesInc k < 0) ∧
      (¬ k.1 < negCount v → 0 < hM_herm.eigenvaluesInc k)) :
    ∃ U_i ∈ Matrix.orthogonalGroup (Fin m) ℝ,
      ‖M - U_i * Matrix.diagonal v * U_iᵀ‖ ^ 2 ≤ ‖1 - Mᵀ * M‖ ^ 2 := by
  obtain ⟨U₀, hU₀, hB_eq⟩ := exists_orthogonal_conj_eigenvaluesInc hM_herm
  obtain ⟨σ, hσ⟩ := exists_perm_sort_pm_one v hv
  let e₀ : Fin m ≃ Fin (Fintype.card (Fin m)) := (finCongr (Fintype.card_fin m)).symm
  let d_inc : Fin m → ℝ := fun b ↦ hM_herm.eigenvaluesInc (e₀ b)
  let d_sgn : Fin m → ℝ := fun b ↦ if b.1 < negCount v then -1 else 1
  refine ⟨U₀ * σ.permMatrix ℝ, Submonoid.mul_mem _ hU₀ (permMatrix_mem_orthogonalGroup σ), ?_⟩
  have hU_conj : (U₀ * σ.permMatrix ℝ) * Matrix.diagonal v * (U₀ * σ.permMatrix ℝ)ᵀ =
      U₀ * Matrix.diagonal d_sgn * U₀ᵀ := by
    have hdiag :
        σ.permMatrix ℝ * Matrix.diagonal v * (σ.permMatrix ℝ)ᵀ = Matrix.diagonal d_sgn := by
      rw [permMatrix_mul_diagonal_mul_transpose σ]; congr 1; ext b; exact hσ b
    calc (U₀ * σ.permMatrix ℝ) * Matrix.diagonal v * (U₀ * σ.permMatrix ℝ)ᵀ
        = U₀ * (σ.permMatrix ℝ * Matrix.diagonal v * (σ.permMatrix ℝ)ᵀ) * U₀ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U₀ * Matrix.diagonal d_sgn * U₀ᵀ := by rw [hdiag]
  have hdiff_norm : ‖M - (U₀ * σ.permMatrix ℝ) * Matrix.diagonal v * (U₀ * σ.permMatrix ℝ)ᵀ‖ ^ 2 =
      ∑ b : Fin m, (d_inc b - d_sgn b) ^ 2 := by
    rw [hU_conj, show M - U₀ * Matrix.diagonal d_sgn * U₀ᵀ =
        U₀ * Matrix.diagonal (fun b ↦ d_inc b - d_sgn b) * U₀ᵀ by
      conv_lhs => rw [hB_eq]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub],
      frobenius_norm_orth_conj hU₀, frobenius_norm_sq_eq_sum_sq]
    simp [Matrix.diagonal_apply, ite_pow]
  have hgram_norm : ‖1 - Mᵀ * M‖ ^ 2 = ∑ b : Fin m, (1 - d_inc b ^ 2) ^ 2 := by
    have hU₀' : U₀ᵀ * U₀ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU₀
    have hU₀1 : U₀ * U₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU₀
    have hprod : 1 - Mᵀ * M = U₀ * Matrix.diagonal (fun b ↦ 1 - d_inc b ^ 2) * U₀ᵀ := by
      rw [hM_symm]; conv_lhs => rw [hB_eq, ← hU₀1]
      have hsq_diag : (U₀ * Matrix.diagonal d_inc * U₀ᵀ) * (U₀ * Matrix.diagonal d_inc * U₀ᵀ) =
          U₀ * Matrix.diagonal (fun b ↦ d_inc b ^ 2) * U₀ᵀ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U₀ᵀ U₀, hU₀', Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal d_inc) (Matrix.diagonal d_inc) U₀ᵀ,
          Matrix.diagonal_mul_diagonal,
          show (fun b ↦ d_inc b * d_inc b) = (fun b ↦ d_inc b ^ 2) from
            funext fun b ↦ (sq _).symm]
      rw [hsq_diag, show U₀ * U₀ᵀ = U₀ * Matrix.diagonal 1 * U₀ᵀ by simp [hU₀1],
        ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]; rfl
    rw [hprod, frobenius_norm_orth_conj hU₀, frobenius_norm_sq_eq_sum_sq]
    simp [Matrix.diagonal_apply, ite_pow]
  rw [hdiff_norm, hgram_norm]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hsq_abs : (d_inc b - d_sgn b) ^ 2 = (1 - |d_inc b|) ^ 2 := by
    dsimp only [d_inc, d_sgn]
    by_cases hb : b.1 < negCount v
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h, abs_of_neg ((hsign (e₀ b)).1 hb)]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, abs_of_pos ((hsign (e₀ b)).2 hb)]; ring
  rw [hsq_abs]
  have h1 : (1 : ℝ) ≤ (1 + |d_inc b|) ^ 2 := by nlinarith [abs_nonneg (d_inc b)]
  have h2 : (1 - |d_inc b|) ^ 2 * 1 ≤ (1 - |d_inc b|) ^ 2 * (1 + |d_inc b|) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  nlinarith [sq_abs (d_inc b)]

private lemma symm_gram_sub_one_le {m : ℕ} (Qii : Matrix (Fin m) (Fin m) ℝ)
    (hspec : Matrix.spectralNorm Qii ≤ 1) :
    let tildeQ := (1 / 2 : ℝ) • (Qii + Qiiᵀ)
    ‖1 - tildeQᵀ * tildeQ‖ ^ 2 ≤
      3 * ‖1 - Qiiᵀ * Qii‖ ^ 2 + (15 / 4 : ℝ) * ‖Qii - Qiiᵀ‖ ^ 2 := by
  let tildeQ := (1 / 2 : ℝ) • (Qii + Qiiᵀ); let Δ := Qii - Qiiᵀ
  have htilde_eq : tildeQ = Qii - (1 / 2 : ℝ) • Δ := by
    ext x y; simp only [tildeQ, Δ, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]; ring
  have htilde_t_eq : tildeQᵀ = Qiiᵀ + (1 / 2 : ℝ) • Δ := by
    ext x y; simp only [tildeQ, Δ, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  have hexpand : 1 - tildeQᵀ * tildeQ =
      (1 - Qiiᵀ * Qii) + (1 / 2 : ℝ) • (Qiiᵀ * Δ - Δ * Qii) + (1 / 4 : ℝ) • (Δ * Δ) := by
    rw [htilde_t_eq, htilde_eq, Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hmid : ‖(1 / 2 : ℝ) • (Qiiᵀ * Δ - Δ * Qii)‖ ^ 2 ≤ ‖Δ‖ ^ 2 := by
    have htr : (Qiiᵀ * Δ)ᵀ = -(Δ * Qii) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, show Δᵀ = -Δ by ext x y; simp [Δ],
        Matrix.neg_mul]
    have hsym : (1 / 2 : ℝ) • (Qiiᵀ * Δ - Δ * Qii) = (1 / 2 : ℝ) • (Qiiᵀ * Δ + (Qiiᵀ * Δ)ᵀ) := by
      rw [sub_eq_add_neg, ← htr]
    have hle1 : ‖(1 / 2 : ℝ) • (Qiiᵀ * Δ - Δ * Qii)‖ ≤ ‖Qiiᵀ * Δ‖ := by
      rw [hsym, norm_smul, Real.norm_of_nonneg (by positivity)]
      have := norm_add_le (Qiiᵀ * Δ) (Qiiᵀ * Δ)ᵀ
      rw [Matrix.frobenius_norm_transpose] at this; linarith
    have hle2 := Matrix.frobenius_norm_mul_le_spectralNorm_mul Qiiᵀ Δ
    rw [Matrix.spectralNorm_transpose] at hle2
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hle1.trans (hle2.trans (mul_le_of_le_one_left (norm_nonneg _) hspec))) 2
  have hlast : ‖(1 / 4 : ℝ) • (Δ * Δ)‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖Δ‖ ^ 2 := by
    have hspec_Δ : Matrix.spectralNorm Δ ≤ 2 := by
      have h := Matrix.spectralNorm_sub_le Qii Qiiᵀ
      rw [Matrix.spectralNorm_transpose] at h; linarith
    have h1 := (Matrix.frobenius_norm_mul_le_spectralNorm_mul Δ Δ).trans
      (mul_le_mul_of_nonneg_right hspec_Δ (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have h3 := norm_sq_add_three_le (1 - Qiiᵀ * Qii)
    ((1 / 2 : ℝ) • (Qiiᵀ * Δ - Δ * Qii)) ((1 / 4 : ℝ) • (Δ * Δ))
  rw [← hexpand] at h3
  linarith

/-- Proposition 5 (`prop:blk1`): local bound on the distance from $\mathbf{Q}_1$ to
$\mathcal{Q}_{\mathbf{q}}^1$ when $\mathrm{dist}(\mathbf{Q}, \mathcal{Q}_{\mathbf{q}}) < 1$. -/
theorem exists_blkDiagonalBlock_dist_sq_le {d K r : ℕ} {P : SingValPartition r}
    {hr_d : r ≤ d} {hr_K : r ≤ K} {a : Fin r → ℝ} (hP : P.Matches a)
    {q : Fin r → ℝ} (hq : ∀ j, q j = 1 ∨ q j = -1)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K))
    (hdist : Metric.infDist Q (critBlockSet P hr_d hr_K q) < 1) :
    ∃ U : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ,
      (∀ i, U i ∈ Matrix.orthogonalGroup (Fin (P.h i)) ℝ) ∧
      ‖topLeftBlock hr_d hr_K Q - blkDiagonalBlock P
        (fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ)‖ ^ 2 ≤
        (1 / P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩ ^ 2) *
          (10 + if 2 ≤ P.p then 6 * (6 * (P.p : ℝ) - 5) * (minDeltaSq P)⁻¹ else 0) *
          ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
  let Q₁ := topLeftBlock hr_d hr_K Q; let Q₃ := botLeftBlock hr_d hr_K Q
  let a_r := P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩
  have ha_r_sq_pos : 0 < a_r ^ 2 := sq_pos_of_pos P.lastVal_pos
  have hKd : K ≤ d := by
    simpa [Fintype.card_fin] using (Matrix.mem_stiefelMatrixSet_iff.mp hQ).card_le
  obtain ⟨W, hW_mem, hQW_lt⟩ :=
    (Metric.infDist_lt_iff (critBlockSet_nonempty P hr_d hr_K hKd q)).mp hdist
  rcases mem_critBlockSet_iff.mp hW_mem with ⟨U_W, V_W, hUW, _, rfl⟩
  let tildeQ : ∀ i : Fin P.p, Matrix (Fin (P.h i)) (Fin (P.h i)) ℝ := fun i ↦
    (1 / 2 : ℝ) • (diagSubBlock P Q₁ i i + (diagSubBlock P Q₁ i i)ᵀ)
  have htilde_symm : ∀ i : Fin P.p, (tildeQ i)ᵀ = tildeQ i := fun i ↦ by
    ext x y; simp [tildeQ, add_comm]
  have htilde_herm : ∀ i : Fin P.p, (tildeQ i).IsHermitian := fun i ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, htilde_symm i]
  have hspec_Q₁ : Matrix.spectralNorm Q₁ ≤ 1 :=
    (spectralNorm_topLeftBlock_le hr_d hr_K Q).trans
      ((Matrix.mem_stiefelMatrixSet_iff.mp hQ).spectralNorm_le_one)
  have hspec_sub : ∀ i j : Fin P.p, Matrix.spectralNorm (diagSubBlock P Q₁ i j) ≤ 1 :=
    fun i j ↦ (spectralNorm_diagSubBlock_le P Q₁ i j).trans hspec_Q₁
  have hex_U : ∀ i : Fin P.p, ∃ U_i ∈ Matrix.orthogonalGroup (Fin (P.h i)) ℝ,
      ‖tildeQ i - U_i * Matrix.diagonal (qBlock P q i) * U_iᵀ‖ ^ 2 ≤
        ‖1 - (tildeQ i)ᵀ * tildeQ i‖ ^ 2 := fun i ↦ by
    let B_W := U_W i * Matrix.diagonal (qBlock P q i) * (U_W i)ᵀ
    have hBW_symm : B_Wᵀ = B_W := by
      simp only [B_W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    have hBW_herm : B_W.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hBW_symm]
    have hsub_lt : ‖tildeQ i - B_W‖ < 1 := by
      have h1 : ‖tildeQ i - B_W‖ ^ 2 ≤ ‖diagSubBlock P Q₁ i i - B_W‖ ^ 2 := by
        have hs := frobenius_norm_sq_symmetrize_sub_symm (M := diagSubBlock P Q₁ i i) hBW_symm
        change ‖diagSubBlock P Q₁ i i - B_W‖ ^ 2 =
          (1 / 4 : ℝ) * ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2 +
            ‖tildeQ i - B_W‖ ^ 2 at hs
        linarith [sq_nonneg ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖]
      have h2 : diagSubBlock P Q₁ i i - B_W = diagSubBlock P (topLeftBlock hr_d hr_K (Q -
          blkMatrix hr_d hr_K (blkDiagonalBlock P fun j ↦
            U_W j * Matrix.diagonal (qBlock P q j) * (U_W j)ᵀ) 0 0 V_W)) i i := by
        rw [topLeftBlock_sub, topLeftBlock_blkMatrix, diagSubBlock_sub,
          diagSubBlock_blkDiagonalBlock_self]
      have h3 : ‖diagSubBlock P Q₁ i i - B_W‖ ≤
          ‖Q - blkMatrix hr_d hr_K (blkDiagonalBlock P fun j ↦
            U_W j * Matrix.diagonal (qBlock P q j) * (U_W j)ᵀ) 0 0 V_W‖ := by
        rw [h2]; exact (norm_diagSubBlock_le P _ i i).trans (norm_topLeftBlock_le hr_d hr_K _)
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1).trans_lt
        (h3.trans_lt (by simpa [dist_eq_norm] using hQW_lt))
    have hsign := sign_eigenvaluesInc_of_close (hUW i)
      (fun b ↦ by simpa [qBlock_apply] using hq (P.indexEquiv ⟨i, b⟩)) rfl
      (htilde_herm i) hBW_herm hsub_lt
    exact exists_orth_diag_close_of_sign_match (htilde_symm i) (htilde_herm i)
      (fun b ↦ by simpa [qBlock_apply] using hq (P.indexEquiv ⟨i, b⟩)) hsign
  choose U hU_mem hU_bound using hex_U
  refine ⟨U, hU_mem, ?_⟩
  let S_off := ∑ i : Fin P.p, ∑ j ∈ Finset.univ.erase i, ‖diagSubBlock P Q₁ i j‖ ^ 2
  have hsplit := norm_sub_blkDiagonalBlock_sq P Q₁
    (fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ)
  change ‖Q₁ - blkDiagonalBlock P (fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ)‖ ^ 2 =
    S_off + ∑ i : Fin P.p,
      ‖diagSubBlock P Q₁ i i - U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ‖ ^ 2 at hsplit
  have hdiag_split : ∑ i : Fin P.p,
      ‖diagSubBlock P Q₁ i i - U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ‖ ^ 2 ≤
      (1 / 4 : ℝ) * (∑ i : Fin P.p, ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2) +
        ∑ i : Fin P.p, ‖1 - (tildeQ i)ᵀ * tildeQ i‖ ^ 2 := by
    have hle_i : ∀ i : Fin P.p,
        ‖diagSubBlock P Q₁ i i - U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ‖ ^ 2 ≤
          (1 / 4 : ℝ) * ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2 +
            ‖1 - (tildeQ i)ᵀ * tildeQ i‖ ^ 2 := fun i ↦ by
      have hS_symm : (U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ)ᵀ =
          U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
      have hs := frobenius_norm_sq_symmetrize_sub_symm (M := diagSubBlock P Q₁ i i) hS_symm
      change _ = (1 / 4 : ℝ) * ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2 +
        ‖tildeQ i - U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ‖ ^ 2 at hs
      linarith [hU_bound i]
    calc ∑ i : Fin P.p,
          ‖diagSubBlock P Q₁ i i - U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ‖ ^ 2
        ≤ ∑ i : Fin P.p, ((1 / 4 : ℝ) * ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2 +
            ‖1 - (tildeQ i)ᵀ * tildeQ i‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hle_i i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hgram_tilde : ∑ i : Fin P.p, ‖1 - (tildeQ i)ᵀ * tildeQ i‖ ^ 2 ≤
      3 * (∑ i : Fin P.p, ‖1 - (diagSubBlock P Q₁ i i)ᵀ * diagSubBlock P Q₁ i i‖ ^ 2) +
        (15 / 4 : ℝ) * ∑ i : Fin P.p, ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2 := by
    calc ∑ i : Fin P.p, ‖1 - (tildeQ i)ᵀ * tildeQ i‖ ^ 2
        ≤ ∑ i : Fin P.p, (3 * ‖1 - (diagSubBlock P Q₁ i i)ᵀ * diagSubBlock P Q₁ i i‖ ^ 2 +
            (15 / 4 : ℝ) * ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ symm_gram_sub_one_le (diagSubBlock P Q₁ i i) (hspec_sub i i)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hQ₁_gram : ∑ j : Fin P.p, ‖1 - (diagSubBlock P Q₁ j j)ᵀ * diagSubBlock P Q₁ j j‖ ^ 2 ≤
      2 * ‖Q₃‖ ^ 2 + 2 * ((P.p : ℝ) - 1) * S_off := by
    have h11 := (stiefel_block_eqs hr_d hr_K hQ).1
    have hstep_j : ∀ j : Fin P.p,
        ‖1 - (diagSubBlock P Q₁ j j)ᵀ * diagSubBlock P Q₁ j j‖ ^ 2 ≤
          2 * ‖diagSubBlock P (1 - Q₁ᵀ * Q₁) j j‖ ^ 2 +
            2 * ((P.p : ℝ) - 1) * ∑ i ∈ Finset.univ.erase j, ‖diagSubBlock P Q₁ i j‖ ^ 2 :=
      fun j ↦ by
        have hdecomp : 1 - (diagSubBlock P Q₁ j j)ᵀ * diagSubBlock P Q₁ j j =
            diagSubBlock P (1 - Q₁ᵀ * Q₁) j j +
              ∑ i ∈ Finset.univ.erase j, (diagSubBlock P Q₁ i j)ᵀ * diagSubBlock P Q₁ i j := by
          rw [diagSubBlock_sub, diagSubBlock_one_self, diagSubBlock_mul]
          simp_rw [diagSubBlock_transpose]
          rw [← Finset.add_sum_erase Finset.univ
            (fun i ↦ (diagSubBlock P Q₁ i j)ᵀ * diagSubBlock P Q₁ i j) (Finset.mem_univ j)]
          abel
        have htwo := norm_sq_add_le_two (diagSubBlock P (1 - Q₁ᵀ * Q₁) j j)
          (∑ i ∈ Finset.univ.erase j, (diagSubBlock P Q₁ i j)ᵀ * diagSubBlock P Q₁ i j)
        rw [← hdecomp] at htwo
        have hcard_erase :
            ((Finset.univ.erase j : Finset (Fin P.p)).card : ℝ) = (P.p : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub P.hp, Nat.cast_one]
        have hcs :
            (∑ i ∈ Finset.univ.erase j, ‖(diagSubBlock P Q₁ i j)ᵀ * diagSubBlock P Q₁ i j‖) ^ 2 ≤
              ((P.p : ℝ) - 1) * ∑ i ∈ Finset.univ.erase j,
                ‖(diagSubBlock P Q₁ i j)ᵀ * diagSubBlock P Q₁ i j‖ ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase j) (fun _ ↦ (1 : ℝ))
            (fun i ↦ ‖(diagSubBlock P Q₁ i j)ᵀ * diagSubBlock P Q₁ i j‖)
          simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase] at h
          simpa only [one_mul] using h
        have hn3 : ∑ i ∈ Finset.univ.erase j,
              ‖(diagSubBlock P Q₁ i j)ᵀ * diagSubBlock P Q₁ i j‖ ^ 2 ≤
            ∑ i ∈ Finset.univ.erase j, ‖diagSubBlock P Q₁ i j‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hm := Matrix.frobenius_norm_mul_le_spectralNorm_mul
            (diagSubBlock P Q₁ i j)ᵀ (diagSubBlock P Q₁ i j)
          rw [Matrix.spectralNorm_transpose] at hm
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hm.trans (mul_le_of_le_one_left (norm_nonneg _) (hspec_sub i j))) 2
        have hsum_norm :
            ‖∑ i ∈ Finset.univ.erase j, (diagSubBlock P Q₁ i j)ᵀ * diagSubBlock P Q₁ i j‖ ^ 2 ≤
              ((P.p : ℝ) - 1) * ∑ i ∈ Finset.univ.erase j, ‖diagSubBlock P Q₁ i j‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
            (hcs.trans (mul_le_mul_of_nonneg_left hn3 (by
              have hP1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp
              linarith)))
        linarith
    have hsum_Q₃ : ∑ j : Fin P.p, ‖diagSubBlock P (1 - Q₁ᵀ * Q₁) j j‖ ^ 2 ≤ ‖Q₃‖ ^ 2 := by
      have hle_tot :
          ∑ j : Fin P.p, ‖diagSubBlock P (1 - Q₁ᵀ * Q₁) j j‖ ^ 2 ≤ ‖1 - Q₁ᵀ * Q₁‖ ^ 2 := by
        rw [norm_sq_eq_sum_diagSubBlock P (1 - Q₁ᵀ * Q₁)]
        exact Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum
          (f := fun k ↦ ‖diagSubBlock P (1 - Q₁ᵀ * Q₁) j k‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have hQ₁_eq : 1 - Q₁ᵀ * Q₁ = Q₃ᵀ * Q₃ := by rw [← h11]; abel
      have hspec_Q₃ : Matrix.spectralNorm Q₃ ≤ 1 :=
        (spectralNorm_botLeftBlock_le hr_d hr_K Q).trans
          ((Matrix.mem_stiefelMatrixSet_iff.mp hQ).spectralNorm_le_one)
      have hm := Matrix.frobenius_norm_mul_le_spectralNorm_mul Q₃ᵀ Q₃
      rw [Matrix.spectralNorm_transpose] at hm
      exact hle_tot.trans (by
        rw [hQ₁_eq]; exact pow_le_pow_left₀ (norm_nonneg _)
          (hm.trans (mul_le_of_le_one_left (norm_nonneg _) hspec_Q₃)) 2)
    have hsum_swap :
        ∑ j : Fin P.p, ∑ i ∈ Finset.univ.erase j, ‖diagSubBlock P Q₁ i j‖ ^ 2 = S_off := by
      dsimp only [S_off]
      simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
    calc ∑ j : Fin P.p, ‖1 - (diagSubBlock P Q₁ j j)ᵀ * diagSubBlock P Q₁ j j‖ ^ 2
        ≤ ∑ j : Fin P.p, (2 * ‖diagSubBlock P (1 - Q₁ᵀ * Q₁) j j‖ ^ 2 +
            2 * ((P.p : ℝ) - 1) * ∑ i ∈ Finset.univ.erase j, ‖diagSubBlock P Q₁ i j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hstep_j j
      _ = 2 * ∑ j : Fin P.p, ‖diagSubBlock P (1 - Q₁ᵀ * Q₁) j j‖ ^ 2 +
            2 * ((P.p : ℝ) - 1) * S_off := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_swap]
      _ ≤ 2 * ‖Q₃‖ ^ 2 + 2 * ((P.p : ℝ) - 1) * S_off := by linarith
  have hdiag_div :
      ∑ i : Fin P.p, ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2 ≤
        (1 / a_r ^ 2) * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ ha_r_sq_pos, mul_comm]
    exact bound_diag_subBlocks hr_d hr_K hP hQ
  have hQ₃_div : ‖Q₃‖ ^ 2 ≤
      (1 / a_r ^ 2) * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ ha_r_sq_pos, mul_comm]
    exact lastVal_sq_mul_botLeftBlock_sq_le hr_d hr_K hP hQ
  have hcomb :
      ‖Q₁ - blkDiagonalBlock P (fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ)‖ ^ 2 ≤
        (6 * (P.p : ℝ) - 5) * S_off +
          (10 / a_r ^ 2) * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
    calc ‖Q₁ - blkDiagonalBlock P (fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ)‖ ^ 2
        = S_off + ∑ i : Fin P.p,
            ‖diagSubBlock P Q₁ i i - U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ‖ ^ 2 :=
          hsplit
      _ ≤ S_off + ((1 / 4 : ℝ) *
            (∑ i : Fin P.p, ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2) +
            ∑ i : Fin P.p, ‖1 - (tildeQ i)ᵀ * tildeQ i‖ ^ 2) := by linarith [hdiag_split]
      _ ≤ S_off + 4 * ∑ i : Fin P.p, ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2 +
            3 * (2 * ‖Q₃‖ ^ 2 + 2 * ((P.p : ℝ) - 1) * S_off) := by
          linarith [hgram_tilde, hQ₁_gram]
      _ = (6 * (P.p : ℝ) - 5) * S_off +
            4 * ∑ i : Fin P.p, ‖diagSubBlock P Q₁ i i - (diagSubBlock P Q₁ i i)ᵀ‖ ^ 2 +
            6 * ‖Q₃‖ ^ 2 := by ring
      _ ≤ (6 * (P.p : ℝ) - 5) * S_off +
            10 * ((1 / a_r ^ 2) *
              ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2) := by
          linarith [hdiag_div, hQ₃_div]
      _ = (6 * (P.p : ℝ) - 5) * S_off +
            (10 / a_r ^ 2) * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
          ring
  by_cases hp : 2 ≤ P.p
  · have hp_real : 0 ≤ 6 * (P.p : ℝ) - 5 := by
      have : (2 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp
      linarith
    have hoff_div : S_off ≤ (6 * (minDeltaSq P)⁻¹ / a_r ^ 2) *
        ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
      have hden : 0 < a_r ^ 2 * minDeltaSq P := mul_pos ha_r_sq_pos (minDeltaSq_pos hp)
      have hle' : S_off ≤ 6 * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 /
          (a_r ^ 2 * minDeltaSq P) :=
        (le_div_iff₀ hden).mpr (by linarith [bound_offDiag_subBlocks hr_d hr_K hP hQ])
      refine hle'.trans_eq ?_; field_simp
    have hmul := mul_le_mul_of_nonneg_left hoff_div hp_real
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    refine hcomb.trans (le_of_le_of_eq (add_le_add hmul le_rfl) ?_)
    dsimp only [a_r]; ring
  · have hP1 : P.p = 1 := by have := P.hp; omega
    have hS0 : S_off = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      exfalso; have := i.2; have := j.2
      exact (Finset.mem_erase.mp hj).1 (Fin.ext (by omega))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, add_zero]
    rw [hS0, mul_zero, zero_add] at hcomb
    exact hcomb.trans_eq (by dsimp only [a_r]; ring)

/-! ### 5. Theorem 4 (`lem:EB`): Local Error Bound for `(LO-OC)` -/

/-- Theorem 4 (`lem:EB`), block-diagonal case: for $\mathbf{A} = \mathrm{blockDiagA}(a)$ and any
sign vector $\mathbf{q} \in \{\pm 1\}^r$, every $\mathbf{Q} \in \mathrm{St}(d, K)$ with
$\mathrm{dist}(\mathbf{Q}, \mathcal{Q}_{\mathbf{q}}) < 1$ admits a closest point $\mathbf{W} \in
\mathcal{Q}_{\mathbf{q}}$ satisfying $\|\mathbf{Q} - \mathbf{W}\|_F =
\mathrm{dist}(\mathbf{Q}, \mathcal{Q}_{\mathbf{q}}) \le \kappa \|R(\mathbf{Q})\|_F$. -/
theorem looc_local_error_bound_blockDiag {d K r : ℕ} {P : SingValPartition r}
    (hr_d : r ≤ d) (hr_K : r ≤ K) {a : Fin r → ℝ} (hP : P.Matches a)
    {q : Fin r → ℝ} (hq : ∀ j, q j = 1 ∨ q j = -1)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K))
    (hdist : Metric.infDist Q (critBlockSet P hr_d hr_K q) < 1) :
    ∃ W ∈ critBlockSet P hr_d hr_K q,
      ‖Q - W‖ = Metric.infDist Q (critBlockSet P hr_d hr_K q) ∧
      ‖Q - W‖ ≤ ebKappa P * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ := by
  let a_r := P.val ⟨P.p - 1, Nat.sub_lt P.hp Nat.one_pos⟩
  have ha_r_sq_pos : 0 < a_r ^ 2 := sq_pos_of_pos P.lastVal_pos
  have hKd : K ≤ d := by
    simpa [Fintype.card_fin] using (Matrix.mem_stiefelMatrixSet_iff.mp hQ).card_le
  obtain ⟨U, hU, hQ₁_bnd⟩ := exists_blkDiagonalBlock_dist_sq_le hP hq hQ hdist
  obtain ⟨V, hV, hQ₄_bnd⟩ := exists_stiefel_botRightBlock_dist_sq_le hr_d hr_K hQ
  let W₀ : Matrix (Fin d) (Fin K) ℝ :=
    blkMatrix hr_d hr_K
      (blkDiagonalBlock P (fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ)) 0 0 V
  have hW₀_mem : W₀ ∈ critBlockSet P hr_d hr_K q := mem_critBlockSet_iff.mpr ⟨U, V, hU, hV, rfl⟩
  have hQ₂_div : ‖topRightBlock hr_d hr_K Q‖ ^ 2 ≤
      (1 / a_r ^ 2) * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ ha_r_sq_pos, mul_comm]
    exact lastVal_sq_mul_topRightBlock_sq_le hr_d hr_K hP hQ
  have hQ₃_div : ‖botLeftBlock hr_d hr_K Q‖ ^ 2 ≤
      (1 / a_r ^ 2) * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ ha_r_sq_pos, mul_comm]
    exact lastVal_sq_mul_botLeftBlock_sq_le hr_d hr_K hP hQ
  have hW₀_sq : ‖Q - W₀‖ ^ 2 ≤
      (ebKappa P * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖) ^ 2 := by
    have hdecomp : ‖Q - W₀‖ ^ 2 =
        ‖topLeftBlock hr_d hr_K Q -
          blkDiagonalBlock P (fun i ↦ U i * Matrix.diagonal (qBlock P q i) * (U i)ᵀ)‖ ^ 2 +
        ‖topRightBlock hr_d hr_K Q‖ ^ 2 + ‖botLeftBlock hr_d hr_K Q‖ ^ 2 +
        ‖botRightBlock hr_d hr_K Q - V‖ ^ 2 := by
      rw [norm_sq_eq_blk_sum hr_d hr_K (Q - W₀)]
      simp only [topLeftBlock_sub, topRightBlock_sub, botLeftBlock_sub, botRightBlock_sub,
        W₀, topLeftBlock_blkMatrix, topRightBlock_blkMatrix, botLeftBlock_blkMatrix,
        botRightBlock_blkMatrix, sub_zero]
    have hsum : ‖Q - W₀‖ ^ 2 ≤
        (1 / a_r ^ 2) *
          (13 + if 2 ≤ P.p then 6 * (6 * (P.p : ℝ) - 5) * (minDeltaSq P)⁻¹ else 0) *
          ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ ^ 2 := by
      rw [hdecomp]
      linarith [hQ₁_bnd, hQ₂_div, hQ₃_div, hQ₄_bnd]
    rw [mul_pow, ebKappa_sq P]
    refine hsum.trans_eq ?_
    by_cases hp : 2 ≤ P.p
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hp h]; rfl
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hp]; rfl
  have hW₀_norm : ‖Q - W₀‖ ≤
      ebKappa P * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ :=
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (ebKappa_pos P).le (norm_nonneg _))).mp hW₀_sq
  obtain ⟨W, hW_mem, hW_dist⟩ := (isCompact_critBlockSet P hr_d hr_K q).exists_infDist_eq_dist
    (critBlockSet_nonempty P hr_d hr_K hKd q) Q
  refine ⟨W, hW_mem, (dist_eq_norm Q W).symm.trans hW_dist.symm, ?_⟩
  have hle : dist Q W ≤ dist Q W₀ := hW_dist.symm.trans_le (Metric.infDist_le_dist_of_mem hW₀_mem)
  rw [dist_eq_norm, dist_eq_norm] at hle
  exact hle.trans hW₀_norm

/-- Theorem 4 (`lem:EB`), block-diagonal `Metric.infDist` form. -/
theorem infDist_critBlockSet_le_ebKappa {d K r : ℕ} {P : SingValPartition r}
    (hr_d : r ≤ d) (hr_K : r ≤ K) {a : Fin r → ℝ} (hP : P.Matches a)
    {q : Fin r → ℝ} (hq : ∀ j, q j = 1 ∨ q j = -1)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K))
    (hdist : Metric.infDist Q (critBlockSet P hr_d hr_K q) < 1) :
    Metric.infDist Q (critBlockSet P hr_d hr_K q) ≤
      ebKappa P * ‖Matrix.stiefelCanonicalGrad Q (blockDiagA hr_d hr_K a)‖ := by
  obtain ⟨W, _, hdist_eq, hle⟩ := looc_local_error_bound_blockDiag hr_d hr_K hP hq hQ hdist
  exact hdist_eq.symm.trans_le hle

/-- Theorem 4 (`lem:EB`): local error bound for general matrices
$\mathbf{A} \in \mathbb{R}^{d \times K}$ with SVD
$\mathbf{A} = \mathbf{U}_{\mathbf{A}} \mathbf{\Sigma}_{\mathbf{A}} \mathbf{V}_{\mathbf{A}}^T$
and distinct singular-value partition `P`. -/
theorem looc_local_error_bound {d K r : ℕ} {P : SingValPartition r}
    (hr_d : r ≤ d) (hr_K : r ≤ K)
    {U_A : Matrix (Fin d) (Fin d) ℝ} {V_A : Matrix (Fin K) (Fin K) ℝ}
    (hU : U_A ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V_A ∈ Matrix.orthogonalGroup (Fin K) ℝ)
    {a : Fin r → ℝ} (hP : P.Matches a)
    {A : Matrix (Fin d) (Fin K) ℝ} (hA : A = U_A * blockDiagA hr_d hr_K a * V_Aᵀ)
    {q : Fin r → ℝ} (hq : ∀ j, q j = 1 ∨ q j = -1)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K))
    (hdist : Metric.infDist Q ((fun W ↦ U_A * W * V_Aᵀ) '' critBlockSet P hr_d hr_K q) < 1) :
    let barQ_q := (fun W ↦ U_A * W * V_Aᵀ) '' critBlockSet P hr_d hr_K q
    ∃ W ∈ barQ_q,
      ‖Q - W‖ = Metric.infDist Q barQ_q ∧
      ‖Q - W‖ ≤ ebKappa P * ‖Matrix.stiefelCanonicalGrad Q A‖ := by
  let Φ : Matrix (Fin d) (Fin K) ℝ → Matrix (Fin d) (Fin K) ℝ := fun W ↦ U_A * W * V_Aᵀ
  have hU_mul : U_A * U_Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
  have hV_mul : V_Aᵀ * V_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mp hV
  have hU_left : U_Aᵀ * U_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hV_right : V_A * V_Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin K) ℝ).mp hV
  have hΦ_isom : Isometry Φ := Isometry.of_dist_eq fun W₁ W₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have heq := frobenius_norm_sub_orthogonal_conj hU hV (Φ W₁) (Φ W₂)
    have hinv : ∀ W, U_Aᵀ * Φ W * V_A = W := fun W ↦ by
      calc U_Aᵀ * (U_A * W * V_Aᵀ) * V_A
          = (U_Aᵀ * U_A) * W * (V_Aᵀ * V_A) := by simp only [Matrix.mul_assoc]
        _ = W := by rw [hU_left, hV_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hinv, hinv] at heq
    exact heq.symm
  let Q' : Matrix (Fin d) (Fin K) ℝ := U_Aᵀ * Q * V_A
  have hΦQ' : Φ Q' = Q := by
    calc U_A * (U_Aᵀ * Q * V_A) * V_Aᵀ
        = (U_A * U_Aᵀ) * Q * (V_A * V_Aᵀ) := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hU_mul, hV_right, Matrix.one_mul, Matrix.mul_one]
  have hQ' : Q' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) :=
    (orthogonal_conj_mem_stiefelMatrixSet_iff hU hV Q).mpr hQ
  have hdist_eq : Metric.infDist Q (Φ '' critBlockSet P hr_d hr_K q) =
      Metric.infDist Q' (critBlockSet P hr_d hr_K q) := by
    conv_lhs => rw [← hΦQ']
    exact Metric.infDist_image hΦ_isom
  have hdist' : Metric.infDist Q' (critBlockSet P hr_d hr_K q) < 1 := hdist_eq ▸ hdist
  obtain ⟨W₀, hW₀_mem, hW₀_dist, hW₀_le⟩ :=
    looc_local_error_bound_blockDiag hr_d hr_K hP hq hQ' hdist'
  refine ⟨Φ W₀, Set.mem_image_of_mem Φ hW₀_mem, ?_, ?_⟩
  · have hnorm_eq : ‖Q - Φ W₀‖ = ‖Q' - W₀‖ := by
      rw [← hΦQ', ← dist_eq_norm, ← dist_eq_norm, hΦ_isom.dist_eq]
    rw [hnorm_eq, hW₀_dist, hdist_eq]
  · have hnorm_eq : ‖Q - Φ W₀‖ = ‖Q' - W₀‖ := by
      rw [← hΦQ', ← dist_eq_norm, ← dist_eq_norm, hΦ_isom.dist_eq]
    have hgrad_eq : ‖Matrix.stiefelCanonicalGrad Q' (blockDiagA hr_d hr_K a)‖ =
        ‖Matrix.stiefelCanonicalGrad Q A‖ := by
      rw [hA]
      exact norm_stiefelCanonicalGrad_orthogonal_conj hU hV (blockDiagA hr_d hr_K a) Q
    rw [hnorm_eq, ← hgrad_eq]
    exact hW₀_le

/-- Theorem 4 (`lem:EB`), general `Metric.infDist` form. -/
theorem infDist_looc_local_error_bound {d K r : ℕ} {P : SingValPartition r}
    (hr_d : r ≤ d) (hr_K : r ≤ K)
    {U_A : Matrix (Fin d) (Fin d) ℝ} {V_A : Matrix (Fin K) (Fin K) ℝ}
    (hU : U_A ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hV : V_A ∈ Matrix.orthogonalGroup (Fin K) ℝ)
    {a : Fin r → ℝ} (hP : P.Matches a)
    {A : Matrix (Fin d) (Fin K) ℝ} (hA : A = U_A * blockDiagA hr_d hr_K a * V_Aᵀ)
    {q : Fin r → ℝ} (hq : ∀ j, q j = 1 ∨ q j = -1)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K))
    (hdist : Metric.infDist Q ((fun W ↦ U_A * W * V_Aᵀ) '' critBlockSet P hr_d hr_K q) < 1) :
    Metric.infDist Q ((fun W ↦ U_A * W * V_Aᵀ) '' critBlockSet P hr_d hr_K q) ≤
      ebKappa P * ‖Matrix.stiefelCanonicalGrad Q A‖ := by
  obtain ⟨W, _, hdist_eq, hle⟩ := looc_local_error_bound hr_d hr_K hU hV hP hA hq hQ hdist
  exact hdist_eq.symm.trans_le hle

end Papers.arxiv_2107_07107
