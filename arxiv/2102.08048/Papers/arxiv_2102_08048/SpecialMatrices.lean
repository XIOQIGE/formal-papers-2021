module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyue Zhang, Bingjie Li, "Exterior Point
   Method for Completely Positive Factorization", arXiv:2102.08048 (v1),
   https://arxiv.org/abs/2102.08048. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.KaykobadDecomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2102_08048.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Order.Sum.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Column Distributions, Rank-One Deletion, and Special CP Matrices $A_1, A_2, A_3(k)$

This module formalizes Section 4 (relative CPF error, column-norm distributions, column
normalization, and approximate CP-rank deficiency under rank-one column deletion) and Section 6.3's
first three benchmark completely positive matrices $A_1, A_2, A_3(k)$ (with $A_4$ formalized in
`Papers.«arxiv-2102.08048».SpecialMatrixA4`) satisfying $r_{\mathrm{cp}}(A) > \mathrm{rank}(A)$
of Zhenyue Zhang and Bingjie Li, *Exterior Point Method for Completely Positive Factorization*
(`arXiv:2102.08048v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.08048».cpfRelError`, `cpfRelError_eq_zero_iff`: relative Frobenius
  factorization error $\|A - \tilde B \tilde B^T\|_F / \|A\|_F$ and exact zero characterization.
- `Papers.«arxiv-2102.08048».colNormProfile`, `normalizeCols`,
  `euclidean_col_norm_eq_sqrt_sum_sq`: column-norm distribution family
  $b_i = 1 - (1 - b_{\min})\frac{i^d - 1}{r^d - 1} \in [b_{\min}, 1]$ and Euclidean column
  rescaling.
- `Papers.«arxiv-2102.08048».approxCPRankDeletion_error`,
  `approxCPRankDeletion_error_bMin_sq`: rank-one last-column deletion theorems showing $\hat A$ is
  completely positive of CP-rank at most $r$ with $\|A - \hat A\|_F = d_r = b_{\min}^2$.
- `Papers.«arxiv-2102.08048».specialMatrixA1`, `specialFactorB1`: $4 \times 4$ matrix with
  $(\mathrm{rank}, r_{\mathrm{cp}}) = (3, 4)$ and explicit strict CPF.
- `Papers.«arxiv-2102.08048».specialMatrixA2`, `specialFactorB2`: $5 \times 5$ matrix
  $A_2 = W D W^T$ with $(\mathrm{rank}, r_{\mathrm{cp}}) = (3, 5)$ attaining the Barioli–Berman
  bound $\frac{r(r+1)}{2} - 1$ and explicit strict CPF.
- `Papers.«arxiv-2102.08048».specialMatrixA3`, `specialFactorB3`: $2k \times 2k$ diagonally
  dominant block family with $(\mathrm{rank}, r_{\mathrm{cp}}) = (2k - 1, k^2)$, zero diagonal
  dominance excess, Kaykobad bound, and explicit strict CPF.

## Source correspondence

- Source file: `EPM_CPF.tex` (`arXiv:2102.08048v1`)
- Section 4 (`lines 950–965, 1071–1073`, `\label{b_i}`): `cpfRelError`, `colNormProfile`,
  `normalizeCols`, `approxCPRankDeletion_error`, `approxCPRankDeletion_error_bMin_sq`.
- Section 6.3 (`lines 1418–1470`, `\label{factor dominant}`): `specialMatrixA1`,
  `specialMatrixA2`, `specialMatrixA3`, and their rank and CP-rank theorems (see
  `Papers.«arxiv-2102.08048».SpecialMatrixA4` for `A_4` and Appendix C).
-/

public section

namespace Papers.arxiv_2102_08048

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix

/-! ### Section 4: Relative Error, Column-Norm Distribution, and Approximate CP-Rank Deficiency -/

section Section4

/-- Relative Frobenius factorization error `‖A - B * Bᵀ‖ / ‖A‖` measuring CPF accuracy. -/
noncomputable def cpfRelError {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n k ℝ) : ℝ :=
  ‖A - B * Bᵀ‖ / ‖A‖

theorem cpfRelError_def {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n k ℝ) :
    cpfRelError A B = ‖A - B * Bᵀ‖ / ‖A‖ := by rfl

theorem cpfRelError_nonneg {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n k ℝ) : 0 ≤ cpfRelError A B :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem cpfRelError_eq_zero_of_isCPFFactor {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n k ℝ} (h : IsCPFFactor A B) :
    cpfRelError A B = 0 := by
  rw [isCPFFactor_iff] at h
  rw [cpfRelError_def, sub_eq_zero.mpr h.2, norm_zero, zero_div]

@[grind =]
theorem cpfRelError_eq_zero_iff {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n k ℝ} (hA : A ≠ 0) (hB : B.IsEntrywiseNonneg) :
    cpfRelError A B = 0 ↔ IsCPFFactor A B := by
  rw [cpfRelError_def, isCPFFactor_iff, div_eq_zero_iff]
  have hAnorm : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  refine ⟨fun h ↦ ?_, fun ⟨_, hAB⟩ ↦ Or.inl (by rw [sub_eq_zero.mpr hAB, norm_zero])⟩
  rcases h with h0 | h0
  · exact ⟨hB, sub_eq_zero.mp (norm_eq_zero.mp h0)⟩
  · exact absurd h0 hAnorm

/-- Column-norm distribution profile
`b_i = 1 - (1 - bMin) * (((i + 1) ^ d - 1) / (r ^ d - 1))` for `i : Fin r`. -/
noncomputable def colNormProfile (r : ℕ) (bMin d : ℝ) (i : Fin r) : ℝ :=
  1 - (1 - bMin) * ((((i.val : ℝ) + 1) ^ d - 1) / ((r : ℝ) ^ d - 1))

theorem colNormProfile_def (r : ℕ) (bMin d : ℝ) :
    colNormProfile r bMin d =
      fun i ↦ 1 - (1 - bMin) * ((((i.val : ℝ) + 1) ^ d - 1) / ((r : ℝ) ^ d - 1)) := by rfl

theorem colNormProfile_apply (r : ℕ) (bMin d : ℝ) (i : Fin r) :
    colNormProfile r bMin d i =
      1 - (1 - bMin) * ((((i.val : ℝ) + 1) ^ d - 1) / ((r : ℝ) ^ d - 1)) := by rfl

@[simp]
theorem colNormProfile_zero {r : ℕ} (hr : 0 < r) (bMin d : ℝ) :
    colNormProfile r bMin d ⟨0, hr⟩ = 1 := by
  simp [colNormProfile_apply]

theorem colNormProfile_last {r : ℕ} (hr : 2 ≤ r) (bMin : ℝ) {d : ℝ} (hd : d ≠ 0) :
    colNormProfile r bMin d ⟨r - 1, Nat.sub_lt (by omega) (by omega)⟩ = bMin := by
  rw [colNormProfile_apply]
  have hr1 : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  rw [hr1]
  have hr_gt : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hden : (r : ℝ) ^ d - 1 ≠ 0 := by
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have hgt : 1 < (r : ℝ) ^ (-d) := Real.one_lt_rpow hr_gt (neg_pos.mpr hneg)
      have hpos_r : (0 : ℝ) < (r : ℝ) := by linarith
      have heq : (r : ℝ) ^ d = ((r : ℝ) ^ (-d))⁻¹ := by simpa using Real.rpow_neg hpos_r.le (-d)
      have hlt : (r : ℝ) ^ d < 1 := heq ▸ inv_lt_one_of_one_lt₀ hgt
      linarith
    · linarith [Real.one_lt_rpow hr_gt hpos]
  rw [div_self hden]; ring

theorem colNormProfile_mem_Icc {r : ℕ} {bMin d : ℝ} (hb : bMin ≤ 1) (hd : d ≠ 0) (i : Fin r) :
    colNormProfile r bMin d i ∈ Set.Icc bMin 1 := by
  have hi_lt := i.isLt
  rcases Nat.lt_or_ge r 2 with hr_small | hr
  · have hr1 : r = 1 := by omega
    subst hr1
    have hi0 : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
    rw [hi0, colNormProfile_zero]
    exact ⟨hb, le_rfl⟩
  · rw [colNormProfile_apply, Set.mem_Icc]
    have hi_nn : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
    have hx_ge : (1 : ℝ) ≤ (i.val : ℝ) + 1 := by linarith
    have hx_le : (i.val : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hi_lt
    have hr_gt : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hx_pos : (0 : ℝ) < (i.val : ℝ) + 1 := by linarith
    have hratio :
        0 ≤ ((((i.val : ℝ) + 1) ^ d - 1) / ((r : ℝ) ^ d - 1)) ∧
          ((((i.val : ℝ) + 1) ^ d - 1) / ((r : ℝ) ^ d - 1)) ≤ 1 := by
      rcases lt_or_gt_of_ne hd with hneg | hpos
      · have hpos' : 0 < -d := neg_pos.mpr hneg
        have h1 : 1 ≤ ((i.val : ℝ) + 1) ^ (-d) := by
          simpa using Real.rpow_le_rpow zero_le_one hx_ge hpos'.le
        have h2 : ((i.val : ℝ) + 1) ^ (-d) ≤ (r : ℝ) ^ (-d) :=
          Real.rpow_le_rpow hx_pos.le hx_le hpos'.le
        have h3 : 1 < (r : ℝ) ^ (-d) := Real.one_lt_rpow hr_gt hpos'
        have hx_inv : ((i.val : ℝ) + 1) ^ d = (((i.val : ℝ) + 1) ^ (-d))⁻¹ := by
          simpa using Real.rpow_neg hx_pos.le (-d)
        have hr_inv : (r : ℝ) ^ d = ((r : ℝ) ^ (-d))⁻¹ := by
          simpa using Real.rpow_neg hr_pos.le (-d)
        have hx_le1 : ((i.val : ℝ) + 1) ^ d ≤ 1 := hx_inv ▸ inv_le_one_of_one_le₀ h1
        have hr_le_x : (r : ℝ) ^ d ≤ ((i.val : ℝ) + 1) ^ d := by
          rw [hr_inv, hx_inv]; exact inv_anti₀ (by linarith) h2
        have hr_lt1 : (r : ℝ) ^ d < 1 := hr_inv ▸ inv_lt_one_of_one_lt₀ h3
        have hrewrite :
            ((((i.val : ℝ) + 1) ^ d - 1) / ((r : ℝ) ^ d - 1)) =
              (1 - ((i.val : ℝ) + 1) ^ d) / (1 - (r : ℝ) ^ d) := by
          have : (r : ℝ) ^ d - 1 ≠ 0 := by linarith
          have : 1 - (r : ℝ) ^ d ≠ 0 := by linarith
          field_simp; ring
        rw [hrewrite]
        exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩
      · have h1 : 1 ≤ ((i.val : ℝ) + 1) ^ d := by
          simpa using Real.rpow_le_rpow zero_le_one hx_ge hpos.le
        have h2 : ((i.val : ℝ) + 1) ^ d ≤ (r : ℝ) ^ d :=
          Real.rpow_le_rpow hx_pos.le hx_le hpos.le
        have h3 : 1 < (r : ℝ) ^ d := Real.one_lt_rpow hr_gt hpos
        exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩
    have h1mb : 0 ≤ 1 - bMin := by linarith
    exact ⟨by nlinarith [hratio.2], by nlinarith [hratio.1]⟩

/-- Column rescaling `b_{ij} = B̂_{ij} * (b_j / ‖B̂_{·, j}‖_2)` assigning target Euclidean column
norms `b_j`. -/
noncomputable def normalizeCols {n k : Type*} [Fintype n]
    (B_hat : Matrix n k ℝ) (b : k → ℝ) : Matrix n k ℝ :=
  Matrix.of fun i j ↦ B_hat i j * (b j / ‖WithLp.toLp 2 (fun i' ↦ B_hat i' j)‖)

theorem normalizeCols_def {n k : Type*} [Fintype n]
    (B_hat : Matrix n k ℝ) (b : k → ℝ) :
    normalizeCols B_hat b =
      Matrix.of fun i j ↦ B_hat i j * (b j / ‖WithLp.toLp 2 (fun i' ↦ B_hat i' j)‖) := by rfl

@[simp, grind =]
theorem normalizeCols_apply {n k : Type*} [Fintype n]
    (B_hat : Matrix n k ℝ) (b : k → ℝ) (i : n) (j : k) :
    normalizeCols B_hat b i j =
      B_hat i j * (b j / ‖WithLp.toLp 2 (fun i' ↦ B_hat i' j)‖) := by rfl

theorem euclidean_col_norm_eq_sqrt_sum_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ i : n, v i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

theorem isEntrywiseNonneg_normalizeCols {n k : Type*} [Fintype n]
    {B_hat : Matrix n k ℝ} {b : k → ℝ}
    (hB : B_hat.IsEntrywiseNonneg) (hb : ∀ j, 0 ≤ b j) :
    (normalizeCols B_hat b).IsEntrywiseNonneg :=
  fun i j ↦ mul_nonneg (hB i j) (div_nonneg (hb j) (norm_nonneg _))

theorem col_norm_normalizeCols {n k : Type*} [Fintype n]
    {B_hat : Matrix n k ℝ} {b : k → ℝ} (j : k)
    (hcol : ∃ i : n, B_hat i j ≠ 0) (hb : 0 ≤ b j) :
    ‖WithLp.toLp 2 (fun i ↦ normalizeCols B_hat b i j)‖ = b j := by
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i ↦ B_hat i j)
  have hv_ne : v ≠ 0 := by
    rcases hcol with ⟨i, hi⟩
    intro hzero
    exact hi (by simpa [v] using congr_fun (congr_arg WithLp.ofLp hzero) i)
  have hnorm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  have hscale : WithLp.toLp 2 (fun i ↦ normalizeCols B_hat b i j) = (b j / ‖v‖) • v := by
    ext i; simp [v, normalizeCols_apply, mul_comm]
  rw [hscale, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hb (norm_nonneg v)), div_mul_cancel₀ _ hnorm_ne]

private theorem frobenius_norm_vecMulVec_self {n : Type*} [Fintype n] (v : n → ℝ)
    (hv : ‖WithLp.toLp 2 v‖ = 1) : ‖Matrix.vecMulVec v v‖ = 1 := by
  have hsum : ∑ i : n, v i ^ 2 = 1 := by
    have h1 := euclidean_col_norm_eq_sqrt_sum_sq v
    rw [hv] at h1
    have hnn : 0 ≤ ∑ i : n, v i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
    have hsq := congr_arg (· ^ 2) h1.symm
    simpa [Real.sq_sqrt hnn] using hsq
  have hnorm_sq : ‖Matrix.vecMulVec v v‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    calc
      ∑ i : n, ∑ j : n, Matrix.vecMulVec v v i j ^ 2
        = ∑ i : n, ∑ j : n, v i ^ 2 * v j ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              simp [Matrix.vecMulVec_apply]; ring
      _ = (∑ i : n, v i ^ 2) * (∑ j : n, v j ^ 2) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 1 := by rw [hsum]; ring
  nlinarith [norm_nonneg (Matrix.vecMulVec v v)]

private theorem isCompletelyPositive_sum_vecMulVec {n : Type*} {m : ℕ}
    (d : Fin m → ℝ) (u : Fin m → n → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hu : ∀ i k, 0 ≤ u i k) :
    (∑ i : Fin m, d i • Matrix.vecMulVec (u i) (u i)).IsCompletelyPositiveMatrix ∧
      (∑ i : Fin m, d i • Matrix.vecMulVec (u i) (u i)).completelyPositiveRank ≤ m := by
  let B : Matrix n (Fin m) ℝ := Matrix.of fun k i ↦ Real.sqrt (d i) * u i k
  have hB : B.IsEntrywiseNonneg := fun k i ↦ mul_nonneg (Real.sqrt_nonneg _) (hu i k)
  have hAB : (∑ i : Fin m, d i • Matrix.vecMulVec (u i) (u i)) = B * Bᵀ := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.mul_apply, transpose_apply, B, of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd i)
    linear_combination u i r * u i s * hsq.symm
  have hfac : IsCPFFactor (∑ i : Fin m, d i • Matrix.vecMulVec (u i) (u i)) B :=
    isCPFFactor_iff.mpr ⟨hB, hAB⟩
  exact ⟨hfac.isCompletelyPositive, by simpa using hfac.completelyPositiveRank_le⟩

/-- Section 4.3 rank-one last-column deletion theorem: deleting the last rank-one term yields a
completely positive matrix `Â` of CP-rank at most `r` with `‖A - Â‖ = d (Fin.last r)`. -/
theorem approxCPRankDeletion_error {n : Type*} [Fintype n] {r : ℕ}
    (u : Fin (r + 1) → n → ℝ) (d : Fin (r + 1) → ℝ)
    (hu_nonneg : ∀ i k, 0 ≤ u i k)
    (hu_unit : ∀ i, ‖WithLp.toLp 2 (u i)‖ = 1)
    (hd : ∀ i, 0 ≤ d i) :
    let A : Matrix n n ℝ := ∑ i : Fin (r + 1), d i • Matrix.vecMulVec (u i) (u i)
    let A_hat : Matrix n n ℝ :=
      ∑ i : Fin r, d i.castSucc • Matrix.vecMulVec (u i.castSucc) (u i.castSucc)
    A.IsCompletelyPositiveMatrix ∧ A_hat.IsCompletelyPositiveMatrix ∧
      A_hat.completelyPositiveRank ≤ r ∧ ‖A - A_hat‖ = d (Fin.last r) := by
  intro A A_hat
  have hA := isCompletelyPositive_sum_vecMulVec d u hd hu_nonneg
  have hA_hat := isCompletelyPositive_sum_vecMulVec
    (fun i : Fin r ↦ d i.castSucc) (fun i : Fin r ↦ u i.castSucc)
    (fun i ↦ hd i.castSucc) (fun i k ↦ hu_nonneg i.castSucc k)
  have hdiff :
      A - A_hat = d (Fin.last r) • Matrix.vecMulVec (u (Fin.last r)) (u (Fin.last r)) := by
    dsimp [A, A_hat]; rw [Fin.sum_univ_castSucc, add_sub_cancel_left]
  refine ⟨hA.1, hA_hat.1, hA_hat.2, ?_⟩
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hd (Fin.last r)),
    frobenius_norm_vecMulVec_self _ (hu_unit (Fin.last r)), mul_one]

/-- When `d (Fin.last r) = bMin ^ 2`, rank-one deletion incurs Frobenius error `bMin ^ 2`. -/
theorem approxCPRankDeletion_error_bMin_sq {n : Type*} [Fintype n] {r : ℕ}
    (u : Fin (r + 1) → n → ℝ) (d : Fin (r + 1) → ℝ) (bMin : ℝ)
    (hu_nonneg : ∀ i k, 0 ≤ u i k)
    (hu_unit : ∀ i, ‖WithLp.toLp 2 (u i)‖ = 1)
    (hd : ∀ i, 0 ≤ d i) (hlast : d (Fin.last r) = bMin ^ 2) :
    ‖(∑ i : Fin (r + 1), d i • Matrix.vecMulVec (u i) (u i)) -
      (∑ i : Fin r, d i.castSucc • Matrix.vecMulVec (u i.castSucc) (u i.castSucc))‖ =
      bMin ^ 2 := by
  rw [(approxCPRankDeletion_error u d hu_nonneg hu_unit hd).2.2.2, hlast]

end Section4

/-! ### Section 6.3, Matrix $A_1$: $4 \times 4$ Matrix with `(rank, cpRank) = (3, 4)` -/

section MatrixA1

/-- The $4 \times 4$ completely positive benchmark matrix `A_1` of rank `3` and CP-rank `4`. -/
def specialMatrixA1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![6, 3, 3, 0], ![3, 5, 1, 3], ![3, 1, 5, 3], ![0, 3, 3, 6]]

theorem specialMatrixA1_def :
    specialMatrixA1 =
      Matrix.of ![![6, 3, 3, 0], ![3, 5, 1, 3], ![3, 1, 5, 3], ![0, 3, 3, 6]] := by rfl

/-- Explicit $4 \times 4$ nonnegative factor `B_1` satisfying `A_1 = B_1 * B_1ᵀ`. -/
noncomputable def specialFactorB1 : Matrix (Fin 4) (Fin 4) ℝ :=
  let a := (Real.sqrt 3 + Real.sqrt 2) / 2
  let b := (Real.sqrt 3 - Real.sqrt 2) / 2
  Matrix.of ![![Real.sqrt 3, Real.sqrt 3, 0, 0], ![a, b, a, b], ![b, a, b, a],
    ![0, 0, Real.sqrt 3, Real.sqrt 3]]

theorem specialFactorB1_def :
    specialFactorB1 =
      Matrix.of ![![Real.sqrt 3, Real.sqrt 3, 0, 0],
        ![(Real.sqrt 3 + Real.sqrt 2) / 2, (Real.sqrt 3 - Real.sqrt 2) / 2,
          (Real.sqrt 3 + Real.sqrt 2) / 2, (Real.sqrt 3 - Real.sqrt 2) / 2],
        ![(Real.sqrt 3 - Real.sqrt 2) / 2, (Real.sqrt 3 + Real.sqrt 2) / 2,
          (Real.sqrt 3 - Real.sqrt 2) / 2, (Real.sqrt 3 + Real.sqrt 2) / 2],
        ![0, 0, Real.sqrt 3, Real.sqrt 3]] := by rfl

theorem isCPFFactor_specialMatrixA1 : IsCPFFactor specialMatrixA1 specialFactorB1 := by
  rw [isCPFFactor_iff]
  have hs23 : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [specialFactorB1_def] <;>
      linarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [specialMatrixA1_def, specialFactorB1_def, Matrix.mul_apply, Fin.sum_univ_four] <;>
      nlinarith [hs3_sq, hs2_sq]

theorem isCompletelyPositive_specialMatrixA1 : specialMatrixA1.IsCompletelyPositiveMatrix :=
  isCPFFactor_specialMatrixA1.isCompletelyPositive

theorem isSymm_specialMatrixA1 : specialMatrixA1.IsSymm :=
  isCompletelyPositive_specialMatrixA1.isSymm

theorem isEntrywiseNonneg_specialMatrixA1 : specialMatrixA1.IsEntrywiseNonneg :=
  isCompletelyPositive_specialMatrixA1.isEntrywiseNonneg

theorem rank_specialMatrixA1 : specialMatrixA1.rank = 3 := by
  let v : Fin 4 → ℝ := ![1, -1, -1, 1]
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; norm_num [v] at h0
  have hker : LinearMap.ker specialMatrixA1.mulVecLin = ℝ ∙ v := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hw
      have hw0 : (specialMatrixA1 *ᵥ w) 0 = 0 := congr_fun hw 0
      have hw1 : (specialMatrixA1 *ᵥ w) 1 = 0 := congr_fun hw 1
      have hw2 : (specialMatrixA1 *ᵥ w) 2 = 0 := congr_fun hw 2
      have hw3 : (specialMatrixA1 *ᵥ w) 3 = 0 := congr_fun hw 3
      simp [specialMatrixA1_def, mulVec, dotProduct, Fin.sum_univ_four] at hw0 hw1 hw2 hw3
      refine ⟨w 0, ?_⟩
      ext i; fin_cases i <;> simp [v] <;> linarith
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;>
        simp [specialMatrixA1_def, v, mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have hnull : Module.finrank ℝ (LinearMap.ker specialMatrixA1.mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton hv_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker specialMatrixA1.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin, hnull] at hrn
  change Module.finrank ℝ (LinearMap.range specialMatrixA1.mulVecLin) = 3
  omega

private theorem not_hasNonnegFactorization_three_specialMatrixA1 :
    ¬ ∃ B : Matrix (Fin 4) (Fin 3) ℝ, B.IsEntrywiseNonneg ∧ specialMatrixA1 = B * Bᵀ := by
  rintro ⟨B, hB, hAB⟩
  have entry (i j : Fin 4) : ∑ l : Fin 3, B i l * B j l = specialMatrixA1 i j := by
    simpa [Matrix.mul_apply] using (congr_fun (congr_fun hAB i) j).symm
  have h03 : ∀ l : Fin 3, B 0 l = 0 ∨ B 3 l = 0 := by
    have hsum := entry 0 3; simp [specialMatrixA1_def, Fin.sum_univ_three] at hsum
    have p0 := mul_nonneg (hB 0 0) (hB 3 0); have p1 := mul_nonneg (hB 0 1) (hB 3 1)
    have p2 := mul_nonneg (hB 0 2) (hB 3 2)
    exact fun l ↦ mul_eq_zero.mp (by fin_cases l <;> (dsimp; linarith))
  have hsingle_or :
      (∃ l₀ : Fin 3, ∀ l : Fin 3, l ≠ l₀ → B 0 l = 0) ∨
        (∃ l₀ : Fin 3, ∀ l : Fin 3, l ≠ l₀ → B 3 l = 0) := by
    by_cases h00 : B 0 0 = 0 <;> by_cases h01 : B 0 1 = 0 <;> by_cases h02 : B 0 2 = 0
    · exact Or.inl ⟨0, fun l _ ↦ by fin_cases l <;> assumption⟩
    · exact Or.inl ⟨2, fun l hl ↦ by fin_cases l <;> simp_all⟩
    · exact Or.inl ⟨1, fun l hl ↦ by fin_cases l <;> simp_all⟩
    · have := (h03 1).resolve_left h01; have := (h03 2).resolve_left h02
      exact Or.inr ⟨0, fun l hl ↦ by fin_cases l <;> simp_all⟩
    · exact Or.inl ⟨0, fun l hl ↦ by fin_cases l <;> simp_all⟩
    · have := (h03 0).resolve_left h00; have := (h03 2).resolve_left h02
      exact Or.inr ⟨1, fun l hl ↦ by fin_cases l <;> simp_all⟩
    · have := (h03 0).resolve_left h00; have := (h03 1).resolve_left h01
      exact Or.inr ⟨2, fun l hl ↦ by fin_cases l <;> simp_all⟩
    · have := (h03 0).resolve_left h00; have := (h03 1).resolve_left h01
      exact Or.inr ⟨2, fun l hl ↦ by fin_cases l <;> simp_all⟩
  have h12 := entry 1 2; simp [specialMatrixA1_def, Fin.sum_univ_three] at h12
  have hp0 := mul_nonneg (hB 1 0) (hB 2 0); have hp1 := mul_nonneg (hB 1 1) (hB 2 1)
  have hp2 := mul_nonneg (hB 1 2) (hB 2 2)
  rcases hsingle_or with ⟨l₀, hl₀⟩ | ⟨l₀, hl₀⟩
  · have h00 := entry 0 0; have h01 := entry 0 1; have h02 := entry 0 2
    simp [specialMatrixA1_def, Fin.sum_univ_three] at h00 h01 h02
    fin_cases l₀ <;> (have zA := hl₀ 0; have zB := hl₀ 1; have zC := hl₀ 2; simp_all; nlinarith)
  · have h33 := entry 3 3; have h13 := entry 1 3; have h23 := entry 2 3
    simp [specialMatrixA1_def, Fin.sum_univ_three] at h33 h13 h23
    fin_cases l₀ <;> (have zA := hl₀ 0; have zB := hl₀ 1; have zC := hl₀ 2; simp_all; nlinarith)

theorem completelyPositiveRank_specialMatrixA1 :
    specialMatrixA1.completelyPositiveRank = 4 := by
  have hle : specialMatrixA1.completelyPositiveRank ≤ 4 := by
    simpa using isCPFFactor_specialMatrixA1.completelyPositiveRank_le
  have hge : 4 ≤ specialMatrixA1.completelyPositiveRank := by
    by_contra hlt
    exact not_hasNonnegFactorization_three_specialMatrixA1
      ((Matrix.completelyPositiveRank_le_iff isCompletelyPositive_specialMatrixA1).mp (by omega))
  omega

theorem isStrictCPF_specialMatrixA1 : IsStrictCPF specialMatrixA1 specialFactorB1 := by
  have hf := isCPFFactor_iff.mp isCPFFactor_specialMatrixA1
  exact isStrictCPF_iff.mpr ⟨hf.1, hf.2, by simp [completelyPositiveRank_specialMatrixA1]⟩

theorem rank_lt_completelyPositiveRank_specialMatrixA1 :
    specialMatrixA1.rank < specialMatrixA1.completelyPositiveRank := by
  rw [rank_specialMatrixA1, completelyPositiveRank_specialMatrixA1]; omega

end MatrixA1

/-! ### Section 6.3, Matrix $A_2$: $5 \times 5$ Matrix $W D W^T$ with `(rank, cpRank) = (3, 5)` -/

section MatrixA2

/-- Constant `a = (√5 - 1) / 4` appearing in `specialW2`. -/
noncomputable def specialConstA2a : ℝ := (Real.sqrt 5 - 1) / 4

theorem specialConstA2a_def : specialConstA2a = (Real.sqrt 5 - 1) / 4 := by rfl

/-- Constant `b = (√5 + 1) / 4` appearing in `specialW2`. -/
noncomputable def specialConstA2b : ℝ := (Real.sqrt 5 + 1) / 4

theorem specialConstA2b_def : specialConstA2b = (Real.sqrt 5 + 1) / 4 := by rfl

/-- Factor matrix `W : Matrix (Fin 5) (Fin 3) ℝ` defining `A_2 = W * D * Wᵀ`. -/
noncomputable def specialW2 : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 1],
    ![specialConstA2a, Real.sqrt specialConstA2b, 1],
    ![-specialConstA2b, Real.sqrt specialConstA2a, 1],
    ![-specialConstA2b, -Real.sqrt specialConstA2a, 1],
    ![specialConstA2a, -Real.sqrt specialConstA2b, 1]]

theorem specialW2_def :
    specialW2 =
      Matrix.of ![![1, 0, 1],
        ![specialConstA2a, Real.sqrt specialConstA2b, 1],
        ![-specialConstA2b, Real.sqrt specialConstA2a, 1],
        ![-specialConstA2b, -Real.sqrt specialConstA2a, 1],
        ![specialConstA2a, -Real.sqrt specialConstA2b, 1]] := by rfl

/-- Diagonal scaling matrix `D = diag(2, √5, (3 + √5) / 2)` in `A_2 = W * D * Wᵀ`. -/
noncomputable def specialD2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![2, Real.sqrt 5, (3 + Real.sqrt 5) / 2]

theorem specialD2_def :
    specialD2 = Matrix.diagonal ![2, Real.sqrt 5, (3 + Real.sqrt 5) / 2] := by rfl

/-- The $5 \times 5$ completely positive benchmark matrix `A_2 = W * D * Wᵀ`. -/
noncomputable def specialMatrixA2 : Matrix (Fin 5) (Fin 5) ℝ :=
  specialW2 * specialD2 * specialW2ᵀ

theorem specialMatrixA2_def : specialMatrixA2 = specialW2 * specialD2 * specialW2ᵀ := by rfl

/-- Explicit $5 \times 5$ circulant nonnegative factor `B_2` with `φ = (1 + √5) / 2`. -/
noncomputable def specialFactorB2 : Matrix (Fin 5) (Fin 5) ℝ :=
  let φ := (1 + Real.sqrt 5) / 2
  Matrix.of ![![1, 0, 0, 1, φ], ![φ, 1, 0, 0, 1], ![1, φ, 1, 0, 0],
    ![0, 1, φ, 1, 0], ![0, 0, 1, φ, 1]]

theorem specialFactorB2_def :
    specialFactorB2 =
      Matrix.of ![![1, 0, 0, 1, (1 + Real.sqrt 5) / 2],
        ![(1 + Real.sqrt 5) / 2, 1, 0, 0, 1],
        ![1, (1 + Real.sqrt 5) / 2, 1, 0, 0],
        ![0, 1, (1 + Real.sqrt 5) / 2, 1, 0],
        ![0, 0, 1, (1 + Real.sqrt 5) / 2, 1]] := by rfl

private theorem sqrt5_gt_two : 2 < Real.sqrt 5 := by
  have h4 : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  rw [← h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem specialConstA2_relations :
    0 < specialConstA2a ∧ 0 < specialConstA2b ∧
      Real.sqrt specialConstA2a ^ 2 = specialConstA2a ∧
      Real.sqrt specialConstA2b ^ 2 = specialConstA2b ∧
      Real.sqrt specialConstA2a * Real.sqrt specialConstA2b = 1 / 2 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt : 2 < Real.sqrt 5 := sqrt5_gt_two
  have ha : 0 < specialConstA2a := by rw [specialConstA2a_def]; linarith
  have hb : 0 < specialConstA2b := by rw [specialConstA2b_def]; linarith
  have hab : specialConstA2a * specialConstA2b = 1 / 4 := by
    rw [specialConstA2a_def, specialConstA2b_def]; nlinarith [hs5]
  have hmul : Real.sqrt specialConstA2a * Real.sqrt specialConstA2b = 1 / 2 := by
    rw [← Real.sqrt_mul ha.le, hab, Real.sqrt_eq_iff_eq_sq] <;> norm_num
  exact ⟨ha, hb, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, hmul⟩

theorem isCPFFactor_specialMatrixA2 : IsCPFFactor specialMatrixA2 specialFactorB2 := by
  rw [isCPFFactor_iff]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨ha, hb, _, _, hmul_ab⟩ := specialConstA2_relations
  have hmul_a : Real.sqrt specialConstA2a * Real.sqrt specialConstA2a = specialConstA2a :=
    Real.mul_self_sqrt ha.le
  have hmul_b : Real.sqrt specialConstA2b * Real.sqrt specialConstA2b = specialConstA2b :=
    Real.mul_self_sqrt hb.le
  have hmul_ba : Real.sqrt specialConstA2b * Real.sqrt specialConstA2a = 1 / 2 := by linarith
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [specialFactorB2_def] <;> linarith [Real.sqrt_nonneg 5]
  · ext i j
    have hLHS : specialMatrixA2 i j =
        2 * (specialW2 i 0 * specialW2 j 0) +
          Real.sqrt 5 * (specialW2 i 1 * specialW2 j 1) +
          ((3 + Real.sqrt 5) / 2) * (specialW2 i 2 * specialW2 j 2) := by
      rw [specialMatrixA2_def, Matrix.mul_apply, Fin.sum_univ_three]
      simp [specialD2_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [hLHS, Matrix.mul_apply, Fin.sum_univ_five]
    (fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        specialW2_def, specialFactorB2_def, of_apply, transpose_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        neg_mul, mul_neg, neg_neg, mul_zero, zero_mul,
        hmul_a, hmul_b, hmul_ab, hmul_ba] <;>
      simp only [specialConstA2a_def, specialConstA2b_def, one_mul] <;>
      ring_nf) <;>
      (rw [hs5]; ring)

theorem isCompletelyPositive_specialMatrixA2 : specialMatrixA2.IsCompletelyPositiveMatrix :=
  isCPFFactor_specialMatrixA2.isCompletelyPositive

theorem isSymm_specialMatrixA2 : specialMatrixA2.IsSymm :=
  isCompletelyPositive_specialMatrixA2.isSymm

theorem isEntrywiseNonneg_specialMatrixA2 : specialMatrixA2.IsEntrywiseNonneg :=
  isCompletelyPositive_specialMatrixA2.isEntrywiseNonneg

theorem rank_specialMatrixA2 : specialMatrixA2.rank = 3 := by
  have hle : specialMatrixA2.rank ≤ 3 := by
    rw [specialMatrixA2_def]
    exact (Matrix.rank_mul_le_right (specialW2 * specialD2) specialW2ᵀ).trans
      (by simpa using Matrix.rank_le_card_height specialW2ᵀ)
  have hWTW : specialW2ᵀ * specialW2 = Matrix.diagonal ![5 / 2, Real.sqrt 5, 5] := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    obtain ⟨_, _, hsq_a, hsq_b, _⟩ := specialConstA2_relations
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [specialW2_def, Matrix.mul_apply, Fin.sum_univ_five] <;>
      nlinarith [hs5, hsq_a, hsq_b, specialConstA2a_def, specialConstA2b_def]
  let M : Matrix (Fin 3) (Fin 3) ℝ := specialW2ᵀ * specialMatrixA2 * specialW2
  have hM : M = Matrix.diagonal ![25 / 2, 5 * Real.sqrt 5, 25 * (3 + Real.sqrt 5) / 2] := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hassoc : M = (specialW2ᵀ * specialW2) * specialD2 * (specialW2ᵀ * specialW2) := by
      simp only [M, specialMatrixA2_def, Matrix.mul_assoc]
    rw [hassoc, hWTW, specialD2_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> nlinarith [hs5]
  have hM_rank : M.rank = 3 := by
    classical
    rw [hM, Matrix.rank_diagonal]
    have hgt : 2 < Real.sqrt 5 := sqrt5_gt_two
    have huniv :
        (Finset.univ.filter fun i : Fin 3 ↦
          ![(25 / 2 : ℝ), 5 * Real.sqrt 5, 25 * (3 + Real.sqrt 5) / 2] i ≠ 0) =
          Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      (fin_cases i <;> simp); linarith
    rw [Fintype.card_subtype, huniv, Finset.card_univ, Fintype.card_fin]
  have hge : 3 ≤ specialMatrixA2.rank := by
    rw [← hM_rank]
    exact (Matrix.rank_mul_le_left _ specialW2).trans
      (Matrix.rank_mul_le_right specialW2ᵀ specialMatrixA2)
  omega

private noncomputable def a2Ray (r : Fin 5) (i : Fin 5) : ℝ :=
  specialFactorB2 i r

private theorem a2_col_in_cone (y : Fin 5 → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hu1 : y 0 - ((1 + Real.sqrt 5) / 2) * y 1 + ((1 + Real.sqrt 5) / 2) * y 2 - y 3 = 0)
    (hu2 : y 1 - ((1 + Real.sqrt 5) / 2) * y 2 + ((1 + Real.sqrt 5) / 2) * y 3 - y 4 = 0) :
    ∃ w : Fin 5 → ℝ, (∀ r, 0 ≤ w r) ∧ y = ∑ r : Fin 5, w r • a2Ray r := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_pos : 0 < φ := by dsimp [φ]; linarith [sqrt5_gt_two]
  have hφ_sq : φ ^ 2 = φ + 1 := by dsimp [φ]; nlinarith [hs5]
  have hy1 : y 1 = φ * y 2 - φ * y 3 + y 4 := by linarith
  have hy0 : y 0 = y 2 - φ * y 3 + φ * y 4 := by
    linear_combination hu1 + φ * hu2 + ((y 2 - y 3) / 4) * hs5
  by_cases hc1 : φ * y 4 ≤ y 3
  · refine ⟨![y 0, y 3 - φ * y 4, y 4, 0, 0], fun r ↦ by
      (fin_cases r <;> simp [hy 0, hy 4]); linarith, ?_⟩
    ext i
    (fin_cases i <;>
      simp [a2Ray, specialFactorB2_def, Fin.sum_univ_five, ← show φ = (1 + Real.sqrt 5) / 2
        from rfl, hy0, hy1] <;> ring_nf) <;> (rw [hφ_sq]; ring)
  · by_cases hc2 : φ * y 3 ≤ y 4
    · refine ⟨![y 2, 0, 0, y 3, y 4 - φ * y 3], fun r ↦ by
        (fin_cases r <;> simp [hy 2, hy 3]); linarith, ?_⟩
      ext i
      (fin_cases i <;>
        simp [a2Ray, specialFactorB2_def, Fin.sum_univ_five, ← show φ = (1 + Real.sqrt 5) / 2
          from rfl, hy0, hy1] <;> ring_nf); rw [hφ_sq]; ring
    · refine ⟨![y 1 / φ, 0, (φ * y 3 - y 4) / φ, (φ * y 4 - y 3) / φ, 0], ?_, ?_⟩
      · intro r
        fin_cases r <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, le_refl]
        · exact div_nonneg (hy 1) hφ_pos.le
        · exact div_nonneg (by linarith) hφ_pos.le
        · exact div_nonneg (by linarith) hφ_pos.le
      · have hφ_ne : φ ≠ 0 := hφ_pos.ne'
        ext i
        (fin_cases i <;>
          simp [a2Ray, specialFactorB2_def, Fin.sum_univ_five, ← show φ = (1 + Real.sqrt 5) / 2
            from rfl, hy0, hy1] <;> field_simp [hφ_ne] <;> ring_nf) <;> (rw [hφ_sq]; ring)

private noncomputable def a2QuadForm (y : Fin 5 → ℝ) : ℝ :=
  let φ := (1 + Real.sqrt 5) / 2
  (2 + φ ^ 2) * (∑ i : Fin 5, y i) ^ 2 - 5 * φ ^ 2 * (∑ i : Fin 5, y i ^ 2)

private theorem a2QuadForm_cone_nonneg_and_single_ray (w : Fin 5 → ℝ) (hw : ∀ r, 0 ≤ w r) :
    0 ≤ a2QuadForm (∑ r : Fin 5, w r • a2Ray r) ∧
      (a2QuadForm (∑ r : Fin 5, w r • a2Ray r) = 0 →
        ∃ r₀ : Fin 5, ∃ t : ℝ, 0 ≤ t ∧ (∑ r : Fin 5, w r • a2Ray r) = t • a2Ray r₀) := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_gt : 1 < φ := by dsimp [φ]; linarith [sqrt5_gt_two]
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hφ3 : φ ^ 3 = 2 * φ + 1 := by nlinarith [hφ_sq]
  have hφ4 : φ ^ 4 = 3 * φ + 2 := by nlinarith [hφ_sq]
  let adjSum : ℝ := w 0 * w 1 + w 1 * w 2 + w 2 * w 3 + w 3 * w 4 + w 4 * w 0
  let diagSum : ℝ := w 0 * w 2 + w 1 * w 3 + w 2 * w 4 + w 3 * w 0 + w 4 * w 1
  have hadj_nn : 0 ≤ adjSum := by dsimp [adjSum]; positivity [hw 0, hw 1, hw 2, hw 3, hw 4]
  have hdiag_nn : 0 ≤ diagSum := by dsimp [diagSum]; positivity [hw 0, hw 1, hw 2, hw 3, hw 4]
  have hq_eq :
      a2QuadForm (∑ r : Fin 5, w r • a2Ray r) =
        (10 * φ + 20) * adjSum + (40 * φ + 30) * diagSum := by
    dsimp [adjSum, diagSum]
    simp [a2QuadForm, a2Ray, specialFactorB2_def, Fin.sum_univ_five,
      ← show φ = (1 + Real.sqrt 5) / 2 from rfl]
    ring_nf; rw [hφ4, hφ3, hφ_sq]; ring
  refine ⟨by rw [hq_eq]; nlinarith, fun hq0 ↦ ?_⟩
  rw [hq_eq] at hq0
  have hadj0 : adjSum = 0 := by nlinarith
  have hdiag0 : diagSum = 0 := by nlinarith
  have hprod : ∀ r s : Fin 5, r ≠ s → w r * w s = 0 := by
    intro r s hrs
    dsimp [adjSum, diagSum] at hadj0 hdiag0
    have p01 := mul_nonneg (hw 0) (hw 1); have p12 := mul_nonneg (hw 1) (hw 2)
    have p23 := mul_nonneg (hw 2) (hw 3); have p34 := mul_nonneg (hw 3) (hw 4)
    have p40 := mul_nonneg (hw 4) (hw 0); have p02 := mul_nonneg (hw 0) (hw 2)
    have p13 := mul_nonneg (hw 1) (hw 3); have p24 := mul_nonneg (hw 2) (hw 4)
    have p30 := mul_nonneg (hw 3) (hw 0); have p41 := mul_nonneg (hw 4) (hw 1)
    fin_cases r <;> fin_cases s <;> try exact absurd rfl hrs
    all_goals dsimp; linarith
  by_cases hex : ∃ r₀ : Fin 5, w r₀ ≠ 0
  · rcases hex with ⟨r₀, hr₀⟩
    refine ⟨r₀, w r₀, hw r₀, Finset.sum_eq_single r₀ (fun r _ hne ↦ ?_) fun habs ↦
      absurd (Finset.mem_univ r₀) habs⟩
    simp [(mul_eq_zero.mp (hprod r r₀ hne)).resolve_right hr₀]
  · push Not at hex
    exact ⟨0, 0, le_rfl, by simp [hex]⟩

theorem completelyPositiveRank_specialMatrixA2 :
    specialMatrixA2.completelyPositiveRank = 5 := by
  have hle : specialMatrixA2.completelyPositiveRank ≤ 5 := by
    simpa using isCPFFactor_specialMatrixA2.completelyPositiveRank_le
  have hge : 5 ≤ specialMatrixA2.completelyPositiveRank := by
    obtain ⟨m, hm_eq⟩ : ∃ m, specialMatrixA2.completelyPositiveRank = m := ⟨_, rfl⟩
    rw [hm_eq]
    obtain ⟨Y, hY, hAY⟩ := hm_eq ▸
      Matrix.completelyPositiveRank_spec isCompletelyPositive_specialMatrixA2
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    have hφ_sq : φ ^ 2 = φ + 1 := by
      dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hBB : Y * Yᵀ = specialFactorB2 * specialFactorB2ᵀ := by
      rw [← hAY, (isCPFFactor_iff.mp isCPFFactor_specialMatrixA2).2]
    let u₁ : Fin 5 → ℝ := ![1, -φ, φ, -1, 0]
    let u₂ : Fin 5 → ℝ := ![0, 1, -φ, φ, -1]
    have horth (u : Fin 5 → ℝ) (hu : specialFactorB2ᵀ *ᵥ u = 0) (j : Fin m) :
        dotProduct u (fun i ↦ Y i j) = 0 := by
      have hsum_zero : ∑ l : Fin m, (dotProduct u (fun i ↦ Y i l)) ^ 2 = 0 := by
        calc
          ∑ l : Fin m, (dotProduct u (fun i ↦ Y i l)) ^ 2
            = dotProduct u ((Y * Yᵀ) *ᵥ u) := by
                simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply]
                simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
          _ = dotProduct u (specialFactorB2 *ᵥ (specialFactorB2ᵀ *ᵥ u)) := by
                rw [hBB, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hu, mulVec_zero, dotProduct_zero]
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp
        hsum_zero j (Finset.mem_univ j))
    have hu₁B : specialFactorB2ᵀ *ᵥ u₁ = 0 := by
      ext r; fin_cases r <;>
        simp [u₁, specialFactorB2_def, mulVec, dotProduct, Fin.sum_univ_five,
          ← show φ = (1 + Real.sqrt 5) / 2 from rfl] <;> nlinarith [hφ_sq]
    have hu₂B : specialFactorB2ᵀ *ᵥ u₂ = 0 := by
      ext r; fin_cases r <;>
        simp [u₂, specialFactorB2_def, mulVec, dotProduct, Fin.sum_univ_five,
          ← show φ = (1 + Real.sqrt 5) / 2 from rfl] <;> nlinarith [hφ_sq]
    have hcone : ∀ j : Fin m, ∃ w : Fin 5 → ℝ, (∀ r, 0 ≤ w r) ∧
        (fun i ↦ Y i j) = ∑ r : Fin 5, w r • a2Ray r := by
      intro j
      have heq1 : Y 0 j - ((1 + Real.sqrt 5) / 2) * Y 1 j +
          ((1 + Real.sqrt 5) / 2) * Y 2 j - Y 3 j = 0 := by
        have h1 := horth u₁ hu₁B j
        simp [u₁, φ, dotProduct, Fin.sum_univ_five] at h1
        linarith
      have heq2 : Y 1 j - ((1 + Real.sqrt 5) / 2) * Y 2 j +
          ((1 + Real.sqrt 5) / 2) * Y 3 j - Y 4 j = 0 := by
        have h2 := horth u₂ hu₂B j
        simp [u₂, φ, dotProduct, Fin.sum_univ_five] at h2
        linarith
      exact a2_col_in_cone (fun i ↦ Y i j) (fun i ↦ hY i j) heq1 heq2
    choose w hw hYw using hcone
    have hquad_sum {k : Type} [Fintype k] (M : Matrix (Fin 5) k ℝ) :
        (∑ l : k, a2QuadForm fun i ↦ M i l) =
          (2 + φ ^ 2) * (∑ a : Fin 5, ∑ b : Fin 5, (M * Mᵀ) a b) -
            5 * φ ^ 2 * (∑ a : Fin 5, (M * Mᵀ) a a) := by
      dsimp [a2QuadForm]
      simp only [← show φ = (1 + Real.sqrt 5) / 2 from rfl, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      congr 2
      · simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.mul_apply]
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [Matrix.mul_apply, sq]
    have hsum_q : (∑ j : Fin m, a2QuadForm fun i ↦ Y i j) = 0 := by
      rw [hquad_sum Y, hBB, ← hquad_sum specialFactorB2]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      fin_cases r <;>
        simp [a2QuadForm, specialFactorB2_def, Fin.sum_univ_five,
          ← show φ = (1 + Real.sqrt 5) / 2 from rfl] <;> nlinarith [hφ_sq]
    have hq_nonneg : ∀ j ∈ Finset.univ, 0 ≤ a2QuadForm (fun i ↦ Y i j) := fun j _ ↦ by
      rw [hYw j]; exact (a2QuadForm_cone_nonneg_and_single_ray (w j) (hw j)).1
    have hsingle : ∀ j : Fin m, ∃ r₀ : Fin 5, ∃ t : ℝ, 0 ≤ t ∧
        (fun i ↦ Y i j) = t • a2Ray r₀ := fun j ↦ by
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hq_nonneg).mp hsum_q j (Finset.mem_univ j)
      rw [hYw j] at hj0 ⊢
      exact (a2QuadForm_cone_nonneg_and_single_ray (w j) (hw j)).2 hj0
    choose rayIdx wt _ hYray using hsingle
    have hsurj : Function.Surjective rayIdx := by
      intro r
      let p : Fin 5 × Fin 5 := ![((0 : Fin 5), 2), (1, 3), (2, 4), (3, 0), (4, 1)] r
      have hp_pos : (specialFactorB2 * specialFactorB2ᵀ) p.1 p.2 = 1 := by
        fin_cases r <;> simp [p, specialFactorB2_def, Matrix.mul_apply, Fin.sum_univ_five]
      have hsum_p : ∑ j : Fin m, Y p.1 j * Y p.2 j = 1 := by
        simpa [Matrix.mul_apply, hp_pos] using congr_fun (congr_fun hBB p.1) p.2
      have hex_j : ∃ j : Fin m, Y p.1 j * Y p.2 j ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ j : Fin m, Y p.1 j * Y p.2 j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
        linarith
      rcases hex_j with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      have hp1 := congr_fun (hYray j) p.1; have hp2 := congr_fun (hYray j) p.2
      simp only [Pi.smul_apply, smul_eq_mul] at hp1 hp2
      rw [hp1, hp2] at hj
      by_contra hne
      have hz : a2Ray (rayIdx j) p.1 * a2Ray (rayIdx j) p.2 = 0 := by
        generalize hk : rayIdx j = k at hne ⊢
        fin_cases r <;> fin_cases k <;> try exact absurd rfl hne
        all_goals simp [p, a2Ray, specialFactorB2_def]
      exact hj (by linear_combination wt j * wt j * hz)
    exact Fintype.card_fin 5 ▸ Fintype.card_fin m ▸ Fintype.card_le_of_surjective rayIdx hsurj
  omega

theorem isStrictCPF_specialMatrixA2 : IsStrictCPF specialMatrixA2 specialFactorB2 := by
  have hf := isCPFFactor_iff.mp isCPFFactor_specialMatrixA2
  exact isStrictCPF_iff.mpr ⟨hf.1, hf.2, by simp [completelyPositiveRank_specialMatrixA2]⟩

theorem specialMatrixA2_attains_barioli_berman_bound :
    specialMatrixA2.completelyPositiveRank =
      specialMatrixA2.rank * (specialMatrixA2.rank + 1) / 2 - 1 := by
  rw [completelyPositiveRank_specialMatrixA2, rank_specialMatrixA2]

end MatrixA2

/-! ### Section 6.3, Matrix Family $A_3(k)$: $2k \times 2k$ Diagonally Dominant Family -/

section MatrixA3

/-- The $2k \times 2k$ symmetric diagonally dominant benchmark matrix
`A_3(k) = [[I_k, (1/k) J_k], [(1/k) J_k, I_k]]` on `Fin k ⊕ Fin k`. -/
noncomputable def specialMatrixA3 (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks 1 ((1 / (k : ℝ)) • Matrix.of fun _ _ ↦ 1)
    ((1 / (k : ℝ)) • Matrix.of fun _ _ ↦ 1) 1

theorem specialMatrixA3_def (k : ℕ) :
    specialMatrixA3 k =
      Matrix.fromBlocks 1 ((1 / (k : ℝ)) • Matrix.of fun _ _ ↦ 1)
        ((1 / (k : ℝ)) • Matrix.of fun _ _ ↦ 1) 1 := by rfl

/-- Explicit `(Fin k × Fin k)`-indexed nonnegative factor `B_3(k)` with columns
`(1 / √k) • (e_{inl i} + e_{inr j})`, matching Kaykobad's edge decomposition. -/
noncomputable def specialFactorB3 (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k × Fin k) ℝ :=
  Matrix.of fun r p ↦
    match r with
    | Sum.inl i => if i = p.1 then 1 / Real.sqrt k else 0
    | Sum.inr j => if j = p.2 then 1 / Real.sqrt k else 0

theorem specialFactorB3_def (k : ℕ) :
    specialFactorB3 k =
      Matrix.of fun r p ↦
        match r with
        | Sum.inl i => if i = p.1 then 1 / Real.sqrt k else 0
        | Sum.inr j => if j = p.2 then 1 / Real.sqrt k else 0 := by rfl

theorem isSymm_specialMatrixA3 (k : ℕ) : (specialMatrixA3 k).IsSymm := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;>
    simp [specialMatrixA3_def, Matrix.one_apply, eq_comm]

theorem isEntrywiseNonneg_specialMatrixA3 (k : ℕ) : (specialMatrixA3 k).IsEntrywiseNonneg := by
  rintro (i | i) (j | j) <;> dsimp [specialMatrixA3, Matrix.one_apply]
  · split_ifs <;> positivity
  · positivity
  · positivity
  · split_ifs <;> positivity

theorem diagonalDominanceExcess_specialMatrixA3 {k : ℕ} (hk : 1 ≤ k) (x : Fin k ⊕ Fin k) :
    (specialMatrixA3 k).diagonalDominanceExcess x = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.diagonalDominanceExcess_apply]
  have htot :=
    Finset.sum_erase_add Finset.univ (fun y ↦ specialMatrixA3 k x y) (Finset.mem_univ x)
  rcases x with i | j
  · have hcalc : (∑ y : Fin k ⊕ Fin k, specialMatrixA3 k (Sum.inl i) y) = 2 := by
      rw [Fintype.sum_sum_type]; simp [specialMatrixA3_def, Matrix.one_apply, hk_ne]; ring
    have hdiag : specialMatrixA3 k (Sum.inl i) (Sum.inl i) = 1 := by simp [specialMatrixA3_def]
    linarith
  · have hcalc : (∑ y : Fin k ⊕ Fin k, specialMatrixA3 k (Sum.inr j) y) = 2 := by
      rw [Fintype.sum_sum_type]; simp [specialMatrixA3_def, Matrix.one_apply, hk_ne]; ring
    have hdiag : specialMatrixA3 k (Sum.inr j) (Sum.inr j) = 1 := by simp [specialMatrixA3_def]
    linarith

theorem isDiagonallyDominant_specialMatrixA3 (k : ℕ) :
    (specialMatrixA3 k).IsRowDiagDominant := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Matrix.isRowDiagDominant_iff]; rintro (i | j) <;> exact Fin.elim0 ‹_›
  · rw [Matrix.isRowDiagDominant_iff_diagonalDominanceExcess_nonneg
      (isEntrywiseNonneg_specialMatrixA3 k)]
    intro x; rw [diagonalDominanceExcess_specialMatrixA3 hk]

theorem isCompletelyPositive_specialMatrixA3_of_kaykobad (k : ℕ) :
    (specialMatrixA3 k).IsCompletelyPositiveMatrix :=
  Matrix.isCompletelyPositiveMatrix_of_isRowDiagDominant (isSymm_specialMatrixA3 k)
    (isEntrywiseNonneg_specialMatrixA3 k) (isDiagonallyDominant_specialMatrixA3 k)

/-- Kaykobad's diagonal-dominance upper bound applied directly to `specialMatrixA3 k` via the
lexicographic linear order `Fin k ⊕ₗ Fin k`, yielding `completelyPositiveRank ≤ k ^ 2`. -/
theorem completelyPositiveRank_specialMatrixA3_le_of_kaykobad {k : ℕ} (hk : 1 ≤ k) :
    (specialMatrixA3 k).completelyPositiveRank ≤ k ^ 2 := by
  let A_lex : Matrix (Fin k ⊕ₗ Fin k) (Fin k ⊕ₗ Fin k) ℝ :=
    (specialMatrixA3 k).submatrix ofLex ofLex
  have hSymm : A_lex.IsSymm := (isSymm_specialMatrixA3 k).submatrix ofLex
  have hNonneg : A_lex.IsEntrywiseNonneg :=
    fun x y ↦ isEntrywiseNonneg_specialMatrixA3 k (ofLex x) (ofLex y)
  have hExcess : ∀ x : Fin k ⊕ₗ Fin k, A_lex.diagonalDominanceExcess x = 0 := by
    intro x; rw [Matrix.diagonalDominanceExcess_apply]
    have hsum : (∑ y ∈ Finset.univ.erase x, A_lex x y) =
        ∑ y ∈ Finset.univ.erase (ofLex x), specialMatrixA3 k (ofLex x) y := by
      refine Finset.sum_bij (fun y _ ↦ ofLex y) ?_ (fun _ _ _ _ h ↦ ofLex.injective h) ?_
        fun _ _ ↦ rfl
      · exact fun y hy ↦ Finset.mem_erase.mpr ⟨ofLex.injective.ne (Finset.mem_erase.mp hy).1,
          Finset.mem_univ _⟩
      · exact fun z hz ↦ ⟨toLex z, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hz).1
          (congr_arg ofLex h), Finset.mem_univ _⟩, rfl⟩
    rw [hsum]; change specialMatrixA3 k (ofLex x) (ofLex x) - _ = 0
    rw [← Matrix.diagonalDominanceExcess_apply, diagonalDominanceExcess_specialMatrixA3 hk]
  have hDom : A_lex.IsRowDiagDominant := by
    rw [Matrix.isRowDiagDominant_iff_diagonalDominanceExcess_nonneg hNonneg]
    intro x; rw [hExcess x]
  have hbound := Matrix.completelyPositiveRank_le_of_isRowDiagDominant hSymm hNonneg hDom
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hE : (Finset.univ.filter fun p : (Fin k ⊕ₗ Fin k) × (Fin k ⊕ₗ Fin k) ↦
      p.1 < p.2 ∧ A_lex p.1 p.2 ≠ 0).card = k ^ 2 := by
    let f : Fin k × Fin k ↪ (Fin k ⊕ₗ Fin k) × (Fin k ⊕ₗ Fin k) :=
      ⟨fun q ↦ (toLex (Sum.inl q.1), toLex (Sum.inr q.2)), fun q₁ q₂ h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Sum.inl.inj (toLex.injective h1)) (Sum.inr.inj (toLex.injective h2))⟩
    have hmap : (Finset.univ.filter fun p : (Fin k ⊕ₗ Fin k) × (Fin k ⊕ₗ Fin k) ↦
        p.1 < p.2 ∧ A_lex p.1 p.2 ≠ 0) = Finset.univ.map f := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Prod.exists]
      rcases hx : ofLex x with i | i <;> rcases hy : ofLex y with j | j
      · have hx' : x = toLex (Sum.inl i) := hx ▸ rfl
        have hy' : y = toLex (Sum.inl j) := hy ▸ rfl; subst hx' hy'
        simp only [Sum.Lex.inl_lt_inl_iff, A_lex, submatrix_apply, ofLex_toLex,
          specialMatrixA3_def, fromBlocks_apply₁₁, Matrix.one_apply, f]
        exact ⟨fun ⟨hij, hne⟩ ↦ absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne) hne,
          fun ⟨_, _, h⟩ ↦ nomatch toLex.injective (Prod.mk.inj h).2⟩
      · have hx' : x = toLex (Sum.inl i) := hx ▸ rfl
        have hy' : y = toLex (Sum.inr j) := hy ▸ rfl; subst hx' hy'
        exact ⟨fun _ ↦ ⟨i, j, rfl⟩,
          fun _ ↦ by simp [Sum.Lex.sep, A_lex, specialMatrixA3_def, hk_ne]⟩
      · have hx' : x = toLex (Sum.inr i) := hx ▸ rfl
        have hy' : y = toLex (Sum.inl j) := hy ▸ rfl; subst hx' hy'
        exact ⟨fun h ↦ by simp at h, fun ⟨_, _, h⟩ ↦ nomatch toLex.injective (Prod.mk.inj h).1⟩
      · have hx' : x = toLex (Sum.inr i) := hx ▸ rfl
        have hy' : y = toLex (Sum.inr j) := hy ▸ rfl; subst hx' hy'
        simp only [Sum.Lex.inr_lt_inr_iff, A_lex, submatrix_apply, ofLex_toLex,
          specialMatrixA3_def, fromBlocks_apply₂₂, Matrix.one_apply, f]
        exact ⟨fun ⟨hij, hne⟩ ↦ absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hij.ne) hne,
          fun ⟨_, _, h⟩ ↦ nomatch toLex.injective (Prod.mk.inj h).1⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hcp_eq : (specialMatrixA3 k).completelyPositiveRank ≤ A_lex.completelyPositiveRank := by
    rcases Matrix.completelyPositiveRank_spec
      (Matrix.isCompletelyPositiveMatrix_of_isRowDiagDominant hSymm hNonneg hDom)
      with ⟨B, hB, hAB⟩
    have hEq : specialMatrixA3 k = (B.submatrix toLex id) * (B.submatrix toLex id)ᵀ := by
      ext r s; simpa [A_lex, Matrix.mul_apply] using congr_fun (congr_fun hAB (toLex r)) (toLex s)
    rw [hEq]
    exact Matrix.completelyPositiveRank_le fun r c ↦ hB (toLex r) c
  rw [hE] at hbound
  refine hcp_eq.trans (hbound.trans_eq ?_)
  rw [Nat.add_eq_left, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hne
  exact hne (by convert hExcess x)

theorem isCPFFactor_specialMatrixA3 {k : ℕ} (hk : 1 ≤ k) :
    IsCPFFactor (specialMatrixA3 k) (specialFactorB3 k) := by
  rw [isCPFFactor_iff]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hinv_sq : (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ = (k : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hk_pos.le]
  refine ⟨?_, Matrix.ext fun r s ↦ ?_⟩
  · rintro (i | j) p <;> simp only [specialFactorB3_def, of_apply] <;> split_ifs <;> positivity
  · rcases r with i | i <;> rcases s with j | j
    · simp only [specialMatrixA3_def, fromBlocks_apply₁₁, Matrix.one_apply, Matrix.mul_apply,
        transpose_apply, specialFactorB3_def, of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [hinv_sq, mul_inv_cancel₀ hk_pos.ne']
        · simp [hij, Ne.symm hij]
      · exact fun a _ hai ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hai]
      · exact fun habs ↦ absurd (Finset.mem_univ i) habs
    · simp only [specialMatrixA3_def, fromBlocks_apply₁₂, Matrix.smul_apply, of_apply,
        smul_eq_mul, mul_one, Matrix.mul_apply, transpose_apply, specialFactorB3_def,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [hinv_sq]
      · exact fun b _ hbj ↦ by simp [Ne.symm hbj]
      · exact fun habs ↦ absurd (Finset.mem_univ j) habs
      · exact fun a _ hai ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hai]
      · exact fun habs ↦ absurd (Finset.mem_univ i) habs
    · simp only [specialMatrixA3_def, fromBlocks_apply₂₁, Matrix.smul_apply, of_apply,
        smul_eq_mul, mul_one, Matrix.mul_apply, transpose_apply, specialFactorB3_def,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
      · simp [hinv_sq]
      · exact fun b _ hbi ↦ by simp [Ne.symm hbi]
      · exact fun habs ↦ absurd (Finset.mem_univ i) habs
      · exact fun a _ haj ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm haj]
      · exact fun habs ↦ absurd (Finset.mem_univ j) habs
    · simp only [specialMatrixA3_def, fromBlocks_apply₂₂, Matrix.one_apply, Matrix.mul_apply,
        transpose_apply, specialFactorB3_def, of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [hinv_sq, mul_inv_cancel₀ hk_pos.ne']
        · simp [hij, Ne.symm hij]
      · exact fun b _ hbi ↦ Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hbi]
      · exact fun habs ↦ absurd (Finset.mem_univ i) habs

theorem completelyPositiveRank_specialMatrixA3 (k : ℕ) :
    (specialMatrixA3 k).completelyPositiveRank = k ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hz : specialMatrixA3 0 = 0 := by ext (i | j) _ <;> exact Fin.elim0 ‹_›
    rw [hz, Matrix.completelyPositiveRank_zero]; rfl
  · have hle : (specialMatrixA3 k).completelyPositiveRank ≤ k ^ 2 := by
      simpa [sq] using (isCPFFactor_specialMatrixA3 hk).completelyPositiveRank_le
    have hge : k ^ 2 ≤ (specialMatrixA3 k).completelyPositiveRank := by
      obtain ⟨m, hm_eq⟩ : ∃ m, (specialMatrixA3 k).completelyPositiveRank = m := ⟨_, rfl⟩
      rw [hm_eq]
      obtain ⟨B, hB, hAB⟩ := hm_eq ▸
        Matrix.completelyPositiveRank_spec (isCompletelyPositive_specialMatrixA3_of_kaykobad k)
      have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      have hex_col : ∀ p : Fin k × Fin k,
          ∃ c : Fin m, B (Sum.inl p.1) c ≠ 0 ∧ B (Sum.inr p.2) c ≠ 0 := fun p ↦ by
        have hsum : ∑ c : Fin m, B (Sum.inl p.1) c * B (Sum.inr p.2) c = 1 / (k : ℝ) := by
          simpa [specialMatrixA3_def, Matrix.mul_apply] using
            (congr_fun (congr_fun hAB (Sum.inl p.1)) (Sum.inr p.2)).symm
        by_contra hall; push Not at hall
        have hz : ∑ c : Fin m, B (Sum.inl p.1) c * B (Sum.inr p.2) c = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by
            by_cases h1 : B (Sum.inl p.1) c = 0 <;> simp [h1, hall c]
        linarith
      choose colFn hcolFn using hex_col
      have hinj : Function.Injective colFn := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
        have h1 := hcolFn (i₁, j₁); have h2 := hcolFn (i₂, j₂)
        dsimp at heq h1 h2; rw [heq] at h1
        let c₀ : Fin m := colFn (i₂, j₂)
        have horth_eq (r₁ r₂ : Fin k ⊕ Fin k) (hz : specialMatrixA3 k r₁ r₂ = 0)
            (hn1 : B r₁ c₀ ≠ 0) (hn2 : B r₂ c₀ ≠ 0) : False := by
          have h0 : ∑ c : Fin m, B r₁ c * B r₂ c = 0 := by
            simpa [hz, Matrix.mul_apply] using (congr_fun (congr_fun hAB r₁) r₂).symm
          have hpos_c : 0 < B r₁ c₀ * B r₂ c₀ :=
            mul_pos (lt_of_le_of_ne (hB _ _) hn1.symm) (lt_of_le_of_ne (hB _ _) hn2.symm)
          have hle_sum := Finset.single_le_sum (f := fun c : Fin m ↦ B r₁ c * B r₂ c)
            (fun c _ ↦ mul_nonneg (hB _ _) (hB _ _)) (Finset.mem_univ c₀)
          linarith
        refine Prod.ext (by_contra fun hne ↦ horth_eq (Sum.inl i₁) (Sum.inl i₂)
          (by simp [specialMatrixA3_def, hne]) h1.1 h2.1)
          (by_contra fun hne ↦ horth_eq (Sum.inr j₁) (Sum.inr j₂)
          (by simp [specialMatrixA3_def, hne]) h1.2 h2.2)
      simpa [sq] using Fintype.card_le_of_injective colFn hinj
    omega

theorem isStrictCPF_specialMatrixA3 {k : ℕ} (hk : 1 ≤ k) :
    IsStrictCPF (specialMatrixA3 k) (specialFactorB3 k) := by
  have hf := isCPFFactor_iff.mp (isCPFFactor_specialMatrixA3 hk)
  exact isStrictCPF_iff.mpr ⟨hf.1, hf.2, by simp [completelyPositiveRank_specialMatrixA3, sq]⟩

theorem rank_specialMatrixA3 {k : ℕ} (hk : 1 ≤ k) :
    (specialMatrixA3 k).rank = 2 * k - 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let v : Fin k ⊕ Fin k → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (Sum.inl ⟨0, by omega⟩); simp [v] at h0
  have hker : LinearMap.ker (specialMatrixA3 k).mulVecLin = ℝ ∙ v := by
    ext w; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hw
      let s₁ : ℝ := (1 / (k : ℝ)) * ∑ i : Fin k, w (Sum.inl i)
      let s₂ : ℝ := (1 / (k : ℝ)) * ∑ j : Fin k, w (Sum.inr j)
      have hinl (i : Fin k) : w (Sum.inl i) = -s₂ := by
        have hi : (specialMatrixA3 k *ᵥ w) (Sum.inl i) = 0 := congr_fun hw (Sum.inl i)
        simp only [specialMatrixA3_def, mulVec, dotProduct, Fintype.sum_sum_type,
          fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.one_apply, Matrix.smul_apply, of_apply,
          smul_eq_mul, mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, ← Finset.mul_sum] at hi
        linarith [show s₂ = 1 / (k : ℝ) * ∑ j : Fin k, w (Sum.inr j) from rfl]
      have hinr (j : Fin k) : w (Sum.inr j) = -s₁ := by
        have hj : (specialMatrixA3 k *ᵥ w) (Sum.inr j) = 0 := congr_fun hw (Sum.inr j)
        simp only [specialMatrixA3_def, mulVec, dotProduct, Fintype.sum_sum_type,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.one_apply, Matrix.smul_apply, of_apply,
          smul_eq_mul, mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, ← Finset.mul_sum] at hj
        linarith [show s₁ = 1 / (k : ℝ) * ∑ i : Fin k, w (Sum.inl i) from rfl]
      have hs : s₁ = -s₂ := by
        dsimp [s₁]; simp_rw [hinl]; simp [Finset.sum_const, nsmul_eq_mul, hk_ne]
      refine ⟨-s₂, ?_⟩; ext (i | j)
      · simp [v, hinl i]
      · simp [v, hinr j, hs]
    · rintro ⟨c, rfl⟩; ext (i | j) <;>
        simp [mulVec, dotProduct, Fintype.sum_sum_type, specialMatrixA3_def, v,
          Matrix.one_apply, hk_ne]
  have hnull : Module.finrank ℝ (LinearMap.ker (specialMatrixA3 k).mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton hv_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (specialMatrixA3 k).mulVecLin
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, hnull] at hrn
  change Module.finrank ℝ (LinearMap.range (specialMatrixA3 k).mulVecLin) = 2 * k - 1; omega

theorem rank_lt_completelyPositiveRank_specialMatrixA3 {k : ℕ} (hk : 2 ≤ k) :
    (specialMatrixA3 k).rank < (specialMatrixA3 k).completelyPositiveRank := by
  rw [rank_specialMatrixA3 (by omega), completelyPositiveRank_specialMatrixA3, sq]
  have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk; omega

end MatrixA3

end Papers.arxiv_2102_08048
