module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import «Papers».arxiv_2106_07247.HeterogeneousStationaryMatrix
import Mathlib.Tactic

/-!
# Sub-Block Matrix `T_0`, Nonsingular M-Matrix Properties, and Fixed-Suffix Block Decomposition

This module formalizes the canonical `m! \times m!` sub-block matrix `T_0` (Equations
(45)-(46)), its column-sum identity (Lemma 5), nonsingular column-diagonally dominant M-matrix
invertibility,
injectivity, and positivity properties for `T_0` (supporting Lemma 6),
and the fixed-suffix coset block decomposition of each level submatrix of `T` into `T_0` subsystems
(Lemma 4, and Algorithm 2) from Section IV-C and
Appendix A of Alireza Javani, Marwen Zorgui, and Zhiying Wang, *Age of Information for
Multiple-Source Multiple-Server Networks* (`arXiv:2106.07247v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07247.heteroMatrixT0`,
  `Papers.arxiv_2106_07247.heteroMatrixT0_of_le_one`,
  `Papers.arxiv_2106_07247.heteroMatrixT_zero_zero_eq_heteroMatrixT0`,
  `Papers.arxiv_2106_07247.sum_col_heteroMatrixT0`, and
  `Papers.arxiv_2106_07247.sum_vec_of_mulVec_heteroMatrixT0`: the `m! \times m!` sub-block matrix
  `T_0`, its scalar base case for `m \le 1`, identification with the monitor `(0, 0)` block of `T`,
  and the column-sum identity `\sum_q v_{0, q} = (\sum_q c_{0, q}) / \mathrm{muSum}`.
* `Papers.arxiv_2106_07247.mMatrix_nonneg_of_mulVec_nonneg`,
  `Papers.arxiv_2106_07247.mMatrix_pos_of_mulVec_pos`,
  `Papers.arxiv_2106_07247.mMatrix_mulVec_injective`,
  `Papers.arxiv_2106_07247.mMatrix_isUnit_det`,
  `Papers.arxiv_2106_07247.isUnit_det_heteroMatrixT0`, and
  `Papers.arxiv_2106_07247.mulVec_heteroMatrixT0_injective`: non-negativity, strict positivity,
  injectivity, and determinant invertibility for column-diagonally dominant M-matrices and `T_0`.
* `Papers.arxiv_2106_07247.embedPrefixPerm`, `Papers.arxiv_2106_07247.extendPrefix`,
  `Papers.arxiv_2106_07247.heteroLevelMatrix`,
  `Papers.arxiv_2106_07247.heteroLevelMatrix_eq_zero_of_suffix_ne`,
  `Papers.arxiv_2106_07247.heteroLevelMatrix_extendPrefix`,
  `Papers.arxiv_2106_07247.mulVec_heteroLevelMatrix_extendPrefix`, and
  `Papers.arxiv_2106_07247.isHeteroGeneralEqSolution_iff_level_eqs`: fixed-suffix coset
  parametrization, block-diagonal decomposition of level submatrices into `T_0` blocks, and
  equivalence between `T \mathbf{v} = \boldsymbol{\pi}` and the levelwise decoupled equations.

## Source correspondence

* Section IV-C, Lemma 4 (`\label{break_gen}`, Equations (45)-(46), lines 1434-1453) and Appendix
  A proof (`\label{step1}`, Equation (79),
  lines 2576-2656): `heteroMatrixT0`, `heteroMatrixT0_of_le_one`,
  `heteroMatrixT_zero_zero_eq_heteroMatrixT0`, `embedPrefixPerm`, `extendPrefix`,
  `heteroLevelMatrix`, `heteroLevelMatrix_eq_zero_of_suffix_ne`,
  `heteroLevelMatrix_extendPrefix`, `mulVec_heteroLevelMatrix_extendPrefix`,
  `heteroGeneralEq_level_one`, `heteroGeneralEq_level_succ`, `heteroGeneralEq_level_zero`,
  `isHeteroGeneralEqSolution_iff_level_eqs`.
* Section IV-C, Lemma 5 (`\label{lem:alg2_output}`, lines 1523-1528): `sum_col_heteroMatrixT0`,
  `sum_vec_of_mulVec_heteroMatrixT0`.
* Section IV-C, Lemma 6 (`\label{lem:heter_nonneg}`, lines 1533-1541):
  `mMatrix_nonneg_of_mulVec_nonneg`, `mMatrix_pos_of_mulVec_pos`, `mMatrix_mulVec_injective`,
  `mMatrix_isUnit_det`, `isUnit_det_heteroMatrixT0`, `mulVec_heteroMatrixT0_injective`,
  `heteroMatrixT0_nonneg_of_mulVec_nonneg`, `heteroMatrixT0_pos_of_mulVec_pos`.

## Formalization Notes

None.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2106_07247

/-! ### Sub-Block Matrix `T_0` and Column-Sum Identity -/

/-- The canonical `m! \times m!` sub-block matrix `T_0` indexed by permutation states of `m`
servers, with diagonal entries `(\sum_{j \ge 1} \lambda_{q_j}) + \mathrm{muSum}` and off-diagonal
entries `-\lambda_{p_j}` whenever `q = h_j(p)` for `1 \le j < m`. -/
def heteroMatrixT0 (m : ℕ) (lam : Fin m → ℝ) (muSum : ℝ) : Matrix (PermState m) (PermState m) ℝ :=
  fun q p ↦
    if q = p then (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val), lam (q j)) + muSum
    else ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ q = permH j p), -lam (p j)

@[simp] theorem heteroMatrixT0_def (m : ℕ) (lam : Fin m → ℝ) (muSum : ℝ) (q p : PermState m) :
    heteroMatrixT0 m lam muSum q p =
      if q = p then (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val), lam (q j)) + muSum
      else ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ q = permH j p), -lam (p j) := by
  unfold heteroMatrixT0; rfl

theorem heteroMatrixT0_apply_self (m : ℕ) (lam : Fin m → ℝ) (muSum : ℝ) (q : PermState m) :
    heteroMatrixT0 m lam muSum q q =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val), lam (q j)) + muSum := by
  simp [heteroMatrixT0]

/-- Scalar base case `T_0(q, p) = \mathrm{muSum}` when `m \le 1`. -/
theorem heteroMatrixT0_of_le_one {m : ℕ} (hm : m ≤ 1) (lam : Fin m → ℝ) (muSum : ℝ)
    (q p : PermState m) : heteroMatrixT0 m lam muSum q p = muSum := by
  have hqp : q = p := Equiv.ext fun x ↦ Fin.ext (by have := (q x).isLt; have := (p x).isLt; omega)
  subst hqp; rw [heteroMatrixT0_apply_self]
  have hempty : Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := j.isLt; omega
  rw [hempty, Finset.sum_empty, zero_add]

/-- Right-translation symmetry of `heteroMatrixT0` under relabelling server rates by `\sigma`. -/
theorem heteroMatrixT0_comp_perm (m : ℕ) (lam : Fin m → ℝ) (muSum : ℝ)
    (σ q p : PermState m) :
    heteroMatrixT0 m (lam ∘ σ) muSum q p =
      heteroMatrixT0 m lam muSum (q.trans σ) (p.trans σ) := by
  rw [heteroMatrixT0_def, heteroMatrixT0_def]
  have cancel : ∀ u v : PermState m, u.trans σ = v.trans σ ↔ u = v := fun u v ↦
    ⟨fun h ↦ Equiv.ext fun x ↦ σ.injective (Equiv.congr_fun h x), fun h ↦ h ▸ rfl⟩
  by_cases hqp : q = p
  · subst hqp; simp [Function.comp_apply, Equiv.trans_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hqp h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hqp ((cancel q p).mp h)).elim]
    refine Finset.sum_congr (by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ ↦ ?_
      rw [permH_def j (p.trans σ), ← Equiv.trans_assoc, ← permH_def j p, cancel]) fun _ _ ↦ rfl

/-- Right-translation equivariance of `Matrix.mulVec (heteroMatrixT0 m lam muSum)`. -/
theorem mulVec_heteroMatrixT0_comp_perm (m : ℕ) (lam : Fin m → ℝ) (muSum : ℝ)
    (σ : PermState m) (v : PermState m → ℝ) (q : PermState m) :
    Matrix.mulVec (heteroMatrixT0 m (lam ∘ σ) muSum) (fun p ↦ v (p.trans σ)) q =
      Matrix.mulVec (heteroMatrixT0 m lam muSum) v (q.trans σ) := by
  simp only [Matrix.mulVec, dotProduct, heteroMatrixT0_comp_perm]
  let e : PermState m ≃ PermState m :=
    { toFun := fun p ↦ p.trans σ
      invFun := fun p ↦ p.trans σ.symm
      left_inv := fun p ↦ by ext x; simp
      right_inv := fun p ↦ by ext x; simp }
  exact Equiv.sum_comp e (fun r ↦ heteroMatrixT0 m lam muSum (q.trans σ) r * v r)

/-- Evaluating `heteroFirstRate` after front-inserting position `j` yields `\lambda_{p_j}`. -/
theorem heteroFirstRate_permH {m : ℕ} (lam : Fin m → ℝ) (j : Fin m) (p : PermState m) :
    heteroFirstRate lam (permH j p) = lam (p j) := by
  have : NeZero m := ⟨Nat.ne_of_gt j.pos⟩; rw [heteroFirstRate_eq, permH_apply_zero]

private theorem mulVec_basis_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (r c : α) :
    Matrix.mulVec A (fun idx ↦ if idx = c then 1 else 0) r = A r c := by
  simp [Matrix.mulVec, dotProduct]

private theorem neg_heteroFirstRate_mul_sum_permHInv {n : ℕ} (lam : Fin n → ℝ)
    (P : Fin n → Prop) [DecidablePred P] (q p : PermState n) :
    -(heteroFirstRate lam q * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val),
        if permHInv j q = p ∧ P j then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (1 ≤ j.val ∧ P j) ∧ q = permH j p), -lam (p j) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (permHInv j q = p) ↔ (q = permH j p) := by rw [eq_comm, ← eq_permH_iff_eq_permHInv]
  by_cases hj1 : 1 ≤ j.val
  · by_cases hqp : q = permH j p
    · by_cases hP : P j
      · simp only [hj1, hP, hqp, and_self, ↓reduceIte, permHInv_permH, mul_one]
        rw [heteroFirstRate_permH]
      · simp [hj1, hP, heq.mpr hqp]
    · simp [hj1, hqp, mt heq.mp hqp]
  · simp [hj1]

/-- Monitor `(0, 0)` block of `heteroMatrixT` coincides with `heteroMatrixT0` with service-rate sum
`\sum_l \mu_l`. -/
theorem heteroMatrixT_zero_zero_eq_heteroMatrixT0 (n : ℕ) (lam mu : Fin n → ℝ) (q p : PermState n) :
    heteroMatrixT n lam mu (q, 0) (p, 0) = heteroMatrixT0 n lam (∑ l : Fin n, mu l) q p := by
  let e : PermState n → Fin (n + 1) → ℝ := fun p' k' ↦ if (p', k') = (p, 0) then 1 else 0
  rw [← mulVec_basis_apply (heteroMatrixT n lam mu) (q, 0) (p, 0), mulVec_heteroMatrixT_zero n
    lam mu e q, heteroMatrixT0_def, Finset.sum_eq_zero (f := fun b : Fin n ↦ mu (q b) *
      e q (Fin.succ b)) (fun b _ ↦ by simp [e]), sub_zero]
  by_cases hqp : q = p
  · subst hqp; simp only [↓reduceIte, e, Prod.mk.injEq, and_true, mul_one]
    have hj0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val),
        if permHInv j q = q then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hne : permHInv j q ≠ q := fun h ↦ permH_ne_self_of_pos (Finset.mem_filter.mp hj).2 q
        ((eq_permH_iff_eq_permHInv j q q).mpr h.symm).symm
      simp [hne]
    rw [hj0, mul_zero, sub_zero, Equiv.sum_comp q mu]
  · have h0 : e q 0 = 0 := by simp [e, hqp]
    rw [h0, mul_zero, zero_sub, ite_eq_right_iff.mpr fun h ↦ False.elim (hqp h)]
    have hrew : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val), e (permHInv j q) 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val),
          if permHInv j q = p ∧ True then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [e]
    rw [hrew, neg_heteroFirstRate_mul_sum_permHInv]
    exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

/-- Summing `f(j)` over off-diagonal rows `q = h_j(p)` (`q \ne p`) recovers `\sum_{P(j)} f(j)`. -/
theorem sum_offDiag_permH_col {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (hP : ∀ j, P j → 1 ≤ j.val) (f : Fin m → ℝ) (p : PermState m) :
    (∑ q ∈ Finset.univ.filter (fun q : PermState m ↦ ¬ q = p),
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ P j ∧ q = permH j p), f j) =
      ∑ j ∈ Finset.univ.filter P, f j := by
  rw [Finset.sum_filter]
  have hswap : (∑ q : PermState m,
      if ¬ q = p then ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ P j ∧ q = permH j p), f j else 0) =
        ∑ q : PermState m, ∑ j ∈ Finset.univ.filter P, if q = permH j p then f j else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hqp : q = p
    · subst hqp; simp only [not_true_eq_false, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim ((permH_ne_self_of_pos (hP j (Finset.mem_filter.mp hj).2) q).symm h)
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hqp), Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> first | rfl | tauto
  rw [hswap, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Every column of `heteroMatrixT0 m lam muSum` sums to `muSum`. -/
theorem sum_col_heteroMatrixT0 (m : ℕ) (lam : Fin m → ℝ) (muSum : ℝ) (p : PermState m) :
    ∑ q : PermState m, heteroMatrixT0 m lam muSum q p = muSum := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : PermState m ↦ q = p)
    (fun q ↦ heteroMatrixT0 m lam muSum q p)]
  have hdiag : (∑ q ∈ Finset.univ.filter (fun q : PermState m ↦ q = p),
      heteroMatrixT0 m lam muSum q p) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val), lam (p j)) + muSum := by
    rw [Finset.sum_filter]; simp [heteroMatrixT0]
  have hcongr : (∑ q ∈ Finset.univ.filter (fun q : PermState m ↦ ¬ q = p),
      heteroMatrixT0 m lam muSum q p) =
        ∑ q ∈ Finset.univ.filter (fun q : PermState m ↦ ¬ q = p),
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ j.val ∧ q = permH j p), -lam (p j) :=
    Finset.sum_congr rfl fun q hq ↦ by
      dsimp [heteroMatrixT0]; exact ite_eq_right_iff.mpr fun h ↦ False.elim <|
        (Finset.mem_filter.mp hq).2 h
  rw [hdiag, hcongr, sum_offDiag_permH_col (fun j : Fin m ↦ 1 ≤ j.val) (fun _ h ↦ h),
    Finset.sum_neg_distrib]; ring

/-- Entry-sum identity for any solution of `T_0 \mathbf{v}_0 = \mathbf{c}_0`:
`\sum_q v_{0, q} = (\sum_q c_{0, q}) / \mathrm{muSum}`. -/
theorem sum_vec_of_mulVec_heteroMatrixT0 {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ}
    {v0 c0 : PermState m → ℝ} (h : Matrix.mulVec (heteroMatrixT0 m lam muSum) v0 = c0)
    (hmu : muSum ≠ 0) : ∑ q : PermState m, v0 q = (∑ q : PermState m, c0 q) / muSum := by
  have hsum : ∑ q : PermState m, c0 q = muSum * ∑ p : PermState m, v0 p := by
    rw [← h]; simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_mul, sum_col_heteroMatrixT0]
  rw [hsum, mul_div_cancel_left₀ _ hmu]

/-! ### Nonsingular M-Matrix Properties for `T_0` -/

/-- Column-diagonally dominant M-matrix non-negativity: `A \mathbf{v} \ge 0 \implies v \ge 0`. -/
theorem mMatrix_nonneg_of_mulVec_nonneg {α : Type*} [Fintype α] {A : Matrix α α ℝ}
    (hoff : ∀ q p, q ≠ p → A q p ≤ 0) (hcol : ∀ p, 0 < ∑ q : α, A q p) {v : α → ℝ}
    (hv : ∀ q, 0 ≤ Matrix.mulVec A v q) : ∀ p, 0 ≤ v p := by
  classical
  intro p₀; by_contra hlt; push Not at hlt; let S := Finset.univ.filter (fun p : α ↦ v p < 0)
  have hS_nn : 0 ≤ ∑ q ∈ S, Matrix.mulVec A v q := Finset.sum_nonneg fun q _ ↦ hv q
  have hS_rew : (∑ q ∈ S, Matrix.mulVec A v q) = ∑ p : α, (∑ q ∈ S, A q p) * v p := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
  have hS_sp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : α ↦ v p < 0)
    (fun p ↦ (∑ q ∈ S, A q p) * v p)).symm
  have h1 : ∑ p ∈ S, (∑ q ∈ S, A q p) * v p < 0 := Finset.sum_neg (fun p hp ↦ by
    have hvp := (Finset.mem_filter.mp hp).2
    have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : α ↦ v q < 0)
      (fun q ↦ A q p)).symm
    have hle : ∑ q ∈ Finset.univ.filter (fun q : α ↦ ¬ v q < 0), A q p ≤ 0 :=
      Finset.sum_nonpos fun q hq ↦ hoff q p fun hqp ↦ (Finset.mem_filter.mp hq).2 (hqp ▸ hvp)
    exact mul_neg_of_pos_of_neg (by linarith [hcol p]) hvp)
    ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hlt⟩⟩
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : α ↦ ¬ v p < 0), (∑ q ∈ S, A q p) * v p ≤ 0 :=
    Finset.sum_nonpos fun p hp ↦ mul_nonpos_of_nonpos_of_nonneg
      (Finset.sum_nonpos fun q hq ↦ hoff q p fun hqp ↦
        (Finset.mem_filter.mp hp).2 (hqp ▸ (Finset.mem_filter.mp hq).2))
      (not_lt.mp (Finset.mem_filter.mp hp).2)
  linarith

/-- Column-diagonally dominant M-matrix strict positivity: `A \mathbf{v} > 0 \implies v > 0`. -/
theorem mMatrix_pos_of_mulVec_pos {α : Type*} [Fintype α] {A : Matrix α α ℝ}
    (hoff : ∀ q p, q ≠ p → A q p ≤ 0) (hcol : ∀ p, 0 < ∑ q : α, A q p) {v : α → ℝ}
    (hv : ∀ q, 0 < Matrix.mulVec A v q) : ∀ p, 0 < v p := by
  classical
  have hnn := mMatrix_nonneg_of_mulVec_nonneg hoff hcol (fun q ↦ le_of_lt (hv q))
  intro q; by_contra hle; have hq0 : v q = 0 := le_antisymm (not_lt.mp hle) (hnn q)
  have hmul : Matrix.mulVec A v q ≤ 0 := Finset.sum_nonpos fun p _ ↦ by
    by_cases hqp : p = q; · rw [hqp, hq0, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hoff q p (Ne.symm hqp)) (hnn p)
  linarith [hv q]

/-- Injectivity of `Matrix.mulVec` for column-diagonally dominant M-matrices. -/
theorem mMatrix_mulVec_injective {α : Type*} [Fintype α] {A : Matrix α α ℝ}
    (hoff : ∀ q p, q ≠ p → A q p ≤ 0) (hcol : ∀ p, 0 < ∑ q : α, A q p) :
    Function.Injective (Matrix.mulVec A) := by
  intro v w hvw
  have h1 := mMatrix_nonneg_of_mulVec_nonneg hoff hcol (v := v - w) fun q ↦ by
    rw [Matrix.mulVec_sub, Pi.sub_apply, hvw, sub_self]
  have h2 := mMatrix_nonneg_of_mulVec_nonneg hoff hcol (v := w - v) fun q ↦ by
    rw [Matrix.mulVec_sub, Pi.sub_apply, hvw, sub_self]
  ext p; have h1p : 0 ≤ v p - w p := h1 p; have h2p : 0 ≤ w p - v p := h2 p; linarith

/-- Nonsingularity (`IsUnit A.det`) for column-diagonally dominant M-matrices. -/
theorem mMatrix_isUnit_det {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}
    (hoff : ∀ q p, q ≠ p → A q p ≤ 0) (hcol : ∀ p, 0 < ∑ q : α, A q p) : IsUnit A.det := by
  have hinj : Function.Injective (Matrix.mulVecLin A) := mMatrix_mulVec_injective hoff hcol
  have hsurj : Function.Surjective (Matrix.mulVec A) := LinearMap.injective_iff_surjective.mp hinj
  let B : Matrix α α ℝ := fun i j ↦ (hsurj (fun k ↦ (1 : Matrix α α ℝ) k j)).choose i
  exact Matrix.isUnit_det_of_right_inverse (B := B)
    (by ext i j; exact congrFun (hsurj (fun k ↦ (1 : Matrix α α ℝ) k j)).choose_spec i)

private theorem heteroMatrixT0_offDiag_nonpos {m : ℕ} {lam : Fin m → ℝ} (muSum : ℝ)
    (hlam : ∀ i : Fin m, 0 < lam i) {q p : PermState m} (hne : q ≠ p) :
    heteroMatrixT0 m lam muSum q p ≤ 0 := by
  dsimp [heteroMatrixT0]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
  exact Finset.sum_nonpos fun j _ ↦ neg_nonpos.mpr (le_of_lt (hlam (p j)))

/-- Nonsingularity of `heteroMatrixT0 m lam muSum` when `\lambda > 0` and `\mathrm{muSum} > 0`. -/
theorem isUnit_det_heteroMatrixT0 {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hmu : 0 < muSum) :
    IsUnit (heteroMatrixT0 m lam muSum).det :=
  mMatrix_isUnit_det (fun _ _ hne ↦ heteroMatrixT0_offDiag_nonpos muSum hlam hne)
    (fun p ↦ by rw [sum_col_heteroMatrixT0]; exact hmu)

/-- Injectivity of `Matrix.mulVec (heteroMatrixT0 m lam muSum)` when `\lambda > 0` and
`\mathrm{muSum} > 0`. -/
theorem mulVec_heteroMatrixT0_injective {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hmu : 0 < muSum) :
    Function.Injective (Matrix.mulVec (heteroMatrixT0 m lam muSum)) :=
  mMatrix_mulVec_injective (fun _ _ hne ↦ heteroMatrixT0_offDiag_nonpos muSum hlam hne)
    (fun p ↦ by rw [sum_col_heteroMatrixT0]; exact hmu)

/-- Entrywise non-negativity of any solution `v` satisfying `T_0 v \ge 0` when `\lambda > 0` and
`\mathrm{muSum} > 0`. -/
theorem heteroMatrixT0_nonneg_of_mulVec_nonneg {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hmu : 0 < muSum) {v : PermState m → ℝ}
    (hv : ∀ q, 0 ≤ Matrix.mulVec (heteroMatrixT0 m lam muSum) v q) :
    ∀ p, 0 ≤ v p :=
  mMatrix_nonneg_of_mulVec_nonneg (fun _ _ hne ↦ heteroMatrixT0_offDiag_nonpos muSum hlam hne)
    (fun p ↦ by rw [sum_col_heteroMatrixT0]; exact hmu) hv

/-- Entrywise strict positivity of any solution `v` satisfying `T_0 v > 0` when `\lambda > 0` and
`\mathrm{muSum} > 0`. -/
theorem heteroMatrixT0_pos_of_mulVec_pos {m : ℕ} {lam : Fin m → ℝ} {muSum : ℝ}
    (hlam : ∀ i : Fin m, 0 < lam i) (hmu : 0 < muSum) {v : PermState m → ℝ}
    (hv : ∀ q, 0 < Matrix.mulVec (heteroMatrixT0 m lam muSum) v q) :
    ∀ p, 0 < v p :=
  mMatrix_pos_of_mulVec_pos (fun _ _ hne ↦ heteroMatrixT0_offDiag_nonpos muSum hlam hne)
    (fun p ↦ by rw [sum_col_heteroMatrixT0]; exact hmu) hv

/-! ### Fixed-Suffix Cosets and Block Decomposition into `T_0` -/

/-- Embed `\sigma : \mathrm{PermState}\ m` (`m \le n`) into `\mathrm{PermState}\ n` on `[0, m)`. -/
def embedPrefixPerm {n m : ℕ} (hm : m ≤ n) (σ : PermState m) : PermState n where
  toFun x := if hx : x.val < m then
      ⟨(σ ⟨x.val, hx⟩).val, Nat.lt_of_lt_of_le (σ ⟨x.val, hx⟩).isLt hm⟩ else x
  invFun x := if hx : x.val < m then
      ⟨(σ.symm ⟨x.val, hx⟩).val, Nat.lt_of_lt_of_le (σ.symm ⟨x.val, hx⟩).isLt hm⟩ else x
  left_inv x := by by_cases hx : x.val < m <;> [simp [hx, (σ ⟨x.val, hx⟩).isLt]; simp [hx]]
  right_inv x := by by_cases hx : x.val < m <;> [simp [hx, (σ.symm ⟨x.val, hx⟩).isLt]; simp [hx]]
/-- Parametrize the fixed-suffix coset of `p_0 : \mathrm{PermState}\ n` at level `a : Fin n`. -/
def extendPrefix {n : ℕ} (a : Fin n) (σ : PermState a.val) (p₀ : PermState n) : PermState n :=
  (embedPrefixPerm (le_of_lt a.isLt) σ).trans p₀
theorem extendPrefix_apply_of_lt {n : ℕ} (a : Fin n) (σ : PermState a.val) (p₀ : PermState n)
    {m : Fin n} (hm : m.val < a.val) : extendPrefix a σ p₀ m =
      p₀ ⟨(σ ⟨m.val, hm⟩).val, lt_trans (σ ⟨m.val, hm⟩).isLt a.isLt⟩ := by
  unfold extendPrefix embedPrefixPerm; dsimp; rw [dite_eq_left_of_eq_true (eq_true hm)]
@[simp] theorem extendPrefix_apply_of_le {n : ℕ} (a : Fin n) (σ : PermState a.val)
    (p₀ : PermState n) {m : Fin n} (hm : a ≤ m) : extendPrefix a σ p₀ m = p₀ m := by
  have hnot : ¬ m.val < a.val := not_lt.mpr hm
  unfold extendPrefix embedPrefixPerm; dsimp; rw [dite_eq_right_of_eq_false (eq_false hnot)]
@[simp] theorem extendPrefix_refl {n : ℕ} (a : Fin n) (p₀ : PermState n) :
    extendPrefix a (Equiv.refl (Fin a.val)) p₀ = p₀ := by
  ext m; by_cases hm : m.val < a.val
  · exact congrArg Fin.val (extendPrefix_apply_of_lt a (Equiv.refl _) p₀ hm)
  · exact congrArg Fin.val (extendPrefix_apply_of_le a (Equiv.refl _) p₀ (not_lt.mp hm))
/-- Right-composition law for `extendPrefix` on `[0, a)`: extending by `\tau` after `\sigma` equals
extending by `\tau.\mathrm{trans}\ \sigma`. -/
theorem extendPrefix_extendPrefix {n : ℕ} (a : Fin n) (τ σ : PermState a.val) (p₀ : PermState n) :
    extendPrefix a τ (extendPrefix a σ p₀) = extendPrefix a (τ.trans σ) p₀ := by
  ext m; by_cases hm : m.val < a.val
  · have hτ : (τ ⟨m.val, hm⟩).val < a.val := (τ ⟨m.val, hm⟩).isLt
    rw [extendPrefix_apply_of_lt a τ _ hm,
      extendPrefix_apply_of_lt a σ p₀ (m := ⟨(τ ⟨m.val, hm⟩).val, lt_trans hτ a.isLt⟩) hτ,
      extendPrefix_apply_of_lt a (τ.trans σ) p₀ hm]
    rfl
  · rw [extendPrefix_apply_of_le a τ _ (not_lt.mp hm),
      extendPrefix_apply_of_le a σ p₀ (not_lt.mp hm),
      extendPrefix_apply_of_le a (τ.trans σ) p₀ (not_lt.mp hm)]

/-- Injectivity of the fixed-suffix coset parametrization `\sigma \mapsto
\mathrm{extendPrefix}\ a\ \sigma\ p_0`. -/
theorem extendPrefix_injective {n : ℕ} (a : Fin n) (p₀ : PermState n) :
    Function.Injective (fun σ : PermState a.val ↦ extendPrefix a σ p₀) := by
  intro σ τ h; apply Equiv.ext; intro r; apply Fin.ext
  have hm : (⟨r.val, lt_trans r.isLt a.isLt⟩ : Fin n).val < a.val := r.isLt
  have hr := congrArg (· ⟨r.val, lt_trans r.isLt a.isLt⟩) h
  rw [extendPrefix_apply_of_lt a σ p₀ hm, extendPrefix_apply_of_lt a τ p₀ hm] at hr
  exact Fin.mk.inj (p₀.injective hr)

/-- Suffix-agreement characterization of the coset `{extendPrefix a σ p₀}`. -/
theorem existsUnique_extendPrefix_iff {n : ℕ} (a : Fin n) (p₀ q : PermState n) :
    (∀ m : Fin n, a ≤ m → q m = p₀ m) ↔ ∃! σ : PermState a.val, extendPrefix a σ p₀ = q := by
  refine ⟨fun hsuf ↦ ?_, fun ⟨σ, hσ, _⟩ m hm ↦ hσ ▸ extendPrefix_apply_of_le a σ p₀ hm⟩
  let e : PermState n := q.trans p₀.symm
  have he_fix : ∀ m : Fin n, a ≤ m → e m = m := fun m hm ↦ by
    dsimp [e]; rw [hsuf m hm, p₀.symm_apply_apply]
  have he_symm : ∀ m : Fin n, a ≤ m → e.symm m = m := fun m hm ↦
    e.injective (by rw [e.apply_symm_apply, he_fix m hm])
  have he_lt : ∀ (d : PermState n), (∀ m : Fin n, a ≤ m → d.symm m = m) →
      ∀ r : Fin a.val, (d ⟨r.val, lt_trans r.isLt a.isLt⟩).val < a.val := fun d hd r ↦ by
    by_contra hge; have hfix := hd _ (not_lt.mp hge); rw [d.symm_apply_apply] at hfix
    have hval := congrArg Fin.val hfix; dsimp at hval; omega
  let σ : PermState a.val :=
    { toFun := fun r ↦ ⟨(e ⟨r.val, lt_trans r.isLt a.isLt⟩).val, he_lt e he_symm r⟩
      invFun := fun r ↦ ⟨(e.symm ⟨r.val, lt_trans r.isLt a.isLt⟩).val, he_lt e.symm he_fix r⟩
      left_inv := fun r ↦ by ext; simp, right_inv := fun r ↦ by ext; simp }
  have hσq : extendPrefix a σ p₀ = q := by
    ext m; by_cases hm : m.val < a.val
    · rw [extendPrefix_apply_of_lt a σ p₀ hm]
      change (p₀ (e m)).val = (q m).val; dsimp [e]; rw [p₀.apply_symm_apply]
    · rw [extendPrefix_apply_of_le a σ p₀ (not_lt.mp hm), hsuf m (not_lt.mp hm)]
  exact ⟨σ, hσq, fun τ hτ ↦ extendPrefix_injective a p₀ (hτ.trans hσq.symm)⟩

/-- Front-shifting at position `r < a` commutes with `extendPrefix a · p₀`. -/
theorem permH_extendPrefix_of_lt {n : ℕ} (a : Fin n) (r : Fin a.val)
    (τ : PermState a.val) (p₀ : PermState n) :
    permH ⟨r.val, lt_trans r.isLt a.isLt⟩ (extendPrefix a τ p₀) =
      extendPrefix a (permH r τ) p₀ := by
  apply Equiv.ext; intro m; by_cases hm : m.val < a.val
  · have hcf_lt : (cycleFrontPerm n ⟨r.val, lt_trans r.isLt a.isLt⟩ m).val < a.val := by
      rw [cycleFrontPerm_apply_val]; dsimp; split_ifs <;> omega
    rw [permH_def]; dsimp
    rw [extendPrefix_apply_of_lt a τ p₀ hcf_lt, extendPrefix_apply_of_lt a (permH r τ) p₀ hm]
    congr 1; apply Fin.ext; rw [permH_def]; dsimp; congr 2; apply Fin.ext
    simp only [cycleFrontPerm_apply_val]
  · have hge : a ≤ m := not_lt.mp hm
    have hgt : (⟨r.val, lt_trans r.isLt a.isLt⟩ : Fin n).val < m.val := lt_of_lt_of_le r.isLt hge
    rw [permH_apply_of_gt _ hgt, extendPrefix_apply_of_le a τ p₀ hge,
      extendPrefix_apply_of_le a (permH r τ) p₀ hge]

/-- Diagonal level-`a` submatrix `T((q, Fin.succ a), (p, Fin.succ a))` of `T`. -/
def heteroLevelMatrix (n : ℕ) (lam mu : Fin n → ℝ) (a : Fin n) :
    Matrix (PermState n) (PermState n) ℝ := fun q p ↦ heteroMatrixT n lam mu (q, a.succ) (p, a.succ)
theorem heteroLevelMatrix_def (n : ℕ) (lam mu : Fin n → ℝ) (a : Fin n) (q p : PermState n) :
    heteroLevelMatrix n lam mu a q p = heteroMatrixT n lam mu (q, a.succ) (p, a.succ) := by
  unfold heteroLevelMatrix; rfl

private theorem heteroShiftIndex_eq_self_iff {n : ℕ} {a j : Fin n} (ha : 1 ≤ a.val) :
    Fin.succ a = Fin.succ (heteroShiftIndex a j) ↔ j < a := by
  rw [Fin.succ_inj, Fin.ext_iff, heteroShiftIndex_val]
  change (a.val = if a.val ≤ j.val then a.val - 1 else a.val) ↔ j.val < a.val; split_ifs <;> omega

private theorem mulVec_heteroLevelMatrix_pos (n : ℕ) (lam mu : Fin n → ℝ)
    (w : PermState n → ℝ) (q : PermState n) (a : Fin n) (ha : 1 ≤ a.val) :
    Matrix.mulVec (heteroLevelMatrix n lam mu a) w q =
      ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val), lam (q l)) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l)) * w q -
      heteroFirstRate lam q * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j < a),
        w (permHInv j q) := by
  have h2 := mulVec_heteroMatrixT_succ_pos n lam mu (fun p k ↦ if k = a.succ then w p else 0) q a ha
  have h3 : Matrix.mulVec (heteroMatrixT n lam mu) (fun idx : PermState n × Fin (n + 1) ↦
      if idx.2 = a.succ then w idx.1 else 0) (q, a.succ) =
        Matrix.mulVec (heteroLevelMatrix n lam mu a) w q := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [heteroLevelMatrix, mul_ite]
  have hb0 : (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < a),
      mu (q b) * (if b.succ = a.succ then w q else 0)) = 0 := Finset.sum_eq_zero fun b hb ↦ by
    simp [Fin.succ_inj.not.mpr (ne_of_lt (Finset.mem_filter.mp hb).2)]
  have hj0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val),
      if (heteroShiftIndex a j).succ = a.succ then w (permHInv j q) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j < a), w (permHInv j q) := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    exact Finset.sum_congr (by ext j; simp [eq_comm, heteroShiftIndex_eq_self_iff ha]) fun _ _ ↦ rfl
  rw [h3, hb0, hj0, sub_zero] at h2; simpa only [↓reduceIte] using h2

private theorem heteroLevelMatrix_apply_of_val_zero {n : ℕ} (lam mu : Fin n → ℝ)
    {a : Fin n} (ha : a.val = 0) (q p : PermState n) :
    heteroLevelMatrix n lam mu a q p = if q = p then ∑ l : Fin n, lam (q l) else 0 := by
  let e : PermState n → Fin (n + 1) → ℝ := fun p' k' ↦ if (p', k') = (p, Fin.succ a) then 1 else 0
  rw [show heteroLevelMatrix n lam mu a q p = heteroMatrixT n lam mu (q, Fin.succ a) (p, Fin.succ a)
      from rfl, ← mulVec_basis_apply (heteroMatrixT n lam mu) (q, Fin.succ a) (p, Fin.succ a),
    mulVec_heteroMatrixT_succ_zero n lam mu e q a ha]; simp [e, Prod.mk.injEq]

/-- Explicit diagonal and off-diagonal entries of `heteroLevelMatrix` for `1 ≤ a.val`. -/
theorem heteroLevelMatrix_apply_pos {n : ℕ} (lam mu : Fin n → ℝ)
    {a : Fin n} (ha : 1 ≤ a.val) (q p : PermState n) :
    heteroLevelMatrix n lam mu a q p =
      if q = p then (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val), lam (q l)) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l)
      else ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (1 ≤ j.val ∧ j < a) ∧ q = permH j p),
          -lam (p j) := by
  rw [← mulVec_basis_apply (heteroLevelMatrix n lam mu a) q p,
    mulVec_heteroLevelMatrix_pos n lam mu _ q a ha]
  by_cases hqp : q = p
  · subst hqp; simp only [↓reduceIte, mul_one]
    have hj0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j < a),
        if permHInv j q = q then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hne : permHInv j q ≠ q := fun h ↦ permH_ne_self_of_pos (Finset.mem_filter.mp hj).2.1 q
        ((eq_permH_iff_eq_permHInv j q q).mpr h.symm).symm
      simp [hne]
    rw [hj0, mul_zero, sub_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hqp h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hqp h), mul_zero, zero_sub,
      ← neg_heteroFirstRate_mul_sum_permHInv lam (· < a) q p]
    congr 2; rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> first | rfl | tauto

/-- Block-diagonal vanishing of `heteroLevelMatrix` between distinct fixed-suffix cosets. -/
theorem heteroLevelMatrix_eq_zero_of_suffix_ne (n : ℕ) (lam mu : Fin n → ℝ) (a : Fin n)
    {q p : PermState n} (hsuf : ∃ m : Fin n, a ≤ m ∧ q m ≠ p m) :
    heteroLevelMatrix n lam mu a q p = 0 := by
  obtain ⟨m, ham, hqm⟩ := hsuf; have hne : q ≠ p := fun h ↦ hqm (congrArg (· m) h)
  by_cases ha0 : a.val = 0
  · rw [heteroLevelMatrix_apply_of_val_zero lam mu ha0]; simp [hne]
  · rw [heteroLevelMatrix_apply_pos lam mu (by omega) q p,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_; obtain ⟨⟨_, hja⟩, hqp⟩ := (Finset.mem_filter.mp hj).2
    rw [hqp, permH_apply_of_gt p (lt_of_lt_of_le hja ham)] at hqm; exact False.elim (hqm rfl)

/-- Reindexing a sum over `l : Fin n` with `l < a` as a sum over `Fin a.val`. -/
theorem sum_filter_lt_eq_sum_fin {n : ℕ} (a : Fin n) (g : Fin n → ℝ) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), g l =
      ∑ r : Fin a.val, g ⟨r.val, lt_trans r.isLt a.isLt⟩ :=
  (Finset.sum_nbij (fun r : Fin a.val ↦ (⟨r.val, lt_trans r.isLt a.isLt⟩ : Fin n))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun (l : Fin n) hl ↦ ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Fixed-suffix diagonal blocks of `heteroLevelMatrix` coincide with `heteroMatrixT0 a.val`. -/
theorem heteroLevelMatrix_extendPrefix (n : ℕ) (lam mu : Fin n → ℝ)
    (a : Fin n) (p₀ : PermState n) (σ τ : PermState a.val) :
    heteroLevelMatrix n lam mu a (extendPrefix a σ p₀) (extendPrefix a τ p₀) =
      heteroMatrixT0 a.val (fun r : Fin a.val ↦ lam (p₀ ⟨r.val, lt_trans r.isLt a.isLt⟩))
        ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (p₀ l)) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (p₀ l)) σ τ := by
  by_cases ha0 : a.val = 0
  · have h0 : ∀ ρ : PermState a.val, extendPrefix a ρ p₀ = p₀ := fun ρ ↦ Equiv.ext fun m ↦
      extendPrefix_apply_of_le a ρ p₀ (by change a.val ≤ m.val; omega)
    rw [h0 σ, h0 τ, heteroLevelMatrix_apply_of_val_zero lam mu ha0,
      heteroMatrixT0_of_le_one (by omega), ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    have huniv : Finset.univ.filter (fun l : Fin n ↦ a ≤ l) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change a.val ≤ l.val; omega
    have hempty : Finset.univ.filter (fun l : Fin n ↦ l < a) = ∅ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; change ¬ l.val < a.val; omega
    rw [huniv, hempty, Finset.sum_empty, add_zero]
  · rw [heteroLevelMatrix_apply_pos lam mu (by omega)]
    by_cases hστ : σ = τ
    · subst hστ; simp only [↓reduceIte, heteroMatrixT0_apply_self]
      have hlam_split :
          (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val), lam (extendPrefix a σ p₀ l)) =
            (∑ r ∈ Finset.univ.filter (fun r : Fin a.val ↦ 1 ≤ r.val),
              lam (p₀ ⟨(σ r).val, lt_trans (σ r).isLt a.isLt⟩)) +
            ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (p₀ l) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val)) (fun l : Fin n ↦ l < a)]; congr 1
        · let g : Fin n → ℝ := fun l ↦ if 1 ≤ l.val then lam (extendPrefix a σ p₀ l) else 0
          rw [Finset.filter_comm, Finset.sum_filter, sum_filter_lt_eq_sum_fin a g,
            Finset.sum_filter]
          exact Finset.sum_congr rfl fun r _ ↦ by
            dsimp [g]
            rw [extendPrefix_apply_of_lt a σ p₀ (m := ⟨r.val, lt_trans r.isLt a.isLt⟩) r.isLt]
        · rw [Finset.filter_filter]
          have hset : Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val ∧ ¬ l < a) =
              Finset.univ.filter (fun l : Fin n ↦ a ≤ l) := by
            apply Finset.ext; intro l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change (1 ≤ l.val ∧ ¬ l.val < a.val) ↔ a.val ≤ l.val; omega
          rw [hset]; exact Finset.sum_congr rfl fun l hl ↦
            congrArg lam (extendPrefix_apply_of_le a σ p₀ (Finset.mem_filter.mp hl).2)
      have hmu_eq :
          (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (extendPrefix a σ p₀ l)) =
            ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (p₀ l) := by
        rw [sum_filter_lt_eq_sum_fin a (fun l ↦ mu (extendPrefix a σ p₀ l)),
          sum_filter_lt_eq_sum_fin a (fun l ↦ mu (p₀ l)), Finset.sum_congr rfl fun r _ ↦ congrArg mu
            (extendPrefix_apply_of_lt a σ p₀ (m := ⟨r.val, lt_trans r.isLt a.isLt⟩) r.isLt)]
        exact Equiv.sum_comp σ (fun r : Fin a.val ↦ mu (p₀ ⟨r.val, lt_trans r.isLt a.isLt⟩))
      rw [hlam_split, hmu_eq]; ring
    · have hne : extendPrefix a σ p₀ ≠ extendPrefix a τ p₀ :=
        fun h ↦ hστ (extendPrefix_injective a p₀ h)
      rw [heteroMatrixT0_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hστ h)]
      refine (Finset.sum_nbij (fun r : Fin a.val ↦ (⟨r.val, lt_trans r.isLt a.isLt⟩ : Fin n))
        (fun r hr ↦ by obtain ⟨hr1, hσr⟩ := (Finset.mem_filter.mp hr).2
                       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hr1, r.isLt⟩,
                         by rw [permH_extendPrefix_of_lt, hσr]⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj ↦ by
          obtain ⟨⟨hj1, hja⟩, hqj⟩ := (Finset.mem_filter.mp hj).2; let r : Fin a.val := ⟨j.val, hja⟩
          rw [show permH j (extendPrefix a τ p₀) = extendPrefix a (permH r τ) p₀ from
            permH_extendPrefix_of_lt a r τ p₀] at hqj
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1,
            extendPrefix_injective a p₀ hqj⟩, rfl⟩)
        (fun r _ ↦ by
          rw [extendPrefix_apply_of_lt a τ p₀ (m := ⟨r.val, lt_trans r.isLt a.isLt⟩) r.isLt])).symm

/-- Coset restriction of `mulVec (heteroLevelMatrix n lam mu a)` to `heteroMatrixT0 a.val`. -/
theorem mulVec_heteroLevelMatrix_extendPrefix (n : ℕ) (lam mu : Fin n → ℝ)
    (a : Fin n) (p₀ : PermState n) (w : PermState n → ℝ) (σ : PermState a.val) :
    Matrix.mulVec (heteroLevelMatrix n lam mu a) w (extendPrefix a σ p₀) =
      Matrix.mulVec (heteroMatrixT0 a.val
        (fun r : Fin a.val ↦ lam (p₀ ⟨r.val, lt_trans r.isLt a.isLt⟩))
        ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (p₀ l)) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (p₀ l)))
        (fun τ ↦ w (extendPrefix a τ p₀)) σ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : PermState n ↦ ∀ m : Fin n, a ≤ m → p m = p₀ m)]
  have hzero : (∑ p ∈ Finset.univ.filter
      (fun p : PermState n ↦ ¬ ∀ m : Fin n, a ≤ m → p m = p₀ m),
        heteroLevelMatrix n lam mu a (extendPrefix a σ p₀) p * w p) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      have hnot := (Finset.mem_filter.mp hp).2; push Not at hnot; obtain ⟨m, ham, hpm⟩ := hnot
      rw [heteroLevelMatrix_eq_zero_of_suffix_ne n lam mu a
        ⟨m, ham, by rw [extendPrefix_apply_of_le a σ p₀ ham]; exact Ne.symm hpm⟩, zero_mul]
  rw [hzero, add_zero]
  refine (Finset.sum_nbij (fun τ : PermState a.val ↦ extendPrefix a τ p₀)
    (fun τ _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun m hm ↦ extendPrefix_apply_of_le a τ p₀ hm⟩)
    (fun _ _ _ _ h ↦ extendPrefix_injective a p₀ h)
    (fun p hp ↦ by
      obtain ⟨τ, hτ, _⟩ := (existsUnique_extendPrefix_iff a p₀ p).mp (Finset.mem_filter.mp hp).2
      exact ⟨τ, Finset.mem_univ τ, hτ⟩)
    (fun τ _ ↦ congrArg (· * w (extendPrefix a τ p₀))
      (heteroLevelMatrix_extendPrefix n lam mu a p₀ σ τ).symm)).symm

private theorem mulVec_heteroMatrixT_zero_eq_mulVec_heteroMatrixT0 (n : ℕ) (lam mu : Fin n → ℝ)
    (v : PermState n → Fin (n + 1) → ℝ) (q : PermState n) :
    Matrix.mulVec (heteroMatrixT n lam mu) (fun idx ↦ v idx.1 idx.2) (q, 0) =
      Matrix.mulVec (heteroMatrixT0 n lam (∑ l : Fin n, mu l)) (fun p ↦ v p 0) q -
        ∑ b : Fin n, mu (q b) * v q b.succ := by
  have h1 := mulVec_heteroMatrixT_zero n lam mu v q
  have h2 := mulVec_heteroMatrixT_zero n lam mu (fun p k ↦ Fin.cases (v p 0) (fun _ ↦ 0) k) q
  have h3 : Matrix.mulVec (heteroMatrixT n lam mu) (fun idx : PermState n × Fin (n + 1) ↦
      Fin.cases (v idx.1 0) (fun _ ↦ 0) idx.2) (q, 0) =
        Matrix.mulVec (heteroMatrixT0 n lam (∑ l : Fin n, mu l)) (fun p ↦ v p 0) q := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; refine Finset.sum_congr rfl ?_
    intro p _; rw [Fin.sum_univ_succ, heteroMatrixT_zero_zero_eq_heteroMatrixT0]; simp
  rw [h3] at h2; simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero,
    sub_zero] at h2; linarith

private theorem mulVec_heteroMatrixT_succ_pos_eq_mulVec_heteroLevelMatrix (n : ℕ)
    (lam mu : Fin n → ℝ) (v : PermState n → Fin (n + 1) → ℝ) (q : PermState n)
    (a : Fin n) (ha : 1 ≤ a.val) :
    Matrix.mulVec (heteroMatrixT n lam mu) (fun idx ↦ v idx.1 idx.2) (q, a.succ) =
      Matrix.mulVec (heteroLevelMatrix n lam mu a) (fun p ↦ v p a.succ) q -
      (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < a), mu (q b) * v q b.succ) -
      heteroFirstRate lam q * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j),
          v (permHInv j q) (Fin.succ ⟨a.val - 1, by omega⟩) := by
  have h1 := mulVec_heteroMatrixT_succ_pos n lam mu v q a ha
  have h2 := mulVec_heteroLevelMatrix_pos n lam mu (fun p ↦ v p a.succ) q a ha
  have hsplit_j : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val),
        v (permHInv j q) (heteroShiftIndex a j).succ) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ j < a), v (permHInv j q) a.succ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j),
          v (permHInv j q) (Fin.succ ⟨a.val - 1, by omega⟩) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val))
      (fun j : Fin n ↦ j < a), Finset.filter_filter]; congr 1
    · exact Finset.sum_congr rfl fun j hj ↦
        by rw [← (heteroShiftIndex_eq_self_iff ha).mpr (Finset.mem_filter.mp hj).2.2]
    · rw [Finset.filter_filter]
      have hset : Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ ¬ j < a) =
          Finset.univ.filter (fun j : Fin n ↦ a ≤ j) := by
        apply Finset.ext; intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (1 ≤ j.val ∧ ¬ j.val < a.val) ↔ a.val ≤ j.val; omega
      rw [hset]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have haj : a.val ≤ j.val := (Finset.mem_filter.mp hj).2
      rw [show heteroShiftIndex a j = ⟨a.val - 1, by omega⟩ by
        apply Fin.ext; rw [heteroShiftIndex_val]; dsimp; split_ifs; omega]
  rw [hsplit_j, mul_add] at h1; linarith

/-- Level-`1` decoupling equation: at `a = 0`, `(\sum_l \lambda_{q_l}) v_{q, 1} = \pi_q`. -/
theorem heteroGeneralEq_level_one {n : ℕ} {lam mu : Fin n → ℝ}
    {v : PermState n → Fin (n + 1) → ℝ} (hv : IsHeteroGeneralEqSolution n lam mu v)
    (a : Fin n) (ha : a.val = 0) (q : PermState n) :
    (∑ l : Fin n, lam (q l)) * v q a.succ = heteroStationaryDist lam q := by
  have h := congrFun ((isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT n lam mu v).mp hv)
    (q, a.succ); rwa [mulVec_heteroMatrixT_succ_zero n lam mu v q a ha, heteroPiVec_apply] at h

/-- Level-`(a+1)` decoupling equation for `1 \le a`. -/
theorem heteroGeneralEq_level_succ {n : ℕ} {lam mu : Fin n → ℝ}
    {v : PermState n → Fin (n + 1) → ℝ} (hv : IsHeteroGeneralEqSolution n lam mu v)
    (a : Fin n) (ha : 1 ≤ a.val) (q : PermState n) :
    Matrix.mulVec (heteroLevelMatrix n lam mu a) (fun p ↦ v p a.succ) q =
      heteroStationaryDist lam q +
      (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < a), mu (q b) * v q b.succ) +
      heteroFirstRate lam q * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j),
          v (permHInv j q) (Fin.succ ⟨a.val - 1, by omega⟩) := by
  have h := congrFun ((isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT n lam mu v).mp hv)
    (q, a.succ)
  rw [mulVec_heteroMatrixT_succ_pos_eq_mulVec_heteroLevelMatrix n lam mu v q a ha,
    heteroPiVec_apply] at h; linarith

/-- Level-`0` monitor decoupling equation: `T_0 \mathbf{v}_0 = \boldsymbol{\pi} + \sum_b \mu v`. -/
theorem heteroGeneralEq_level_zero {n : ℕ} {lam mu : Fin n → ℝ}
    {v : PermState n → Fin (n + 1) → ℝ} (hv : IsHeteroGeneralEqSolution n lam mu v)
    (q : PermState n) : Matrix.mulVec (heteroMatrixT0 n lam (∑ l : Fin n, mu l)) (fun p ↦ v p 0) q =
      heteroStationaryDist lam q + ∑ b : Fin n, mu (q b) * v q b.succ := by
  have h := congrFun ((isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT n lam mu v).mp hv) (q, 0)
  rw [mulVec_heteroMatrixT_zero_eq_mulVec_heteroMatrixT0, heteroPiVec_apply] at h; linarith

/-- Equivalence between `IsHeteroGeneralEqSolution` and the decoupled level-`1`, higher-server, and
monitor level-`0` linear systems. -/
theorem isHeteroGeneralEqSolution_iff_level_eqs (n : ℕ) (lam mu : Fin n → ℝ)
    (v : PermState n → Fin (n + 1) → ℝ) :
    IsHeteroGeneralEqSolution n lam mu v ↔
      (∀ (a : Fin n), a.val = 0 → ∀ q : PermState n,
        (∑ l : Fin n, lam (q l)) * v q a.succ = heteroStationaryDist lam q) ∧
      (∀ (a : Fin n) (ha : 1 ≤ a.val) (q : PermState n),
        Matrix.mulVec (heteroLevelMatrix n lam mu a) (fun p ↦ v p a.succ) q =
          heteroStationaryDist lam q +
          (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < a), mu (q b) * v q b.succ) +
          heteroFirstRate lam q * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a ≤ j),
            v (permHInv j q) (Fin.succ ⟨a.val - 1, by omega⟩)) ∧
      (∀ q : PermState n,
        Matrix.mulVec (heteroMatrixT0 n lam (∑ l : Fin n, mu l)) (fun p ↦ v p 0) q =
          heteroStationaryDist lam q + ∑ b : Fin n, mu (q b) * v q b.succ) := by
  refine ⟨fun hv ↦ ⟨heteroGeneralEq_level_one hv, heteroGeneralEq_level_succ hv,
    heteroGeneralEq_level_zero hv⟩, fun ⟨h1, hsucc, h0⟩ ↦ ?_⟩
  rw [isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT]
  ext ⟨q, i⟩
  induction i using Fin.cases with
  | zero =>
    rw [mulVec_heteroMatrixT_zero_eq_mulVec_heteroMatrixT0, heteroPiVec_apply, h0 q]
    ring
  | succ a =>
    by_cases ha0 : a.val = 0
    · rw [mulVec_heteroMatrixT_succ_zero n lam mu v q a ha0, heteroPiVec_apply, h1 a ha0 q]
    · have ha1 : 1 ≤ a.val := Nat.pos_of_ne_zero ha0
      rw [mulVec_heteroMatrixT_succ_pos_eq_mulVec_heteroLevelMatrix n lam mu v q a ha1,
        heteroPiVec_apply, hsucc a ha1 q]
      ring

/-- Strict positivity of the effective service-plus-suffix-arrival rate sum on each level-`a`
fixed-suffix coset when all arrival and service rates are strictly positive. -/
theorem levelCosetMuSum_pos {n : ℕ} {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i) (a : Fin n) (p₀ : PermState n) :
    0 < (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ a ≤ l), lam (p₀ l)) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (p₀ l) :=
  add_pos_of_pos_of_nonneg
    (Finset.sum_pos (fun l _ ↦ hlam (p₀ l)) ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl⟩⟩)
    (Finset.sum_nonneg fun l _ ↦ le_of_lt (hmu (p₀ l)))

/-- Injectivity of `Matrix.mulVec (heteroMatrixT n lam mu)` when `n \ge 1` and all arrival and
service rates are strictly positive. -/
theorem mulVec_heteroMatrixT_injective {n : ℕ} [NeZero n] {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (hmu : ∀ i : Fin n, 0 < mu i) :
    Function.Injective (Matrix.mulVec (heteroMatrixT n lam mu)) := by
  intro v₁ v₂ h12; let w : PermState n → Fin (n + 1) → ℝ := fun q i ↦ v₁ (q, i) - v₂ (q, i)
  have hw : Matrix.mulVec (heteroMatrixT n lam mu) (fun idx ↦ w idx.1 idx.2) = 0 := by
    change Matrix.mulVec (heteroMatrixT n lam mu) (v₁ - v₂) = 0
    rw [Matrix.mulVec_sub, h12, sub_self]
  have hsucc : ∀ (m : ℕ) (hm : m < n) (q : PermState n), w q (Fin.succ ⟨m, hm⟩) = 0 := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih =>
      intro hm q; by_cases hm0 : m = 0
      · have hrow := congrFun hw (q, Fin.succ ⟨m, hm⟩)
        rw [mulVec_heteroMatrixT_succ_zero n lam mu w q ⟨m, hm⟩ hm0] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left
          (ne_of_gt (Finset.sum_pos (fun l _ ↦ hlam (q l)) ⟨0, Finset.mem_univ 0⟩))
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0; let a : Fin n := ⟨m, hm⟩
        have hmul0 : Matrix.mulVec (heteroLevelMatrix n lam mu a) (fun p ↦ w p (Fin.succ a)) = 0 :=
          funext fun p ↦ by
            have hrow := congrFun hw (p, Fin.succ a)
            rw [mulVec_heteroMatrixT_succ_pos_eq_mulVec_heteroLevelMatrix n lam mu w p a hm1,
              Finset.sum_eq_zero (fun b hb ↦ by
                rw [ih b.val (Finset.mem_filter.mp hb).2 b.isLt p, mul_zero]),
              Finset.sum_eq_zero (fun j _ ↦ ih (m - 1) (by omega) (by omega) (permHInv j p)),
              mul_zero, sub_zero, sub_zero] at hrow; exact hrow
        have hcoset : (fun τ ↦ w (extendPrefix a τ q) (Fin.succ a)) = 0 :=
          mulVec_heteroMatrixT0_injective
            (fun r ↦ hlam (q ⟨r.val, lt_trans r.isLt a.isLt⟩))
            (levelCosetMuSum_pos hlam hmu a q)
            ((funext fun σ ↦ (mulVec_heteroLevelMatrix_extendPrefix n lam mu a q
              (fun p ↦ w p (Fin.succ a)) σ).symm.trans
              (congrFun hmul0 (extendPrefix a σ q))).trans (Matrix.mulVec_zero _).symm)
        have hq := congrFun hcoset (Equiv.refl (Fin a.val))
        rwa [extendPrefix_refl, Pi.zero_apply] at hq
  have hzero : ∀ q : PermState n, w q 0 = 0 := fun q ↦ by
    have hsol : (fun p ↦ w p 0) = 0 :=
      mulVec_heteroMatrixT0_injective hlam
        (Finset.sum_pos (fun l _ ↦ hmu l) ⟨0, Finset.mem_univ 0⟩)
        ((funext fun p ↦ by
          have hrow := congrFun hw (p, 0)
          have hs0 : (∑ b : Fin n, mu (p b) * w p (Fin.succ b)) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by rw [hsucc b.val b.isLt p, mul_zero]
          rw [mulVec_heteroMatrixT_zero_eq_mulVec_heteroMatrixT0, hs0, sub_zero] at hrow
          exact hrow).trans (Matrix.mulVec_zero _).symm)
    exact congrFun hsol q
  ext ⟨q, i⟩; suffices hwi : w q i = 0 by exact sub_eq_zero.mp hwi
  induction i using Fin.cases with | zero => exact hzero q | succ a => exact hsucc a.val a.isLt q

end Papers.arxiv_2106_07247
end
