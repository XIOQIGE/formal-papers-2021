module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Expressions and
   characterizations for the Moore-Penrose inverse", arXiv:2112.10856,
   https://arxiv.org/abs/2112.10856, DOI: https://doi.org/10.13001/ela.2023.7315. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10856.Matrices
public import Papers.arxiv_2112_10856.WheelGraphsSums
public import PaperLib.Combinatorics.VertexSpan.Metric
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moore--Penrose Inverse of Distance Matrices of Odd Wheel Graphs

This module formalizes Section 5.2 of Patricia Mariela Morillas,
"Expressions and characterizations for the Moore--Penrose inverse" (`arXiv:2112.10856`,
`main.tex`, lines 1349--1427 and 1817--1923) under standard Lean
axioms.

## Main declarations

* Wheel graph indexing, shortest-path distances, and distance matrix:
  `wheelFinEquiv`, `wheelIndexEquiv`, `dist_wheelGraph`, `wheelDistMatrix`,
  `wheelDistMatrix_reindex_fromBlocks`.
* Null space and rank-1 perturbation formula (`P MPI dmwgo null space`):
  `wheelNullVec`, `ker_wheelDistMatrix_mulVecLin`, `rank_wheelDistMatrix`,
  `isUnit_wheelDistMatrix_add_vecMulVec`, `wheelDistMatrix_pinv_eq_add_inv_sub`,
  `p_mpi_dmwgo_null_space`.
* Closed-form inverse and Moore--Penrose pseudoinverse (`T MPI dmwgo`) plus Erratum 5:
  `wheelDPlusInvBlock`, `wheelDistMatrix_add_vecMulVec_inv`, `wheelPinvBlock`,
  `wheelDistMatrix_pinv_eq_sub_alt`, `refuted_wheelDistMatrix_pinv_add_alt`,
  `refuted_wheelDistMatrix_pinv_add_alt_of_odd`.
* Generalized Laplacian `wheelGenLap` (`P MPI dmwgo properties 123D`):
  `wheelWVec`, `wheelGenLap`, `wheelDistMatrix_add_vecMulVec_inv_eq_genLap`,
  `wheelDPlusInv_mulVec_wheelNullVec`, `wheelDistMatrix_pinv_eq_add_inv_mul_proj`,
  `wheelGenLap_eq_sub_proj`, `wheelGenLap_mulVec_ones`, `rank_wheelGenLap`,
  `wheelDPlusInv_sub_w_negSemidef_on_range`, `posSemidef_wheelGenLap`,
  `p_mpi_dmwgo_properties`.
-/

public section

namespace Papers.arxiv_2112_10856

open scoped BigOperators Matrix

/-! ### 1. Wheel graph indexing, distances, and distance matrix -/

section WheelGraphDistance

/-- Canonical vertex bijection between `Fin 1 ⊕ Fin (n - 1)` and `Option (Fin (n - 1))`,
sending `Sum.inl 0` to the hub `none` and `Sum.inr i` to the rim vertex `some i`. -/
def wheelFinEquiv (n : ℕ) : Fin 1 ⊕ Fin (n - 1) ≃ Option (Fin (n - 1)) where
  toFun := Sum.elim (fun _ ↦ none) some
  invFun := Option.elim' (Sum.inl 0) Sum.inr
  left_inv x := Sum.casesOn x (fun j ↦ congrArg Sum.inl (Subsingleton.elim 0 j)) fun _ ↦ rfl
  right_inv x := by cases x <;> rfl

theorem wheelFinEquiv_def (n : ℕ) :
    wheelFinEquiv n =
      { toFun := Sum.elim (fun _ ↦ none) some
        invFun := Option.elim' (Sum.inl 0) Sum.inr
        left_inv := fun x ↦
          Sum.casesOn x (fun j ↦ congrArg Sum.inl (Subsingleton.elim 0 j)) fun _ ↦ rfl
        right_inv := fun x ↦ by cases x <;> rfl } := by rfl

@[simp]
theorem wheelFinEquiv_inl (n : ℕ) (j : Fin 1) :
    wheelFinEquiv n (Sum.inl j) = none := by rfl

@[simp]
theorem wheelFinEquiv_inr (n : ℕ) (i : Fin (n - 1)) :
    wheelFinEquiv n (Sum.inr i) = some i := by rfl

@[simp]
theorem wheelFinEquiv_symm_none (n : ℕ) :
    (wheelFinEquiv n).symm none = Sum.inl 0 := by rfl

@[simp]
theorem wheelFinEquiv_symm_some (n : ℕ) (i : Fin (n - 1)) :
    (wheelFinEquiv n).symm (some i) = Sum.inr i := by rfl

/-- Canonical block indexing bijection `Fin n ≃ Fin 1 ⊕ Fin (n - 1)`, sending `0` to `Sum.inl 0`
and `k + 1` to `Sum.inr k`. -/
def wheelIndexEquiv (n : ℕ) [NeZero n] : Fin n ≃ Fin 1 ⊕ Fin (n - 1) where
  toFun i := if _h : i.val = 0 then Sum.inl 0
    else Sum.inr ⟨i.val - 1, by have := NeZero.pos n; omega⟩
  invFun := Sum.elim (fun _ ↦ 0) (fun k ↦ ⟨k.val + 1, by have := NeZero.pos n; omega⟩)
  left_inv i := by
    by_cases h : i.val = 0 <;> [simp [h, Fin.ext_iff]; (simp [h, Fin.ext_iff]; omega)]
  right_inv x := by
    rcases x with j | k
    · simp [Subsingleton.elim j 0]
    · simp

theorem wheelIndexEquiv_def (n : ℕ) [NeZero n] :
    wheelIndexEquiv n =
      { toFun := fun i ↦ if _h : i.val = 0 then Sum.inl 0
          else Sum.inr ⟨i.val - 1, by have := NeZero.pos n; omega⟩
        invFun := Sum.elim (fun _ ↦ 0) (fun k ↦ ⟨k.val + 1, by have := NeZero.pos n; omega⟩)
        left_inv := fun i ↦ by
          by_cases h : i.val = 0 <;> [simp [h, Fin.ext_iff]; (simp [h, Fin.ext_iff]; omega)]
        right_inv := fun x ↦ by
          rcases x with j | k
          · simp [Subsingleton.elim j 0]
          · simp } := by rfl

@[simp]
theorem wheelIndexEquiv_zero (n : ℕ) [NeZero n] :
    wheelIndexEquiv n 0 = Sum.inl 0 := by
  rw [wheelIndexEquiv_def]; simp

@[simp]
theorem wheelIndexEquiv_of_ne_zero (n : ℕ) [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    wheelIndexEquiv n i = Sum.inr ⟨i.val - 1, by have := NeZero.pos n; omega⟩ := by
  rw [wheelIndexEquiv_def]; simp [hi]

@[simp]
theorem wheelIndexEquiv_symm_inl (n : ℕ) [NeZero n] (j : Fin 1) :
    (wheelIndexEquiv n).symm (Sum.inl j) = 0 := by rfl

@[simp]
theorem wheelIndexEquiv_symm_inr (n : ℕ) [NeZero n] (k : Fin (n - 1)) :
    (wheelIndexEquiv n).symm (Sum.inr k) = ⟨k.val + 1, by have := NeZero.pos n; omega⟩ := by rfl

private lemma dotProduct_comp_symm {n : ℕ} [NeZero n] (f g : Fin n → ℝ) :
    (f ∘ (wheelIndexEquiv n).symm) ⬝ᵥ (g ∘ (wheelIndexEquiv n).symm) = f ⬝ᵥ g :=
  Fintype.sum_equiv (wheelIndexEquiv n).symm _ _ fun _ ↦ rfl

private lemma vecMulVec_mulVec' {α β : Type*} [Fintype β] (a : α → ℝ) (b v : β → ℝ) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

/-- Exact shortest-path distances in `SimpleGraph.wheelGraph (n - 1)` for all `n : ℕ`. -/
theorem dist_wheelGraph (n : ℕ) :
    ((SimpleGraph.wheelGraph (n - 1)).dist none none = 0) ∧
      (∀ i : Fin (n - 1), (SimpleGraph.wheelGraph (n - 1)).dist none (some i) = 1) ∧
      (∀ i : Fin (n - 1), (SimpleGraph.wheelGraph (n - 1)).dist (some i) none = 1) ∧
      (∀ i j : Fin (n - 1), (SimpleGraph.wheelGraph (n - 1)).dist (some i) (some j) =
        if i = j then 0
        else if (SimpleGraph.cycleGraph (n - 1)).Adj i j then 1 else 2) := by
  refine ⟨SimpleGraph.dist_self, ?_, ?_, ?_⟩
  · exact fun i ↦ SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)
  · exact fun i ↦ SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)
  · intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ite_false]
      by_cases hadj : (SimpleGraph.cycleGraph (n - 1)).Adj i j
      · simp only [hadj, ite_true]
        exact SimpleGraph.dist_eq_one_iff_adj.mpr (by simpa)
      · simp only [hadj, ite_false]
        have hed : (SimpleGraph.wheelGraph (n - 1)).edist (some i) (some j) = 2 :=
          SimpleGraph.edist_eq_two_iff.mpr ⟨by simp [hij], by simpa,
            ⟨none, by simp [SimpleGraph.mem_commonNeighbors]⟩⟩
        rw [SimpleGraph.dist, hed]; rfl

private lemma cycleGraph_adj_iff_wheelU_eq_one {n : ℕ} (hn5 : 5 ≤ n) (i j : Fin (n - 1)) :
    ((SimpleGraph.wheelGraph (n - 1)).dist (some i) (some j) : ℝ) = wheelU n (j - i) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  rw [(dist_wheelGraph n).2.2.2 i j, wheelU_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hsub_ne : (j - i).val ≠ 0 := fun h ↦ hij (sub_eq_zero.mp (Fin.ext h)).symm
    have hneg1 : ∀ x : Fin (n - 1), (-x).val = 1 ↔ x.val = n - 2 := fun x ↦ by
      rw [Fin.val_neg]
      split_ifs with hx
      · simp [hx]; omega
      · have hx' : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
        omega
    have hcycle : (SimpleGraph.cycleGraph (n - 1)).Adj i j ↔
        (j - i).val = 1 ∨ (j - i).val = n - 2 := by
      rw [SimpleGraph.cycleGraph_adj', show i - j = -(j - i) by abel, hneg1, or_comm]
    by_cases hadj : (SimpleGraph.cycleGraph (n - 1)).Adj i j
    · simp [hij, hadj, hsub_ne, hcycle.mp hadj]
    · have hnot : ¬ ((j - i).val = 1 ∨ (j - i).val = n - 2) := mt hcycle.mpr hadj
      simp [hij, hadj, hsub_ne, hnot]

/-- The distance matrix `D` of the wheel graph `W(n)` on `Fin n` (with center at index `0` and
rim cycle vertices at indices `1, ..., n - 1`). -/
noncomputable def wheelDistMatrix (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℝ :=
  ((SimpleGraph.wheelGraph (n - 1)).distanceMatrix ℝ).submatrix
    (wheelFinEquiv n ∘ wheelIndexEquiv n) (wheelFinEquiv n ∘ wheelIndexEquiv n)

theorem wheelDistMatrix_def (n : ℕ) [NeZero n] :
    wheelDistMatrix n =
      ((SimpleGraph.wheelGraph (n - 1)).distanceMatrix ℝ).submatrix
        (wheelFinEquiv n ∘ wheelIndexEquiv n) (wheelFinEquiv n ∘ wheelIndexEquiv n) := by rfl

@[simp]
theorem wheelDistMatrix_apply (n : ℕ) [NeZero n] (i j : Fin n) :
    wheelDistMatrix n i j =
      ((SimpleGraph.wheelGraph (n - 1)).dist
        (wheelFinEquiv n (wheelIndexEquiv n i))
        (wheelFinEquiv n (wheelIndexEquiv n j)) : ℝ) := by rfl

theorem isHermitian_wheelDistMatrix (n : ℕ) [NeZero n] :
    (wheelDistMatrix n).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, SimpleGraph.dist_comm]

/-- Reindexing `wheelDistMatrix n` via `(wheelIndexEquiv n).symm` gives
`[0, eᵀ; e, circ(u)]`. -/
theorem wheelDistMatrix_reindex_fromBlocks {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) :
    (wheelDistMatrix n).reindex (wheelIndexEquiv n) (wheelIndexEquiv n) =
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
        (Matrix.rowCirculant (wheelU n)) := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, wheelDistMatrix_apply]
  rcases x with ix | ix <;> rcases y with iy | iy
  · simp
  · simp [(dist_wheelGraph n).2.1 iy]
  · simp [(dist_wheelGraph n).2.2.1 ix]
  · simp [cycleGraph_adj_iff_wheelU_eq_one hn5 ix iy]

theorem wheelDistMatrix_submatrix_fromBlocks {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) :
    (wheelDistMatrix n).submatrix (wheelIndexEquiv n).symm (wheelIndexEquiv n).symm =
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
        (Matrix.rowCirculant (wheelU n)) :=
  wheelDistMatrix_reindex_fromBlocks hn5

theorem wheelDistMatrix_eq_reindex_fromBlocks {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) :
    wheelDistMatrix n =
      (Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
        (Matrix.rowCirculant (wheelU n))).reindex
        (wheelIndexEquiv n).symm (wheelIndexEquiv n).symm := by
  rw [← wheelDistMatrix_reindex_fromBlocks hn5]
  exact ((Matrix.reindex (wheelIndexEquiv n) (wheelIndexEquiv n)).symm_apply_apply
    (wheelDistMatrix n)).symm

end WheelGraphDistance

/-! ### 2. Null space and rank-1 perturbation formula (`P MPI dmwgo null space`) -/

section NullSpace

/-- The null vector `a = (0, -1, 1, ..., -1, 1) ∈ ℝ^n` spanning `N(D)` for odd `n ≥ 5`. -/
noncomputable def wheelNullVec (n : ℕ) [NeZero n] : Fin n → ℝ :=
  Sum.elim (0 : Fin 1 → ℝ) (-wheelAlt n) ∘ wheelIndexEquiv n

theorem wheelNullVec_def (n : ℕ) [NeZero n] :
    wheelNullVec n = Sum.elim (0 : Fin 1 → ℝ) (-wheelAlt n) ∘ wheelIndexEquiv n := by rfl

@[simp]
theorem wheelNullVec_apply (n : ℕ) [NeZero n] (i : Fin n) :
    wheelNullVec n i = Sum.elim (0 : Fin 1 → ℝ) (-wheelAlt n) (wheelIndexEquiv n i) := by rfl

theorem wheelNullVec_zero (n : ℕ) [NeZero n] : wheelNullVec n 0 = 0 := by
  simp [wheelNullVec_apply]

theorem wheelNullVec_of_ne_zero (n : ℕ) [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    wheelNullVec n i = -wheelAlt n ⟨i.val - 1, by have := NeZero.pos n; omega⟩ := by
  simp [wheelNullVec_apply, hi]

@[simp]
theorem wheelNullVec_comp_symm (n : ℕ) [NeZero n] :
    wheelNullVec n ∘ (wheelIndexEquiv n).symm = Sum.elim (0 : Fin 1 → ℝ) (-wheelAlt n) := by
  ext x; simp [wheelNullVec_apply]

theorem wheelNullVec_ne_zero {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) : wheelNullVec n ≠ 0 := by
  intro h
  have h1 : wheelNullVec n ⟨1, hn2⟩ = 0 := congrFun h ⟨1, hn2⟩
  have hne : (⟨1, hn2⟩ : Fin n) ≠ 0 := fun h0 ↦ by
    have := congrArg Fin.val h0; simp at this
  rw [wheelNullVec_of_ne_zero n hne] at h1
  simp [wheelAlt_apply] at h1

private lemma sum_neg_one_pow_fin {n : ℕ} (hn_odd : Odd n) :
    ∑ k : Fin (n - 1), (-1 : ℝ) ^ k.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (-1 : ℝ) ^ k) (n - 1)]
  obtain ⟨t, rfl⟩ := hn_odd; rw [show 2 * t + 1 - 1 = 2 * t by omega]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]; simp [pow_add]

private lemma sum_wheelAlt_eq_zero {n : ℕ} (hn_odd : Odd n) :
    ∑ k : Fin (n - 1), wheelAlt n k = 0 := by
  simp [wheelAlt_apply, sum_neg_one_pow_fin hn_odd]

private lemma wheelAlt_sub_eq_mul {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) (i j : Fin (n - 1)) :
    wheelAlt n (j - i) = wheelAlt n i * wheelAlt n j := by
  have : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨t, ht⟩ := hn_odd
  have hsub : (j - i).val + i.val ≡ j.val [MOD 2] := by
    rw [Fin.val_sub]
    rcases le_or_gt i.val j.val with hij | hij
    · rw [show n - 1 - i.val + j.val = (n - 1) + (j.val - i.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hij]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.ModEq,
        show n - 1 - i.val + j.val + i.val = 2 * t + j.val by omega,
        Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  simp only [wheelAlt_apply, ← pow_add]
  rcases Nat.even_or_odd (j - i).val with ⟨ra, hra⟩ | ⟨ra, hra⟩ <;>
    rcases Nat.even_or_odd (i.val + j.val) with ⟨rb, hrb⟩ | ⟨rb, hrb⟩
  · rw [Even.neg_one_pow ⟨ra, hra⟩, Even.neg_one_pow ⟨rb, hrb⟩]
  · exfalso; rw [Nat.ModEq] at hsub; omega
  · exfalso; rw [Nat.ModEq] at hsub; omega
  · rw [Odd.neg_one_pow ⟨ra, hra⟩, Odd.neg_one_pow ⟨rb, hrb⟩]

theorem wheelNullVec_dotProduct_self {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) :
    wheelNullVec n ⬝ᵥ wheelNullVec n = (n : ℝ) - 1 := by
  rw [← dotProduct_comp_symm, wheelNullVec_comp_symm, Matrix.dotProduct_block]
  simp [dotProduct, wheelAlt_apply, ← pow_add, ← two_mul, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ n)]

theorem wheelNullVec_dotProduct_ones {n : ℕ} [NeZero n] (hn_odd : Odd n) :
    wheelNullVec n ⬝ᵥ (fun _ ↦ 1) = 0 := by
  have h1 : ((fun _ : Fin n ↦ (1 : ℝ)) ∘ (wheelIndexEquiv n).symm) =
      Sum.elim (fun _ ↦ 1) (fun _ ↦ 1) := by ext x; rcases x with _ | _ <;> rfl
  rw [← dotProduct_comp_symm, wheelNullVec_comp_symm, h1, Matrix.dotProduct_block]
  simp [dotProduct, wheelAlt_apply, sum_neg_one_pow_fin hn_odd]

private lemma sum_sq_add_shift_eq_dotProduct {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    ∑ i : Fin m, (y i + y (i + 1)) ^ 2 =
      ∑ i : Fin m, y i * (2 * y i + y (i + 1) + y (i - 1)) := by
  have h1 : ∑ i : Fin m, y (i + 1) ^ 2 = ∑ i : Fin m, y i ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  have h2 : ∑ i : Fin m, y (i + 1) * y i = ∑ i : Fin m, y i * y (i - 1) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i ↦ by simp [mul_comm, add_sub_cancel_right]
  have h3 : ∑ i : Fin m, y i * y (i + 1) = ∑ i : Fin m, y i * y (i - 1) :=
    h2 ▸ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hL : ∑ i : Fin m, (y i + y (i + 1)) ^ 2 =
      ∑ i : Fin m, y i ^ 2 + 2 * ∑ i : Fin m, y (i + 1) * y i + ∑ i : Fin m, y (i + 1) ^ 2 := by
    simp_rw [show ∀ i : Fin m, (y i + y (i + 1)) ^ 2 =
      y i ^ 2 + 2 * (y (i + 1) * y i) + y (i + 1) ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hR : ∑ i : Fin m, y i * (2 * y i + y (i + 1) + y (i - 1)) =
      2 * ∑ i : Fin m, y i ^ 2 + ∑ i : Fin m, y i * y (i + 1) +
        ∑ i : Fin m, y i * y (i - 1) := by
    simp_rw [show ∀ i : Fin m, y i * (2 * y i + y (i + 1) + y (i - 1)) =
      2 * y i ^ 2 + y i * y (i + 1) + y i * y (i - 1) from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hL, h1, h2, hR, h3]; ring

private lemma sum_two_sub_wheelU_mul {n : ℕ} [NeZero (n - 1)] (hn5 : 5 ≤ n)
    (f : Fin (n - 1) → ℝ) :
    ∑ k : Fin (n - 1), (2 - wheelU n k) * f k = 2 * f 0 + f 1 + f (-1) := by
  have h1_lt : 1 < n - 1 := by omega
  have hval1 : (1 : Fin (n - 1)).val = 1 := by
    rw [Fin.val_one' (n - 1), Nat.mod_eq_of_lt h1_lt]
  have h01 : (0 : Fin (n - 1)) ≠ 1 := fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero, hval1] at this; omega
  have hvalm1 : (-1 : Fin (n - 1)).val = n - 2 := by
    rw [Fin.val_neg, ite_eq_right_iff.mpr (fun h ↦ absurd h h01.symm), hval1]; omega
  have h0m1 : (0 : Fin (n - 1)) ≠ -1 := fun h ↦ by
    have := congrArg Fin.val h; rw [Fin.val_zero, hvalm1] at this; omega
  have h1m1 : (1 : Fin (n - 1)) ≠ -1 := fun h ↦ by
    have := congrArg Fin.val h; rw [hval1, hvalm1] at this; omega
  have hpt : ∀ k : Fin (n - 1), (2 - wheelU n k) * f k =
      (if k = 0 then 2 * f 0 else 0) + (if k = 1 then f 1 else 0) +
        (if k = -1 then f (-1) else 0) := by
    intro k; rw [wheelU_apply]
    by_cases hk0 : k = 0
    · subst hk0; simp [h01, h0m1]
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [h01.symm, h1m1, ite_false, ite_true, hval1, one_ne_zero, true_or]; ring
      · by_cases hkm1 : k = -1
        · subst hkm1; simp [h0m1.symm, h1m1.symm, hvalm1, show n - 2 ≠ 0 by omega]; ring
        · have hv0 : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          have hv1 : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext (h.trans hval1.symm))
          have hvm1 : k.val ≠ n - 2 := fun h ↦ hkm1 (Fin.ext (h.trans hvalm1.symm))
          simp [hk0, hk1, hkm1, hv0, hv1, hvm1]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma rowCirculant_wheelU_mulVec_apply {n : ℕ} [NeZero (n - 1)] (hn5 : 5 ≤ n)
    (ξ : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    (Matrix.rowCirculant (wheelU n) *ᵥ ξ) i =
      2 * (∑ j : Fin (n - 1), ξ j) - (2 * ξ i + ξ (i + 1) + ξ (i - 1)) := by
  rw [Matrix.mulVec, dotProduct]
  have hreidx : ∑ j : Fin (n - 1), Matrix.rowCirculant (wheelU n) i j * ξ j =
      ∑ k : Fin (n - 1), wheelU n k * ξ (i + k) :=
    Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ by
      simp [Matrix.rowCirculant_apply, add_sub_cancel]
  have hsplit : ∀ k : Fin (n - 1), wheelU n k * ξ (i + k) =
      2 * ξ (i + k) - (2 - wheelU n k) * ξ (i + k) := fun _ ↦ by ring
  have hsum : ∑ k : Fin (n - 1), ξ (i + k) = ∑ j : Fin (n - 1), ξ j :=
    Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ ↦ rfl
  rw [hreidx]
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    sum_two_sub_wheelU_mul hn5 (fun k ↦ ξ (i + k)), add_zero, ← sub_eq_add_neg]

private lemma wheelAlt_add_one {n : ℕ} [NeZero (n - 1)] (hn_odd : Odd n) (hn5 : 5 ≤ n)
    (i : Fin (n - 1)) :
    wheelAlt n (i + 1) = -wheelAlt n i := by
  have hmul := wheelAlt_sub_eq_mul hn_odd hn5 i (i + 1)
  have h1v : wheelAlt n 1 = -1 := by
    simp [wheelAlt_apply, Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
  rw [show i + 1 - i = 1 by abel, h1v] at hmul
  have hsq : wheelAlt n i * wheelAlt n i = 1 := by simp [wheelAlt_apply, ← pow_add, ← two_mul]
  calc wheelAlt n (i + 1) = (wheelAlt n i * wheelAlt n i) * wheelAlt n (i + 1) := by
        rw [hsq, one_mul]
    _ = wheelAlt n i * (wheelAlt n i * wheelAlt n (i + 1)) := mul_assoc _ _ _
    _ = -wheelAlt n i := by rw [← hmul]; ring

private lemma rowCirculant_wheelU_mulVec_wheelAlt {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    Matrix.rowCirculant (wheelU n) *ᵥ wheelAlt n = 0 := by
  have : NeZero (n - 1) := ⟨by omega⟩
  ext i
  rw [rowCirculant_wheelU_mulVec_apply hn5 (wheelAlt n) i, sum_wheelAlt_eq_zero hn_odd,
    mul_zero, zero_sub, Pi.zero_apply, neg_eq_zero]
  have h1 := wheelAlt_add_one hn_odd hn5 i
  have hm1 : wheelAlt n (i - 1) = -wheelAlt n i := by
    have h := wheelAlt_add_one hn_odd hn5 (i - 1)
    rw [sub_add_cancel] at h
    linarith
  rw [h1, hm1]
  ring

private lemma wheelDistMatrix_reindex_mulVec {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ((wheelDistMatrix n).reindex (wheelIndexEquiv n) (wheelIndexEquiv n)) *ᵥ
      (x ∘ (wheelIndexEquiv n).symm) = (wheelDistMatrix n *ᵥ x) ∘ (wheelIndexEquiv n).symm := by
  have hx : (x ∘ (wheelIndexEquiv n).symm) ∘ wheelIndexEquiv n = x := by ext i; simp
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, hx]

private lemma wheelDistMatrix_mulVec_eq_zero_iff_reindex {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    wheelDistMatrix n *ᵥ x = 0 ↔
      ((wheelDistMatrix n).reindex (wheelIndexEquiv n) (wheelIndexEquiv n)) *ᵥ
        (x ∘ (wheelIndexEquiv n).symm) = 0 := by
  rw [wheelDistMatrix_reindex_mulVec]
  exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ funext fun i ↦ by
    simpa using congrFun h (wheelIndexEquiv n i)⟩

theorem wheelDistMatrix_mulVec_wheelNullVec {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    wheelDistMatrix n *ᵥ wheelNullVec n = 0 := by
  rw [wheelDistMatrix_mulVec_eq_zero_iff_reindex, wheelDistMatrix_reindex_fromBlocks hn5,
    wheelNullVec_comp_symm, Matrix.fromBlocks_mulVec]
  ext x
  rcases x with j | i
  · simp [Matrix.mulVec, dotProduct, sum_neg_one_pow_fin hn_odd]
  · simp [Matrix.mulVec_neg, rowCirculant_wheelU_mulVec_wheelAlt hn_odd hn5]

/-- Proposition `P MPI dmwgo null space` (first part, `main.tex:1367-1370`): for odd `n ≥ 5`,
`N(D) = span {a}`. -/
theorem ker_wheelDistMatrix_mulVecLin {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    LinearMap.ker (wheelDistMatrix n).mulVecLin = Submodule.span ℝ {wheelNullVec n} := by
  have : NeZero (n - 1) := ⟨by omega⟩
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, wheelDistMatrix_mulVec_eq_zero_iff_reindex,
      wheelDistMatrix_reindex_fromBlocks hn5, Matrix.fromBlocks_mulVec] at hx
    let x₀ : Fin 1 → ℝ := (x ∘ (wheelIndexEquiv n).symm) ∘ Sum.inl
    let ξ : Fin (n - 1) → ℝ := (x ∘ (wheelIndexEquiv n).symm) ∘ Sum.inr
    have hx_top : ∑ j : Fin (n - 1), ξ j = 0 := by
      simpa [dotProduct, Matrix.mulVec, x₀, ξ] using congrFun hx (Sum.inl 0)
    have hx_bot : ∀ i : Fin (n - 1), x₀ 0 - (2 * ξ i + ξ (i + 1) + ξ (i - 1)) = 0 := fun i ↦ by
      have hi := congrFun hx (Sum.inr i)
      simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply] at hi
      rw [rowCirculant_wheelU_mulVec_apply hn5 ξ i, hx_top, mul_zero, zero_sub] at hi
      have hof : ((Matrix.of fun (_ : Fin (n - 1)) (_ : Fin 1) ↦ (1 : ℝ)) *ᵥ x₀) i = x₀ 0 := by
        simp [Matrix.mulVec, dotProduct]
      rw [hof] at hi; linarith
    have hx0 : x₀ 0 = 0 := by
      have hsum : ∑ i : Fin (n - 1), (x₀ 0 - (2 * ξ i + ξ (i + 1) + ξ (i - 1))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hx_bot i
      have h1 : ∑ i : Fin (n - 1), ξ (i + 1) = ∑ i : Fin (n - 1), ξ i :=
        Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
      have h2 : ∑ i : Fin (n - 1), ξ (i - 1) = ∑ i : Fin (n - 1), ξ i :=
        Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ ↦ rfl
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, h1, h2,
        hx_top] at hsum
      have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp (by linarith : ((n - 1 : ℕ) : ℝ) * x₀ 0 = 0)).resolve_left hn1
    have hsq0 : ∑ i : Fin (n - 1), (ξ i + ξ (i + 1)) ^ 2 = 0 := by
      rw [sum_sq_add_shift_eq_dotProduct]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have := hx_bot i; rw [hx0, zero_sub, neg_eq_zero] at this; rw [this, mul_zero]
    have hstep : ∀ i : Fin (n - 1), ξ (i + 1) = -ξ i := fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsq0 i
        (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hi]
    have hξ : ∀ k : ℕ, (hk : k < n - 1) → ξ ⟨k, hk⟩ = (-1 : ℝ) ^ k * ξ 0 := by
      intro k; induction k with
      | zero => intro hk; simp
      | succ k ih =>
        intro hk
        have hk' : k < n - 1 := by omega
        have hmk : (⟨k + 1, hk⟩ : Fin (n - 1)) = ⟨k, hk'⟩ + 1 := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n - 1), Nat.mod_eq_of_lt hk]
        rw [hmk, hstep ⟨k, hk'⟩, ih hk', pow_succ]; ring
    rw [Submodule.mem_span_singleton]
    refine ⟨-ξ 0, funext fun i ↦ ?_⟩
    by_cases hi : i = 0
    · subst hi; simp [show x 0 = x₀ 0 from rfl, hx0]
    · have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      have hlt : i.val - 1 < n - 1 := by omega
      have hxi : x i = ξ ⟨i.val - 1, hlt⟩ := by
        change x i = x ((wheelIndexEquiv n).symm (Sum.inr ⟨i.val - 1, hlt⟩))
        congr 1; ext; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]
      rw [hxi, hξ (i.val - 1) hlt, Pi.smul_apply, smul_eq_mul, wheelNullVec_of_ne_zero n hi,
        wheelAlt_apply]; ring
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    change (wheelDistMatrix n).mulVecLin (wheelNullVec n) = 0
    rw [Matrix.mulVecLin_apply]
    exact wheelDistMatrix_mulVec_wheelNullVec hn_odd hn5

theorem rank_wheelDistMatrix {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (wheelDistMatrix n).rank = n - 1 := by
  have hsum := (wheelDistMatrix n).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, ker_wheelDistMatrix_mulVecLin hn_odd hn5,
    finrank_span_singleton (wheelNullVec_ne_zero (by omega)),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  omega

private lemma wheelDistMatrix_pinv_setup {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    IsUnit (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)) ∧
      (wheelDistMatrix n).pinv =
        (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ -
          (1 / ((n : ℝ) - 1) ^ 2) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) := by
  have hcard : Fintype.card (Fin n) - (wheelDistMatrix n).rank = 1 := by
    rw [Fintype.card_fin, rank_wheelDistMatrix hn_odd hn5]; omega
  let e1 : Fin (Fintype.card (Fin n) - (wheelDistMatrix n).rank) ≃ Fin 1 := finCongr hcard
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    linarith
  have hsq : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hn1_pos.le
  have hsqrt_ne : Real.sqrt ((n : ℝ) - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hn1_pos
  let f : Fin (Fintype.card (Fin n) - (wheelDistMatrix n).rank) → (Fin n → ℝ) :=
    fun _ ↦ (Real.sqrt ((n : ℝ) - 1))⁻¹ • wheelNullVec n
  have hf_mem : ∀ k, wheelDistMatrix n *ᵥ f k = 0 := fun _ ↦ by
    rw [Matrix.mulVec_smul, wheelDistMatrix_mulVec_wheelNullVec hn_odd hn5, smul_zero]
  have hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0 := fun a b ↦ by
    have hab : a = b := e1.injective (Subsingleton.elim (e1 a) (e1 b))
    subst hab
    simp only [ite_true, f, star_trivial, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      wheelNullVec_dotProduct_self hn5]
    field_simp [hsqrt_ne]; rw [hsq]
  have hg_mem : ∀ k, (wheelDistMatrix n)ᴴ *ᵥ f k = 0 := fun k ↦ by
    rw [(isHermitian_wheelDistMatrix n).eq, hf_mem k]
  have hvv : ∀ k, Matrix.vecMulVec (f k) (star (f k)) =
      (1 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) := fun _ ↦ by
    ext i j
    simp only [f, star_trivial, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp [hsqrt_ne, hn1_pos.ne']; rw [hsq]
  have hsum1 : ∑ k, ((n : ℝ) - 1) • Matrix.vecMulVec (f k) (star (f k)) =
      Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) := by
    rw [Fintype.sum_equiv e1 _ (fun _ ↦ Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))
      fun k ↦ by rw [hvv k, smul_smul, one_div, mul_inv_cancel₀ hn1_pos.ne', one_smul]]
    simp
  have hsum2 : ∑ k, ((n : ℝ) - 1)⁻¹ • Matrix.vecMulVec (f k) (star (f k)) =
      (1 / ((n : ℝ) - 1) ^ 2) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) := by
    have hc : ((n : ℝ) - 1)⁻¹ * (1 / ((n : ℝ) - 1)) = 1 / ((n : ℝ) - 1) ^ 2 := by
      rw [one_div, ← sq, inv_pow, ← one_div]
    rw [Fintype.sum_equiv e1 _
      (fun _ ↦ (1 / ((n : ℝ) - 1) ^ 2) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))
      fun k ↦ by rw [hvv k, smul_smul, hc]]
    simp
  have hU := isUnit_add_sum_vecMulVec (wheelDistMatrix n) hf_mem hf_ortho hg_mem hf_ortho
    (fun _ ↦ hn1_pos.ne')
  have hP := pinv_eq_add_sum_vecMulVec_inv_sub (wheelDistMatrix n) hf_mem hf_ortho hg_mem
    hf_ortho (fun _ ↦ hn1_pos.ne')
  rw [hsum1] at hU hP; rw [hsum2] at hP
  exact ⟨hU, hP⟩

theorem isUnit_wheelDistMatrix_add_vecMulVec {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    IsUnit (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)) :=
  (wheelDistMatrix_pinv_setup hn_odd hn5).1

/-- Equation (5.7) (`E MPI dmwto D aat`):
`D† = (D + aaᵀ)⁻¹ - (1 / (n - 1)^2) a aᵀ`. -/
theorem wheelDistMatrix_pinv_eq_add_inv_sub {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (wheelDistMatrix n).pinv =
      (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ -
        (1 / ((n : ℝ) - 1) ^ 2) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) :=
  (wheelDistMatrix_pinv_setup hn_odd hn5).2

/-- Bundled Proposition `P MPI dmwgo null space` (`main.tex:1367-1373`). -/
theorem p_mpi_dmwgo_null_space {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    LinearMap.ker (wheelDistMatrix n).mulVecLin = Submodule.span ℝ {wheelNullVec n} ∧
      (wheelDistMatrix n).pinv =
        (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ -
          (1 / ((n : ℝ) - 1) ^ 2) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) :=
  ⟨ker_wheelDistMatrix_mulVecLin hn_odd hn5, wheelDistMatrix_pinv_eq_add_inv_sub hn_odd hn5⟩

end NullSpace

/-! ### 3. Explicit formulas (`T MPI dmwgo`) and Erratum 5 -/

section ExplicitPinvAndErratum5

/-- Equation (5.28) (`E T MPI dmwgo aat`): reindexing `a aᵀ` into blocks gives
`fromBlocks 0 0 0 (rowCirculant (wheelAlt n))`. -/
theorem vecMulVec_wheelNullVec_reindex_fromBlocks {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (hn5 : 5 ≤ n) :
    (Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)).reindex
        (wheelIndexEquiv n) (wheelIndexEquiv n) =
      Matrix.fromBlocks 0 0 0 (Matrix.rowCirculant (wheelAlt n)) := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vecMulVec_apply]
  rcases x with ix | ix <;> rcases y with iy | iy
  · simp [wheelNullVec_apply]
  · simp [wheelNullVec_apply]
  · simp [wheelNullVec_apply]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.rowCirculant_apply, wheelNullVec_apply,
      wheelIndexEquiv_symm_inr]
    change (-wheelAlt n ix) * (-wheelAlt n iy) = wheelAlt n (iy - ix)
    rw [neg_mul_neg]
    exact (wheelAlt_sub_eq_mul hn_odd hn5 ix iy).symm

private lemma wheelDistMatrix_add_vecMulVec_reindex {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (hn5 : 5 ≤ n) :
    (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)).reindex
        (wheelIndexEquiv n) (wheelIndexEquiv n) =
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
        (Matrix.rowCirculant (wheelU n + wheelAlt n)) := by
  have hadd :
      (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)).reindex
          (wheelIndexEquiv n) (wheelIndexEquiv n) =
        (wheelDistMatrix n).reindex (wheelIndexEquiv n) (wheelIndexEquiv n) +
          (Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)).reindex
            (wheelIndexEquiv n) (wheelIndexEquiv n) := by ext i j; simp
  rw [hadd, wheelDistMatrix_reindex_fromBlocks hn5,
    vecMulVec_wheelNullVec_reindex_fromBlocks hn_odd hn5, Matrix.fromBlocks_add]
  ext x y; rcases x with _ | _ <;> rcases y with _ | _ <;> simp [Matrix.rowCirculant_add]

/-- Block matrix `((n - 1)^2)⁻¹ • [ -2(n - 1)(n - 3), (n - 1)eᵀ ; (n - 1)e, circ(z) ]`
representing `(D + a aᵀ)⁻¹` in `Fin 1 ⊕ Fin (n - 1)` coordinates. -/
noncomputable def wheelDPlusInvBlock (n : ℕ) :
    Matrix (Fin 1 ⊕ Fin (n - 1)) (Fin 1 ⊕ Fin (n - 1)) ℝ :=
  (1 / ((n : ℝ) - 1) ^ 2) • Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ -2 * ((n : ℝ) - 1) * ((n : ℝ) - 3))
    (Matrix.of fun _ _ ↦ (n : ℝ) - 1)
    (Matrix.of fun _ _ ↦ (n : ℝ) - 1)
    (Matrix.rowCirculant (wheelZ n))

theorem wheelDPlusInvBlock_def (n : ℕ) :
    wheelDPlusInvBlock n =
      (1 / ((n : ℝ) - 1) ^ 2) • Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ -2 * ((n : ℝ) - 1) * ((n : ℝ) - 3))
        (Matrix.of fun _ _ ↦ (n : ℝ) - 1)
        (Matrix.of fun _ _ ↦ (n : ℝ) - 1)
        (Matrix.rowCirculant (wheelZ n)) := by rfl

theorem isHermitian_wheelDPlusInvBlock {n : ℕ} (hn5 : 5 ≤ n) :
    (wheelDPlusInvBlock n).IsHermitian := by
  have hZ : (Matrix.rowCirculant (wheelZ n))ᵀ = Matrix.rowCirculant (wheelZ n) :=
    transpose_rowCirculant_wheelZ hn5
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, wheelDPlusInvBlock_def,
    Matrix.transpose_smul, Matrix.fromBlocks_transpose, hZ]
  congr 1

private lemma sum_wheelU_eq {n : ℕ} (hn5 : 5 ≤ n) :
    ∑ k : Fin (n - 1), wheelU n k = 2 * ((n : ℝ) - 3) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have hsub := sum_two_sub_wheelU_mul hn5 (fun _ ↦ 1)
  simp only [mul_one] at hsub
  have htot : ∑ k : Fin (n - 1), (2 - wheelU n k) =
      2 * ((n : ℝ) - 1) - ∑ k : Fin (n - 1), wheelU n k := by
    simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n)]; ring
  linarith [hsub, htot]

private lemma rowCirculant_wheelUV_mulVec_ones {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    Matrix.rowCirculant (wheelU n + wheelAlt n) *ᵥ (fun _ ↦ (1 : ℝ)) =
      fun _ ↦ 2 * ((n : ℝ) - 3) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, mul_one]
  have heq : ∑ j : Fin (n - 1), (wheelU n + wheelAlt n) (j - i) =
      ∑ k : Fin (n - 1), (wheelU n k + wheelAlt n k) :=
    Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl
  rw [heq, Finset.sum_add_distrib, sum_wheelU_eq hn5, sum_wheelAlt_eq_zero hn_odd, add_zero]

theorem wheelDistMatrix_add_vecMulVec_mul_wheelDPlusInvBlock {n : ℕ} (hn_odd : Odd n)
    (hn5 : 5 ≤ n) :
    Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
        (Matrix.rowCirculant (wheelU n + wheelAlt n)) *
      wheelDPlusInvBlock n = 1 := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    linarith
  rw [wheelDPlusInvBlock_def, Matrix.mul_smul, Matrix.fromBlocks_multiply]
  have h11 : (0 : Matrix (Fin 1) (Fin 1) ℝ) *
        (Matrix.of fun _ _ ↦ -2 * ((n : ℝ) - 1) * ((n : ℝ) - 3)) +
      (Matrix.of fun (_ : Fin 1) (_ : Fin (n - 1)) ↦ (1 : ℝ)) *
        (Matrix.of fun (_ : Fin (n - 1)) (_ : Fin 1) ↦ (n : ℝ) - 1) =
      (((n : ℝ) - 1) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have h12 : (0 : Matrix (Fin 1) (Fin 1) ℝ) *
        (Matrix.of fun (_ : Fin 1) (_ : Fin (n - 1)) ↦ (n : ℝ) - 1) +
      (Matrix.of fun (_ : Fin 1) (_ : Fin (n - 1)) ↦ (1 : ℝ)) *
        Matrix.rowCirculant (wheelZ n) = 0 := by
    rw [Matrix.zero_mul, zero_add]; ext i j
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using
      congrFun (vecMul_rowCirculant_wheelZ hn_odd hn5) j
  have h21 : (Matrix.of fun (_ : Fin (n - 1)) (_ : Fin 1) ↦ (1 : ℝ)) *
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ -2 * ((n : ℝ) - 1) * ((n : ℝ) - 3)) +
      Matrix.rowCirculant (wheelU n + wheelAlt n) *
        (Matrix.of fun (_ : Fin (n - 1)) (_ : Fin 1) ↦ (n : ℝ) - 1) = 0 := by
    ext i j; fin_cases j
    have hv := congrFun (rowCirculant_wheelUV_mulVec_ones hn_odd hn5) i
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.zero_apply,
      Fintype.sum_unique]
    simp only [Matrix.mulVec, dotProduct, mul_one] at hv
    rw [← Finset.sum_mul, hv]; ring
  have h22 : (Matrix.of fun (_ : Fin (n - 1)) (_ : Fin 1) ↦ (1 : ℝ)) *
        (Matrix.of fun (_ : Fin 1) (_ : Fin (n - 1)) ↦ (n : ℝ) - 1) +
      Matrix.rowCirculant (wheelU n + wheelAlt n) * Matrix.rowCirculant (wheelZ n) =
      (((n : ℝ) - 1) ^ 2) • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) := by
    have hmul : (Matrix.of fun (_ : Fin (n - 1)) (_ : Fin 1) ↦ (1 : ℝ)) *
        (Matrix.of fun (_ : Fin 1) (_ : Fin (n - 1)) ↦ (n : ℝ) - 1) =
        ((n : ℝ) - 1) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by ext i j; simp [Matrix.mul_apply]
    rw [hmul, rowCirculant_wheelUV_mul_rowCirculant_wheelZ hn_odd hn5]; abel
  have h012 : (0 : Matrix (Fin 1) (Fin (n - 1)) ℝ) = ((n : ℝ) - 1) ^ 2 • 0 := (smul_zero _).symm
  have h021 : (0 : Matrix (Fin (n - 1)) (Fin 1) ℝ) = ((n : ℝ) - 1) ^ 2 • 0 := (smul_zero _).symm
  rw [h11, h12, h21, h22, h012, h021, ← Matrix.fromBlocks_smul, Matrix.fromBlocks_one, smul_smul]
  field_simp [hn1]; simp

/-- Block-coordinate form of Eq. (5.26) (`E T MPI dmwgo D+aat inv`). -/
theorem wheelDistMatrix_add_vecMulVec_inv_reindex {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (hn5 : 5 ≤ n) :
    ((wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹).reindex
        (wheelIndexEquiv n) (wheelIndexEquiv n) =
      wheelDPlusInvBlock n := by
  have hmul :
      ((wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)).reindex
          (wheelIndexEquiv n) (wheelIndexEquiv n)) * wheelDPlusInvBlock n = 1 := by
    rw [wheelDistMatrix_add_vecMulVec_reindex hn_odd hn5]
    exact wheelDistMatrix_add_vecMulVec_mul_wheelDPlusInvBlock hn_odd hn5
  have hinv := (((wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)).reindex
    (wheelIndexEquiv n) (wheelIndexEquiv n)).inv_eq_right_inv hmul).symm
  rw [← Matrix.inv_reindex, ← hinv]

/-- Equation (5.26) (`E T MPI dmwgo D+aat inv`):
`(D + a aᵀ)⁻¹ = ((n - 1)^2)⁻¹ [ -2(n - 1)(n - 3), (n - 1)eᵀ ; (n - 1)e, circ(z) ]`
reindexed to `Fin n`. -/
theorem wheelDistMatrix_add_vecMulVec_inv {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ =
      (wheelDPlusInvBlock n).reindex (wheelIndexEquiv n).symm (wheelIndexEquiv n).symm := by
  rw [← wheelDistMatrix_add_vecMulVec_inv_reindex hn_odd hn5]
  exact ((Matrix.reindex (wheelIndexEquiv n) (wheelIndexEquiv n)).symm_apply_apply
    (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹).symm

/-- Repaired block matrix
`((n - 1)^2)⁻¹ • [ -2(n - 1)(n - 3), (n - 1)eᵀ ; (n - 1)e, circ(z - v) ]` for `D†`. -/
noncomputable def wheelPinvBlock (n : ℕ) :
    Matrix (Fin 1 ⊕ Fin (n - 1)) (Fin 1 ⊕ Fin (n - 1)) ℝ :=
  (1 / ((n : ℝ) - 1) ^ 2) • Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ -2 * ((n : ℝ) - 1) * ((n : ℝ) - 3))
    (Matrix.of fun _ _ ↦ (n : ℝ) - 1)
    (Matrix.of fun _ _ ↦ (n : ℝ) - 1)
    (Matrix.rowCirculant (wheelZ n - wheelAlt n))

theorem wheelPinvBlock_def (n : ℕ) :
    wheelPinvBlock n =
      (1 / ((n : ℝ) - 1) ^ 2) • Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ -2 * ((n : ℝ) - 1) * ((n : ℝ) - 3))
        (Matrix.of fun _ _ ↦ (n : ℝ) - 1)
        (Matrix.of fun _ _ ↦ (n : ℝ) - 1)
        (Matrix.rowCirculant (wheelZ n - wheelAlt n)) := by rfl

private lemma wheelPinvBlock_eq_sub {n : ℕ} :
    wheelPinvBlock n =
      wheelDPlusInvBlock n -
        (1 / ((n : ℝ) - 1) ^ 2) • Matrix.fromBlocks 0 0 0 (Matrix.rowCirculant (wheelAlt n)) := by
  rw [wheelPinvBlock_def, wheelDPlusInvBlock_def, ← smul_sub]
  congr 1; ext x y; rcases x with _ | _ <;> rcases y with _ | _ <;> simp [Matrix.rowCirculant_sub]

/-- Repaired Eq. (5.27) (`T MPI dmwgo`) in block coordinates:
`D†` reindexed via `wheelIndexEquiv n` equals `wheelPinvBlock n` (`circ(z - v)`). -/
theorem wheelDistMatrix_pinv_reindex {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (wheelDistMatrix n).pinv.reindex (wheelIndexEquiv n) (wheelIndexEquiv n) =
      wheelPinvBlock n := by
  rw [wheelDistMatrix_pinv_eq_add_inv_sub hn_odd hn5]
  have hsub :
      ((wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ -
          (1 / ((n : ℝ) - 1) ^ 2) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)).reindex
          (wheelIndexEquiv n) (wheelIndexEquiv n) =
        ((wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹).reindex
            (wheelIndexEquiv n) (wheelIndexEquiv n) -
          (1 / ((n : ℝ) - 1) ^ 2) • (Matrix.vecMulVec (wheelNullVec n)
            (wheelNullVec n)).reindex (wheelIndexEquiv n) (wheelIndexEquiv n) := by ext i j; simp
  rw [hsub, wheelDistMatrix_add_vecMulVec_inv_reindex hn_odd hn5,
    vecMulVec_wheelNullVec_reindex_fromBlocks hn_odd hn5, ← wheelPinvBlock_eq_sub]

/-- Repaired Eq. (5.27) (`T MPI dmwgo`): for odd `n ≥ 5`, `D†` equals `wheelPinvBlock n` reindexed
to `Fin n`. -/
theorem wheelDistMatrix_pinv_eq_sub_alt {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (wheelDistMatrix n).pinv =
      (wheelPinvBlock n).reindex (wheelIndexEquiv n).symm (wheelIndexEquiv n).symm := by
  rw [← wheelDistMatrix_pinv_reindex hn_odd hn5]
  exact ((Matrix.reindex (wheelIndexEquiv n) (wheelIndexEquiv n)).symm_apply_apply
    (wheelDistMatrix n).pinv).symm

/-- **Erratum 5 Disproof** (all odd `n ≥ 5`): Eq. (5.27) (`main.tex:1834-1841`) with `circ(z + v)`
is false for every odd `n ≥ 5`; entry `(1, 1)` differs by `2 / (n - 1)^2`. -/
theorem refuted_wheelDistMatrix_pinv_add_alt_of_odd {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (hn5 : 5 ≤ n) :
    (wheelDistMatrix n).pinv ≠
      ((1 / ((n : ℝ) - 1) ^ 2) • Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ -2 * ((n : ℝ) - 1) * ((n : ℝ) - 3))
        (Matrix.of fun _ _ ↦ (n : ℝ) - 1)
        (Matrix.of fun _ _ ↦ (n : ℝ) - 1)
        (Matrix.rowCirculant (wheelZ n + wheelAlt n))).reindex
        (wheelIndexEquiv n).symm (wheelIndexEquiv n).symm := by
  have : NeZero (n - 1) := ⟨by omega⟩
  intro h
  have hre := congrArg
    (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.reindex (wheelIndexEquiv n) (wheelIndexEquiv n)) h
  rw [wheelDistMatrix_pinv_reindex hn_odd hn5] at hre
  change wheelPinvBlock n = (Matrix.reindex (wheelIndexEquiv n) (wheelIndexEquiv n))
    ((Matrix.reindex (wheelIndexEquiv n) (wheelIndexEquiv n)).symm _) at hre
  rw [Equiv.apply_symm_apply] at hre
  have hentry := congrFun (congrFun hre (Sum.inr 0)) (Sum.inr 0)
  rw [wheelPinvBlock_def] at hentry
  simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.rowCirculant_apply, sub_self,
    Pi.sub_apply, Pi.add_apply, wheelAlt_apply, Fin.val_zero, pow_zero, smul_eq_mul] at hentry
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) - 1) ^ 2 := one_div_pos.mpr (pow_pos hn1_pos 2)
  linarith [mul_left_cancel₀ hpos.ne' hentry]

/-- **Erratum 5 Disproof** at `n = 5` (`main.tex:1834-1841`): `(wheelDistMatrix 5).pinv` does not
equal the `circ(z + v)` block matrix from Eq. (5.27). -/
theorem refuted_wheelDistMatrix_pinv_add_alt :
    (wheelDistMatrix 5).pinv ≠
      ((1 / ((5 : ℝ) - 1) ^ 2) • Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ -2 * ((5 : ℝ) - 1) * ((5 : ℝ) - 3))
        (Matrix.of fun _ _ ↦ (5 : ℝ) - 1)
        (Matrix.of fun _ _ ↦ (5 : ℝ) - 1)
        (Matrix.rowCirculant (wheelZ 5 + wheelAlt 5))).reindex
        (wheelIndexEquiv 5).symm (wheelIndexEquiv 5).symm :=
  refuted_wheelDistMatrix_pinv_add_alt_of_odd ⟨2, rfl⟩ (by decide)

end ExplicitPinvAndErratum5

/-! ### 4. Generalized Laplacian `wheelGenLap` and PSDness (`P MPI dmwgo properties 123D`) -/

section GenLapProperties

/-- Vector `w = (1 / 4) (5 - n, 1, ..., 1) ∈ ℝ^n` from Eq. (5.11) and `P MPI dmwgo properties
123D` (`main.tex:1410, 1890`). -/
noncomputable def wheelWVec (n : ℕ) [NeZero n] : Fin n → ℝ :=
  ((1 / 4 : ℝ) •
      Sum.elim (fun _ : Fin 1 ↦ (5 : ℝ) - n) (fun _ : Fin (n - 1) ↦ (1 : ℝ))) ∘
    wheelIndexEquiv n

theorem wheelWVec_def (n : ℕ) [NeZero n] :
    wheelWVec n =
      ((1 / 4 : ℝ) •
          Sum.elim (fun _ : Fin 1 ↦ (5 : ℝ) - n) (fun _ : Fin (n - 1) ↦ (1 : ℝ))) ∘
        wheelIndexEquiv n := by rfl

@[simp]
theorem wheelWVec_apply (n : ℕ) [NeZero n] (i : Fin n) :
    wheelWVec n i =
      (1 / 4 : ℝ) *
        Sum.elim (fun _ : Fin 1 ↦ (5 : ℝ) - n) (fun _ : Fin (n - 1) ↦ (1 : ℝ))
          (wheelIndexEquiv n i) := by rfl

theorem wheelWVec_zero (n : ℕ) [NeZero n] :
    wheelWVec n 0 = ((5 : ℝ) - n) / 4 := by
  simp [wheelWVec_apply]; ring

theorem wheelWVec_of_ne_zero (n : ℕ) [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    wheelWVec n i = 1 / 4 := by
  simp [wheelWVec_apply, hi]

@[simp]
theorem wheelWVec_comp_symm (n : ℕ) [NeZero n] :
    wheelWVec n ∘ (wheelIndexEquiv n).symm =
      (1 / 4 : ℝ) • Sum.elim (fun _ : Fin 1 ↦ (5 : ℝ) - n) (fun _ : Fin (n - 1) ↦ (1 : ℝ)) := by
  ext x; rcases x with _ | _ <;> simp [wheelWVec_apply]

theorem wheelWVec_dotProduct_wheelNullVec {n : ℕ} [NeZero n] (hn_odd : Odd n) :
    wheelWVec n ⬝ᵥ wheelNullVec n = 0 := by
  rw [← dotProduct_comp_symm, wheelWVec_comp_symm, wheelNullVec_comp_symm,
    Matrix.dotProduct_block]
  simp [dotProduct, wheelAlt_apply, ← Finset.mul_sum, Finset.sum_neg_distrib,
    sum_neg_one_pow_fin hn_odd]

theorem wheelWVec_dotProduct_ones {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) :
    wheelWVec n ⬝ᵥ (fun _ ↦ 1) = 1 := by
  have h1 : ((fun _ : Fin n ↦ (1 : ℝ)) ∘ (wheelIndexEquiv n).symm) =
      Sum.elim (fun _ ↦ 1) (fun _ ↦ 1) := by ext x; rcases x with _ | _ <;> rfl
  rw [← dotProduct_comp_symm, wheelWVec_comp_symm, h1, Matrix.dotProduct_block]
  simp [dotProduct, Finset.sum_const, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]; ring

/-- The generalized Laplacian `L̃` of `W(n)` defined from Eq. (5.11) (`E MPI dmwto BBG`):
`L̃ = -2 (D† - (4 / (n - 1)) w wᵀ)`. -/
noncomputable def wheelGenLap (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℝ :=
  (-2 : ℝ) • ((wheelDistMatrix n).pinv -
    (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n))

theorem wheelGenLap_def (n : ℕ) [NeZero n] :
    wheelGenLap n =
      (-2 : ℝ) • ((wheelDistMatrix n).pinv -
        (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n)) := by rfl

theorem isHermitian_wheelGenLap (n : ℕ) [NeZero n] :
    (wheelGenLap n).IsHermitian := by
  have hpinv : (wheelDistMatrix n).pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, (isHermitian_wheelDistMatrix n).eq]
  have hpinv' : ∀ i j, (wheelDistMatrix n).pinv j i = (wheelDistMatrix n).pinv i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hpinv.eq i) j
  ext i j
  simp [wheelGenLap_def, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, hpinv', mul_comm]

/-- Equation (5.11) (`E MPI dmwto BBG`): `D† = -(1 / 2) L̃ + (4 / (n - 1)) w wᵀ`. -/
theorem wheelDistMatrix_pinv_eq_genLap (n : ℕ) [NeZero n] :
    (wheelDistMatrix n).pinv =
      -(1 / 2 : ℝ) • wheelGenLap n +
        (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n) := by
  rw [wheelGenLap_def]; ext i j; simp

/-- Any matrix `Ltilde` satisfying Eq. (5.11) equals `wheelGenLap n`. -/
theorem eq_wheelGenLap_of_pinv_eq {n : ℕ} [NeZero n] {Ltilde : Matrix (Fin n) (Fin n) ℝ}
    (hL : (wheelDistMatrix n).pinv =
      -(1 / 2 : ℝ) • Ltilde +
        (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n)) :
    Ltilde = wheelGenLap n := by
  rw [wheelGenLap_def, hL]; ext i j; simp

/-- Equation (5.12) (`E MPI dmwto = BBG`):
`(D + a aᵀ)⁻¹ = -(1 / 2) L̃ + (4 / (n - 1)) w wᵀ + (1 / (n - 1)^2) a aᵀ`. -/
theorem wheelDistMatrix_add_vecMulVec_inv_eq_genLap {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (hn5 : 5 ≤ n) :
    (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ =
      -(1 / 2 : ℝ) • wheelGenLap n +
        (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n) +
        (1 / ((n : ℝ) - 1) ^ 2) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) := by
  rw [← wheelDistMatrix_pinv_eq_genLap, wheelDistMatrix_pinv_eq_add_inv_sub hn_odd hn5,
    sub_add_cancel]

private lemma wheelDistMatrix_add_vecMulVec_mulVec_null {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (hn5 : 5 ≤ n) :
    (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)) *ᵥ wheelNullVec n =
      ((n : ℝ) - 1) • wheelNullVec n := by
  rw [Matrix.add_mulVec, wheelDistMatrix_mulVec_wheelNullVec hn_odd hn5, zero_add,
    vecMulVec_mulVec', wheelNullVec_dotProduct_self hn5]

/-- Equation (5.29) (`E MPI dmwto pa`): `(D + a aᵀ)⁻¹ a = (1 / (n - 1)) a`. -/
theorem wheelDPlusInv_mulVec_wheelNullVec {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ *ᵥ wheelNullVec n =
      (1 / ((n : ℝ) - 1)) • wheelNullVec n := by
  have hdet : IsUnit (wheelDistMatrix n +
      Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_wheelDistMatrix_add_vecMulVec hn_odd hn5)
  have hmul := congrArg
    ((wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ *ᵥ ·)
    (wheelDistMatrix_add_vecMulVec_mulVec_null hn_odd hn5)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hmul
  have hn1 : ((n : ℝ) - 1) ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))).ne'
  simpa [smul_smul, one_div, inv_mul_cancel₀ hn1] using
    congrArg (fun v : Fin n → ℝ ↦ (1 / ((n : ℝ) - 1)) • v) hmul.symm

/-- Equation (5.30) (`E MPI dmwto p`): `D† = (D + a aᵀ)⁻¹ (I - (1 / (n - 1)) a aᵀ)`. -/
theorem wheelDistMatrix_pinv_eq_add_inv_mul_proj {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (hn5 : 5 ≤ n) :
    (wheelDistMatrix n).pinv =
      (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ *
        (1 - (1 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)) := by
  have hc : (1 / ((n : ℝ) - 1)) * (1 / ((n : ℝ) - 1)) = 1 / ((n : ℝ) - 1) ^ 2 := by
    rw [one_div, ← sq, inv_pow, ← one_div]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec,
    wheelDPlusInv_mulVec_wheelNullVec hn_odd hn5, Matrix.smul_vecMulVec, smul_smul, hc,
    wheelDistMatrix_pinv_eq_add_inv_sub hn_odd hn5]

/-- Equation (5.31) (`E MPI dmwto Lmonio`):
`L̃ = -2 ((D + a aᵀ)⁻¹ - (4 / (n - 1)) w wᵀ) (I - (1 / (n - 1)) a aᵀ)`. -/
theorem wheelGenLap_eq_sub_proj {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    wheelGenLap n =
      (-2 : ℝ) • (((wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ -
          (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n)) *
        (1 - (1 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))) := by
  have hwP : Matrix.vecMulVec (wheelWVec n) (wheelWVec n) *
      (1 - (1 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)) =
      Matrix.vecMulVec (wheelWVec n) (wheelWVec n) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
      wheelWVec_dotProduct_wheelNullVec hn_odd]
    ext i j; simp
  rw [Matrix.sub_mul, smul_mul_assoc, hwP,
    ← wheelDistMatrix_pinv_eq_add_inv_mul_proj hn_odd hn5, wheelGenLap_def]

private lemma wheelDistMatrix_pinv_mulVec_ones {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (wheelDistMatrix n).pinv *ᵥ (fun _ ↦ 1) = (4 / ((n : ℝ) - 1)) • wheelWVec n := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    linarith
  rw [wheelDistMatrix_pinv_eq_add_inv_mul_proj hn_odd hn5, ← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec',
    wheelNullVec_dotProduct_ones hn_odd, zero_smul, smul_zero, sub_zero,
    wheelDistMatrix_add_vecMulVec_inv hn_odd hn5, Matrix.reindex_apply,
    Matrix.submatrix_mulVec_equiv]
  have hones_l : ((fun _ : Fin n ↦ (1 : ℝ)) ∘ (wheelIndexEquiv n).symm) ∘ Sum.inl =
      fun _ ↦ 1 := rfl
  have hones_r : ((fun _ : Fin n ↦ (1 : ℝ)) ∘ (wheelIndexEquiv n).symm) ∘ Sum.inr =
      fun _ ↦ 1 := rfl
  have hZ : Matrix.rowCirculant (wheelZ n) *ᵥ (fun _ : Fin (n - 1) ↦ (1 : ℝ)) = 0 :=
    rowCirculant_wheelZ_mulVec hn_odd hn5
  ext i
  simp only [Function.comp_apply, Equiv.symm_symm, Pi.smul_apply, smul_eq_mul,
    wheelDPlusInvBlock_def, Matrix.smul_mulVec, Matrix.fromBlocks_mulVec, hones_l, hones_r]
  cases hi : wheelIndexEquiv n i with
  | inl j =>
    fin_cases j
    have hi0 : i = 0 := (wheelIndexEquiv n).injective (hi.trans (wheelIndexEquiv_zero n).symm)
    subst hi0
    simp [Matrix.mulVec, dotProduct, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n)]
    field_simp [hn1]; ring
  | inr k =>
    have hi0 : i ≠ 0 := fun h ↦ by subst h; simp [wheelIndexEquiv_zero] at hi
    simp only [Sum.elim_inr, Pi.add_apply]
    rw [wheelWVec_of_ne_zero n hi0, congrFun hZ k, Pi.zero_apply, add_zero]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_unique, mul_one]
    field_simp [hn1]

/-- The generalized Laplacian `wheelGenLap n` annihilates the all-ones vector `e`. -/
theorem wheelGenLap_mulVec_ones {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    wheelGenLap n *ᵥ (fun _ ↦ 1) = 0 := by
  rw [wheelGenLap_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec', wheelWVec_dotProduct_ones hn5, one_smul,
    wheelDistMatrix_pinv_mulVec_ones hn_odd hn5, sub_self, smul_zero]

private lemma wheelDistMatrix_pinv_mulVec_wheelNullVec {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (hn5 : 5 ≤ n) :
    (wheelDistMatrix n).pinv *ᵥ wheelNullVec n = 0 := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    linarith
  rw [wheelDistMatrix_pinv_eq_add_inv_mul_proj hn_odd hn5, ← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec',
    wheelNullVec_dotProduct_self hn5, smul_smul, one_div, inv_mul_cancel₀ hn1, one_smul,
    sub_self, Matrix.mulVec_zero]

theorem wheelGenLap_mulVec_wheelNullVec {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    wheelGenLap n *ᵥ wheelNullVec n = 0 := by
  rw [wheelGenLap_def, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec', wheelWVec_dotProduct_wheelNullVec hn_odd, zero_smul, smul_zero,
    wheelDistMatrix_pinv_mulVec_wheelNullVec hn_odd hn5, sub_zero, smul_zero]

private lemma wheelDistMatrix_mul_pinv {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    wheelDistMatrix n * (wheelDistMatrix n).pinv =
      1 - (1 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) := by
  let D := wheelDistMatrix n
  let A := Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)
  have hA_pinv : A * D.pinv = 0 := by
    have hsymm : D.pinvᵀ = D.pinv := by
      simpa using show D.pinvᴴ = D.pinv by
        rw [← Matrix.pinv_conjTranspose, (isHermitian_wheelDistMatrix n).eq]
    have hdot : wheelNullVec n ᵥ* D.pinv = 0 := by
      rw [← Matrix.mulVec_transpose, hsymm]
      exact wheelDistMatrix_pinv_mulVec_wheelNullVec hn_odd hn5
    ext i j
    calc (A * D.pinv) i j
        = wheelNullVec n i * (wheelNullVec n ᵥ* D.pinv) j := by
            simp only [A, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
            rfl
      _ = 0 := by rw [hdot, Pi.zero_apply, mul_zero]
  have hdet : IsUnit (D + A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_wheelDistMatrix_add_vecMulVec hn_odd hn5)
  have hsum : (D + A) * D.pinv =
      1 - (1 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) := by
    conv_lhs => rw [wheelDistMatrix_pinv_eq_add_inv_mul_proj hn_odd hn5]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  calc D * D.pinv = (D + A) * D.pinv - A * D.pinv := by rw [Matrix.add_mul, add_sub_cancel_right]
    _ = 1 - (1 / ((n : ℝ) - 1)) • A := by rw [hsum, hA_pinv, sub_zero]

private lemma wheelDistMatrix_mulVec_wheelWVec {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) :
    wheelDistMatrix n *ᵥ wheelWVec n = (((n : ℝ) - 1) / 4) • (fun _ ↦ 1) := by
  have : NeZero (n - 1) := ⟨by omega⟩
  have hwl : (Sum.elim (fun _ : Fin 1 ↦ (5 : ℝ) - n) (fun _ : Fin (n - 1) ↦ (1 : ℝ))) ∘
      Sum.inl = fun _ ↦ (5 : ℝ) - n := rfl
  have hwr : (Sum.elim (fun _ : Fin 1 ↦ (5 : ℝ) - n) (fun _ : Fin (n - 1) ↦ (1 : ℝ))) ∘
      Sum.inr = fun _ ↦ (1 : ℝ) := rfl
  ext i
  rw [wheelDistMatrix_eq_reindex_fromBlocks hn5, Matrix.reindex_apply,
    Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_symm, wheelWVec_comp_symm, Matrix.mulVec_smul,
    Matrix.fromBlocks_mulVec, hwl, hwr, Pi.smul_apply, smul_eq_mul, mul_one]
  cases hi : wheelIndexEquiv n i with
  | inl j =>
    fin_cases j
    simp [Matrix.mulVec, dotProduct, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n)]; ring
  | inr k =>
    have hcirc : (Matrix.rowCirculant (wheelU n) *ᵥ (fun _ : Fin (n - 1) ↦ (1 : ℝ))) k =
        2 * ((n : ℝ) - 3) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, mul_one]
      have heq : ∑ i : Fin (n - 1), wheelU n (i - k) = ∑ r : Fin (n - 1), wheelU n r :=
        Fintype.sum_equiv (Equiv.subRight k) _ _ fun _ ↦ rfl
      rw [heq, sum_wheelU_eq hn5]
    simp only [Sum.elim_inr, Pi.add_apply, hcirc]
    simp [Matrix.mulVec, dotProduct]; ring

theorem ker_wheelGenLap_mulVecLin {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    LinearMap.ker (wheelGenLap n).mulVecLin =
      Submodule.span ℝ {wheelNullVec n, fun _ ↦ 1} := by
  have hn1 : ((n : ℝ) - 1) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))).ne'
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, wheelGenLap_def, Matrix.smul_mulVec,
      smul_eq_zero_iff_right (by norm_num : (-2 : ℝ) ≠ 0), Matrix.sub_mulVec, sub_eq_zero,
      Matrix.smul_mulVec, vecMulVec_mulVec'] at hx
    have hmul := congrArg (wheelDistMatrix n *ᵥ ·) hx
    rw [Matrix.mulVec_mulVec, wheelDistMatrix_mul_pinv hn_odd hn5, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec', Matrix.mulVec_smul,
      Matrix.mulVec_smul, wheelDistMatrix_mulVec_wheelWVec hn5] at hmul
    have hx_eq : x =
        ((1 / ((n : ℝ) - 1)) * (wheelNullVec n ⬝ᵥ x)) • wheelNullVec n +
          (wheelWVec n ⬝ᵥ x) • (fun _ ↦ 1) := by
      ext i; have hi := congrFun hmul i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi ⊢
      have hRHS : (4 / ((n : ℝ) - 1)) * ((wheelWVec n ⬝ᵥ x) * (((n : ℝ) - 1) / 4)) =
          wheelWVec n ⬝ᵥ x := by field_simp [hn1]
      linarith
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · simpa [Matrix.mulVecLin_apply] using wheelGenLap_mulVec_wheelNullVec hn_odd hn5
    · simpa [Matrix.mulVecLin_apply] using wheelGenLap_mulVec_ones hn_odd hn5

theorem rank_wheelGenLap {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (wheelGenLap n).rank = n - 2 := by
  have hli : LinearIndependent ℝ ![wheelNullVec n, fun _ : Fin n ↦ (1 : ℝ)] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 := congrFun hg 0; have h1 := congrFun hg ⟨1, by omega⟩
    have hne : (⟨1, by omega⟩ : Fin n) ≠ 0 := by simp [Fin.ext_iff]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, wheelNullVec_zero, mul_zero, zero_add,
      mul_one] at h0 h1
    rw [wheelNullVec_of_ne_zero n hne, wheelAlt_apply] at h1
    norm_num at h1
    intro i; fin_cases i
    · simp; linarith
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue]; exact h0
  have hspan : Submodule.span ℝ {wheelNullVec n, fun _ ↦ 1} =
      Submodule.span ℝ (Set.range ![wheelNullVec n, fun _ : Fin n ↦ (1 : ℝ)]) := by
    congr 1; ext v
    exact ⟨fun h ↦ h.elim (· ▸ ⟨0, rfl⟩) (· ▸ ⟨1, rfl⟩),
      by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩
  have hfin : Module.finrank ℝ (LinearMap.ker (wheelGenLap n).mulVecLin) = 2 := by
    rw [ker_wheelGenLap_mulVecLin hn_odd hn5, hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hsum := (wheelGenLap n).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, hfin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
  omega

private lemma mem_range_wheelDistMatrix_iff {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n)
    (x : Fin n → ℝ) :
    x ∈ LinearMap.range (wheelDistMatrix n).mulVecLin ↔ wheelNullVec n ⬝ᵥ x = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hsymm : (wheelDistMatrix n)ᵀ = wheelDistMatrix n := by
      simpa using (isHermitian_wheelDistMatrix n).eq
    rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm,
      wheelDistMatrix_mulVec_wheelNullVec hn_odd hn5, zero_dotProduct]
  · intro hx
    refine ⟨(wheelDistMatrix n).pinv *ᵥ x, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, wheelDistMatrix_mul_pinv hn_odd hn5,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec', hx, zero_smul,
      smul_zero, sub_zero]

private lemma rowCirculant_wheelZ_mulVec_wheelAlt {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    Matrix.rowCirculant (wheelZ n) *ᵥ wheelAlt n = ((n : ℝ) - 1) • wheelAlt n := by
  have : NeZero n := ⟨by omega⟩
  have hpa := wheelDPlusInv_mulVec_wheelNullVec hn_odd hn5
  rw [wheelDistMatrix_add_vecMulVec_inv hn_odd hn5, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_mulVec_equiv] at hpa
  have hpa' := congrArg (· ∘ (wheelIndexEquiv n).symm) hpa
  have hL : ((wheelDPlusInvBlock n *ᵥ (wheelNullVec n ∘ (wheelIndexEquiv n).symm)) ∘
      (wheelIndexEquiv n)) ∘ (wheelIndexEquiv n).symm =
      wheelDPlusInvBlock n *ᵥ (wheelNullVec n ∘ (wheelIndexEquiv n).symm) := by ext x; simp
  rw [hL, wheelNullVec_comp_symm] at hpa'
  have hn1 : ((n : ℝ) - 1) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))).ne'
  have hpa_r : ∀ x : Fin 1 ⊕ Fin (n - 1),
      (wheelDPlusInvBlock n *ᵥ (Sum.elim (0 : Fin 1 → ℝ) (-wheelAlt n))) x =
        (1 / ((n : ℝ) - 1)) * Sum.elim (0 : Fin 1 → ℝ) (-wheelAlt n) x := fun x ↦ by
    simpa [Function.comp_apply, wheelNullVec_apply] using congrFun hpa' x
  have hz_l : (Sum.elim (0 : Fin 1 → ℝ) (-wheelAlt n)) ∘ Sum.inl = 0 := rfl
  have hz_r : (Sum.elim (0 : Fin 1 → ℝ) (-wheelAlt n)) ∘ Sum.inr = -wheelAlt n := rfl
  have hof0 :
      (Matrix.of fun (_ : Fin (n - 1)) (_ : Fin 1) ↦ (n : ℝ) - 1) *ᵥ (0 : Fin 1 → ℝ) = 0 :=
    Matrix.mulVec_zero _
  ext i; have hi := hpa_r (Sum.inr i)
  rw [wheelDPlusInvBlock_def, Matrix.smul_mulVec, Matrix.fromBlocks_mulVec, hz_l, hz_r] at hi
  simp only [Pi.smul_apply, Sum.elim_inr, smul_eq_mul, hof0, zero_add, Matrix.mulVec_neg,
    Pi.neg_apply] at hi ⊢
  field_simp [hn1] at hi; linarith

private lemma rowCirculant_wheelUV_mulVec_eq_sub_neighbors {n : ℕ} [NeZero (n - 1)]
    (hn_odd : Odd n) (hn5 : 5 ≤ n) {y : Fin (n - 1) → ℝ}
    (he : (fun _ : Fin (n - 1) ↦ (1 : ℝ)) ⬝ᵥ y = 0)
    (hv : wheelAlt n ⬝ᵥ y = 0) (i : Fin (n - 1)) :
    (Matrix.rowCirculant (wheelU n + wheelAlt n) *ᵥ y) i =
      -(2 * y i + y (i + 1) + y (i - 1)) := by
  rw [Matrix.rowCirculant_add, Matrix.add_mulVec, Pi.add_apply,
    rowCirculant_wheelU_mulVec_apply hn5 y i]
  have he' : ∑ j : Fin (n - 1), y j = 0 := by simpa [dotProduct] using he
  have hv' : ∑ j : Fin (n - 1), wheelAlt n j * y j = 0 := by simpa [dotProduct] using hv
  have halt : (Matrix.rowCirculant (wheelAlt n) *ᵥ y) i = 0 := by
    rw [Matrix.mulVec, dotProduct]
    have hpt : ∀ j : Fin (n - 1), Matrix.rowCirculant (wheelAlt n) i j * y j =
        wheelAlt n i * (wheelAlt n j * y j) := fun j ↦ by
      rw [Matrix.rowCirculant_apply, wheelAlt_sub_eq_mul hn_odd hn5 i j, mul_assoc]
    simp_rw [hpt, ← Finset.mul_sum, hv', mul_zero]
  rw [he', halt]; ring

private lemma wheelDPlusInvBlock_sub_w_neg_of_orth {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n)
    (u : Fin 1 ⊕ Fin (n - 1) → ℝ)
    (hu_null : Sum.elim (0 : Fin 1 → ℝ) (-wheelAlt n) ⬝ᵥ u = 0) :
    let wB : Fin 1 ⊕ Fin (n - 1) → ℝ :=
      (1 / 4 : ℝ) • Sum.elim (fun _ : Fin 1 ↦ (5 : ℝ) - n) (fun _ : Fin (n - 1) ↦ (1 : ℝ))
    let MB := wheelDPlusInvBlock n - (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec wB wB
    u ⬝ᵥ (MB *ᵥ u) ≤ 0 := by
  intro wB MB
  have : NeZero (n - 1) := ⟨by omega⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hn1 : ((n : ℝ) - 1) ≠ 0 := hn1_pos.ne'
  let x0 : ℝ := u (Sum.inl 0)
  let ξ : Fin (n - 1) → ℝ := u ∘ Sum.inr
  let e : Fin (n - 1) → ℝ := fun _ ↦ 1
  let c : ℝ := (e ⬝ᵥ ξ) / ((n : ℝ) - 1)
  let η : Fin (n - 1) → ℝ := ξ - c • e
  let u1 : Fin 1 ⊕ Fin (n - 1) → ℝ := Sum.elim (fun _ ↦ x0) (c • e)
  let u2 : Fin 1 ⊕ Fin (n - 1) → ℝ := Sum.elim (0 : Fin 1 → ℝ) η
  have hu_decomp : u = u1 + u2 := by
    ext x; rcases x with j | k
    · fin_cases j; simp [u1, u2, x0]
    · simp [u1, u2, η, ξ]
  have he_dot_e : e ⬝ᵥ e = (n : ℝ) - 1 := by
    simp [dotProduct, e, Finset.sum_const, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]
  have he_dot_eta : e ⬝ᵥ η = 0 := by
    simp only [η, dotProduct_sub, dotProduct_smul, he_dot_e, smul_eq_mul, c]
    field_simp [hn1]; ring
  have hv_dot_xi : wheelAlt n ⬝ᵥ ξ = 0 := by
    rw [Matrix.dotProduct_block] at hu_null; simpa [ξ] using hu_null
  have hv_dot_eta : wheelAlt n ⬝ᵥ η = 0 := by
    have hv_e : wheelAlt n ⬝ᵥ e = 0 := by simpa [dotProduct, e] using sum_wheelAlt_eq_zero hn_odd
    simp [η, dotProduct_sub, dotProduct_smul, hv_dot_xi, hv_e]
  have hMB_symm : MBᵀ = MB := by
    have hD : ∀ a b, wheelDPlusInvBlock n b a = wheelDPlusInvBlock n a b := fun a b ↦ by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (isHermitian_wheelDPlusInvBlock hn5).eq a) b
    ext a b; simp [MB, Matrix.transpose_apply, Matrix.vecMulVec_apply, hD a b, mul_comm]
  have hMB_u1 : MB *ᵥ u1 = Sum.elim (fun _ ↦ -((n : ℝ) - 1) / 4 * (x0 - c))
      (((x0 - c) / 4) • e) := by
    have hu1_inl : u1 ∘ Sum.inl = fun _ ↦ x0 := rfl
    have hu1_inr : u1 ∘ Sum.inr = c • e := rfl
    have hZ : Matrix.rowCirculant (wheelZ n) *ᵥ (c • e) = 0 := by
      rw [Matrix.mulVec_smul, rowCirculant_wheelZ_mulVec hn_odd hn5, smul_zero]
    have hD_u1 : wheelDPlusInvBlock n *ᵥ u1 =
        Sum.elim (fun _ ↦ -2 * ((n : ℝ) - 3) / ((n : ℝ) - 1) * x0 + c)
          ((x0 / ((n : ℝ) - 1)) • e) := by
      rw [wheelDPlusInvBlock_def, Matrix.smul_mulVec, Matrix.fromBlocks_mulVec, hu1_inl, hu1_inr]
      ext x; rcases x with j | k
      · fin_cases j
        simp only [Pi.smul_apply, Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct,
          Matrix.of_apply, smul_eq_mul, e, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]
        field_simp [hn1]; ring
      · have hcomp : ((Matrix.rowCirculant (wheelZ n)) *ᵥ (c • e)) k = 0 := congrFun hZ k
        simp only [Pi.smul_apply, Sum.elim_inr, Pi.add_apply, hcomp, add_zero, smul_eq_mul, e]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_unique]
        field_simp [hn1]
    have hw_dot_u1 : wB ⬝ᵥ u1 = ((5 - (n : ℝ)) * x0 + ((n : ℝ) - 1) * c) / 4 := by
      rw [Matrix.dotProduct_block, hu1_inl, hu1_inr]
      simp [wB, dotProduct, e, Finset.sum_const, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n)]; ring
    have hw_u1 : ((4 / ((n : ℝ) - 1)) • Matrix.vecMulVec wB wB) *ᵥ u1 =
        (4 / ((n : ℝ) - 1) * (wB ⬝ᵥ u1)) • wB := by
      rw [Matrix.smul_mulVec, vecMulVec_mulVec', smul_smul]
    ext x; dsimp only [MB]
    rw [Matrix.sub_mulVec, Pi.sub_apply, hD_u1, hw_u1, hw_dot_u1]
    rcases x with j | k
    · fin_cases j; simp [wB]; field_simp [hn1]; ring
    · simp [wB, e]; field_simp [hn1]; ring
  have h11 : u1 ⬝ᵥ (MB *ᵥ u1) = -((n : ℝ) - 1) / 4 * (x0 - c) ^ 2 := by
    rw [hMB_u1, Matrix.dotProduct_block]
    have hce : (c • e) ⬝ᵥ (((x0 - c) / 4) • e) = c * ((x0 - c) / 4) * ((n : ℝ) - 1) := by
      rw [dotProduct_smul, smul_dotProduct, he_dot_e]; simp [smul_eq_mul]; ring
    simp only [u1, Sum.elim_inl, Sum.elim_inr, Function.comp_def] at hce ⊢
    rw [hce]; simp [dotProduct]; ring
  have h12 : u2 ⬝ᵥ (MB *ᵥ u1) = 0 := by
    rw [hMB_u1, Matrix.dotProduct_block]
    simp only [u2, Sum.elim_inl, Sum.elim_inr, Function.comp_def, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm η e, he_dot_eta, mul_zero]; simp [dotProduct]
  have h21 : u1 ⬝ᵥ (MB *ᵥ u2) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMB_symm, dotProduct_comm _ u2, h12]
  have h22 : u2 ⬝ᵥ (MB *ᵥ u2) ≤ 0 := by
    have hw_dot_u2 : wB ⬝ᵥ u2 = 0 := by
      have hr : (wB ∘ Sum.inr) ⬝ᵥ η = 0 := by
        rw [show wB ∘ Sum.inr = (1 / 4 : ℝ) • e from rfl, smul_dotProduct, he_dot_eta, smul_zero]
      rw [Matrix.dotProduct_block, show u2 ∘ Sum.inl = 0 from rfl, dotProduct_zero, zero_add,
        show u2 ∘ Sum.inr = η from rfl, hr]
    let y : Fin (n - 1) → ℝ := Matrix.rowCirculant (wheelZ n) *ᵥ η
    have he_y : e ⬝ᵥ y = 0 := by
      dsimp [y]
      rw [Matrix.dotProduct_mulVec, vecMul_rowCirculant_wheelZ hn_odd hn5, zero_dotProduct]
    have hv_y : wheelAlt n ⬝ᵥ y = 0 := by
      dsimp [y]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_rowCirculant_wheelZ hn5,
        rowCirculant_wheelZ_mulVec_wheelAlt hn_odd hn5, smul_dotProduct, hv_dot_eta, smul_zero]
    have hUV_y : Matrix.rowCirculant (wheelU n + wheelAlt n) *ᵥ y =
        (((n : ℝ) - 1) ^ 2) • η := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, rowCirculant_wheelUV_mul_rowCirculant_wheelZ hn_odd hn5,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      have hof : (Matrix.of fun (_ _ : Fin (n - 1)) ↦ (1 : ℝ)) *ᵥ η = 0 := by
        ext i; simpa [Matrix.mulVec, dotProduct, e] using he_dot_eta
      rw [hof, smul_zero, sub_zero]
    have heta_y : (((n : ℝ) - 1) ^ 2) * (η ⬝ᵥ y) =
        -∑ i : Fin (n - 1), (y i + y (i + 1)) ^ 2 := by
      calc (((n : ℝ) - 1) ^ 2) * (η ⬝ᵥ y)
          = (Matrix.rowCirculant (wheelU n + wheelAlt n) *ᵥ y) ⬝ᵥ y := by
              rw [hUV_y, smul_dotProduct, smul_eq_mul]
        _ = -∑ i : Fin (n - 1), y i * (2 * y i + y (i + 1) + y (i - 1)) := by
            simp only [dotProduct,
              rowCirculant_wheelUV_mulVec_eq_sub_neighbors hn_odd hn5 he_y hv_y,
              ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = -∑ i : Fin (n - 1), (y i + y (i + 1)) ^ 2 := by rw [sum_sq_add_shift_eq_dotProduct]
    have hu2_val : u2 ⬝ᵥ (MB *ᵥ u2) = (1 / ((n : ℝ) - 1) ^ 2) * (η ⬝ᵥ y) := by
      have hww : ((4 / ((n : ℝ) - 1)) • Matrix.vecMulVec wB wB) *ᵥ u2 = 0 := by
        rw [Matrix.smul_mulVec, vecMulVec_mulVec', hw_dot_u2, zero_smul, smul_zero]
      dsimp only [MB]
      rw [Matrix.sub_mulVec, hww, sub_zero, wheelDPlusInvBlock_def, Matrix.smul_mulVec,
        Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, show u2 ∘ Sum.inl = 0 from rfl,
        show u2 ∘ Sum.inr = η from rfl, zero_dotProduct, zero_add]
      simp only [Matrix.mulVec_zero, zero_add]
      change η ⬝ᵥ ((1 / ((n : ℝ) - 1) ^ 2) • y) = _
      rw [dotProduct_smul, smul_eq_mul]
    rw [hu2_val]
    have hsq_nonneg : 0 ≤ ∑ i : Fin (n - 1), (y i + y (i + 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have heta_nonpos : η ⬝ᵥ y ≤ 0 := by nlinarith [pow_pos hn1_pos 2]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) heta_nonpos
  rw [hu_decomp, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h11, h12, h21]
  have h11_nonpos : -((n : ℝ) - 1) / 4 * (x0 - c) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Part of `P MPI dmwgo properties 123D`: `(D + a aᵀ)⁻¹ - (4 / (n - 1)) w wᵀ` is negative
semidefinite on `R(D)`. -/
theorem wheelDPlusInv_sub_w_negSemidef_on_range {n : ℕ} [NeZero n] (hn_odd : Odd n)
    (hn5 : 5 ≤ n) :
    ∀ x ∈ LinearMap.range (wheelDistMatrix n).mulVecLin,
      x ⬝ᵥ (((wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ -
        (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n)) *ᵥ x) ≤ 0 := by
  intro x hx
  have hx_null : wheelNullVec n ⬝ᵥ x = 0 := (mem_range_wheelDistMatrix_iff hn_odd hn5 x).mp hx
  let M : Matrix (Fin n) (Fin n) ℝ :=
    (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ -
      (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n)
  let u : Fin 1 ⊕ Fin (n - 1) → ℝ := x ∘ (wheelIndexEquiv n).symm
  have hu_null : Sum.elim (0 : Fin 1 → ℝ) (-wheelAlt n) ⬝ᵥ u = 0 := by
    rw [← wheelNullVec_comp_symm n, dotProduct_comp_symm]; exact hx_null
  have hre : M.reindex (wheelIndexEquiv n) (wheelIndexEquiv n) =
      wheelDPlusInvBlock n - (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec
        ((1 / 4 : ℝ) • Sum.elim (fun _ : Fin 1 ↦ (5 : ℝ) - n)
          (fun _ : Fin (n - 1) ↦ (1 : ℝ)))
        ((1 / 4 : ℝ) • Sum.elim (fun _ : Fin 1 ↦ (5 : ℝ) - n)
          (fun _ : Fin (n - 1) ↦ (1 : ℝ))) := by
    have hsub : M.reindex (wheelIndexEquiv n) (wheelIndexEquiv n) =
        ((wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹).reindex
            (wheelIndexEquiv n) (wheelIndexEquiv n) -
          (4 / ((n : ℝ) - 1)) • (Matrix.vecMulVec (wheelWVec n) (wheelWVec n)).reindex
            (wheelIndexEquiv n) (wheelIndexEquiv n) := by ext a b; simp [M]
    rw [hsub, wheelDistMatrix_add_vecMulVec_inv_reindex hn_odd hn5]
    congr 2; ext a b
    rcases a with _ | _ <;> rcases b with _ | _ <;>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vecMulVec_apply, wheelWVec_apply]
  have hdot : x ⬝ᵥ (M *ᵥ x) =
      u ⬝ᵥ ((M.reindex (wheelIndexEquiv n) (wheelIndexEquiv n)) *ᵥ u) := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
      show u ∘ wheelIndexEquiv n = x from funext fun _ ↦ by simp [u],
      ← dotProduct_comp_symm x (M *ᵥ x)]
  rw [hdot, hre]
  exact wheelDPlusInvBlock_sub_w_neg_of_orth hn_odd hn5 u hu_null

/-- `wheelGenLap n` is positive semidefinite for all odd `n ≥ 5`. -/
theorem posSemidef_wheelGenLap {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (wheelGenLap n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_wheelGenLap n) fun x ↦ ?_
  rw [star_trivial]
  have hn1 : ((n : ℝ) - 1) ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))).ne'
  let P : Matrix (Fin n) (Fin n) ℝ :=
    1 - (1 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)
  let M : Matrix (Fin n) (Fin n) ℝ :=
    (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ -
      (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n)
  have hPa : P *ᵥ wheelNullVec n = 0 := by
    simp only [P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec',
      wheelNullVec_dotProduct_self hn5, smul_smul, one_div, inv_mul_cancel₀ hn1, one_smul,
      sub_self]
  have hPx_range : P *ᵥ x ∈ LinearMap.range (wheelDistMatrix n).mulVecLin := by
    rw [mem_range_wheelDistMatrix_iff hn_odd hn5]
    simp only [P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec',
      dotProduct_sub, dotProduct_smul, smul_eq_mul, wheelNullVec_dotProduct_self hn5]
    field_simp [hn1]; ring
  have hP_symm : Pᵀ = P := by
    ext i j; simp [P, Matrix.transpose_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      eq_comm, mul_comm]
  have hM_symm : Mᵀ = M := by
    have hDinv_H : ((wheelDistMatrix n +
        Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹).IsHermitian :=
      ((isHermitian_wheelDistMatrix n).add (by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm])).inv
    have h1 := fun i j ↦ by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hDinv_H.eq i) j
    ext i j; simp [M, Matrix.transpose_apply, h1 i j, Matrix.vecMulVec_apply, mul_comm]
  have hMa : M *ᵥ wheelNullVec n = (1 / ((n : ℝ) - 1)) • wheelNullVec n := by
    simp only [M, Matrix.sub_mulVec, wheelDPlusInv_mulVec_wheelNullVec hn_odd hn5,
      Matrix.smul_mulVec, vecMulVec_mulVec', wheelWVec_dotProduct_wheelNullVec hn_odd, zero_smul,
      smul_zero, sub_zero]
  have hPMP : P * M * P = M * P := by
    have haP : Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) * (M * P) = 0 := by
      have hdot : wheelNullVec n ᵥ* (M * P) = 0 := by
        rw [← Matrix.mulVec_transpose, Matrix.transpose_mul, hP_symm, hM_symm,
          ← Matrix.mulVec_mulVec, hMa, Matrix.mulVec_smul, hPa, smul_zero]
      ext i j
      calc (Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) * (M * P)) i j
          = wheelNullVec n i * (wheelNullVec n ᵥ* (M * P)) j := by
              simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
              rfl
        _ = 0 := by rw [hdot, Pi.zero_apply, mul_zero]
    calc P * M * P = P * (M * P) := Matrix.mul_assoc P M P
      _ = M * P - (1 / ((n : ℝ) - 1)) •
          (Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n) * (M * P)) := by
          simp only [P, Matrix.sub_mul, Matrix.one_mul, smul_mul_assoc]
      _ = M * P := by rw [haP, smul_zero, sub_zero]
  have hquad : x ⬝ᵥ (wheelGenLap n *ᵥ x) = -2 * ((P *ᵥ x) ⬝ᵥ (M *ᵥ (P *ᵥ x))) := by
    rw [wheelGenLap_eq_sub_proj hn_odd hn5]
    change x ⬝ᵥ (((-2 : ℝ) • (M * P)) *ᵥ x) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    calc x ⬝ᵥ ((M * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ (M *ᵥ (P *ᵥ x))) := by
          rw [← hPMP, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (P *ᵥ x) ⬝ᵥ (M *ᵥ (P *ᵥ x)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP_symm]
  rw [hquad]
  linarith [wheelDPlusInv_sub_w_negSemidef_on_range hn_odd hn5 (P *ᵥ x) hPx_range]

/-- Proposition `P MPI dmwgo properties 123D` (`main.tex:1887-1904`) together with positive
semidefiniteness, rank `n - 2`, and `L̃ *ᵥ e = 0` (`main.tex:1408-1409, 1914`), proved
unconditionally under standard Lean axioms for every `L̃` satisfying Eq. (5.11). -/
theorem p_mpi_dmwgo_properties {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn5 : 5 ≤ n)
    {Ltilde : Matrix (Fin n) (Fin n) ℝ}
    (hL : (wheelDistMatrix n).pinv =
      -(1 / 2 : ℝ) • Ltilde +
        (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n)) :
    (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ *ᵥ wheelNullVec n =
        (1 / ((n : ℝ) - 1)) • wheelNullVec n ∧
      (wheelDistMatrix n).pinv =
        (wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ *
          (1 - (1 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n)) ∧
      Ltilde =
        (-2 : ℝ) • (((wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ -
            (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n)) *
          (1 - (1 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))) ∧
      (∀ x ∈ LinearMap.range (wheelDistMatrix n).mulVecLin,
        x ⬝ᵥ (((wheelDistMatrix n + Matrix.vecMulVec (wheelNullVec n) (wheelNullVec n))⁻¹ -
          (4 / ((n : ℝ) - 1)) • Matrix.vecMulVec (wheelWVec n) (wheelWVec n)) *ᵥ x) ≤ 0) ∧
      Ltilde.PosSemidef ∧ Ltilde.rank = n - 2 ∧ Ltilde *ᵥ (fun _ ↦ 1) = 0 := by
  have hEq : Ltilde = wheelGenLap n := eq_wheelGenLap_of_pinv_eq hL
  subst hEq
  exact ⟨wheelDPlusInv_mulVec_wheelNullVec hn_odd hn5,
    wheelDistMatrix_pinv_eq_add_inv_mul_proj hn_odd hn5, wheelGenLap_eq_sub_proj hn_odd hn5,
    wheelDPlusInv_sub_w_negSemidef_on_range hn_odd hn5, posSemidef_wheelGenLap hn_odd hn5,
    rank_wheelGenLap hn_odd hn5, wheelGenLap_mulVec_ones hn_odd hn5⟩

end GenLapProperties

end Papers.arxiv_2112_10856
