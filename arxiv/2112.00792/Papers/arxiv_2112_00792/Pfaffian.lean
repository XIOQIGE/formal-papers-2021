module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2.6: Pfaffians of Alternating Matrices

This module develops the division-free Pfaffian of a `2n × 2n` alternating (skew-symmetric with
zero diagonal) matrix over any commutative ring `R` (including characteristic `2`), proving the
core Pfaffian identities used in Section 2.6 and Section 4 of Andrews and Forbes
(arXiv:2112.00792):

* `Papers.arxiv_2112_00792.IsAlternating`: zero diagonal and `A i j = -A j i`.
* `Papers.arxiv_2112_00792.pfaffian`: recursive row-0 Laplace-type expansion of `Pf(A)`.
* `Papers.arxiv_2112_00792.pfaffian_blockSkew` (**Lemma `lem:pfaff to det`**):
  `Pf([0, A; -Aᵀ, 0]) = (-1)^(n.choose 2) * det(A)`.
* `Papers.arxiv_2112_00792.pfaffian_submatrix_perm`:
  `Pf(A.submatrix σ σ) = Equiv.Perm.sign σ * Pf(A)`.
* `Papers.arxiv_2112_00792.pfaffian_congruence` (**Lemma `lem:pfaff orthogonal transform`**):
  `IsAlternating (B * A * Bᵀ)` and `Pf(B * A * Bᵀ) = det(B) * Pf(A)` over every `CommRing R`.
* `Papers.arxiv_2112_00792.pfaffian_sq_eq_det`:
  `(Pf(A)) ^ 2 = det(A)` over every `CommRing R`.
* `Papers.arxiv_2112_00792.StrictUpper`, `Papers.arxiv_2112_00792.genericSkewMatrix`:
  the generic alternating matrix over `R[x_{i<j}]`.
-/

public section

namespace Papers.arxiv_2112_00792

open Matrix MvPolynomial

/-! ### Alternating matrices -/

/-- A square matrix `A` is *alternating* if its diagonal is zero and `A i j = -A j i` for all
`i, j`. This agrees with `Aᵀ = -A` whenever `2` is a nonzerodivisor, and remains well-behaved in
characteristic `2`. -/
@[expose] def IsAlternating {ι R : Type*} [Zero R] [Neg R] (A : Matrix ι ι R) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A i j = -A j i)

theorem isAlternating_iff_transpose_eq_neg {ι R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] {A : Matrix ι ι R} :
    IsAlternating A ↔ Aᵀ = -A := by
  constructor
  · intro ⟨_, hskew⟩
    ext i j
    simp [Matrix.transpose_apply, hskew j i]
  · intro h
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · have hi : A i i = -A i i := by simpa using congrArg (fun M : Matrix ι ι R => M i i) h
      have h2 : (2 : R) * A i i = 0 := by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.1 hi
      exact (mul_eq_zero.1 h2).resolve_left (NeZero.ne (2 : R))
    · have hij := congrArg (fun M : Matrix ι ι R => M j i) h
      simpa using hij

theorem isAlternating_zero {ι R : Type*} [Ring R] : IsAlternating (0 : Matrix ι ι R) :=
  ⟨fun _ => rfl, fun _ _ => by simp⟩

theorem isAlternating_submatrix {ι κ R : Type*} [Zero R] [Neg R] {A : Matrix ι ι R}
    (hA : IsAlternating A) (f : κ → ι) : IsAlternating (A.submatrix f f) :=
  ⟨fun i => hA.1 (f i), fun i j => hA.2 (f i) (f j)⟩

theorem isAlternating_map {ι R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {A : Matrix ι ι R}
    (hA : IsAlternating A) : IsAlternating (A.map φ) :=
  ⟨fun i => by simp [hA.1 i], fun i j => by simp [hA.2 i j]⟩

/-- Congruence `B * A * Bᵀ` preserves `IsAlternating` over every commutative ring `R`
(including characteristic `2`). -/
theorem isAlternating_congruence {m n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) (B : Matrix (Fin m) (Fin n) R) :
    IsAlternating (B * A * Bᵀ) := by
  constructor
  · intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [← Finset.sum_product']
    let S := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))
    let f : Fin n × Fin n → R := fun p => B i p.2 * A p.2 p.1 * B i p.1
    have hsplit : ∑ p ∈ S, f p =
        (∑ p ∈ S.filter (fun p => p.1 < p.2), f p) +
        (∑ p ∈ S.filter (fun p => p.1 = p.2), f p) +
        (∑ p ∈ S.filter (fun p => p.2 < p.1), f p) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 < p.2) f).symm
      have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬p.1 < p.2))
        (fun p => p.1 = p.2) f).symm
      rw [h1, h2, ← add_assoc]
      congr 1
      · congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨hp, _⟩, heq⟩; exact ⟨hp, heq⟩
        · rintro ⟨hp, heq⟩; exact ⟨⟨hp, by omega⟩, heq⟩
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨hp, h1⟩, h2⟩; exact ⟨hp, by omega⟩
        · rintro ⟨hp, hgt⟩; exact ⟨⟨hp, by omega⟩, by omega⟩
    have hdiag : ∑ p ∈ S.filter (fun p => p.1 = p.2), f p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have heq : p.1 = p.2 := (Finset.mem_filter.1 hp).2
      simp only [f, heq, hA.1, mul_zero, zero_mul]
    have hpair : ∑ p ∈ S.filter (fun p => p.2 < p.1), f p =
        -(∑ p ∈ S.filter (fun p => p.1 < p.2), f p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro q hq
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and] at hq
        exact ⟨(q.2, q.1), by simp [S, hq], rfl⟩
      · intro p _
        simp only [f, hA.2 p.2 p.1]
        ring
    change ∑ p ∈ S, f p = 0
    rw [hsplit, hdiag, add_zero, hpair, add_neg_cancel]
  · intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hA.2 k l]
    ring

/-! ### Generic alternating matrix -/

/-- Strictly upper-triangular index pairs `(i, j)` with `i < j` in `Fin m`. -/
abbrev StrictUpper (m : ℕ) := { p : Fin m × Fin m // p.1 < p.2 }

/-- The generic `m × m` alternating matrix over `R[x_{i<j}]`. -/
@[expose] noncomputable def genericSkewMatrix (R : Type*) [CommRing R] (m : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (StrictUpper m) R) :=
  Matrix.of fun i j =>
    if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
    else if h' : j < i then -MvPolynomial.X ⟨(j, i), h'⟩
    else 0

theorem genericSkewMatrix_def (R : Type*) [CommRing R] (m : ℕ) :
    genericSkewMatrix R m =
      Matrix.of fun i j =>
        if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
        else if h' : j < i then -MvPolynomial.X ⟨(j, i), h'⟩
        else 0 := rfl

theorem genericSkewMatrix_isAlternating (R : Type*) [CommRing R] (m : ℕ) :
    IsAlternating (genericSkewMatrix R m) := by
  constructor
  · intro i; simp [genericSkewMatrix]
  · intro i j
    simp only [genericSkewMatrix, Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · have hnot : ¬j < i := not_lt_of_gt h
      simp [h, hnot]
    · simp
    · have hnot : ¬i < j := not_lt_of_gt h
      simp [h, hnot]

/-- Every alternating `m × m` matrix `A` over any commutative ring `R` is the image of
`genericSkewMatrix ℤ m` under the evaluation homomorphism sending `x_{i<j} ↦ A i j`. -/
theorem mapMatrix_eval_genericSkewMatrix {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin m) (Fin m) R} (hA : IsAlternating A) :
    (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : StrictUpper m => A p.1.1 p.1.2)).mapMatrix
      (genericSkewMatrix ℤ m) = A := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, genericSkewMatrix, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h]
  · simp [hA.1 i]
  · have hnot : ¬i < j := not_lt_of_gt h
    simp [h, hnot, hA.2 i j]

/-! ### Division-free recursive Pfaffian -/

/-- Order-preserving embedding `Fin (2 * n) ↪ Fin (2 * (n + 1))` that deletes `0` and `k.succ`. -/
@[expose] def deleteZeroAnd {n : ℕ} (k : Fin (2 * n + 1)) :
    Fin (2 * n) → Fin (2 * (n + 1)) :=
  fun i => (k.succAbove i).succ

theorem deleteZeroAnd_def {n : ℕ} (k : Fin (2 * n + 1)) (i : Fin (2 * n)) :
    deleteZeroAnd k i = (k.succAbove i).succ := rfl

theorem deleteZeroAnd_strictMono {n : ℕ} (k : Fin (2 * n + 1)) :
    StrictMono (deleteZeroAnd k) := fun _ _ h =>
  Fin.succ_lt_succ_iff.2 (k.succAbove_lt_succAbove_iff.2 h)

theorem deleteZeroAnd_ne_zero {n : ℕ} (k : Fin (2 * n + 1)) (i : Fin (2 * n)) :
    deleteZeroAnd k i ≠ 0 :=
  Fin.succ_ne_zero _

theorem deleteZeroAnd_ne_succ {n : ℕ} (k : Fin (2 * n + 1)) (i : Fin (2 * n)) :
    deleteZeroAnd k i ≠ k.succ :=
  fun h => k.succAbove_ne i (Fin.succ_inj.1 h)

/-- Division-free recursive definition of the Pfaffian of a `2n × 2n` matrix over any
commutative ring `R`:
`Pf([]) = 1`, and `Pf(A) = ∑_{k=0}^{2n} (-1)^k * A_{0, k+1} * Pf(A_{delete 0, k+1})`. -/
@[expose] def pfaffian {R : Type*} [CommRing R] :
    (n : ℕ) → Matrix (Fin (2 * n)) (Fin (2 * n)) R → R
  | 0, _ => 1
  | n + 1, A =>
      ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ k.1 * A 0 k.succ *
          pfaffian n (A.submatrix (deleteZeroAnd k) (deleteZeroAnd k))

theorem pfaffian_zero_size {R : Type*} [CommRing R] (A : Matrix (Fin 0) (Fin 0) R) :
    pfaffian 0 A = 1 := rfl

theorem pfaffian_succ {R : Type*} [CommRing R] (n : ℕ)
    (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R) :
    pfaffian (n + 1) A =
      ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ k.1 * A 0 k.succ *
          pfaffian n (A.submatrix (deleteZeroAnd k) (deleteZeroAnd k)) := rfl

theorem pfaffian_one {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    pfaffian 1 A = A 0 1 := by
  simp [pfaffian]

theorem pfaffian_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    ∀ (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
      pfaffian n (A.map φ) = φ (pfaffian n A)
  | 0, _ => by simp [pfaffian]
  | n + 1, A => by
    simp only [pfaffian, map_sum, map_mul, map_pow, map_neg, map_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact pfaffian_map φ n (A.submatrix (deleteZeroAnd k) (deleteZeroAnd k))

theorem pfaffian_mapMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    pfaffian n (φ.mapMatrix A) = φ (pfaffian n A) :=
  pfaffian_map φ n A

/-- Scaling rows and columns by a diagonal matrix `D`:
`Pf(diagonal D * A * (diagonal D)ᵀ) = (∏ i, D i) * Pf(A)`. -/
theorem pfaffian_diagonal {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (D : Fin (2 * n) → R) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
      pfaffian n (Matrix.diagonal D * A * (Matrix.diagonal D)ᵀ) =
        (∏ i : Fin (2 * n), D i) * pfaffian n A
  | 0, _, _ => by simp [pfaffian]
  | n + 1, D, A => by
    simp only [pfaffian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : (Matrix.diagonal D * A * (Matrix.diagonal D)ᵀ).submatrix
        (deleteZeroAnd k) (deleteZeroAnd k) =
        Matrix.diagonal (D ∘ deleteZeroAnd k) *
          (A.submatrix (deleteZeroAnd k) (deleteZeroAnd k)) *
          (Matrix.diagonal (D ∘ deleteZeroAnd k))ᵀ := by
      ext i j
      simp [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hsub, pfaffian_diagonal n (D ∘ deleteZeroAnd k)]
    have h0k : (Matrix.diagonal D * A * (Matrix.diagonal D)ᵀ) 0 k.succ =
        D 0 * A 0 k.succ * D k.succ := by
      simp [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [h0k]
    have hprod : ∏ i : Fin (2 * (n + 1)), D i =
        D 0 * (D k.succ * ∏ i : Fin (2 * n), D (deleteZeroAnd k i)) := by
      have hsucc0 : (∏ i : Fin (2 * (n + 1)), D i) = D 0 * ∏ i : Fin (2 * n + 1), D i.succ :=
        Fin.prod_univ_succ (f := D)
      rw [hsucc0]
      congr 1
      exact Fin.prod_univ_succAbove (fun i : Fin (2 * n + 1) => D i.succ) k
    rw [hprod]
    simp only [Function.comp_apply]
    ring

/-! ### Lemma `lem:pfaff to det`: block skew-symmetric matrix -/

/-- The `2n × 2n` block skew-symmetric matrix `[[0, A], [-Aᵀ, 0]]`. -/
@[expose] def blockSkew {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  Matrix.of fun i j =>
    if hi : i.1 < n then
      if hj : j.1 < n then 0 else A ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩
    else
      if hj : j.1 < n then -A ⟨j.1, hj⟩ ⟨i.1 - n, by omega⟩ else 0

theorem blockSkew_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    blockSkew A =
      Matrix.of fun i j =>
        if hi : i.1 < n then
          if hj : j.1 < n then 0 else A ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩
        else
          if hj : j.1 < n then -A ⟨j.1, hj⟩ ⟨i.1 - n, by omega⟩ else 0 := rfl

theorem blockSkew_isAlternating {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    IsAlternating (blockSkew A) := by
  constructor
  · intro i
    simp only [blockSkew, Matrix.of_apply]
    split_ifs <;> rfl
  · intro i j
    simp only [blockSkew, Matrix.of_apply]
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> simp [hi, hj]

/-- **Lemma `lem:pfaff to det`**: `Pf([[0, A], [-Aᵀ, 0]]) = (-1)^(n.choose 2) * det(A)`. -/
theorem pfaffian_blockSkew {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) R),
      pfaffian n (blockSkew A) = (-1 : R) ^ (n.choose 2) * A.det
  | 0, A => by simp [pfaffian]
  | n + 1, A => by
    rw [pfaffian, Matrix.det_succ_row_zero, Finset.mul_sum]
    have hsplit : ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ k.1 * blockSkew A 0 k.succ *
          pfaffian n ((blockSkew A).submatrix (deleteZeroAnd k) (deleteZeroAnd k)) =
        ∑ j : Fin (n + 1),
          (-1 : R) ^ (n + j.1) * blockSkew A 0 ⟨n + j.1 + 1, by omega⟩ *
            pfaffian n ((blockSkew A).submatrix
              (deleteZeroAnd ⟨n + j.1, by omega⟩) (deleteZeroAnd ⟨n + j.1, by omega⟩)) := by
      have hzero : ∀ k : Fin (2 * n + 1), k.1 < n →
          (-1 : R) ^ k.1 * blockSkew A 0 k.succ *
            pfaffian n ((blockSkew A).submatrix (deleteZeroAnd k) (deleteZeroAnd k)) = 0 := by
        intro k hk
        have h0 : blockSkew A 0 k.succ = 0 := by
          simp only [blockSkew, Matrix.of_apply, Fin.val_zero, Fin.val_succ]
          have h1 : (0 : ℕ) < n + 1 := Nat.succ_pos n
          have h2 : k.1 + 1 < n + 1 := by omega
          simp [h1, h2]
        simp [h0]
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter (fun k : Fin (2 * n + 1) => n ≤ k.1)))]
      · refine Finset.sum_bij (fun k hk => ⟨k.1 - n, by
            have := (Finset.mem_filter.1 hk).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ h
          have h1 := (Finset.mem_filter.1 hk₁).2
          have h2 := (Finset.mem_filter.1 hk₂).2
          have hv : k₁.1 - n = k₂.1 - n := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨n + j.1, by omega⟩, by simp, ?_⟩
          apply Fin.ext; dsimp only; omega
        · intro k hk
          have hkn : n ≤ k.1 := (Finset.mem_filter.1 hk).2
          have hkeq : (⟨n + (k.1 - n), by omega⟩ : Fin (2 * n + 1)) = k := by
            apply Fin.ext; dsimp only; omega
          have hsucc : (⟨n + (k.1 - n) + 1, by omega⟩ : Fin (2 * (n + 1))) = k.succ := by
            apply Fin.ext; simp only [Fin.val_succ]; omega
          have hexp : n + (k.1 - n) = k.1 := by omega
          rw [hkeq, hsucc, hexp]
      · intro k _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hzero k hnot
    rw [hsplit]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub_eq : (blockSkew A).submatrix
        (deleteZeroAnd ⟨n + j.1, by omega⟩) (deleteZeroAnd ⟨n + j.1, by omega⟩) =
        blockSkew (A.submatrix Fin.succ j.succAbove) := by
      ext u v
      simp only [Matrix.submatrix_apply, blockSkew, Matrix.of_apply, deleteZeroAnd,
        Fin.val_succ, Fin.succAbove]
      have hu_lt : (u.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩ ↔ u.1 < n + j.1 := by
        simp only [Fin.lt_def, Fin.val_castSucc]
      have hv_lt : (v.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩ ↔ v.1 < n + j.1 := by
        simp only [Fin.lt_def, Fin.val_castSucc]
      by_cases hu : u.1 < n <;> by_cases hv : v.1 < n
      · have h1 : (u.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩ := hu_lt.2 (by omega)
        have h2 : (v.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩ := hv_lt.2 (by omega)
        simp [hu, hv, h1, h2, show u.1 + 1 < n + 1 by omega, show v.1 + 1 < n + 1 by omega]
      · have h1 : (u.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩ := hu_lt.2 (by omega)
        by_cases hvj : v.1 < n + j.1
        · have h2 : (v.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩ := hv_lt.2 hvj
          have hlt_j : (⟨v.1 - n, by omega⟩ : Fin n).castSucc < j := by
            simp only [Fin.lt_def, Fin.val_castSucc]; omega
          simp only [hu, hv, h1, h2, hlt_j, ↓reduceIte, ↓reduceDIte, Fin.val_castSucc,
            show u.1 + 1 < n + 1 by omega, show ¬(v.1 + 1 < n + 1) by omega]
          congr 1
          apply Fin.ext; simp only [Fin.val_castSucc]; omega
        · have h2 : ¬((v.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩) := by
            rw [hv_lt]; exact hvj
          have hlt_j : ¬((⟨v.1 - n, by omega⟩ : Fin n).castSucc < j) := by
            simp only [Fin.lt_def, Fin.val_castSucc]; omega
          simp only [hu, hv, h1, h2, hlt_j, ↓reduceIte, ↓reduceDIte, Fin.val_castSucc,
            Fin.val_succ, show u.1 + 1 < n + 1 by omega, show ¬(v.1 + 1 + 1 < n + 1) by omega]
          congr 1
          apply Fin.ext; simp only [Fin.val_succ]; omega
      · have h2 : (v.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩ := hv_lt.2 (by omega)
        by_cases huj : u.1 < n + j.1
        · have h1 : (u.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩ := hu_lt.2 huj
          have hlt_j : (⟨u.1 - n, by omega⟩ : Fin n).castSucc < j := by
            simp only [Fin.lt_def, Fin.val_castSucc]; omega
          simp only [hu, hv, h1, h2, hlt_j, ↓reduceIte, ↓reduceDIte, Fin.val_castSucc,
            show ¬(u.1 + 1 < n + 1) by omega, show v.1 + 1 < n + 1 by omega]
          congr 2
          apply Fin.ext; simp only [Fin.val_castSucc]; omega
        · have h1 : ¬((u.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩) := by
            rw [hu_lt]; exact huj
          have hlt_j : ¬((⟨u.1 - n, by omega⟩ : Fin n).castSucc < j) := by
            simp only [Fin.lt_def, Fin.val_castSucc]; omega
          simp only [hu, hv, h1, h2, hlt_j, ↓reduceIte, ↓reduceDIte, Fin.val_castSucc,
            Fin.val_succ, show ¬(u.1 + 1 + 1 < n + 1) by omega, show v.1 + 1 < n + 1 by omega]
          congr 2
          apply Fin.ext; simp only [Fin.val_succ]; omega
      · have hu1 : ¬(u.1 + 1 < n + 1) := by omega
        have hu2 : ¬(u.1 + 1 + 1 < n + 1) := by omega
        have hv1 : ¬(v.1 + 1 < n + 1) := by omega
        have hv2 : ¬(v.1 + 1 + 1 < n + 1) := by omega
        by_cases h1 : (u.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩ <;>
          by_cases h2 : (v.castSucc : Fin (2 * n + 1)) < ⟨n + j.1, by omega⟩ <;>
          simp [hu, hv, h1, h2, hu1, hu2, hv1, hv2]
    rw [hsub_eq, pfaffian_blockSkew (A.submatrix Fin.succ j.succAbove)]
    have hentry : blockSkew A 0 ⟨n + j.1 + 1, by omega⟩ = A 0 j := by
      simp only [blockSkew, Matrix.of_apply, Fin.val_zero, show (0 : ℕ) < n + 1 by omega,
        show ¬(n + j.1 + 1 < n + 1) by omega, ↓reduceDIte]
      congr 1
      apply Fin.ext; dsimp only; omega
    rw [hentry]
    have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
      change (n + 1).choose (1 + 1) = n.choose (1 + 1) + n
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    rw [hchoose, pow_add, pow_add]
    ring

/-! ### Alternating sign under row/column permutations -/

/-- Adjacent transposition `(i, i+1)` on `Fin m` for `i + 1 < m`. -/
@[expose] def adjSwap {m : ℕ} (i : ℕ) (hi : i + 1 < m) : Equiv.Perm (Fin m) :=
  Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩

/-- Helper: swapping indices `0` and `1` negates the Pfaffian of an alternating matrix. -/
private theorem pfaffian_swap_zero_one {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R),
      IsAlternating A →
      pfaffian (n + 1) (A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) = -pfaffian (n + 1) A
  | 0, A, hA => by
    change pfaffian 1 (A.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) = -pfaffian 1 A
    simp only [pfaffian_one, Matrix.submatrix_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hA.2 1 0
  | m + 1, A, hA => by
    -- Split `k = 0` and `k = j.succ` in `pfaffian (m + 2)` for both `A` and `B`.
    let B := A.submatrix (Equiv.swap (0 : Fin (2 * (m + 2))) 1) (Equiv.swap 0 1)
    change pfaffian (m + 2) B = -pfaffian (m + 2) A
    have hsplit : ∀ M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R,
        pfaffian (m + 2) M =
          M 0 1 * pfaffian (m + 1) (M.submatrix (deleteZeroAnd 0) (deleteZeroAnd 0)) +
          ∑ j : Fin (2 * m + 2), (-1 : R) ^ (j.1 + 1) * M 0 j.succ.succ *
            pfaffian (m + 1) (M.submatrix (deleteZeroAnd j.succ) (deleteZeroAnd j.succ)) := by
      intro M
      rw [pfaffian, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
      rfl
    rw [hsplit B, hsplit A, neg_add]
    congr 1
    · -- `k = 0` term: `B 0 1 = -A 0 1` and `deleteZeroAnd 0` avoids `0, 1`.
      have hB01 : B 0 1 = -A 0 1 := by
        simp only [B, Matrix.submatrix_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hA.2 1 0
      have hsub0 : B.submatrix (deleteZeroAnd 0) (deleteZeroAnd 0) =
          A.submatrix (deleteZeroAnd 0) (deleteZeroAnd 0) := by
        ext u v
        have hu0 : deleteZeroAnd (0 : Fin (2 * (m + 1) + 1)) u ≠ 0 := deleteZeroAnd_ne_zero _ _
        have hu1 : deleteZeroAnd (0 : Fin (2 * (m + 1) + 1)) u ≠ 1 := deleteZeroAnd_ne_succ _ _
        have hv0 : deleteZeroAnd (0 : Fin (2 * (m + 1) + 1)) v ≠ 0 := deleteZeroAnd_ne_zero _ _
        have hv1 : deleteZeroAnd (0 : Fin (2 * (m + 1) + 1)) v ≠ 1 := deleteZeroAnd_ne_succ _ _
        simp only [B, Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne hu0 hu1,
          Equiv.swap_apply_of_ne_of_ne hv0 hv1]
      rw [hB01, hsub0, neg_mul]
    · -- `k ≥ 1` terms: expand inner `pfaffian (m + 1)` on its row `0` (original row 1).
      have hexpand : ∀ M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R,
          (∑ j : Fin (2 * m + 2), (-1 : R) ^ (j.1 + 1) * M 0 j.succ.succ *
            pfaffian (m + 1) (M.submatrix (deleteZeroAnd j.succ) (deleteZeroAnd j.succ))) =
          ∑ p : Fin (2 * m + 2), ∑ l : Fin (2 * m + 1),
            (-1 : R) ^ (p.1 + 1 + l.1) * M 0 p.succ.succ * M 1 (p.succAbove l).succ.succ *
            pfaffian m (M.submatrix (deleteZeroAnd p.succ ∘ deleteZeroAnd l)
              (deleteZeroAnd p.succ ∘ deleteZeroAnd l)) := by
        intro M
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [pfaffian, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hdel0 : deleteZeroAnd (n := m + 1) p.succ (0 : Fin (2 * (m + 1))) = 1 := by
          ext; simp [deleteZeroAnd, Fin.succAbove]
        have hdell : deleteZeroAnd (n := m + 1) p.succ l.succ = (p.succAbove l).succ.succ := by
          ext
          simp only [deleteZeroAnd, Fin.succAbove, Fin.val_succ]
          by_cases h : l.castSucc < p
          · simp [h]
          · simp [h]
        simp only [Matrix.submatrix_apply, hdel0, hdell, Matrix.submatrix_submatrix]
        rw [pow_add]
        ring
      -- Reindex both double sums over `S_neq = {(p, q) : Fin (2m+2) × Fin (2m+2) | p ≠ q}`.
      let Sneq : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) :=
        Finset.univ.filter (fun pq => pq.1 ≠ pq.2)
      let toIdx : (p : Fin (2 * m + 2)) → (q : Fin (2 * m + 2)) → p ≠ q → Fin (2 * m + 1) :=
        fun p q hpq =>
          if h : p < q then ⟨q.1 - 1, by omega⟩ else ⟨q.1, by omega⟩
      have hsuccAbove_toIdx : ∀ (p q : Fin (2 * m + 2)) (hpq : p ≠ q),
          p.succAbove (toIdx p q hpq) = q := by
        intro p q hpq
        simp only [toIdx, Fin.succAbove]
        by_cases h : p < q
        · simp only [h, ↓reduceDIte]
          have hlt : ¬((⟨q.1 - 1, by omega⟩ : Fin (2 * m + 1)).castSucc < p) := by
            simp only [Fin.lt_def, Fin.val_castSucc] at h ⊢; omega
          simp only [hlt, ↓reduceIte]
          apply Fin.ext; simp only [Fin.val_succ]; omega
        · simp only [h, ↓reduceDIte]
          have hlt : (⟨q.1, by omega⟩ : Fin (2 * m + 1)).castSucc < p := by
            have hne : p.1 ≠ q.1 := fun heq => hpq (Fin.ext heq)
            simp only [Fin.lt_def, Fin.val_castSucc] at h ⊢; omega
          simp only [hlt, ↓reduceIte]
          apply Fin.ext; simp only [Fin.val_castSucc]
      -- Crucial symmetry: `deleteZeroAnd p.succ ∘ deleteZeroAnd (toIdx p q hpq)` equals
      -- `deleteZeroAnd q.succ ∘ deleteZeroAnd (toIdx q p hpq.symm)`!
      have hdel_symm : ∀ (p q : Fin (2 * m + 2)) (hpq : p ≠ q),
          deleteZeroAnd p.succ ∘ deleteZeroAnd (toIdx p q hpq) =
          deleteZeroAnd q.succ ∘ deleteZeroAnd (toIdx q p hpq.symm) := by
        intro p q hpq
        let f₁ := deleteZeroAnd p.succ ∘ deleteZeroAnd (toIdx p q hpq)
        let f₂ := deleteZeroAnd q.succ ∘ deleteZeroAnd (toIdx q p hpq.symm)
        have hf₁ : StrictMono f₁ := (deleteZeroAnd_strictMono _).comp (deleteZeroAnd_strictMono _)
        have hf₂ : StrictMono f₂ := (deleteZeroAnd_strictMono _).comp (deleteZeroAnd_strictMono _)
        have hdel_toIdx : ∀ (a b : Fin (2 * m + 2)) (hab : a ≠ b),
            deleteZeroAnd (n := m + 1) a.succ (toIdx a b hab).succ = b.succ.succ := by
          intro a b hab
          have h := hsuccAbove_toIdx a b hab
          have hstep : deleteZeroAnd (n := m + 1) a.succ (toIdx a b hab).succ =
              (a.succAbove (toIdx a b hab)).succ.succ := by
            ext
            simp only [deleteZeroAnd, Fin.succAbove, Fin.val_succ]
            by_cases hc : (toIdx a b hab).castSucc < a
            · simp [hc]
            · simp [hc]
          rw [hstep, h]
        have hmem_range : ∀ (a b : Fin (2 * m + 2)) (hab : a ≠ b) (x : Fin (2 * (m + 2))),
            (x ∈ Set.range (deleteZeroAnd a.succ ∘ deleteZeroAnd (toIdx a b hab))) ↔
              x ≠ 0 ∧ x ≠ 1 ∧ x ≠ a.succ.succ ∧ x ≠ b.succ.succ := by
          intro a b hab x
          constructor
          · rintro ⟨i, rfl⟩
            refine ⟨deleteZeroAnd_ne_zero _ _, ?_, deleteZeroAnd_ne_succ _ _, ?_⟩
            · intro h1
              have : (a.succ.succAbove (deleteZeroAnd (toIdx a b hab) i)) = 0 :=
                Fin.succ_inj.1 h1
              have hlt : (0 : Fin (2 * (m + 1))) < deleteZeroAnd (toIdx a b hab) i :=
                Fin.pos_of_ne_zero (deleteZeroAnd_ne_zero _ _)
              have h0' : a.succ.succAbove 0 = 0 := by ext; simp [Fin.succAbove]
              rw [← h0'] at this
              exact ne_of_lt hlt (a.succ.succAbove_right_injective this).symm
            · intro hb
              dsimp only [Function.comp_apply] at hb
              have hne : deleteZeroAnd (toIdx a b hab) i ≠ (toIdx a b hab).succ :=
                deleteZeroAnd_ne_succ _ _
              apply hne
              have : deleteZeroAnd a.succ (deleteZeroAnd (toIdx a b hab) i) =
                  deleteZeroAnd a.succ (toIdx a b hab).succ := by
                rw [hb, hdel_toIdx a b hab]
              exact (deleteZeroAnd_strictMono a.succ).injective this
          · rintro ⟨hx0, hx1, hxa, hxb⟩
            obtain ⟨y, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hx0
            have hya : y ≠ a.succ := fun h => hxa (congrArg Fin.succ h)
            obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hya
            have hz0 : z ≠ 0 := by
              intro hz; subst hz
              apply hx1
              ext; simp [Fin.succAbove]
            obtain ⟨w, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hz0
            have hwb : w ≠ toIdx a b hab := by
              intro hw; subst hw
              exact hxb (hdel_toIdx a b hab)
            obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hwb
            exact ⟨i, rfl⟩
        have hrange : Set.range f₁ = Set.range f₂ := by
          ext x
          rw [hmem_range p q hpq, hmem_range q p hpq.symm]
          tauto
        exact (hf₁.range_inj_of_wellFoundedLT hf₂).1 hrange
      have hreidx : ∀ M : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) R,
          (∑ p : Fin (2 * m + 2), ∑ l : Fin (2 * m + 1),
            (-1 : R) ^ (p.1 + 1 + l.1) * M 0 p.succ.succ * M 1 (p.succAbove l).succ.succ *
            pfaffian m (M.submatrix (deleteZeroAnd p.succ ∘ deleteZeroAnd l)
              (deleteZeroAnd p.succ ∘ deleteZeroAnd l))) =
          ∑ pq ∈ Sneq.attach,
            (-1 : R) ^ (pq.1.1.1 + 1 + (toIdx pq.1.1 pq.1.2 (Finset.mem_filter.1 pq.2).2).1) *
            M 0 pq.1.1.succ.succ * M 1 pq.1.2.succ.succ *
            pfaffian m (M.submatrix
              (deleteZeroAnd pq.1.1.succ ∘
                deleteZeroAnd (toIdx pq.1.1 pq.1.2 (Finset.mem_filter.1 pq.2).2))
              (deleteZeroAnd pq.1.1.succ ∘
                deleteZeroAnd (toIdx pq.1.1 pq.1.2 (Finset.mem_filter.1 pq.2).2))) := by
        intro M
        rw [← Finset.sum_product']
        refine Finset.sum_bij
          (fun pl _ => ⟨(pl.1, pl.1.succAbove pl.2),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (pl.1.succAbove_ne pl.2).symm⟩⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_attach _ _
        · rintro ⟨p₁, l₁⟩ _ ⟨p₂, l₂⟩ _ h
          have h1 : p₁ = p₂ := congrArg (fun x => x.1.1) h
          subst h1
          have h2 : p₁.succAbove l₁ = p₁.succAbove l₂ := congrArg (fun x => x.1.2) h
          exact Prod.ext rfl (p₁.succAbove_right_injective h2)
        · intro pq _
          have hpq : pq.1.1 ≠ pq.1.2 := (Finset.mem_filter.1 pq.2).2
          refine ⟨(pq.1.1, toIdx pq.1.1 pq.1.2 hpq), Finset.mem_univ _, ?_⟩
          exact Subtype.ext (Prod.ext rfl (hsuccAbove_toIdx pq.1.1 pq.1.2 hpq))
        · intro ⟨p, l⟩ _
          have hpq : p ≠ p.succAbove l := (p.succAbove_ne l).symm
          have hl : toIdx p (p.succAbove l) hpq = l :=
            p.succAbove_right_injective (hsuccAbove_toIdx p (p.succAbove l) hpq)
          simp only [hl]
      rw [hexpand B, hexpand A, hreidx B, hreidx A, ← Finset.sum_neg_distrib]
      -- Swap `(p, q) ↦ (q, p)` in `Sneq.attach`!
      refine Finset.sum_bij
        (fun pq _ => ⟨(pq.1.2, pq.1.1),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 pq.2).2.symm⟩⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_attach _ _
      · intro x₁ _ x₂ _ h
        exact Subtype.ext (Prod.ext (congrArg (fun z => z.1.2) h) (congrArg (fun z => z.1.1) h))
      · intro y _
        exact ⟨⟨(y.1.2, y.1.1),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 y.2).2.symm⟩⟩,
          Finset.mem_attach _ _, Subtype.ext (Prod.ext rfl rfl)⟩
      · intro ⟨⟨p, q⟩, hpq_mem⟩ _
        have hpq : p ≠ q := (Finset.mem_filter.1 hpq_mem).2
        have hB0 : B 0 p.succ.succ = A 1 p.succ.succ := by
          have hp0 : p.succ.succ ≠ 0 := Fin.succ_ne_zero _
          have hp1 : p.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero _ (Fin.succ_inj.1 h)
          simp [B, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp0 hp1]
        have hB1 : B 1 q.succ.succ = A 0 q.succ.succ := by
          have hq0 : q.succ.succ ≠ 0 := Fin.succ_ne_zero _
          have hq1 : q.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero _ (Fin.succ_inj.1 h)
          simp [B, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hq0 hq1]
        have hBsub : B.submatrix
            (deleteZeroAnd p.succ ∘ deleteZeroAnd (toIdx p q hpq))
            (deleteZeroAnd p.succ ∘ deleteZeroAnd (toIdx p q hpq)) =
            A.submatrix
              (deleteZeroAnd q.succ ∘ deleteZeroAnd (toIdx q p hpq.symm))
              (deleteZeroAnd q.succ ∘ deleteZeroAnd (toIdx q p hpq.symm)) := by
          rw [hdel_symm p q hpq]
          ext u v
          have hne01 : ∀ x : Fin (2 * m),
              (deleteZeroAnd q.succ ∘ deleteZeroAnd (toIdx q p hpq.symm)) x ≠ 0 ∧
              (deleteZeroAnd q.succ ∘ deleteZeroAnd (toIdx q p hpq.symm)) x ≠ 1 := by
            intro x
            refine ⟨deleteZeroAnd_ne_zero _ _, fun h1 => ?_⟩
            have h0 : q.succ.succAbove (deleteZeroAnd (toIdx q p hpq.symm) x) = 0 :=
              Fin.succ_inj.1 h1
            have h0' : q.succ.succAbove 0 = 0 := by ext; simp [Fin.succAbove]
            rw [← h0'] at h0
            exact deleteZeroAnd_ne_zero _ _ (q.succ.succAbove_right_injective h0)
          simp only [B, Matrix.submatrix_apply,
            Equiv.swap_apply_of_ne_of_ne (hne01 u).1 (hne01 u).2,
            Equiv.swap_apply_of_ne_of_ne (hne01 v).1 (hne01 v).2]
        have hsign : (-1 : R) ^ (p.1 + 1 + (toIdx p q hpq).1) =
            -((-1 : R) ^ (q.1 + 1 + (toIdx q p hpq.symm).1)) := by
          simp only [toIdx]
          rcases lt_or_gt_of_ne hpq with hlt | hgt
          · have hnot : ¬q < p := not_lt_of_gt hlt
            simp only [hlt, hnot, ↓reduceDIte]
            have hq1 : 1 ≤ q.1 := by omega
            have heq : q.1 + 1 + p.1 = (p.1 + 1 + (q.1 - 1)) + 1 := by omega
            rw [heq, pow_succ]; ring
          · have hnot : ¬p < q := not_lt_of_gt hgt
            simp only [hgt, hnot, ↓reduceDIte]
            have hp1 : 1 ≤ p.1 := by omega
            have heq : p.1 + 1 + q.1 = (q.1 + 1 + (p.1 - 1)) + 1 := by omega
            rw [heq, pow_succ]; ring
        dsimp only
        rw [hB0, hB1, hBsub, hsign]
        ring

/-- Swapping any two adjacent indices `(i, i + 1)` negates the Pfaffian of an alternating matrix. -/
theorem pfaffian_swap_adj {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R),
      IsAlternating A →
      ∀ (i : ℕ) (hi : i + 1 < 2 * n),
        pfaffian n (A.submatrix (adjSwap i hi) (adjSwap i hi)) = -pfaffian n A
  | 0, _, _, _, hi => by omega
  | n + 1, A, hA, 0, hi => by
    have hsw : adjSwap 0 hi = Equiv.swap (0 : Fin (2 * (n + 1))) 1 := rfl
    rw [hsw]
    exact pfaffian_swap_zero_one n A hA
  | n + 1, A, hA, i + 1, hi => by
    let sw := adjSwap (i + 1) hi
    let B := A.submatrix sw sw
    change pfaffian (n + 1) B = -pfaffian (n + 1) A
    let iF : Fin (2 * n + 1) := ⟨i, by omega⟩
    let i1F : Fin (2 * n + 1) := ⟨i + 1, by omega⟩
    have hsw_eq : sw = Equiv.swap iF.succ i1F.succ := rfl
    have hsw0 : sw 0 = 0 := by
      rw [hsw_eq]
      apply Equiv.swap_apply_of_ne_of_ne <;> (intro h; have := congrArg Fin.val h; simp at this)
    have hsw_i : sw iF.succ = i1F.succ := Equiv.swap_apply_left _ _
    have hsw_i1 : sw i1F.succ = iF.succ := Equiv.swap_apply_right _ _
    rw [pfaffian, pfaffian, ← Finset.sum_neg_distrib]
    rw [← Equiv.sum_comp (Equiv.swap iF i1F)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hki : k = iF
    · subst hki
      rw [Equiv.swap_apply_left]
      have hB0 : B 0 i1F.succ = A 0 iF.succ := by
        simp [B, hsw0, hsw_i1]
      have hsub : B.submatrix (deleteZeroAnd i1F) (deleteZeroAnd i1F) =
          A.submatrix (deleteZeroAnd iF) (deleteZeroAnd iF) := by
        ext u v
        simp only [B, Matrix.submatrix_apply]
        have hcomp : ∀ x : Fin (2 * n), sw (deleteZeroAnd i1F x) = deleteZeroAnd iF x := by
          intro x
          simp only [deleteZeroAnd, Fin.succAbove]
          by_cases hx : x.castSucc < i1F
          · by_cases hx' : x.castSucc < iF
            · have hne1 : x.castSucc.succ ≠ iF.succ := by
                intro h; have := congrArg Fin.val h
                simp only [Fin.lt_def, Fin.val_castSucc, iF] at hx'
                simp only [Fin.val_succ, Fin.val_castSucc, iF] at this; omega
              have hne2 : x.castSucc.succ ≠ i1F.succ := by
                intro h; have := congrArg Fin.val h
                simp only [Fin.lt_def, Fin.val_castSucc, i1F] at hx
                simp only [Fin.val_succ, Fin.val_castSucc, i1F] at this; omega
              simp only [hx, hx', ↓reduceIte, hsw_eq]
              exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
            · have hx_eq : x.castSucc = iF := by
                apply Fin.ext
                simp only [Fin.lt_def, Fin.val_castSucc, iF, i1F] at hx hx'
                simp only [Fin.val_castSucc, iF]; omega
              have hx_eq' : x.succ = i1F := by
                apply Fin.ext
                simp only [Fin.lt_def, Fin.val_castSucc, iF, i1F] at hx hx'
                simp only [Fin.val_succ, i1F]; omega
              simp only [hx, hx', ↓reduceIte]
              rw [hx_eq, hx_eq']
              exact hsw_i
          · have hx' : ¬(x.castSucc < iF) := by
              simp only [Fin.lt_def, Fin.val_castSucc, iF, i1F] at hx ⊢; omega
            have hne1 : x.succ.succ ≠ iF.succ := by
              intro h; have := congrArg Fin.val h
              simp only [Fin.lt_def, Fin.val_castSucc, i1F] at hx
              simp only [Fin.val_succ, iF] at this; omega
            have hne2 : x.succ.succ ≠ i1F.succ := by
              intro h; have := congrArg Fin.val h
              simp only [Fin.lt_def, Fin.val_castSucc, i1F] at hx
              simp only [Fin.val_succ, i1F] at this; omega
            simp only [hx, hx', ↓reduceIte, hsw_eq]
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        rw [hcomp u, hcomp v]
      rw [hB0, hsub]
      simp only [iF, i1F, pow_succ]; ring
    · by_cases hki1 : k = i1F
      · subst hki1
        rw [Equiv.swap_apply_right]
        have hB0 : B 0 iF.succ = A 0 i1F.succ := by
          simp [B, hsw0, hsw_i]
        have hsub : B.submatrix (deleteZeroAnd iF) (deleteZeroAnd iF) =
            A.submatrix (deleteZeroAnd i1F) (deleteZeroAnd i1F) := by
          ext u v
          simp only [B, Matrix.submatrix_apply]
          have hcomp : ∀ x : Fin (2 * n), sw (deleteZeroAnd iF x) = deleteZeroAnd i1F x := by
            intro x
            simp only [deleteZeroAnd, Fin.succAbove]
            by_cases hx : x.castSucc < iF
            · have hx' : x.castSucc < i1F := by
                simp only [Fin.lt_def, Fin.val_castSucc, iF, i1F] at hx ⊢; omega
              have hne1 : x.castSucc.succ ≠ iF.succ := by
                intro h; have := congrArg Fin.val h
                simp only [Fin.lt_def, Fin.val_castSucc, iF] at hx
                simp only [Fin.val_succ, Fin.val_castSucc, iF] at this; omega
              have hne2 : x.castSucc.succ ≠ i1F.succ := by
                intro h; have := congrArg Fin.val h
                simp only [Fin.lt_def, Fin.val_castSucc, i1F] at hx'
                simp only [Fin.val_succ, Fin.val_castSucc, i1F] at this; omega
              simp only [hx, hx', ↓reduceIte, hsw_eq]
              exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
            · by_cases hx' : x.castSucc < i1F
              · have hx_eq : x.succ = i1F := by
                  apply Fin.ext
                  simp only [Fin.lt_def, Fin.val_castSucc, iF, i1F] at hx hx'
                  simp only [Fin.val_succ, i1F]; omega
                have hx_eq' : x.castSucc = iF := by
                  apply Fin.ext
                  simp only [Fin.lt_def, Fin.val_castSucc, iF, i1F] at hx hx'
                  simp only [Fin.val_castSucc, iF]; omega
                simp only [hx, hx', ↓reduceIte]
                rw [hx_eq, hx_eq']
                exact hsw_i1
              · have hne1 : x.succ.succ ≠ iF.succ := by
                  intro h; have := congrArg Fin.val h
                  simp only [Fin.lt_def, Fin.val_castSucc, iF] at hx
                  simp only [Fin.val_succ, iF] at this; omega
                have hne2 : x.succ.succ ≠ i1F.succ := by
                  intro h; have := congrArg Fin.val h
                  simp only [Fin.lt_def, Fin.val_castSucc, i1F] at hx'
                  simp only [Fin.val_succ, i1F] at this; omega
                simp only [hx, hx', ↓reduceIte, hsw_eq]
                exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          rw [hcomp u, hcomp v]
        rw [hB0, hsub]
        simp only [iF, i1F, pow_succ]; ring
      · rw [Equiv.swap_apply_of_ne_of_ne hki hki1]
        have hk_ne1 : k.succ ≠ iF.succ := fun h => hki (Fin.succ_inj.1 h)
        have hk_ne2 : k.succ ≠ i1F.succ := fun h => hki1 (Fin.succ_inj.1 h)
        have hB0 : B 0 k.succ = A 0 k.succ := by
          simp only [B, Matrix.submatrix_apply, hsw0]
          rw [hsw_eq, Equiv.swap_apply_of_ne_of_ne hk_ne1 hk_ne2]
        let j : ℕ := if k.1 < i then i - 1 else i
        have hki' : k.1 ≠ i := fun h => hki (Fin.ext h)
        have hki1' : k.1 ≠ i + 1 := fun h => hki1 (Fin.ext h)
        have hj : j + 1 < 2 * n := by
          dsimp only [j]; split_ifs <;> omega
        have hsub : B.submatrix (deleteZeroAnd k) (deleteZeroAnd k) =
            (A.submatrix (deleteZeroAnd k) (deleteZeroAnd k)).submatrix
              (adjSwap j hj) (adjSwap j hj) := by
          ext u v
          simp only [B, Matrix.submatrix_apply]
          have hcomp : ∀ x : Fin (2 * n),
              sw (deleteZeroAnd k x) = deleteZeroAnd k (adjSwap j hj x) := by
            intro x
            have hdel_j : deleteZeroAnd k ⟨j, by omega⟩ = iF.succ := by
              apply Fin.ext
              simp only [deleteZeroAnd, Fin.succAbove, Fin.val_succ, iF]
              by_cases hlt : k.1 < i
              · have hj_eq : j = i - 1 := by simp [j, hlt]
                have hc : ¬((⟨j, by omega⟩ : Fin (2 * n)).castSucc < k) := by
                  simp only [Fin.lt_def, Fin.val_castSucc]; omega
                simp only [hc, ↓reduceIte, Fin.val_succ]; omega
              · have hj_eq : j = i := by simp [j, hlt]
                have hc : (⟨j, by omega⟩ : Fin (2 * n)).castSucc < k := by
                  simp only [Fin.lt_def, Fin.val_castSucc]; omega
                simp only [hc, ↓reduceIte, Fin.val_castSucc]; omega
            have hdel_j1 : deleteZeroAnd k ⟨j + 1, hj⟩ = i1F.succ := by
              apply Fin.ext
              simp only [deleteZeroAnd, Fin.succAbove, Fin.val_succ, i1F]
              by_cases hlt : k.1 < i
              · have hj_eq : j = i - 1 := by simp [j, hlt]
                have hc : ¬((⟨j + 1, hj⟩ : Fin (2 * n)).castSucc < k) := by
                  simp only [Fin.lt_def, Fin.val_castSucc]; omega
                simp only [hc, ↓reduceIte, Fin.val_succ]; omega
              · have hj_eq : j = i := by simp [j, hlt]
                have hc : (⟨j + 1, hj⟩ : Fin (2 * n)).castSucc < k := by
                  simp only [Fin.lt_def, Fin.val_castSucc]; omega
                simp only [hc, ↓reduceIte, Fin.val_castSucc]; omega
            by_cases hx1 : x = ⟨j, by omega⟩
            · subst hx1; rw [hdel_j, hsw_i, ← hdel_j1]; simp [adjSwap]
            · by_cases hx2 : x = ⟨j + 1, hj⟩
              · subst hx2; rw [hdel_j1, hsw_i1, ← hdel_j]; simp [adjSwap]
              · have h1 : deleteZeroAnd k x ≠ iF.succ := by
                  rw [← hdel_j]; exact fun h => hx1 ((deleteZeroAnd_strictMono k).injective h)
                have h2 : deleteZeroAnd k x ≠ i1F.succ := by
                  rw [← hdel_j1]; exact fun h => hx2 ((deleteZeroAnd_strictMono k).injective h)
                rw [hsw_eq, Equiv.swap_apply_of_ne_of_ne h1 h2,
                  adjSwap, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
          rw [hcomp u, hcomp v]
        rw [hB0, hsub, pfaffian_swap_adj n (A.submatrix (deleteZeroAnd k) (deleteZeroAnd k))
          (isAlternating_submatrix hA (deleteZeroAnd k)) j hj]
        ring

/-- Any transposition `Equiv.swap a b` (`a ≠ b`) on `Fin m` is a product of an odd number of
adjacent transpositions, hence negates `pfaffian`. -/
theorem pfaffian_swap {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hA : IsAlternating A)
    {a b : Fin (2 * n)} (hab : a ≠ b) :
    pfaffian n (A.submatrix (Equiv.swap a b) (Equiv.swap a b)) = -pfaffian n A := by
  suffices hlt : ∀ (d : ℕ) (a b : Fin (2 * n)), a.1 < b.1 → b.1 - a.1 = d →
      ∀ M : Matrix (Fin (2 * n)) (Fin (2 * n)) R, IsAlternating M →
        pfaffian n (M.submatrix (Equiv.swap a b) (Equiv.swap a b)) = -pfaffian n M by
    rcases lt_or_gt_of_ne hab with h | h
    · exact hlt (b.1 - a.1) a b h rfl A hA
    · rw [Equiv.swap_comm]
      exact hlt (a.1 - b.1) b a h rfl A hA
  intro d
  induction d with
  | zero => intro a b hlt hd; omega
  | succ d ih =>
    intro a b hlt hd M hM
    by_cases hd0 : d = 0
    · subst hd0
      have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hb]
      exact pfaffian_swap_adj n M hM a.1 (by omega)
    · let c : Fin (2 * n) := ⟨a.1 + 1, by omega⟩
      have hsw_eq : Equiv.swap a b =
          Equiv.swap a c * (Equiv.swap c b * Equiv.swap a c) := by
        ext x
        have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [c] at this
        have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [c] at this; omega
        have hab' : a ≠ b := by intro h; subst h; omega
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hab'.symm hbc]
        · by_cases hxb : x = b
          · subst hxb
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab'.symm hbc,
              Equiv.swap_apply_right, Equiv.swap_apply_right]
          · by_cases hxc : x = c
            · subst hxc
              rw [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hac hab', Equiv.swap_apply_left]
            · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
                Equiv.swap_apply_of_ne_of_ne hxa hxc,
                Equiv.swap_apply_of_ne_of_ne hxc hxb,
                Equiv.swap_apply_of_ne_of_ne hxa hxc]
      rw [hsw_eq]
      have hsub1 : M.submatrix (Equiv.swap a c * (Equiv.swap c b * Equiv.swap a c))
          (Equiv.swap a c * (Equiv.swap c b * Equiv.swap a c)) =
          ((M.submatrix (Equiv.swap a c) (Equiv.swap a c)).submatrix
            (Equiv.swap c b) (Equiv.swap c b)).submatrix
            (Equiv.swap a c) (Equiv.swap a c) := by
        ext u v; rfl
      rw [hsub1]
      have h1 := pfaffian_swap_adj n
        ((M.submatrix (Equiv.swap a c) (Equiv.swap a c)).submatrix
          (Equiv.swap c b) (Equiv.swap c b))
        (isAlternating_submatrix (isAlternating_submatrix hM _) _) a.1 (by omega)
      have h2 := ih c b (by simp [c]; omega) (by simp [c]; omega)
        (M.submatrix (Equiv.swap a c) (Equiv.swap a c)) (isAlternating_submatrix hM _)
      have h3 := pfaffian_swap_adj n M hM a.1 (by omega)
      have ha_c : adjSwap a.1 (by omega : a.1 + 1 < 2 * n) = Equiv.swap a c := rfl
      rw [ha_c] at h1 h3
      rw [h1, h2, h3, neg_neg]

/-- Permuting rows and columns of an alternating matrix `A` multiplies `Pf(A)` by `sign σ`. -/
theorem pfaffian_submatrix_perm {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hA : IsAlternating A)
    (σ : Equiv.Perm (Fin (2 * n))) :
    pfaffian n (A.submatrix σ σ) = ((Equiv.Perm.sign σ : ℤ) : R) * pfaffian n A := by
  induction σ using Equiv.Perm.swap_induction_on generalizing A with
  | one => simp
  | swap_mul σ a b hab ih =>
    have hsub : A.submatrix (Equiv.swap a b * σ) (Equiv.swap a b * σ) =
        (A.submatrix (Equiv.swap a b) (Equiv.swap a b)).submatrix σ σ := by
      ext i j; rfl
    rw [hsub, ih (isAlternating_submatrix hA _), pfaffian_swap hA hab, map_mul,
      Equiv.Perm.sign_swap hab]
    simp

/-! ### Lemma `lem:pfaff orthogonal transform`: congruence invariance `Pf(B A Bᵀ) = det(B) Pf(A)` -/

/-- Transvection invariance over a field of characteristic zero:
`Pf(t.toMatrix * A * t.toMatrixᵀ) = Pf(A)` for any transvection `t` and alternating `A`. -/
private theorem pfaffian_transvection_charZero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) K} (hA : IsAlternating A)
    (t : Matrix.TransvectionStruct (Fin (2 * n)) K) :
    pfaffian n (t.toMatrix * A * t.toMatrixᵀ) = pfaffian n A := by
  cases n with
  | zero => simp [pfaffian]
  | succ m =>
    have h1val : (1 : Fin (2 * (m + 1))).1 = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have h01 : (0 : Fin (2 * (m + 1))) ≠ 1 := by
      intro h; have := congrArg Fin.val h; rw [Fin.val_zero, h1val] at this; omega
    -- Conjugate by a permutation `σ` sending `0 ↦ t.i` and `1 ↦ t.j`.
    let σ₁ : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap 0 t.i
    let j' : Fin (2 * (m + 1)) := σ₁.symm t.j
    have hj'0 : j' ≠ 0 := by
      intro h
      have := congrArg σ₁ h
      simp only [j', Equiv.apply_symm_apply, σ₁, Equiv.swap_apply_left] at this
      exact t.hij this.symm
    let σ : Equiv.Perm (Fin (2 * (m + 1))) := σ₁ * Equiv.swap 1 j'
    have hσ0 : σ 0 = t.i := by
      simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm]
      exact Equiv.swap_apply_left 0 t.i
    have hσ1 : σ 1 = t.j := by
      simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left, j',
        Equiv.apply_symm_apply]
    let A' := A.submatrix σ σ
    have hA' : IsAlternating A' := isAlternating_submatrix hA σ
    have hconj : (t.toMatrix * A * t.toMatrixᵀ).submatrix σ σ =
        Matrix.transvection (0 : Fin (2 * (m + 1))) 1 t.c * A' *
          (Matrix.transvection (0 : Fin (2 * (m + 1))) 1 t.c)ᵀ := by
      have hT : t.toMatrix.submatrix σ σ = Matrix.transvection (0 : Fin (2 * (m + 1))) 1 t.c := by
        ext u v
        simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.submatrix_apply,
          Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
        have hu : t.i = σ u ↔ 0 = u := by rw [← hσ0]; exact σ.injective.eq_iff
        have hv : t.j = σ v ↔ 1 = v := by rw [← hσ1]; exact σ.injective.eq_iff
        simp only [σ.injective.eq_iff, hu, hv]
      have hmul_sub : ∀ (X Y : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K),
          (X * Y).submatrix σ σ = X.submatrix σ σ * Y.submatrix σ σ := by
        intro X Y; ext u v
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        exact (Equiv.sum_comp σ (fun k => X (σ u) k * Y k (σ v))).symm
      rw [hmul_sub, hmul_sub, ← Matrix.transpose_submatrix, hT]
    have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    suffices h01_pf : pfaffian (m + 1)
        (Matrix.transvection (0 : Fin (2 * (m + 1))) 1 t.c * A' *
          (Matrix.transvection (0 : Fin (2 * (m + 1))) 1 t.c)ᵀ) = pfaffian (m + 1) A' by
      have hL := pfaffian_submatrix_perm (isAlternating_congruence hA t.toMatrix) σ
      have hR := pfaffian_submatrix_perm hA σ
      rw [hconj, h01_pf, hR] at hL
      exact mul_left_cancel₀ hsign_ne hL.symm
    -- Now prove the `(0, 1)` transvection directly from the row-0 expansion!
    let T01 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
      Matrix.transvection (0 : Fin (2 * (m + 1))) 1 t.c
    let M := T01 * A' * T01ᵀ
    have hT01_apply : ∀ u v : Fin (2 * (m + 1)),
        (T01 * A') u v = if u = 0 then A' 0 v + t.c * A' 1 v else A' u v := by
      intro u v
      have hmul : T01 * A' = A' + Matrix.single (0 : Fin (2 * (m + 1))) 1 t.c * A' := by
        simp only [T01, Matrix.transvection, Matrix.add_mul, Matrix.one_mul]
      rw [hmul, Matrix.add_apply, Matrix.mul_apply]
      by_cases hu : u = 0
      · subst hu; simp only [↓reduceIte]
        congr 1
        rw [Finset.sum_eq_single (1 : Fin (2 * (m + 1)))]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hu, ↓reduceIte]
        have hz : ∑ k : Fin (2 * (m + 1)),
            Matrix.single (0 : Fin (2 * (m + 1))) 1 t.c u k * A' k v = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [Ne.symm hu]
        rw [hz, add_zero]
    have hM_apply : ∀ u v : Fin (2 * (m + 1)),
        M u v = (if u = 0 then A' 0 v + t.c * A' 1 v else A' u v) +
          if v = 0 then t.c * (if u = 0 then A' 0 1 + t.c * A' 1 1 else A' u 1) else 0 := by
      intro u v
      have hmul : M = T01 * A' + (T01 * A') * (Matrix.single (0 : Fin (2 * (m + 1))) 1 t.c)ᵀ := by
        simp only [M, T01, Matrix.transvection, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.mul_add, Matrix.mul_one]
      rw [hmul, Matrix.add_apply, hT01_apply]
      congr 1
      rw [Matrix.mul_apply]
      by_cases hv : v = 0
      · subst hv; simp only [↓reduceIte]
        rw [Finset.sum_eq_single (1 : Fin (2 * (m + 1)))]
        · simp only [Matrix.transpose_apply, Matrix.single_apply, and_self, ↓reduceIte, hT01_apply]
          ring
        · intro k _ hk
          simp [Matrix.transpose_apply, hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [Matrix.transpose_apply, Ne.symm hv]
    -- On `deleteZeroAnd k`, neither index is `0`, so `M` agrees with `A'`!
    have hM_sub : ∀ k : Fin (2 * m + 1),
        M.submatrix (deleteZeroAnd k) (deleteZeroAnd k) =
          A'.submatrix (deleteZeroAnd k) (deleteZeroAnd k) := by
      intro k; ext u v
      simp only [Matrix.submatrix_apply, hM_apply, deleteZeroAnd_ne_zero, ↓reduceIte, add_zero]
    -- Define the duplicate-row alternating matrix `D` with row 0 := row 1, col 0 := col 1.
    let D : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
      Matrix.of fun u v => A' (if u = 0 then 1 else u) (if v = 0 then 1 else v)
    have hD_alt : IsAlternating D := by
      constructor
      · intro u; simp only [D, Matrix.of_apply]; exact hA'.1 _
      · intro u v; simp only [D, Matrix.of_apply]; exact hA'.2 _ _
    have hD_swap : D.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) = D := by
      ext u v
      have hfix : ∀ x : Fin (2 * (m + 1)),
          (if Equiv.swap (0 : Fin (2 * (m + 1))) 1 x = 0 then 1
            else Equiv.swap (0 : Fin (2 * (m + 1))) 1 x) =
          if x = 0 then 1 else x := by
        intro x
        by_cases hx0 : x = 0
        · subst hx0; simp [h01.symm]
        · by_cases hx1 : x = 1
          · subst hx1; simp [h01.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne hx0 hx1, hx0]
      simp [D, hfix]
    have hD_pf0 : pfaffian (m + 1) D = 0 := by
      have hneg := pfaffian_swap_zero_one m D hD_alt
      rw [hD_swap] at hneg
      have h2 : (2 : K) * pfaffian (m + 1) D = 0 := by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.1 hneg
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    -- Expand `pfaffian (m + 1) M = pfaffian (m + 1) A' + t.c * pfaffian (m + 1) D`.
    have hM_pf : pfaffian (m + 1) M = pfaffian (m + 1) A' + t.c * pfaffian (m + 1) D := by
      simp only [pfaffian, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hM0k : M 0 k.succ = A' 0 k.succ + t.c * A' 1 k.succ := by
        simp [hM_apply, Fin.succ_ne_zero]
      have hD0k : D 0 k.succ = A' 1 k.succ := by
        simp [D, Fin.succ_ne_zero]
      have hDsub : D.submatrix (deleteZeroAnd k) (deleteZeroAnd k) =
          A'.submatrix (deleteZeroAnd k) (deleteZeroAnd k) := by
        ext u v
        simp [D, deleteZeroAnd_ne_zero]
      rw [hM0k, hD0k, hM_sub, hDsub]
      ring
    rw [hM_pf, hD_pf0, mul_zero, add_zero]

/-- Congruence identity `Pf(B A Bᵀ) = det(B) Pf(A)` over any field of characteristic zero. -/
private theorem pfaffian_congruence_charZero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) K} (hA : IsAlternating A)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K) :
    pfaffian n (B * A * Bᵀ) = B.det * pfaffian n A := by
  let P : Matrix (Fin (2 * n)) (Fin (2 * n)) K → Prop :=
    fun M => ∀ X : Matrix (Fin (2 * n)) (Fin (2 * n)) K, IsAlternating X →
      pfaffian n (M * X * Mᵀ) = M.det * pfaffian n X
  have hP : P B := by
    apply Matrix.diagonal_transvection_induction P B
    · intro D _ X _
      rw [pfaffian_diagonal, Matrix.det_diagonal]
    · intro t X hX
      rw [pfaffian_transvection_charZero hX t, t.det, one_mul]
    · intro M₁ M₂ hM₁ hM₂ X hX
      have hassoc : (M₁ * M₂) * X * (M₁ * M₂)ᵀ = M₁ * (M₂ * X * M₂ᵀ) * M₁ᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [hassoc, hM₁ _ (isAlternating_congruence hX M₂), hM₂ _ hX, Matrix.det_mul, mul_assoc]
  exact hP A hA

/-- **Lemma `lem:pfaff orthogonal transform`**: Over ANY commutative ring `R` (including
characteristic `2`), for any `2n × 2n` alternating matrix `A` and any `2n × 2n` matrix `B`,
`B * A * Bᵀ` is alternating and `Pf(B * A * Bᵀ) = det(B) * Pf(A)`. -/
theorem pfaffian_congruence {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hA : IsAlternating A)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    pfaffian n (B * A * Bᵀ) = B.det * pfaffian n A := by
  -- Universal polynomial identity over `ℤ[x_{i<j}, b_{i,j}] ↪ FractionRing (...)`.
  let Var := StrictUpper (2 * n) ⊕ (Fin (2 * n) × Fin (2 * n))
  let Rpoly := MvPolynomial Var ℤ
  let A_u : Matrix (Fin (2 * n)) (Fin (2 * n)) Rpoly :=
    (genericSkewMatrix ℤ (2 * n)).map (MvPolynomial.rename Sum.inl).toRingHom
  let B_u : Matrix (Fin (2 * n)) (Fin (2 * n)) Rpoly :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inr (i, j))
  have hA_u : IsAlternating A_u :=
    isAlternating_map (MvPolynomial.rename Sum.inl).toRingHom
      (genericSkewMatrix_isAlternating ℤ (2 * n))
  -- Lift into `K = FractionRing Rpoly` (a field of characteristic zero).
  let K := FractionRing Rpoly
  let ι : Rpoly →+* K := algebraMap Rpoly K
  have hι_inj : Function.Injective ι := IsFractionRing.injective Rpoly K
  have : CharZero K := ⟨fun a b h => by
    apply Nat.cast_injective (R := ℤ)
    apply MvPolynomial.C_injective (σ := Var)
    apply hι_inj
    simpa [ι] using h⟩
  have hK : pfaffian n (ι.mapMatrix B_u * ι.mapMatrix A_u * (ι.mapMatrix B_u)ᵀ) =
      (ι.mapMatrix B_u).det * pfaffian n (ι.mapMatrix A_u) :=
    pfaffian_congruence_charZero (isAlternating_map ι hA_u) (ι.mapMatrix B_u)
  have hpoly : pfaffian n (B_u * A_u * B_uᵀ) = B_u.det * pfaffian n A_u := by
    apply hι_inj
    have hmul_map : ι.mapMatrix (B_u * A_u * B_uᵀ) =
        ι.mapMatrix B_u * ι.mapMatrix A_u * (ι.mapMatrix B_u)ᵀ := by
      ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, map_mul]
    rw [← pfaffian_mapMatrix ι, hmul_map, map_mul, RingHom.map_det, ← pfaffian_mapMatrix ι]
    exact hK
  -- Evaluate at `A` and `B` via `MvPolynomial.eval₂Hom (Int.castRingHom R) ...`.
  let ev : Rpoly →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun p => A p.1.1 p.1.2) (fun q => B q.1 q.2))
  have hev_A : ev.mapMatrix A_u = A := by
    ext i j
    simp only [ev, A_u, Rpoly, RingHom.mapMatrix_apply, Matrix.map_apply, genericSkewMatrix,
      Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, ↓reduceDIte, MvPolynomial.rename_X]
      rw [MvPolynomial.eval₂Hom_X']; rfl
    · simp [hA.1 i]
    · have hnot : ¬i < j := not_lt_of_gt h
      simp only [h, hnot, ↓reduceDIte, map_neg, MvPolynomial.rename_X]
      rw [MvPolynomial.eval₂Hom_X', Sum.elim_inl, ← hA.2 i j]
  have hev_B : ev.mapMatrix B_u = B := by
    ext i j
    simp only [ev, B_u, Rpoly, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [MvPolynomial.eval₂Hom_X']; rfl
  have hres := congrArg ev hpoly
  have hmul_ev : ev.mapMatrix (B_u * A_u * B_uᵀ) =
      ev.mapMatrix B_u * ev.mapMatrix A_u * (ev.mapMatrix B_u)ᵀ := by
    ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, map_mul]
  rw [← pfaffian_mapMatrix ev, hmul_ev, map_mul, RingHom.map_det, ← pfaffian_mapMatrix ev,
    hev_A, hev_B] at hres
  exact hres

/-! ### Fundamental identity `Pf(A)^2 = det(A)` -/

/-- Over any field `K` (of any characteristic), `(pfaffian n A) ^ 2 = A.det` for every alternating
matrix `A`. Proved by induction on `n` via symplectic 2×2 block elimination. -/
private theorem pfaffian_sq_eq_det_field {K : Type*} [Field K] :
    ∀ (n : ℕ) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) K),
      IsAlternating A → (pfaffian n A) ^ 2 = A.det
  | 0, _, _ => by simp [pfaffian]
  | n + 1, A, hA => by
    have h1val : (1 : Fin (2 * (n + 1))).1 = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have h01 : (0 : Fin (2 * (n + 1))) ≠ 1 := by
      intro h; have := congrArg Fin.val h; rw [Fin.val_zero, h1val] at this; omega
    by_cases hrow0 : ∀ k : Fin (2 * n + 1), A 0 k.succ = 0
    · -- Entire row 0 is zero (`A 0 0 = 0` by alternating), so both `Pf` and `det` vanish!
      have hpf0 : pfaffian (n + 1) A = 0 := by
        rw [pfaffian]; exact Finset.sum_eq_zero fun k _ => by simp [hrow0 k]
      have hdet0 : A.det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ?_
        cases j using Fin.cases with
        | zero => exact hA.1 0
        | succ k => exact hrow0 k
      rw [hpf0, hdet0, zero_pow two_ne_zero]
    · push Not at hrow0
      obtain ⟨k₀, hk₀⟩ := hrow0
      -- Swap `1` and `k₀.succ` so `(0, 1)` entry is nonzero!
      let σ : Equiv.Perm (Fin (2 * (n + 1))) := Equiv.swap 1 k₀.succ
      let A₁ := A.submatrix σ σ
      have hA₁ : IsAlternating A₁ := isAlternating_submatrix hA σ
      have hA₁_01 : A₁ 0 1 ≠ 0 := by
        have h0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h01 (Fin.succ_ne_zero k₀).symm
        simpa [A₁, σ, h0] using hk₀
      -- Reduce to `A₁` via `pfaffian_submatrix_perm` and `Matrix.det_submatrix_equiv_self`.
      suffices h1 : (pfaffian (n + 1) A₁) ^ 2 = A₁.det by
        rw [pfaffian_submatrix_perm hA σ, Matrix.det_submatrix_equiv_self σ A] at h1
        have hsq : (((Equiv.Perm.sign σ : ℤ) : K)) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [mul_pow, hsq, one_mul] at h1
        exact h1
      -- Symplectic elimination: let `a := A₁ 0 1 ≠ 0`, and define unit-lower-triangular `L`
      -- killing `A₁ (i+2) 0` and `A₁ (i+2) 1`.
      let a : K := A₁ 0 1
      have ha0 : a ≠ 0 := hA₁_01
      let L : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) K :=
        Matrix.of fun i j =>
          if i = j then 1
          else if i.1 ≥ 2 ∧ j = 0 then -(A₁ i 1 * a⁻¹)
          else if i.1 ≥ 2 ∧ j = 1 then A₁ i 0 * a⁻¹
          else 0
      have hL_tri : L.IsLowerTriangular := by
        intro i j hij
        have hij' : i.1 < j.1 := Fin.lt_def.1 hij
        have hne : i ≠ j := ne_of_lt hij
        simp only [L, Matrix.of_apply, hne, ↓reduceIte]
        have h1 : ¬(i.1 ≥ 2 ∧ j = 0) := by
          rintro ⟨hge, rfl⟩; simp only [Fin.val_zero] at hij'; omega
        have h2 : ¬(i.1 ≥ 2 ∧ j = 1) := by
          rintro ⟨hge, rfl⟩; omega
        simp [h1, h2]
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular L hL_tri]
        exact Finset.prod_eq_one fun i _ => by simp [L]
      let M := L * A₁ * Lᵀ
      have hM_alt : IsAlternating M := isAlternating_congruence hA₁ L
      have hL_row0 : ∀ k, L 0 k = if k = 0 then 1 else 0 := fun k => by
        by_cases hk : k = 0
        · subst hk; simp [L]
        · have hne : (0 : Fin (2 * (n + 1))) ≠ k := Ne.symm hk
          simp [L, hne, hk]
      have hL_row1 : ∀ k, L 1 k = if k = 1 then 1 else 0 := fun k => by
        by_cases hk : k = 1
        · subst hk; simp [L]
        · have hne : (1 : Fin (2 * (n + 1))) ≠ k := Ne.symm hk
          have hnot2 : ¬(2 ≤ (1 : Fin (2 * (n + 1))).1) := by omega
          simp only [L, Matrix.of_apply, hne, hk, hnot2, ge_iff_le, false_and, ↓reduceIte]
      have hLA0 : ∀ j, (L * A₁) 0 j = A₁ 0 j := fun j => by
        rw [Matrix.mul_apply, Finset.sum_eq_single 0]
        · simp [hL_row0]
        · intro k _ hk; simp [hL_row0 k, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hLA1 : ∀ j, (L * A₁) 1 j = A₁ 1 j := fun j => by
        rw [Matrix.mul_apply, Finset.sum_eq_single 1]
        · simp [hL_row1]
        · intro k _ hk; simp [hL_row1 k, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hM01 : M 0 1 = a := by
        simp only [M, Matrix.mul_apply, Matrix.transpose_apply, hLA0, hL_row1]
        rw [Finset.sum_eq_single 1]
        · simp [a]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hM0_ge2 : ∀ j : Fin (2 * (n + 1)), 2 ≤ j.1 → M 0 j = 0 := by
        intro j hj
        simp only [M, Matrix.mul_apply, Matrix.transpose_apply, hLA0]
        have h0j : (0 : Fin (2 * (n + 1))) ≠ j := by
          intro h; subst h; simp only [Fin.val_zero] at hj; omega
        have h1j : (1 : Fin (2 * (n + 1))) ≠ j := by intro h; subst h; omega
        have hsum : (∑ k : Fin (2 * (n + 1)), A₁ 0 k * L j k) =
            A₁ 0 0 * L j 0 + A₁ 0 1 * L j 1 + A₁ 0 j * L j j := by
          rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, j} : Finset (Fin (2 * (n + 1)))))]
          · rw [Finset.sum_insert (by simp [h01, h0j]), Finset.sum_insert (by simp [h1j]),
              Finset.sum_singleton]; ring
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have hL0 : L j k = 0 := by
              simp [L, Ne.symm hk.2.2, hk.1, hk.2.1]
            rw [hL0, mul_zero]
        rw [hsum, hA₁.1 0, zero_mul, zero_add]
        have hLj1 : L j 1 = A₁ j 0 * a⁻¹ := by
          simp [L, h1j.symm, h01.symm, hj]
        have hLjj : L j j = 1 := by simp [L]
        rw [hLj1, hLjj, mul_one, hA₁.2 j 0]
        change a * (-A₁ 0 j * a⁻¹) + A₁ 0 j = 0
        field_simp [ha0]
        ring
      have hM1_ge2 : ∀ j : Fin (2 * (n + 1)), 2 ≤ j.1 → M 1 j = 0 := by
        intro j hj
        simp only [M, Matrix.mul_apply, Matrix.transpose_apply, hLA1]
        have h0j : (0 : Fin (2 * (n + 1))) ≠ j := by
          intro h; subst h; simp only [Fin.val_zero] at hj; omega
        have h1j : (1 : Fin (2 * (n + 1))) ≠ j := by intro h; subst h; omega
        have hsum : (∑ k : Fin (2 * (n + 1)), A₁ 1 k * L j k) =
            A₁ 1 0 * L j 0 + A₁ 1 1 * L j 1 + A₁ 1 j * L j j := by
          rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, j} : Finset (Fin (2 * (n + 1)))))]
          · rw [Finset.sum_insert (by simp [h01, h0j]), Finset.sum_insert (by simp [h1j]),
              Finset.sum_singleton]; ring
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have hL0 : L j k = 0 := by
              simp [L, Ne.symm hk.2.2, hk.1, hk.2.1]
            rw [hL0, mul_zero]
        rw [hsum, hA₁.1 1, zero_mul, add_zero]
        have hLj0 : L j 0 = -(A₁ j 1 * a⁻¹) := by
          simp [L, h0j.symm, hj]
        have hLjj : L j j = 1 := by simp [L]
        rw [hLj0, hLjj, mul_one, hA₁.2 1 0, hA₁.2 j 1]
        change -a * -(-A₁ 1 j * a⁻¹) + A₁ 1 j = 0
        field_simp [ha0]
        ring
      let M' : Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
        M.submatrix (deleteZeroAnd 0) (deleteZeroAnd 0)
      have hM_pf : pfaffian (n + 1) M = a * pfaffian n M' := by
        rw [pfaffian, Finset.sum_eq_single (0 : Fin (2 * n + 1))]
        · simp [hM01, M']
        · intro k _ hk
          have hk2 : 2 ≤ k.succ.1 := by
            have : k.1 ≠ 0 := fun h => hk (Fin.ext h)
            simp only [Fin.val_succ]; omega
          simp [hM0_ge2 k.succ hk2]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hM_det : M.det = a ^ 2 * M'.det := by
        have hdet1 : M.det = ∑ j : Fin (2 * (n + 1)),
            (-1 : K) ^ j.1 * M 0 j * (M.submatrix Fin.succ j.succAbove).det :=
          Matrix.det_succ_row_zero M
        rw [hdet1, Finset.sum_eq_single (1 : Fin (2 * (n + 1)))]
        · have hdet2 : (M.submatrix Fin.succ (1 : Fin (2 * (n + 1))).succAbove).det =
              ∑ j : Fin (2 * n + 1), (-1 : K) ^ j.1 *
                (M.submatrix Fin.succ (1 : Fin (2 * (n + 1))).succAbove) 0 j *
                ((M.submatrix Fin.succ (1 : Fin (2 * (n + 1))).succAbove).submatrix
                  Fin.succ j.succAbove).det :=
            Matrix.det_succ_row_zero _
          rw [hdet2, Finset.sum_eq_single (0 : Fin (2 * n + 1))]
          · have hM10 : M 1 0 = -a := by rw [hM_alt.2 1 0, hM01]
            have hsub_eq : (M.submatrix Fin.succ (1 : Fin (2 * (n + 1))).succAbove).submatrix
                Fin.succ (0 : Fin (2 * n + 1)).succAbove = M' := by
              ext u v
              simp only [Matrix.submatrix_apply, M', deleteZeroAnd]
              congr 1
            have h10 : (1 : Fin (2 * (n + 1))).succAbove 0 = 0 := by
              ext; simp [Fin.succAbove]
            simp only [Matrix.submatrix_apply, h1val, Fin.val_zero, pow_one, pow_zero,
              Fin.succ_zero_eq_one, h10, hM01, hM10, hsub_eq]
            ring
          · intro j _ hj
            have hgt : 2 ≤ ((1 : Fin (2 * (n + 1))).succAbove j).1 := by
              have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
              simp only [Fin.succAbove]
              split_ifs with hlt
              · exfalso
                have hlt' : j.1 < (1 : Fin (2 * (n + 1))).1 := Fin.lt_def.1 hlt
                omega
              · simp only [Fin.val_succ]; omega
            simp [Matrix.submatrix_apply, Fin.succ_zero_eq_one, hM1_ge2 _ hgt]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj
          by_cases hj0 : j = 0
          · subst hj0; simp [hM_alt.1 0]
          · have hj2 : 2 ≤ j.1 := by
              have h0 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
              have h1 : j.1 ≠ 1 := fun h => hj (Fin.ext (by rw [h, h1val]))
              omega
            simp [hM0_ge2 j hj2]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Combine via `pfaffian_congruence` and `det_mul` + IH!
      have hpf_eq : pfaffian (n + 1) M = pfaffian (n + 1) A₁ := by
        rw [pfaffian_congruence hA₁ L, hL_det, one_mul]
      have hdet_eq : M.det = A₁.det := by
        simp only [M, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one]
      rw [← hpf_eq, ← hdet_eq, hM_pf, hM_det, mul_pow,
        pfaffian_sq_eq_det_field n M' (isAlternating_submatrix hM_alt _)]

/-- Over EVERY commutative ring `R` (including characteristic `2`), `(Pf(A)) ^ 2 = det(A)` for
every `2n × 2n` alternating matrix `A`. -/
theorem pfaffian_sq_eq_det {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hA : IsAlternating A) :
    (pfaffian n A) ^ 2 = A.det := by
  let Rpoly := MvPolynomial (StrictUpper (2 * n)) ℤ
  let A_u := genericSkewMatrix ℤ (2 * n)
  let K := FractionRing Rpoly
  let ι : Rpoly →+* K := algebraMap Rpoly K
  have hι_inj : Function.Injective ι := IsFractionRing.injective Rpoly K
  have hK : (pfaffian n (ι.mapMatrix A_u)) ^ 2 = (ι.mapMatrix A_u).det :=
    pfaffian_sq_eq_det_field n (ι.mapMatrix A_u)
      (isAlternating_map ι (genericSkewMatrix_isAlternating ℤ (2 * n)))
  have hpoly : (pfaffian n A_u) ^ 2 = A_u.det := by
    apply hι_inj
    rw [map_pow, ← pfaffian_mapMatrix ι, RingHom.map_det]
    exact hK
  let ev : Rpoly →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : StrictUpper (2 * n) => A p.1.1 p.1.2)
  have hres := congrArg ev hpoly
  rw [map_pow, ← pfaffian_mapMatrix ev, RingHom.map_det,
    mapMatrix_eval_genericSkewMatrix hA] at hres
  exact hres

end Papers.arxiv_2112_00792
