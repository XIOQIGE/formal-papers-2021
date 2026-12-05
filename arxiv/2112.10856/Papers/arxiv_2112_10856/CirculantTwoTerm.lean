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
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circulant Shift Algebra and Two-Term Circulant Pseudoinverses

Formalization of the first half of Section 4 ("Moore--Penrose inverse of circulant matrices") from
Patricia Mariela Morillas, "Expressions and characterizations for the Moore--Penrose inverse"
(`arXiv:2112.10856`, `main.tex`, lines 960--1132). All theorems
hold under standard Lean axioms. (The Fourier diagonalization, sum theorem, Erratum 2, and
remaining Section 4 results live in `Papers/arxiv_2112_10856/Circulant.lean`.)

## Main declarations

* Shift matrix, reversal, and product identity (`main.tex:980-993`):
  `circShift`, `circRho`, `rowCirculant_transpose_eq_circRho`, `rowCirculant_conjTranspose_eq`,
  `rowCirculant_mul`, `rowCirculant_circRho_mulVec`, `rowCirculant_mul_split`, `circShift_pow`,
  `circShift_inv_eq_transpose`, `circShift_mem_unitaryGroup`,
  `rowCirculant_eq_sum_smul_circShift_pow`.
* Reverse-order law and reduction (`R MPI rol`, `main.tex:994-1022`):
  `ker_circShift_pow_mul_rowCirculant`, `pinv_circShift_pow_mul_rowCirculant`,
  `pinv_circShift_pow_add_smul`, `pinv_smul_one_add_smul_circShift_pow_sub_one`.
* Rank-1 perturbation inverses (`L circ 2,0,1, ...,1`, `main.tex:1027-1076`):
  `circAlt`, `circTwoZeroAltW`, `isUnit_circOneOne_add_alt`, `inv_circOneOne_add_alt`,
  `isUnit_circOneNegOne_add_allOnes`, `inv_circOneNegOne_add_allOnes`.
* Two-term circulants and Erratum 1 (`P MPI circulant dos`, `main.tex:1083-1132`):
  `not_isUnit_smul_one_add_smul_circShift_iff`, `ker_smul_one_add_smul_circShift_of_even`,
  `ker_smul_one_add_smul_circShift_of_neg`, `pinv_smul_one_add_smul_circShift_of_even`,
  `pinv_smul_one_add_smul_circShift_of_neg`, `pinv_sub_shift_eq_rowCirculant_arith`,
  `refuted_circulant_sub_shift_pinv_eq_two_sub_n`.
-/

public section

namespace Papers.arxiv_2112_10856

open scoped BigOperators ComplexOrder Matrix

section CirculantAlgebra

/-- The `n × n` forward cyclic shift matrix `Π = rowCirculant (0, 1, 0, ..., 0)` over `R`. -/
def circShift (R : Type*) (n : ℕ) [Semiring R] [NeZero n] : Matrix (Fin n) (Fin n) R :=
  Matrix.rowCirculant (Pi.single 1 (1 : R))

theorem circShift_def (R : Type*) (n : ℕ) [Semiring R] [NeZero n] :
    circShift R n = Matrix.rowCirculant (Pi.single 1 (1 : R)) := by rfl

@[simp, grind =]
theorem circShift_apply {R : Type*} {n : ℕ} [Semiring R] [NeZero n] (i j : Fin n) :
    circShift R n i j = if j - i = 1 then (1 : R) else 0 := by
  rw [circShift_def, Matrix.rowCirculant_apply, Pi.single_apply, eq_comm]

/-- Reversal operator `ρ` on `Fin n → R`: `(circRho c) k = c (-k)` (matching `ρ(c)(1) = c(1)`
and `ρ(c)(k) = c(n - k + 2)` for `2 ≤ k ≤ n` in 1-based indexing). -/
def circRho {R : Type*} {n : ℕ} (c : Fin n → R) : Fin n → R := fun k ↦ c (-k)

theorem circRho_def {R : Type*} {n : ℕ} (c : Fin n → R) :
    circRho c = fun k ↦ c (-k) := by rfl

@[simp, grind =]
theorem circRho_apply {R : Type*} {n : ℕ} (c : Fin n → R) (k : Fin n) :
    circRho c k = c (-k) := by rfl

@[simp]
theorem circRho_circRho {R : Type*} {n : ℕ} (c : Fin n → R) : circRho (circRho c) = c := by
  cases n with
  | zero => ext k; exact Fin.elim0 k
  | succ m => ext k; simp

/-- Transpose of a row-circulant matrix (`main.tex:983-985`):
`(rowCirculant c)ᵀ = rowCirculant (circRho c)`. -/
theorem rowCirculant_transpose_eq_circRho {R : Type*} {n : ℕ} (c : Fin n → R) :
    (Matrix.rowCirculant c)ᵀ = Matrix.rowCirculant (circRho c) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m => ext i j; simp [circRho_apply, neg_sub]

/-- Conjugate transpose of a row-circulant matrix over a star ring:
`(rowCirculant c)ᴴ = rowCirculant (fun k ↦ star (circRho c k))`. -/
theorem rowCirculant_conjTranspose_eq {R : Type*} [Star R] {n : ℕ} (c : Fin n → R) :
    (Matrix.rowCirculant c)ᴴ = Matrix.rowCirculant (fun k ↦ star (circRho c k)) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m => ext i j; simp [circRho_apply, neg_sub]

/-- Explicit convolution formula for the product of two row-circulant matrices
(`E producto de circulantes`, `main.tex:987-992`). -/
theorem rowCirculant_mul {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ} (a b : Fin n → R) :
    Matrix.rowCirculant a * Matrix.rowCirculant b =
      Matrix.rowCirculant (fun l ↦ ∑ k : Fin n, a k * b (l - k)) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i j
    simp only [Matrix.mul_apply, Matrix.rowCirculant_apply]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun m ↦ ?_
    simp [sub_sub_sub_cancel_right]

/-- Vector-action form of the row-circulant product (`main.tex:992`):
`(fun l ↦ ∑ k : Fin n, a k * b (l - k)) = rowCirculant (circRho a) *ᵥ b`. -/
theorem rowCirculant_circRho_mulVec {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (a b : Fin n → R) :
    Matrix.rowCirculant (circRho a) *ᵥ b = fun l ↦ ∑ k : Fin n, a k * b (l - k) := by
  cases n with
  | zero => ext l; exact Fin.elim0 l
  | succ m =>
    ext l
    simp only [Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, circRho_apply, neg_sub]
    refine (Fintype.sum_equiv (Equiv.subLeft l) _ _ fun k ↦ ?_).symm
    simp

/-- Split-sum coordinate form of `E producto de circulantes` (`main.tex:991`), splitting `Fin n`
into `k ≤ l` and `l < k`. -/
theorem rowCirculant_mul_split {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ} (a b : Fin n → R)
    (l : Fin n) :
    (∑ k : Fin n, a k * b (l - k)) =
      (∑ k : {k : Fin n // k ≤ l},
        a k.1 * b ⟨(l : ℕ) - (k.1 : ℕ), Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) +
      (∑ k : {k : Fin n // l < k},
        a k.1 * b ⟨n + (l : ℕ) - (k.1 : ℕ), by
          have := k.1.isLt; have : (l : ℕ) < (k.1 : ℕ) := k.2; omega⟩) := by
  classical
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (· ≤ l)
    (fun k ↦ a k * b (l - k))).symm
  rw [hpart]
  congr 1
  · refine (Finset.sum_bij (fun (k : {k : Fin n // k ≤ l}) _ ↦ k.1)
      (fun k _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      fun k _ ↦ ?_).symm
    congr 2; ext; exact (Fin.coe_sub_iff_le.mpr k.2).symm
  · refine (Finset.sum_bij (fun (k : {k : Fin n // l < k}) _ ↦ k.1)
      (fun k _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_le.mpr k.2⟩))
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, lt_of_not_ge (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      fun k _ ↦ ?_).symm
    congr 2; ext
    have hlt := Fin.coe_sub_iff_lt.mpr k.2
    have := k.1.isLt
    have := (k.2 : (l : ℕ) < (k.1 : ℕ))
    rw [hlt]

/-- Powers of the shift matrix `circShift R n`:
`circShift R n ^ k = rowCirculant (Pi.single (Fin.ofNat n k) 1)`. -/
theorem circShift_pow {R : Type*} {n : ℕ} [Semiring R] [NeZero n] (k : ℕ) :
    circShift R n ^ k = Matrix.rowCirculant (Pi.single (Fin.ofNat n k) (1 : R)) := by
  induction k with
  | zero =>
    have h0 : Fin.ofNat n 0 = 0 := by ext; simp [Fin.ofNat]
    rw [pow_zero, h0, Matrix.rowCirculant_single_one]
  | succ k ih =>
    rw [pow_succ, ih, circShift_def, rowCirculant_mul]
    congr 1; ext l
    rw [Finset.sum_eq_single (Fin.ofNat n k)]
    · rw [Pi.single_eq_same, one_mul, Pi.single_apply, Pi.single_apply]
      have hsucc : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
        ext; simp [Fin.val_add, Fin.ofNat, Nat.add_mod_mod]
      have heq : (l - Fin.ofNat n k = 1) ↔ (Fin.ofNat n (k + 1) = l) := by
        rw [hsucc]
        constructor <;> intro h <;> [rw [← h, add_sub_cancel]; rw [← h, add_sub_cancel_left]]
      simp only [heq, eq_comm]
    · intro m _ hm; rw [Pi.single_eq_of_ne hm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem circShift_pow_card {R : Type*} (n : ℕ) [Semiring R] [NeZero n] :
    circShift R n ^ n = 1 := by
  rw [circShift_pow]
  have h0 : Fin.ofNat n n = 0 := by ext; simp [Fin.ofNat]
  rw [h0, Matrix.rowCirculant_single_one]

theorem circShift_pow_mod {R : Type*} (n : ℕ) [Semiring R] [NeZero n] (k : ℕ) :
    circShift R n ^ k = circShift R n ^ (k % n) := by
  conv_lhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, circShift_pow_card, one_pow, one_mul]

/-- Transpose of `circShift R n` equals `circShift R n ^ (n - 1)` (`main.tex:981`). -/
theorem circShift_transpose_eq_pow {R : Type*} (n : ℕ) [Semiring R] [NeZero n] :
    (circShift R n)ᵀ = circShift R n ^ (n - 1) := by
  conv_lhs => rw [circShift_def, rowCirculant_transpose_eq_circRho]
  rw [circShift_pow]
  congr 1; ext l
  have hneg : (-1 : Fin n) = Fin.ofNat n (n - 1) := by
    have hn : 1 ≤ n := NeZero.pos n
    refine (eq_neg_of_add_eq_zero_left ?_).symm
    ext; simp [Fin.val_add, Fin.ofNat, Nat.sub_add_cancel hn]
  rw [← hneg]
  simp only [circRho_apply, Pi.single_apply, neg_eq_iff_eq_neg]

/-- Conjugate transpose of `circShift R n` equals `circShift R n ^ (n - 1)`. -/
theorem circShift_conjTranspose_eq_pow {R : Type*} (n : ℕ) [Semiring R] [StarRing R] [NeZero n] :
    (circShift R n)ᴴ = circShift R n ^ (n - 1) := by
  rw [← circShift_transpose_eq_pow]
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, circShift_apply]
  split_ifs <;> simp

theorem circShift_mul_transpose {R : Type*} (n : ℕ) [Semiring R] [NeZero n] :
    circShift R n * (circShift R n)ᵀ = 1 := by
  rw [circShift_transpose_eq_pow, ← pow_succ', Nat.sub_add_cancel (NeZero.pos n),
    circShift_pow_card]

theorem circShift_transpose_mul {R : Type*} (n : ℕ) [Semiring R] [NeZero n] :
    (circShift R n)ᵀ * circShift R n = 1 := by
  rw [circShift_transpose_eq_pow, ← pow_succ, Nat.sub_add_cancel (NeZero.pos n),
    circShift_pow_card]

theorem isUnit_circShift (R : Type*) (n : ℕ) [Semiring R] [NeZero n] :
    IsUnit (circShift R n) :=
  ⟨⟨circShift R n, (circShift R n)ᵀ, circShift_mul_transpose n, circShift_transpose_mul n⟩, rfl⟩

theorem circShift_inv_eq_transpose {R : Type*} (n : ℕ) [CommRing R] [NeZero n] :
    (circShift R n)⁻¹ = (circShift R n)ᵀ :=
  Matrix.inv_eq_right_inv (circShift_mul_transpose n)

theorem circShift_mem_unitaryGroup {R : Type*} (n : ℕ) [CommRing R] [StarRing R] [NeZero n] :
    circShift R n ∈ Matrix.unitaryGroup (Fin n) R := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    circShift_conjTranspose_eq_pow, ← circShift_transpose_eq_pow]
  exact circShift_mul_transpose n

/-- Decomposition of any row-circulant matrix in the shift basis (`main.tex:982`):
`rowCirculant c = ∑ k : Fin n, c k • circShift R n ^ (k : ℕ)`. -/
theorem rowCirculant_eq_sum_smul_circShift_pow {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (c : Fin n → R) :
    Matrix.rowCirculant c = ∑ k : Fin n, c k • circShift R n ^ (k : ℕ) := by
  ext i j
  have hcast : ∀ k : Fin n, Fin.ofNat n (k : ℕ) = k := fun k ↦
    Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt k.isLt])
  simp only [Matrix.rowCirculant_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    circShift_pow]
  simp_rw [hcast, Pi.single_apply]
  rw [Finset.sum_eq_single (j - i)]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

end CirculantAlgebra

section ReverseOrderLaw

/-- Left-multiplying a row-circulant matrix by `circShift ℂ n ^ l` preserves the kernel
(`R MPI rol`, `main.tex:995-996`). -/
theorem ker_circShift_pow_mul_rowCirculant {n : ℕ} [NeZero n] (c : Fin n → ℂ) (l : ℕ) :
    LinearMap.ker ((circShift ℂ n ^ l * Matrix.rowCirculant c).mulVecLin) =
      LinearMap.ker (Matrix.rowCirculant c).mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  constructor
  · intro hx
    have hunit : IsUnit (circShift ℂ n ^ l) := (isUnit_circShift ℂ n).pow l
    have hmul := congrArg ((↑hunit.unit⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ ·) hx
    rwa [Matrix.mulVec_mulVec, hunit.val_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  · intro hx; rw [hx, Matrix.mulVec_zero]

/-- Reverse-order law for `circShift ℂ n ^ l * rowCirculant c` (`R MPI rol`, `main.tex:996-999`):
`(Π^l C)† = C† Π^{n - l % n}` for all `l : ℕ` (matching `Π^{n - l}` for `0 ≤ l ≤ n - 1`). -/
theorem pinv_circShift_pow_mul_rowCirculant {n : ℕ} [NeZero n] (c : Fin n → ℂ) (l : ℕ) :
    (circShift ℂ n ^ l * Matrix.rowCirculant c).pinv =
      (Matrix.rowCirculant c).pinv * circShift ℂ n ^ (n - l % n) := by
  let U : Matrix.unitaryGroup (Fin n) ℂ := ⟨circShift ℂ n, circShift_mem_unitaryGroup n⟩ ^ l
  have hUval : (U : Matrix (Fin n) (Fin n) ℂ) = circShift ℂ n ^ l := by
    simp [U]
  have hUunit : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp U.2).1
  have hUinv : (circShift ℂ n ^ l) * circShift ℂ n ^ (n - l % n) = 1 := by
    have hmodlt : l % n < n := Nat.mod_lt l (NeZero.pos n)
    rw [circShift_pow_mod, ← pow_add, Nat.add_sub_of_le hmodlt.le, circShift_pow_card]
  have hUadj : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = circShift ℂ n ^ (n - l % n) := by
    calc (U : Matrix (Fin n) (Fin n) ℂ)ᴴ
        = (U : Matrix (Fin n) (Fin n) ℂ)ᴴ *
            ((circShift ℂ n ^ l) * circShift ℂ n ^ (n - l % n)) := by rw [hUinv, Matrix.mul_one]
      _ = ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ)) *
            circShift ℂ n ^ (n - l % n) := by rw [hUval, Matrix.mul_assoc]
      _ = circShift ℂ n ^ (n - l % n) := by rw [hUunit, Matrix.one_mul]
  have h := Matrix.pinv_unitaryGroup_conj U 1 (Matrix.rowCirculant c)
  simp only [OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.one_mul] at h
  rw [hUadj, hUval] at h
  exact h

theorem pinv_circShift_pow_mul_rowCirculant_lt {n : ℕ} [NeZero n] (c : Fin n → ℂ) {l : ℕ}
    (hl : l < n) :
    (circShift ℂ n ^ l * Matrix.rowCirculant c).pinv =
      (Matrix.rowCirculant c).pinv * circShift ℂ n ^ (n - l) := by
  rw [pinv_circShift_pow_mul_rowCirculant, Nat.mod_eq_of_lt hl]

/-- Reduction of `α Π^{k-1} + β Π^k` (`1 ≤ k < n`) to `Π^{k-1} (α I + β Π)`
(`main.tex:1016-1019`). -/
theorem circShift_pow_add_smul_eq {n : ℕ} [NeZero n] (α β : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    α • circShift ℂ n ^ (k - 1) + β • circShift ℂ n ^ k =
      circShift ℂ n ^ (k - 1) * (α • (1 : Matrix (Fin n) (Fin n) ℂ) + β • circShift ℂ n) := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, ← pow_succ,
    Nat.sub_add_cancel hk]

private lemma smul_one_add_smul_circShift_eq_rowCirculant {n : ℕ} [NeZero n] (α β : ℂ) :
    α • (1 : Matrix (Fin n) (Fin n) ℂ) + β • circShift ℂ n =
      Matrix.rowCirculant (Pi.single 0 α + Pi.single 1 β) := by
  rw [← Matrix.rowCirculant_single_one (R := ℂ) (n := n), circShift_def,
    ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_add]
  congr 1; ext j; simp [Pi.single_apply]

/-- Reduction of the Moore--Penrose inverse of `α Π^{k-1} + β Π^k` (`1 ≤ k < n`) via `R MPI rol`
(`main.tex:1016-1022`). -/
theorem pinv_circShift_pow_add_smul {n : ℕ} [NeZero n] (α β : ℂ) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) :
    (α • circShift ℂ n ^ (k - 1) + β • circShift ℂ n ^ k).pinv =
      (α • (1 : Matrix (Fin n) (Fin n) ℂ) + β • circShift ℂ n).pinv *
        circShift ℂ n ^ (n - (k - 1)) := by
  rw [circShift_pow_add_smul_eq α β hk, smul_one_add_smul_circShift_eq_rowCirculant,
    pinv_circShift_pow_mul_rowCirculant_lt _ (by omega)]

/-- Reduction of `α I + β Π^{n-1}` to `Π^{n-1} (β I + α Π)` (`main.tex:1019-1022`). -/
theorem smul_one_add_smul_circShift_pow_sub_one_eq {n : ℕ} [NeZero n] (α β : ℂ) :
    α • (1 : Matrix (Fin n) (Fin n) ℂ) + β • circShift ℂ n ^ (n - 1) =
      circShift ℂ n ^ (n - 1) * (β • (1 : Matrix (Fin n) (Fin n) ℂ) + α • circShift ℂ n) := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, ← pow_succ,
    Nat.sub_add_cancel (NeZero.pos n), circShift_pow_card, add_comm]

/-- Reduction of `(α I + β Π^{n-1})†` to `(β I + α Π)† Π` (`main.tex:1019-1022`). -/
theorem pinv_smul_one_add_smul_circShift_pow_sub_one {n : ℕ} [NeZero n] (α β : ℂ) :
    (α • (1 : Matrix (Fin n) (Fin n) ℂ) + β • circShift ℂ n ^ (n - 1)).pinv =
      (β • (1 : Matrix (Fin n) (Fin n) ℂ) + α • circShift ℂ n).pinv * circShift ℂ n := by
  rw [smul_one_add_smul_circShift_pow_sub_one_eq, smul_one_add_smul_circShift_eq_rowCirculant,
    pinv_circShift_pow_mul_rowCirculant_lt _ (by have := NeZero.pos n; omega),
    show n - (n - 1) = 1 by have := NeZero.pos n; omega, pow_one]

end ReverseOrderLaw

section CirculantTwoZeroAlt

/-- Alternating vector `(1, -1, 1, -1, ...)` of length `n` over `ℝ`. -/
def circAlt (n : ℕ) : Fin n → ℝ := fun k ↦ (-1 : ℝ) ^ (k : ℕ)

theorem circAlt_def (n : ℕ) : circAlt n = fun k : Fin n ↦ (-1 : ℝ) ^ (k : ℕ) := by rfl

@[simp, grind =]
theorem circAlt_apply (n : ℕ) (k : Fin n) : circAlt n k = (-1 : ℝ) ^ (k : ℕ) := by rfl

/-- Explicit vector `w` from `L circ 2,0,1, ...,1` (i) (`main.tex:1032-1033`):
`w(k) = (-1)^k (n^2 - (2k + 1) n + 2)` in 0-based indexing. -/
def circTwoZeroAltW (n : ℕ) : Fin n → ℝ :=
  fun k ↦ (-1 : ℝ) ^ (k : ℕ) * ((n : ℝ) ^ 2 - (2 * (k : ℝ) + 1) * (n : ℝ) + 2)

theorem circTwoZeroAltW_def (n : ℕ) :
    circTwoZeroAltW n =
      fun k : Fin n ↦ (-1 : ℝ) ^ (k : ℕ) * ((n : ℝ) ^ 2 - (2 * (k : ℝ) + 1) * (n : ℝ) + 2) := by
  rfl

@[simp, grind =]
theorem circTwoZeroAltW_apply (n : ℕ) (k : Fin n) :
    circTwoZeroAltW n k =
      (-1 : ℝ) ^ (k : ℕ) * ((n : ℝ) ^ 2 - (2 * (k : ℝ) + 1) * (n : ℝ) + 2) := by rfl

private lemma neg_one_pow_sub_of_even {R : Type*} [CommRing R] {n : ℕ} (hn : Even n)
    (i j : Fin n) :
    (-1 : R) ^ ((j - i : Fin n) : ℕ) = (-1 : R) ^ (j : ℕ) * (-1 : R) ^ (i : ℕ) := by
  have hsq : ∀ m : ℕ, (-1 : R) ^ (2 * m) = 1 := fun m ↦ by rw [pow_mul]; simp
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · rw [Fin.coe_sub_iff_le.mpr hij]
    have hmul : (-1 : R) ^ ((j : ℕ) - (i : ℕ)) * (-1 : R) ^ (2 * (i : ℕ)) =
        (-1 : R) ^ (j : ℕ) * (-1 : R) ^ (i : ℕ) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    simpa [hsq (i : ℕ)] using hmul
  · have hji : (j : ℕ) < (i : ℕ) := Nat.lt_of_not_le hij
    rw [Fin.coe_sub_iff_lt.mpr hji]
    obtain ⟨m, rfl⟩ := hn
    have hmul : (-1 : R) ^ (m + m + (j : ℕ) - (i : ℕ)) * (-1 : R) ^ (2 * (i : ℕ)) =
        (-1 : R) ^ (j : ℕ) * (-1 : R) ^ (i : ℕ) := by
      rw [← pow_add, ← pow_add]
      have hsub : m + m + (j : ℕ) - (i : ℕ) + 2 * (i : ℕ) = 2 * m + ((j : ℕ) + (i : ℕ)) := by
        have := i.isLt
        omega
      rw [hsub, pow_add, hsq m, one_mul]
    simpa [hsq (i : ℕ)] using hmul

theorem circAlt_vecMulVec_self {n : ℕ} (hn : Even n) :
    Matrix.vecMulVec (circAlt n) (circAlt n) = Matrix.rowCirculant (circAlt n) := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.rowCirculant_apply, circAlt_apply]
  rw [neg_one_pow_sub_of_even (R := ℝ) hn i j, mul_comm]

private lemma sum_range_two_mul_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at hval

theorem circOneOne_eq_one_add_circShift {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    Matrix.rowCirculant (fun k : Fin n ↦ if k = 0 ∨ k = 1 then (1 : ℝ) else 0) =
      1 + circShift ℝ n := by
  rw [← Matrix.rowCirculant_single_one, circShift_def, ← Matrix.rowCirculant_add]
  congr 1; ext k
  have h10 : (1 : Fin n) ≠ 0 := fin_one_ne_zero hn2
  by_cases hk0 : k = 0
  · subst hk0; simp [h10.symm]
  · by_cases hk1 : k = 1
    · subst hk1; simp [h10]
    · simp [hk0, hk1]

theorem circOneOne_add_alt_eq {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (hn : Even n) :
    Matrix.rowCirculant (fun k : Fin n ↦ if k = 0 ∨ k = 1 then (1 : ℝ) else 0) +
        Matrix.vecMulVec (circAlt n) (circAlt n) =
      Matrix.rowCirculant
        (fun k : Fin n ↦ if k = 0 then (2 : ℝ) else if k = 1 then 0 else circAlt n k) := by
  rw [circAlt_vecMulVec_self hn, ← Matrix.rowCirculant_add]
  congr 1; ext k
  have h10 : (1 : Fin n) ≠ 0 := fin_one_ne_zero hn2
  by_cases hk0 : k = 0
  · subst hk0; simp [circAlt_apply]; ring
  · by_cases hk1 : k = 1
    · subst hk1
      simp [h10, circAlt_apply, Nat.mod_eq_of_lt (show 1 < n by omega)]
    · simp [hk0, hk1]

theorem circOneOne_add_alt_mul_circTwoZeroAltW {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (hn : Even n) :
    (Matrix.rowCirculant (fun k : Fin n ↦ if k = 0 ∨ k = 1 then (1 : ℝ) else 0) +
        Matrix.vecMulVec (circAlt n) (circAlt n)) *
        Matrix.rowCirculant (circTwoZeroAltW n) =
      (2 * (n : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [circOneOne_eq_one_add_circShift hn2, circAlt_vecMulVec_self hn, Matrix.add_mul,
    Matrix.add_mul, Matrix.one_mul, circShift_def, rowCirculant_mul, rowCirculant_mul]
  have hshift :
      Matrix.rowCirculant (fun l : Fin n ↦ ∑ k : Fin n, (Pi.single 1 (1 : ℝ) : Fin n → ℝ) k *
          circTwoZeroAltW n (l - k)) =
        Matrix.rowCirculant (fun l : Fin n ↦ circTwoZeroAltW n (l - 1)) := by
    congr 1; ext l
    rw [Finset.sum_eq_single (1 : Fin n)]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have halt :
      Matrix.rowCirculant (fun l : Fin n ↦ ∑ k : Fin n, circAlt n k * circTwoZeroAltW n (l - k)) =
        Matrix.rowCirculant (fun l : Fin n ↦ (-1 : ℝ) ^ (l : ℕ) * (2 * (n : ℝ))) := by
    congr 1; ext l
    have hterm : ∀ k : Fin n,
        circAlt n k * circTwoZeroAltW n (l - k) =
          (-1 : ℝ) ^ (l : ℕ) *
            ((n : ℝ) ^ 2 - (2 * ((l - k : Fin n) : ℝ) + 1) * (n : ℝ) + 2) := fun k ↦ by
      simp only [circAlt_apply, circTwoZeroAltW_apply]
      rw [← mul_assoc, neg_one_pow_sub_of_even hn k l]
      have hsq : (-1 : ℝ) ^ (k : ℕ) * ((-1 : ℝ) ^ (l : ℕ) * (-1 : ℝ) ^ (k : ℕ)) =
          (-1 : ℝ) ^ (l : ℕ) := by
        calc (-1 : ℝ) ^ (k : ℕ) * ((-1 : ℝ) ^ (l : ℕ) * (-1 : ℝ) ^ (k : ℕ))
            = (-1 : ℝ) ^ (l : ℕ) * ((-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ)) := by ring
          _ = (-1 : ℝ) ^ (l : ℕ) := by rw [← pow_add, ← two_mul, pow_mul]; simp
      rw [hsq]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    refine (Fintype.sum_equiv (Equiv.subLeft l) _ (fun m : Fin n ↦
      (n : ℝ) ^ 2 - (2 * (m : ℝ) + 1) * (n : ℝ) + 2) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ (n : ℝ) ^ 2 - (2 * (m : ℝ) + 1) * (n : ℝ) + 2) n]
    simp_rw [sub_add_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, sum_range_two_mul_add_one]
    ring
  rw [hshift, halt, ← Matrix.rowCirculant_add, ← Matrix.rowCirculant_add,
    ← Matrix.rowCirculant_single_one, ← Matrix.rowCirculant_smul]
  congr 1; ext l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hl : l = 0
  · subst hl
    have h0sub1 : ((0 - 1 : Fin n) : ℕ) = n - 1 := by
      have h1val : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by rw [Fin.val_zero, h1val]; omega)),
        Fin.val_zero, add_zero, h1val]
    have hn1_odd : (-1 : ℝ) ^ (n - 1) = -1 := by
      obtain ⟨m, rfl⟩ := hn
      have hm : 1 ≤ m := by omega
      rw [show m + m - 1 = 2 * (m - 1) + 1 by omega, pow_add, pow_mul]
      simp
    simp only [circTwoZeroAltW_apply, h0sub1, Fin.val_zero, Nat.cast_zero, pow_zero, one_mul,
      hn1_odd, Pi.single_eq_same, mul_one, mul_zero, zero_add]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  · have hlpos : 1 ≤ (l : ℕ) := Nat.pos_of_ne_zero fun h ↦ hl (Fin.ext h)
    have hlsub1 : ((l - 1 : Fin n) : ℕ) = (l : ℕ) - 1 := by
      have h1val : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
      rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by rw [h1val]; exact hlpos)), h1val]
    have hneg_pow : (-1 : ℝ) ^ ((l : ℕ) - 1) = -((-1 : ℝ) ^ (l : ℕ)) := by
      conv_rhs => rw [← Nat.sub_add_cancel hlpos, pow_add]
      ring
    simp only [circTwoZeroAltW_apply, hlsub1, hneg_pow, Pi.single_eq_of_ne hl, mul_zero]
    rw [Nat.cast_sub hlpos, Nat.cast_one]
    ring

theorem isUnit_circOneOne_add_alt {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (hn : Even n) :
    IsUnit (Matrix.rowCirculant (fun k : Fin n ↦ if k = 0 ∨ k = 1 then (1 : ℝ) else 0) +
      Matrix.vecMulVec (circAlt n) (circAlt n)) := by
  have hn0 : (2 * (n : ℝ) ^ 2) ≠ 0 := by positivity
  have hmul :
      (Matrix.rowCirculant (fun k : Fin n ↦ if k = 0 ∨ k = 1 then (1 : ℝ) else 0) +
          Matrix.vecMulVec (circAlt n) (circAlt n)) *
          (((2 * (n : ℝ) ^ 2)⁻¹) • Matrix.rowCirculant (circTwoZeroAltW n)) = 1 := by
    rw [Matrix.mul_smul, circOneOne_add_alt_mul_circTwoZeroAltW hn2 hn, smul_smul,
      inv_mul_cancel₀ hn0, one_smul]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hmul)

/-- Part (i) of `L circ 2,0,1, ...,1` (`main.tex:1030-1037`). -/
theorem inv_circOneOne_add_alt {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (hn : Even n) :
    (Matrix.rowCirculant (fun k : Fin n ↦ if k = 0 ∨ k = 1 then (1 : ℝ) else 0) +
        Matrix.vecMulVec (circAlt n) (circAlt n))⁻¹ =
      ((2 * (n : ℝ) ^ 2)⁻¹) • Matrix.rowCirculant (circTwoZeroAltW n) := by
  have hn0 : (2 * (n : ℝ) ^ 2) ≠ 0 := by positivity
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, circOneOne_add_alt_mul_circTwoZeroAltW hn2 hn, smul_smul,
    inv_mul_cancel₀ hn0, one_smul]

theorem circOneNegOne_eq_one_sub_circShift {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    Matrix.rowCirculant
        (fun k : Fin n ↦ if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) =
      1 - circShift ℝ n := by
  rw [← Matrix.rowCirculant_single_one, circShift_def, ← Matrix.rowCirculant_sub]
  congr 1; ext k
  have h10 : (1 : Fin n) ≠ 0 := fin_one_ne_zero hn2
  by_cases hk0 : k = 0
  · subst hk0; simp [h10.symm]
  · by_cases hk1 : k = 1
    · subst hk1; simp [h10]
    · simp [hk0, hk1]

theorem circOneNegOne_add_allOnes_eq {n : ℕ} [NeZero n] :
    let e : Fin n → ℝ := fun _ ↦ 1
    Matrix.rowCirculant (fun k : Fin n ↦ if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) +
        Matrix.vecMulVec e e =
      Matrix.rowCirculant (fun k : Fin n ↦ if k = 0 then (2 : ℝ) else if k = 1 then 0 else 1) := by
  intro e
  have he : Matrix.vecMulVec e e = Matrix.rowCirculant e := by
    ext i j; simp [Matrix.vecMulVec_apply, e]
  rw [he, ← Matrix.rowCirculant_add]
  congr 1; ext k
  simp only [Pi.add_apply, e]
  by_cases hk0 : k = 0
  · subst hk0; simp; ring
  · by_cases hk1 : k = 1
    · subst hk1; simp [hk0]
    · simp [hk0, hk1]

private lemma circOneNegOne_add_allOnes_mul_invCand {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    let e : Fin n → ℝ := fun _ ↦ 1
    (Matrix.rowCirculant (fun k : Fin n ↦ if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) +
        Matrix.vecMulVec e e) *
        (-((2 * (n : ℝ))⁻¹) • Matrix.rowCirculant (fun k : Fin n ↦ 2 * (k : ℝ) + 1) +
          (((n : ℝ) ^ 2 + 2) / (2 * (n : ℝ) ^ 2)) • Matrix.vecMulVec e e) = 1 := by
  intro e
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have he_circ : Matrix.vecMulVec e e = Matrix.rowCirculant e := by
    ext i j; simp [Matrix.vecMulVec_apply, e]
  have h1m1_ee : (1 - circShift ℝ n) * Matrix.vecMulVec e e = 0 := by
    rw [he_circ, Matrix.sub_mul, Matrix.one_mul, circShift_def, rowCirculant_mul]
    have hprod : Matrix.rowCirculant
        (fun l : Fin n ↦ ∑ k : Fin n, (Pi.single 1 (1 : ℝ) : Fin n → ℝ) k * e (l - k)) =
        Matrix.rowCirculant e := by
      congr 1; ext l
      rw [Finset.sum_eq_single (1 : Fin n)]
      · simp [e]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod, sub_self]
  have hee_ee : Matrix.vecMulVec e e * Matrix.vecMulVec e e = (n : ℝ) • Matrix.vecMulVec e e := by
    ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, e]
  have hee_odd :
      Matrix.vecMulVec e e * Matrix.rowCirculant (fun k : Fin n ↦ 2 * (k : ℝ) + 1) =
        ((n : ℝ) ^ 2) • Matrix.vecMulVec e e := by
    rw [he_circ, rowCirculant_mul]
    ext i j
    simp only [Matrix.rowCirculant_apply, Matrix.smul_apply, smul_eq_mul, e, one_mul, mul_one]
    refine (Fintype.sum_equiv (Equiv.subLeft (j - i)) _
      (fun m : Fin n ↦ 2 * (m : ℝ) + 1) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ 2 * (m : ℝ) + 1) n, sum_range_two_mul_add_one]
  have h1m1_odd :
      (1 - circShift ℝ n) * Matrix.rowCirculant (fun k : Fin n ↦ 2 * (k : ℝ) + 1) =
        (-2 * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (2 : ℝ) • Matrix.vecMulVec e e := by
    rw [Matrix.sub_mul, Matrix.one_mul, circShift_def, rowCirculant_mul]
    have hshift :
        Matrix.rowCirculant (fun l : Fin n ↦ ∑ k : Fin n, (Pi.single 1 (1 : ℝ) : Fin n → ℝ) k *
            (2 * ((l - k : Fin n) : ℝ) + 1)) =
          Matrix.rowCirculant (fun l : Fin n ↦ 2 * ((l - 1 : Fin n) : ℝ) + 1) := by
      congr 1; ext l
      rw [Finset.sum_eq_single (1 : Fin n)]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hshift, ← Matrix.rowCirculant_sub, he_circ, ← Matrix.rowCirculant_single_one,
      ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_add]
    congr 1; ext l
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, mul_one]
    by_cases hl : l = 0
    · subst hl
      have h0sub1 : ((0 - 1 : Fin n) : ℕ) = n - 1 := by
        have h1val : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by rw [Fin.val_zero, h1val]; omega)),
          Fin.val_zero, add_zero, h1val]
      rw [h0sub1, Nat.cast_sub (by omega : 1 ≤ n)]
      simp; ring
    · have hlpos : 1 ≤ (l : ℕ) := Nat.pos_of_ne_zero fun h ↦ hl (Fin.ext h)
      have hlsub1 : ((l - 1 : Fin n) : ℕ) = (l : ℕ) - 1 := by
        have h1val : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
        rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by rw [h1val]; exact hlpos)), h1val]
      rw [hlsub1, Nat.cast_sub hlpos]
      simp [hl]; ring
  rw [circOneNegOne_eq_one_sub_circShift hn2]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_smul, h1m1_odd, h1m1_ee, hee_odd, hee_ee, smul_zero, add_zero]
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have hc1 : -((2 * (n : ℝ))⁻¹) * (-2 * (n : ℝ)) = 1 := by field_simp [hn0]
  have hc2 : -((2 * (n : ℝ))⁻¹) * 2 +
      (-((2 * (n : ℝ))⁻¹) * (n : ℝ) ^ 2 +
        ((n : ℝ) ^ 2 + 2) / (2 * (n : ℝ) ^ 2) * (n : ℝ)) = 0 := by
    field_simp [hn0]; ring
  rw [hc1, one_smul]
  simp only [add_assoc, ← add_smul]
  rw [hc2, zero_smul, add_zero]

theorem isUnit_circOneNegOne_add_allOnes {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    let e : Fin n → ℝ := fun _ ↦ 1
    IsUnit (Matrix.rowCirculant
        (fun k : Fin n ↦ if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) +
      Matrix.vecMulVec e e) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (circOneNegOne_add_allOnes_mul_invCand hn2))

/-- Part (ii) of `L circ 2,0,1, ...,1` (`main.tex:1039-1043`). -/
theorem inv_circOneNegOne_add_allOnes {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    let e : Fin n → ℝ := fun _ ↦ 1
    (Matrix.rowCirculant
        (fun k : Fin n ↦ if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) +
        Matrix.vecMulVec e e)⁻¹ =
      -((2 * (n : ℝ))⁻¹) • Matrix.rowCirculant (fun k : Fin n ↦ 2 * (k : ℝ) + 1) +
        (((n : ℝ) ^ 2 + 2) / (2 * (n : ℝ) ^ 2)) • Matrix.vecMulVec e e :=
  Matrix.inv_eq_right_inv (circOneNegOne_add_allOnes_mul_invCand hn2)

end CirculantTwoZeroAlt

section CirculantTwoTerm

private lemma smul_one_add_smul_circShift_mulVec_eq_zero_iff {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (x : Fin n → ℂ) :
    (α • (1 : Matrix (Fin n) (Fin n) ℂ) + β • circShift ℂ n) *ᵥ x = 0 ↔
      (∀ k : Fin n, x k = (-(α / β)) ^ (k : ℕ) * x 0) ∧
        (1 - (-(α / β)) ^ n) * x 0 = 0 := by
  have hshift_mv : ∀ i : Fin n, (circShift ℂ n *ᵥ x) i = x (i + 1) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, circShift_apply]
    rw [Finset.sum_eq_single (i + 1)]
    · simp
    · intro j _ hj
      have hsub : j - i ≠ 1 := fun h ↦ hj (eq_add_of_sub_eq' h)
      simp [hsub]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrow : ∀ i : Fin n,
      ((α • (1 : Matrix (Fin n) (Fin n) ℂ) + β • circShift ℂ n) *ᵥ x) i =
        α * x i + β * x (i + 1) := fun i ↦ by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hshift_mv]
  have hstep : (∀ i : Fin n, α * x i + β * x (i + 1) = 0) ↔
      (∀ k : Fin n, x k = (-(α / β)) ^ (k : ℕ) * x 0) ∧ (1 - (-(α / β)) ^ n) * x 0 = 0 := by
    constructor
    · intro h
      have hsucc : ∀ k : ℕ, k ≤ n →
          x (Fin.ofNat n k) = (-(α / β)) ^ k * x 0 := by
        intro k hk
        induction k with
        | zero =>
          have h0 : Fin.ofNat n 0 = 0 := by ext; simp [Fin.ofNat]
          rw [h0]; simp
        | succ k ih =>
          have hk0 := ih (Nat.le_of_succ_le hk)
          have hadd : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
            ext; simp [Fin.val_add, Fin.ofNat, Nat.add_mod_mod]
          have heq := h (Fin.ofNat n k)
          rw [← hadd, hk0] at heq
          rw [pow_succ']
          have : x (Fin.ofNat n (k + 1)) = -(α / β) * ((-(α / β)) ^ k * x 0) := by
            have := eq_neg_of_add_eq_zero_right heq
            calc x (Fin.ofNat n (k + 1))
                = (β⁻¹ * β) * x (Fin.ofNat n (k + 1)) := by rw [inv_mul_cancel₀ hβ, one_mul]
              _ = β⁻¹ * (β * x (Fin.ofNat n (k + 1))) := by ring
              _ = β⁻¹ * -(α * ((-(α / β)) ^ k * x 0)) := by rw [this]
              _ = -(α / β) * ((-(α / β)) ^ k * x 0) := by field_simp [hβ]
          simpa [mul_assoc] using this
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hcast : Fin.ofNat n (k : ℕ) = k := by
          ext; simp [Fin.ofNat, Nat.mod_eq_of_lt k.isLt]
        simpa [hcast] using hsucc (k : ℕ) k.isLt.le
      · have hn0 : Fin.ofNat n n = 0 := by ext; simp [Fin.ofNat]
        have hn_eq := hsucc n le_rfl
        rw [hn0] at hn_eq
        linear_combination hn_eq
    · rintro ⟨hk, hwrap⟩ i
      have h1val : ((1 : Fin n) : ℕ) = 1 := by
        rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
      by_cases hi : (i : ℕ) + 1 < n
      · have hi1 : ((i + 1 : Fin n) : ℕ) = (i : ℕ) + 1 := by
          rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hi]
        rw [hk i, hk (i + 1), hi1, pow_succ']
        field_simp [hβ]; ring
      · have hlast : (i : ℕ) = n - 1 := by have := i.isLt; omega
        have hi1 : i + 1 = 0 := by
          ext; rw [Fin.val_add, h1val, hlast, Nat.sub_add_cancel (by omega : 1 ≤ n)]; simp
        rw [hk i, hi1, hlast]
        have h1 : (-(α / β)) ^ n * x 0 = x 0 := by linear_combination -hwrap
        have hpow : (-(α / β)) ^ n = (-(α / β)) ^ (n - 1) * (-(α / β)) := by
          have hn1 : 1 ≤ n := by omega
          conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
        calc α * ((-(α / β)) ^ (n - 1) * x 0) + β * x 0
            = α * ((-(α / β)) ^ (n - 1) * x 0) + β * ((-(α / β)) ^ n * x 0) := by rw [h1]
          _ = (-(α / β)) ^ (n - 1) * (α + β * (-(α / β))) * x 0 := by rw [hpow]; ring
          _ = 0 := by field_simp [hβ]; ring
  constructor
  · intro hx
    exact hstep.mp fun i ↦ by simpa only [hrow i, Pi.zero_apply] using congrFun hx i
  · intro hx
    ext i
    rw [hrow i, Pi.zero_apply]
    exact hstep.mpr hx i

/-- Singularity criterion of `P MPI circulant dos` (`main.tex:1084-1086`):
`α I + β Π` (`α, β ≠ 0`, `2 ≤ n`) is singular iff `β^n = (-1)^n α^n`. -/
theorem not_isUnit_smul_one_add_smul_circShift_iff {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ IsUnit (α • (1 : Matrix (Fin n) (Fin n) ℂ) + β • circShift ℂ n) ↔
      β ^ n = (-1 : ℂ) ^ n * α ^ n := by
  have hpow : (-(α / β)) ^ n = 1 ↔ β ^ n = (-1 : ℂ) ^ n * α ^ n := by
    have hbn : β ^ n ≠ 0 := pow_ne_zero n hβ
    have heq : (-(α / β)) ^ n = (-1 : ℂ) ^ n * α ^ n / β ^ n := by
      rw [show -(α / β) = (-1 : ℂ) * α / β by ring, div_pow, mul_pow]
    rw [heq, div_eq_one_iff_eq hbn, eq_comm]
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  push Not
  constructor
  · rintro ⟨x, hx0, hne⟩
    obtain ⟨hk, hwrap⟩ :=
      (smul_one_add_smul_circShift_mulVec_eq_zero_iff hn2 hα hβ x).mp hx0
    have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hne (funext fun k ↦ by simp [hk k, h0])
    have hsub : 1 - (-(α / β)) ^ n = 0 := (mul_eq_zero.mp hwrap).resolve_right hx0_ne
    exact hpow.mp (sub_eq_zero.mp hsub).symm
  · intro hbn
    have h1 : (-(α / β)) ^ n = 1 := hpow.mpr hbn
    refine ⟨fun k ↦ (-(α / β)) ^ (k : ℕ), ?_, ?_⟩
    · refine (smul_one_add_smul_circShift_mulVec_eq_zero_iff hn2 hα hβ _).mpr
        ⟨fun k ↦ by simp, by simp [h1]⟩
    · intro h0
      have h00 := congrFun h0 0
      simp at h00

private lemma ker_smul_one_add_smul_circShift_eq_span {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (hbn : β ^ n = (-1 : ℂ) ^ n * α ^ n) :
    LinearMap.ker (α • (1 : Matrix (Fin n) (Fin n) ℂ) + β • circShift ℂ n).mulVecLin =
      Submodule.span ℂ {fun k : Fin n ↦ (-(α / β)) ^ (k : ℕ)} := by
  have h1 : (-(α / β)) ^ n = 1 := by
    have heq : (-(α / β)) ^ n = (-1 : ℂ) ^ n * α ^ n / β ^ n := by
      rw [show -(α / β) = (-1 : ℂ) * α / β by ring, div_pow, mul_pow]
    rw [heq, div_eq_one_iff_eq (pow_ne_zero n hβ)]
    exact hbn.symm
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  rw [smul_one_add_smul_circShift_mulVec_eq_zero_iff hn2 hα hβ]
  constructor
  · rintro ⟨hk, -⟩
    refine ⟨x 0, funext fun k ↦ ?_⟩
    simp [hk k, mul_comm]
  · rintro ⟨c, rfl⟩
    refine ⟨fun k ↦ ?_, by simp [h1]⟩
    simp [mul_comm]

theorem ker_smul_one_add_smul_circShift_of_even {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (hn : Even n)
    {α : ℂ} (hα : α ≠ 0) :
    LinearMap.ker (α • (1 : Matrix (Fin n) (Fin n) ℂ) + α • circShift ℂ n).mulVecLin =
      Submodule.span ℂ {fun k : Fin n ↦ (-1 : ℂ) ^ (k : ℕ)} := by
  have h := ker_smul_one_add_smul_circShift_eq_span hn2 hα hα (by rw [hn.neg_one_pow, one_mul])
  simpa [div_self hα] using h

theorem ker_smul_one_add_smul_circShift_of_neg {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {α : ℂ} (hα : α ≠ 0) :
    LinearMap.ker (α • (1 : Matrix (Fin n) (Fin n) ℂ) + (-α) • circShift ℂ n).mulVecLin =
      Submodule.span ℂ {fun _ : Fin n ↦ (1 : ℂ)} := by
  have h := ker_smul_one_add_smul_circShift_eq_span hn2 hα (neg_ne_zero.mpr hα) (by
    rw [neg_pow, mul_comm])
  simpa [div_neg, div_self hα] using h

private lemma pinv_eq_add_vecMulVec_inv_sub_of_ker_eq_span {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (hv_ne : v ≠ 0)
    (hv_star : star v = v) (hv_norm : star v ⬝ᵥ v = (n : ℂ))
    (hker : LinearMap.ker A.mulVecLin = Submodule.span ℂ {v})
    (hAadj : Aᴴ *ᵥ v = 0) :
    A.pinv = (A + Matrix.vecMulVec v v)⁻¹ - ((n : ℂ) ^ 2)⁻¹ • Matrix.vecMulVec v v := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn_pos.le, Complex.ofReal_natCast]
  have hker_rank : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton hv_ne]
  have hrank : A.rank = n - 1 := by
    have hsum := A.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, hker_rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
    omega
  have hcard : Fintype.card (Fin n) - A.rank = 1 := by
    rw [Fintype.card_fin, hrank]; have := NeZero.pos n; omega
  let cast1 : Fin (Fintype.card (Fin n) - A.rank) ≃ Fin 1 := finCongr hcard
  let f : Fin (Fintype.card (Fin n) - A.rank) → (Fin n → ℂ) :=
    fun _ ↦ ((Real.sqrt n : ℂ)⁻¹) • v
  let d : Fin (Fintype.card (Fin n) - A.rank) → ℂ := fun _ ↦ (n : ℂ)
  have hf_mem : ∀ k, A *ᵥ f k = 0 := fun _ ↦ by
    rw [Matrix.mulVec_smul]
    have hmv : A *ᵥ v = 0 := by
      have hv_mem : v ∈ LinearMap.ker A.mulVecLin := by
        rw [hker]; exact Submodule.subset_span (Set.mem_singleton v)
      simpa [LinearMap.mem_ker] using hv_mem
    rw [hmv, smul_zero]
  have hf_ortho : ∀ a b, star (f a) ⬝ᵥ f b = if a = b then 1 else 0 := fun a b ↦ by
    have hab : a = b := cast1.injective (Subsingleton.elim _ _)
    subst hab
    simp only [ite_true, f, star_smul, RCLike.star_def, map_inv₀, Complex.conj_ofReal,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hv_norm]
    rw [← mul_assoc, ← sq, inv_pow, hsq, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  have hg_mem : ∀ k, Aᴴ *ᵥ f k = 0 := fun _ ↦ by
    rw [Matrix.mulVec_smul, hAadj, smul_zero]
  have hd : ∀ k, d k ≠ 0 := fun _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum1 : ∑ k, d k • Matrix.vecMulVec (f k) (star (f k)) = Matrix.vecMulVec v v := by
    rw [Fintype.sum_equiv cast1 _ (fun _ ↦ Matrix.vecMulVec v v) fun _ ↦ ?_]
    · simp
    · ext i j
      simp only [d, f, hv_star, star_smul, RCLike.star_def, map_inv₀, Complex.conj_ofReal,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      calc (n : ℂ) * (((Real.sqrt n : ℂ)⁻¹ * v i) * ((Real.sqrt n : ℂ)⁻¹ * v j))
          = ((n : ℂ) * ((Real.sqrt n : ℂ) ^ 2)⁻¹) * (v i * v j) := by ring
        _ = v i * v j := by
          rw [hsq, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul]
  have hsum2 : ∑ k, (d k)⁻¹ • Matrix.vecMulVec (f k) (star (f k)) =
      ((n : ℂ) ^ 2)⁻¹ • Matrix.vecMulVec v v := by
    rw [Fintype.sum_equiv cast1 _ (fun _ ↦ ((n : ℂ) ^ 2)⁻¹ • Matrix.vecMulVec v v) fun _ ↦ ?_]
    · simp
    · ext i j
      simp only [d, f, hv_star, star_smul, RCLike.star_def, map_inv₀, Complex.conj_ofReal,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      calc (n : ℂ)⁻¹ * (((Real.sqrt n : ℂ)⁻¹ * v i) * ((Real.sqrt n : ℂ)⁻¹ * v j))
          = ((n : ℂ)⁻¹ * ((Real.sqrt n : ℂ) ^ 2)⁻¹) * (v i * v j) := by ring
        _ = ((n : ℂ) ^ 2)⁻¹ * (v i * v j) := by rw [hsq]; ring
  have hpinv := pinv_eq_add_sum_vecMulVec_inv_sub A hf_mem hf_ortho hg_mem hf_ortho hd
  rwa [hsum1, hsum2] at hpinv

/-- Part (i) of `P MPI circulant dos` (`main.tex:1089-1095`). -/
theorem pinv_smul_one_add_smul_circShift_of_even {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (hn : Even n)
    {α : ℂ} (hα : α ≠ 0) :
    (α • (1 : Matrix (Fin n) (Fin n) ℂ) + α • circShift ℂ n).pinv =
      (α * (n : ℂ) ^ 2)⁻¹ •
        ((1 / 2 : ℂ) • Matrix.rowCirculant (Complex.ofReal ∘ circTwoZeroAltW n) -
          Matrix.rowCirculant (fun k : Fin n ↦ (-1 : ℂ) ^ (k : ℕ))) := by
  have hC : α • (1 : Matrix (Fin n) (Fin n) ℂ) + α • circShift ℂ n =
      α • (1 + circShift ℂ n) := by rw [smul_add]
  rw [hC, pinv_smul]
  set A : Matrix (Fin n) (Fin n) ℂ := 1 + circShift ℂ n
  let v : Fin n → ℂ := fun k ↦ (-1 : ℂ) ^ (k : ℕ)
  have hker : LinearMap.ker A.mulVecLin = Submodule.span ℂ {v} := by
    simpa [A, v] using ker_smul_one_add_smul_circShift_of_even hn2 hn one_ne_zero
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [v] at h0
  have hv_star : star v = v := by ext k; simp [v]
  have hv_norm : star v ⬝ᵥ v = (n : ℂ) := by
    simp only [hv_star, dotProduct, v]
    have h1 : ∀ k : Fin n, (-1 : ℂ) ^ (k : ℕ) * (-1 : ℂ) ^ (k : ℕ) = 1 := fun k ↦ by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    simp [h1]
  have hAadj : Aᴴ *ᵥ v = 0 := by
    ext i
    have hct : Aᴴ = 1 + (circShift ℂ n)ᵀ := by
      dsimp [A]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, circShift_conjTranspose_eq_pow,
        circShift_transpose_eq_pow]
    rw [hct, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply]
    have hshift_mv : ((circShift ℂ n)ᵀ *ᵥ v) i = -v i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, circShift_apply]
      rw [Finset.sum_eq_single (i - 1)]
      · have h1i : (i - (i - 1) = 1) := by abel
        simp only [h1i, ↓reduceIte, one_mul, v]
        have h1val : ((1 : Fin n) : ℕ) = 1 := by
          rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
        rw [neg_one_pow_sub_of_even hn 1 i, h1val]; ring
      · intro j _ hj; simp [show i - j ≠ 1 from fun h ↦ hj (by rw [← h]; abel)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hshift_mv, add_neg_cancel]
  have hpinv := pinv_eq_add_vecMulVec_inv_sub_of_ker_eq_span A v hv_ne hv_star hv_norm hker hAadj
  let B₀ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.rowCirculant (fun k : Fin n ↦ if k = 0 ∨ k = 1 then (1 : ℝ) else 0) +
      Matrix.vecMulVec (circAlt n) (circAlt n)
  have hC11_real : B₀.map Complex.ofReal = A + Matrix.vecMulVec v v := by
    dsimp [B₀]
    rw [circOneOne_eq_one_add_circShift hn2]
    ext i j
    simp only [A, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, circShift_apply,
      Matrix.vecMulVec_apply, circAlt_apply, v]
    push_cast
    split_ifs <;> simp
  have hinv_real : (A + Matrix.vecMulVec v v)⁻¹ =
      ((2 * (n : ℂ) ^ 2)⁻¹) • Matrix.rowCirculant (Complex.ofReal ∘ circTwoZeroAltW n) := by
    have hmul0 : B₀ * B₀⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B₀
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_circOneOne_add_alt hn2 hn))
    have hinv_eq : (B₀⁻¹).map Complex.ofReal =
        ((2 * (n : ℂ) ^ 2)⁻¹) • Matrix.rowCirculant (Complex.ofReal ∘ circTwoZeroAltW n) := by
      rw [inv_circOneOne_add_alt hn2 hn]
      ext i j
      simp [Matrix.smul_apply, Matrix.rowCirculant_apply]
    have hmul_c : (A + Matrix.vecMulVec v v) *
        (((2 * (n : ℂ) ^ 2)⁻¹) •
          Matrix.rowCirculant (Complex.ofReal ∘ circTwoZeroAltW n)) = 1 := by
      rw [← hC11_real, ← hinv_eq]
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [← Matrix.mul_apply, hmul0]
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    exact Matrix.inv_eq_right_inv hmul_c
  have hvv_circ : Matrix.vecMulVec v v =
      Matrix.rowCirculant (fun k : Fin n ↦ (-1 : ℂ) ^ (k : ℕ)) := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.rowCirculant_apply, v]
    rw [neg_one_pow_sub_of_even (R := ℂ) hn i j, mul_comm]
  rw [hpinv, hinv_real, hvv_circ, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  · congr 1
    field_simp [hα, hn0]
  · congr 1
    field_simp [hα, hn0]

/-- Part (ii) first formula of `P MPI circulant dos` (`main.tex:1096-1100`). -/
theorem pinv_smul_one_add_smul_circShift_of_neg {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {α : ℂ} (hα : α ≠ 0) :
    (α • (1 : Matrix (Fin n) (Fin n) ℂ) + (-α) • circShift ℂ n).pinv =
      (2 * α)⁻¹ •
        (-(n : ℂ)⁻¹ • Matrix.rowCirculant (fun k : Fin n ↦ 2 * (k : ℂ) + 1) +
          Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℂ)) (fun _ : Fin n ↦ (1 : ℂ))) := by
  have hC : α • (1 : Matrix (Fin n) (Fin n) ℂ) + (-α) • circShift ℂ n =
      α • (1 - circShift ℂ n) := by rw [smul_sub, sub_eq_add_neg, neg_smul]
  rw [hC, pinv_smul]
  set A : Matrix (Fin n) (Fin n) ℂ := 1 - circShift ℂ n
  let e : Fin n → ℂ := fun _ ↦ 1
  have hker : LinearMap.ker A.mulVecLin = Submodule.span ℂ {e} := by
    simpa [A, e, sub_eq_add_neg, neg_smul] using
      ker_smul_one_add_smul_circShift_of_neg hn2 one_ne_zero
  have he_ne : e ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [e] at h0
  have he_star : star e = e := by ext k; simp [e]
  have he_norm : star e ⬝ᵥ e = (n : ℂ) := by simp [dotProduct, e]
  have hAadj : Aᴴ *ᵥ e = 0 := by
    ext i
    have hct : Aᴴ = 1 - (circShift ℂ n)ᵀ := by
      dsimp [A]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, circShift_conjTranspose_eq_pow,
        circShift_transpose_eq_pow]
    rw [hct, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply]
    have hshift_mv : ((circShift ℂ n)ᵀ *ᵥ e) i = e i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, circShift_apply]
      rw [Finset.sum_eq_single (i - 1)]
      · simp [show i - (i - 1) = 1 by abel, e]
      · intro j _ hj; simp [show i - j ≠ 1 from fun h ↦ hj (by rw [← h]; abel)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hshift_mv, sub_self]
  have hpinv := pinv_eq_add_vecMulVec_inv_sub_of_ker_eq_span A e he_ne he_star he_norm hker hAadj
  let e₀ : Fin n → ℝ := fun _ ↦ 1
  let B₀ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.rowCirculant (fun k : Fin n ↦ if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0) +
      Matrix.vecMulVec e₀ e₀
  have hC1m1_real : B₀.map Complex.ofReal = A + Matrix.vecMulVec e e := by
    dsimp [B₀]
    rw [circOneNegOne_eq_one_sub_circShift hn2]
    ext i j
    simp only [A, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      circShift_apply, Matrix.vecMulVec_apply, e₀, e]
    push_cast
    split_ifs <;> simp
  have hinv_real : (A + Matrix.vecMulVec e e)⁻¹ =
      -((2 * (n : ℂ))⁻¹) • Matrix.rowCirculant (fun k : Fin n ↦ 2 * (k : ℂ) + 1) +
        (((n : ℂ) ^ 2 + 2) / (2 * (n : ℂ) ^ 2)) • Matrix.vecMulVec e e := by
    have hmul0 : B₀ * B₀⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B₀
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_circOneNegOne_add_allOnes hn2))
    have hinv_eq : (B₀⁻¹).map Complex.ofReal =
        -((2 * (n : ℂ))⁻¹) • Matrix.rowCirculant (fun k : Fin n ↦ 2 * (k : ℂ) + 1) +
          (((n : ℂ) ^ 2 + 2) / (2 * (n : ℂ) ^ 2)) • Matrix.vecMulVec e e := by
      rw [inv_circOneNegOne_add_allOnes hn2]
      ext i j
      simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.rowCirculant_apply,
        Matrix.vecMulVec_apply, e]
    have hmul_c : (A + Matrix.vecMulVec e e) *
        (-((2 * (n : ℂ))⁻¹) • Matrix.rowCirculant (fun k : Fin n ↦ 2 * (k : ℂ) + 1) +
          (((n : ℂ) ^ 2 + 2) / (2 * (n : ℂ) ^ 2)) • Matrix.vecMulVec e e) = 1 := by
      rw [← hC1m1_real, ← hinv_eq]
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [← Matrix.mul_apply, hmul0]
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    exact Matrix.inv_eq_right_inv hmul_c
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff : (((n : ℂ) ^ 2 + 2) / (2 * (n : ℂ) ^ 2)) - ((n : ℂ) ^ 2)⁻¹ = (2 : ℂ)⁻¹ := by
    field_simp [hn0]; ring
  rw [hpinv, hinv_real, add_sub_assoc, ← sub_smul, hcoeff]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1; field_simp [hα, hn0]
  · congr 1; ring

/-- Erratum 1 sharp repair (`P MPI circulant dos` (ii), `main.tex:1101`): replacing `c₁` by `α`
and `2 - n` by `3 - n` yields the exact closed form for ALL `n ≥ 2`. -/
theorem pinv_sub_shift_eq_rowCirculant_arith {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {α : ℂ} (hα : α ≠ 0) :
    (α • (1 : Matrix (Fin n) (Fin n) ℂ) + (-α) • circShift ℂ n).pinv =
      (2 * α * (n : ℂ))⁻¹ •
        Matrix.rowCirculant (fun k : Fin n ↦ (n : ℂ) - 1 - 2 * (k : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pinv_smul_one_add_smul_circShift_of_neg hn2 hα]
  have hee : Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℂ)) (fun _ : Fin n ↦ (1 : ℂ)) =
      Matrix.rowCirculant (fun _ : Fin n ↦ (1 : ℂ)) := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [hee, ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_add, ← Matrix.rowCirculant_smul,
    ← Matrix.rowCirculant_smul]
  congr 1; ext k
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp [hα, hn0]; ring

/-- Erratum 1 disproof (`P MPI circulant dos` (ii), `main.tex:1101`): at `n = 3`, `α = 1`, `β = -1`,
the literal penultimate entry `2 - n` is false for every scalar `c₁ : ℂ`. -/
theorem refuted_circulant_sub_shift_pinv_eq_two_sub_n :
    ∀ c₁ : ℂ,
      ((1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (-1 : ℂ) • circShift ℂ 3).pinv ≠
        ((2 * 3 * c₁ : ℂ)⁻¹) •
          Matrix.rowCirculant ![(3 - 1 : ℂ), (2 - 3 : ℂ), (1 - 3 : ℂ)] := by
  intro c₁ h
  have hrep := pinv_sub_shift_eq_rowCirculant_arith (n := 3) (by omega) (α := 1) one_ne_zero
  rw [hrep] at h
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.rowCirculant_apply, sub_zero,
    Fin.val_one, Nat.cast_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h01
  have h01' : (0 : ℂ) = (2 * 3 * c₁ : ℂ)⁻¹ * (-1) := by
    calc (0 : ℂ) = (2 * 1 * (3 : ℂ))⁻¹ * ((3 : ℂ) - 1 - 2 * (1 : ℂ)) := by norm_num
      _ = (2 * 3 * c₁ : ℂ)⁻¹ * ((2 : ℂ) - 3) := h01
      _ = (2 * 3 * c₁ : ℂ)⁻¹ * (-1) := by norm_num
  have hc0 : (2 * 3 * c₁ : ℂ)⁻¹ = 0 := by
    have hmul : (2 * 3 * c₁ : ℂ)⁻¹ * (-1 : ℂ) = 0 := h01'.symm
    exact (mul_eq_zero.mp hmul).resolve_right (by norm_num)
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.rowCirculant_apply, sub_self,
    Fin.val_zero, Nat.cast_zero, Matrix.cons_val_zero, hc0] at h00
  norm_num at h00

end CirculantTwoTerm

end Papers.arxiv_2112_10856
