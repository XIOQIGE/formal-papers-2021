module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Heiland and Benjamin Unger,
   "Identification of linear time-invariant systems with Dynamic Mode Decomposition",
   arXiv:2109.06765 (HeiU21-ArXiv.tex), https://arxiv.org/abs/2109.06765.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2109_06765.RungeKuttaInversion

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Polynomial Representation, Diagonalizability, and Convergence of Linear Runge–Kutta Methods

Formalization of Remark 2.4 (`\eqref{eq:ah-as-polynomial}`, eigenvector/diagonalizability
inheritance), Definition 2.5 (`\eqref{eq:locerror-estimate}`), the $O(h^p)$ global error bound,
and order verifications/sharpness witnesses from Section 2.1 of Jan Heiland and Benjamin Unger,
*Identification of linear time-invariant systems with Dynamic Mode Decomposition*
(`arXiv:2109.06765`, `HeiU21-ArXiv.tex`).

## Main declarations

- **Polynomial representation and diagonalizability (Remark 2.4)**:
  `Papers.arxiv_2109_06765.rkStageMatrix_pow`,
  `Papers.arxiv_2109_06765.rkWeightKronecker_mul_pow_kronecker_mul_rkOnesKronecker`,
  `Papers.arxiv_2109_06765.exists_poly_ah_as_polynomial`,
  `Papers.arxiv_2109_06765.exists_poly_rkStepMatrix_eq_natDegree_lt`,
  `Papers.arxiv_2109_06765.exists_poly_rkStepMatrix_eq`,
  `Papers.arxiv_2109_06765.remark24_binomial_sign_counterexample`,
  `Papers.arxiv_2109_06765.rkStepMatrix_mulVec_of_eigenvector`,
  `Papers.arxiv_2109_06765.rkStepMatrix_isDiagonalizable_of_isDiagonalizable`,
  `Papers.arxiv_2109_06765.rkStepMatrix_diagonalizes_of_diagonalizes`,
  `Papers.arxiv_2109_06765.rkStepMatrix_diagonalizable_of_diagonalizable`.
- **Convergence order and $O(h^p)$ global error bounds (Definition 2.5)**:
  `Papers.arxiv_2109_06765.HasRKOrder`,
  `Papers.arxiv_2109_06765.rk_global_error_bound_uniform`,
  `Papers.arxiv_2109_06765.rk_global_error_bound`,
  `Papers.arxiv_2109_06765.hasRKOrder_forwardEulerTableau`,
  `Papers.arxiv_2109_06765.hasRKOrder_heunTableau`,
  `Papers.arxiv_2109_06765.not_hasRKOrder_forwardEulerTableau_two`.

## Source correspondence

- `HeiU21-ArXiv.tex`:
  - Remark 2.4 (`\eqref{eq:ah-as-polynomial}`, lines 322–336): `rkStageMatrix_pow`,
    `exists_poly_ah_as_polynomial`, `exists_poly_rkStepMatrix_eq_natDegree_lt`,
    `exists_poly_rkStepMatrix_eq`, `remark24_binomial_sign_counterexample`,
    `rkStepMatrix_mulVec_of_eigenvector`, `rkStepMatrix_isDiagonalizable_of_isDiagonalizable`,
    `rkStepMatrix_diagonalizes_of_diagonalizes`, `rkStepMatrix_diagonalizable_of_diagonalizable`.
  - Definition 2.5 (`\eqref{eq:locerror-estimate}`, lines 340–348) and global error bound
    (lines 350–355): `HasRKOrder`, `rk_global_error_bound_uniform`, `rk_global_error_bound`,
    `hasRKOrder_forwardEulerTableau`, `hasRKOrder_heunTableau`,
    `not_hasRKOrder_forwardEulerTableau_two`.

## Formalization Notes

- Remark 2.4 (`HeiU21-ArXiv.tex`, lines 326–333): the binomial expansion of
  `(I_{sn} - h (A ⊗ F)) ^ k` omits the alternating sign `(-1) ^ ρ`; formalized negatively in
  `remark24_binomial_sign_counterexample` and positively in `rkStageMatrix_pow` and
  `exists_poly_ah_as_polynomial`.
-/

@[expose] public section

namespace Papers.arxiv_2109_06765

open scoped Matrix Kronecker

/-! ### 1. Polynomial Representation, Eigenvectors, and Diagonalizability -/

section Remark24

private lemma kronecker_pow {s n : ℕ} (A : Matrix (Fin s) (Fin s) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (ρ : ℕ) : (A ⊗ₖ B) ^ ρ = (A ^ ρ) ⊗ₖ (B ^ ρ) := by
  induction ρ with
  | zero => rw [pow_zero (A ⊗ₖ B), pow_zero A, pow_zero B, Matrix.one_kronecker_one]
  | succ ρ ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.mul_kronecker_mul]

/-- Exact binomial expansion of `(rkStageMatrix T F h) ^ k` (`k : ℕ`), including the alternating
sign `(-h) ^ ρ`. -/
theorem rkStageMatrix_pow {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (k : ℕ) :
    (rkStageMatrix T F h) ^ k =
      ∑ ρ ∈ Finset.range (k + 1),
        (Nat.choose k ρ : ℝ) • ((-h) ^ ρ • ((T.matrix ^ ρ) ⊗ₖ (F ^ ρ))) := by
  rw [rkStageMatrix_eq_one_sub, sub_eq_add_neg, ← neg_smul, add_comm]
  have hcomm : Commute ((-h) • (T.matrix ⊗ₖ F))
      (1 : Matrix (Fin s × Fin n) (Fin s × Fin n) ℝ) := Commute.one_right _
  rw [hcomm.add_pow k]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_pow, kronecker_pow]

/-- Sandwich identity for Kronecker monomials:
`rkWeightKronecker T * ((T.matrix ^ ρ) ⊗ₖ (F ^ ρ)) * rkOnesKronecker F` equals
`(b^T A^ρ e) • F ^ (ρ + 1)`. -/
theorem rkWeightKronecker_mul_pow_kronecker_mul_rkOnesKronecker {s n : ℕ} (T : ButcherTableau s)
    (F : Matrix (Fin n) (Fin n) ℝ) (ρ : ℕ) :
    rkWeightKronecker T * ((T.matrix ^ ρ) ⊗ₖ (F ^ ρ)) * rkOnesKronecker F =
      (dotProduct T.weights (T.matrix ^ ρ *ᵥ fun _ ↦ 1)) • F ^ (ρ + 1) := by
  rw [rkWeightKronecker_mul_kronecker_mul_rkOnesKronecker, pow_succ]

private lemma exists_poly_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : IsUnit M) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ Fintype.card ι - 1 ∧ M⁻¹ = Polynomial.aeval M p := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hc0 : M.charpoly.coeff 0 ≠ 0 := fun h0 ↦ by
    have hdet_eq := Matrix.det_eq_sign_charpoly_coeff M
    rw [h0, mul_zero] at hdet_eq
    exact hdet.ne_zero hdet_eq
  refine ⟨(-((M.charpoly.coeff 0)⁻¹)) • M.charpoly.divX, ?_, ?_⟩
  · have hdeg : M.charpoly.natDegree = Fintype.card ι := M.charpoly_natDegree_eq_dim
    exact (Polynomial.natDegree_smul_le _ _).trans
      ((Polynomial.natDegree_divX_eq_natDegree_tsub_one.le).trans_eq (by rw [hdeg]))
  · have heval := congr_arg (Polynomial.aeval M) (Polynomial.divX_mul_X_add M.charpoly)
    rw [Matrix.aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at heval
    have hcomm : M * Polynomial.aeval M M.charpoly.divX =
        Polynomial.aeval M M.charpoly.divX * M := by
      have hx := congr_arg (Polynomial.aeval M) (mul_comm Polynomial.X M.charpoly.divX)
      simpa [map_mul, Polynomial.aeval_X] using hx
    have hmul : M * ((-((M.charpoly.coeff 0)⁻¹)) • Polynomial.aeval M M.charpoly.divX) = 1 := by
      rw [Matrix.mul_smul, hcomm, eq_neg_of_add_eq_zero_left heval, smul_neg, neg_smul, neg_neg,
        smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [map_smul]
    exact Matrix.inv_eq_right_inv hmul

private lemma aeval_eq_sum_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval F p = ∑ k ∈ p.support, p.coeff k • F ^ k := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]

/-- Explicit Remark 2.4 expansion `\eqref{eq:ah-as-polynomial}` (with corrected alternating sign
`(-1) ^ ρ`): under `IsSuitableStepsize T F h`, there exist coefficients `p : ℕ → ℝ` (coming from a
degree-`< s * n` inverse polynomial of `rkStageMatrix T F h`) expressing `rkStepMatrix T F h` as a
linear combination of `F ^ (ρ + 1)`. -/
theorem exists_poly_ah_as_polynomial {s n : ℕ} (T : ButcherTableau s)
    (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (hs : IsSuitableStepsize T F h) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ s * n - 1 ∧
      (rkStageMatrix T F h)⁻¹ =
        ∑ k ∈ Finset.range (s * n), p.coeff k •
          ∑ ρ ∈ Finset.range (k + 1),
            (Nat.choose k ρ : ℝ) • ((-h) ^ ρ • ((T.matrix ^ ρ) ⊗ₖ (F ^ ρ))) ∧
      rkStepMatrix T F h =
        1 + ∑ k ∈ Finset.range (s * n), p.coeff k •
          ∑ ρ ∈ Finset.range (k + 1),
            ((Nat.choose k ρ : ℝ) * (-1 : ℝ) ^ ρ * h ^ (ρ + 1) *
              dotProduct T.weights (T.matrix ^ ρ *ᵥ fun _ ↦ 1)) • F ^ (ρ + 1) := by
  rcases Nat.eq_zero_or_pos (s * n) with hsn0 | hsn_pos
  · have hsn_eq : Fintype.card (Fin s × Fin n) = 0 := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using hsn0
    have : IsEmpty (Fin s × Fin n) := Fintype.card_eq_zero_iff.mp hsn_eq
    refine ⟨0, by simp, ?_, ?_⟩
    · rw [hsn0, Finset.range_zero, Finset.sum_empty]
      exact Subsingleton.elim _ _
    · rw [hsn0, Finset.range_zero, Finset.sum_empty, add_zero, rkStepMatrix_def]
      have hzero :
          h • (rkWeightKronecker T * (rkStageMatrix T F h)⁻¹ * rkOnesKronecker F) =
            (0 : Matrix (Fin n) (Fin n) ℝ) := by
        have hmid : (rkStageMatrix T F h)⁻¹ = 0 := Subsingleton.elim _ _
        rw [hmid, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
      rw [hzero, add_zero]
  obtain ⟨p, hp_deg, hp⟩ := exists_poly_inv_of_isUnit (rkStageMatrix T F h)
    ((isSuitableStepsize_iff T F h).mp hs)
  have hp_card : p.natDegree ≤ s * n - 1 := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hp_deg
  have hsupp_sub : p.support ⊆ Finset.range (s * n) := by
    intro k hk
    rw [Finset.mem_range]
    have hk_le := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp_card
    omega
  have hinv_exp : (rkStageMatrix T F h)⁻¹ =
      ∑ k ∈ Finset.range (s * n), p.coeff k •
        ∑ ρ ∈ Finset.range (k + 1),
          (Nat.choose k ρ : ℝ) • ((-h) ^ ρ • ((T.matrix ^ ρ) ⊗ₖ (F ^ ρ))) := by
    rw [hp, aeval_eq_sum_support, Finset.sum_subset hsupp_sub]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [rkStageMatrix_pow]
    · intro k _ hk_not
      simp [Polynomial.notMem_support_iff.mp hk_not]
  refine ⟨p, hp_card, hinv_exp, ?_⟩
  rw [rkStepMatrix_def, hinv_exp, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm h (p.coeff k), Matrix.mul_sum, Matrix.sum_mul,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    rkWeightKronecker_mul_pow_kronecker_mul_rkOnesKronecker, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [neg_pow, pow_succ]
  ring

private lemma exists_raw_poly_rkStepMatrix_eq {s n : ℕ} (T : ButcherTableau s)
    (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (hs : IsSuitableStepsize T F h) :
    ∃ P : Polynomial ℝ, rkStepMatrix T F h = Polynomial.aeval F P := by
  obtain ⟨p, _, _, hah⟩ := exists_poly_ah_as_polynomial T F h hs
  let c : ℕ → ℕ → ℝ := fun k ρ ↦
    (Nat.choose k ρ : ℝ) * (-1 : ℝ) ^ ρ * h ^ (ρ + 1) *
      dotProduct T.weights (T.matrix ^ ρ *ᵥ fun _ ↦ 1)
  refine ⟨1 + ∑ k ∈ Finset.range (s * n), Polynomial.C (p.coeff k) *
      ∑ ρ ∈ Finset.range (k + 1), Polynomial.C (c k ρ) * Polynomial.X ^ (ρ + 1), ?_⟩
  rw [hah]
  simp only [map_add, map_one, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul, Finset.smul_sum, smul_smul]
  rfl

/-- When `0 < n` and `IsSuitableStepsize T F h`, there exists a polynomial `q : Polynomial ℝ` of
degree strictly less than `n` such that `rkStepMatrix T F h = Polynomial.aeval F q`. -/
theorem exists_poly_rkStepMatrix_eq_natDegree_lt {s n : ℕ} (hn : 0 < n) (T : ButcherTableau s)
    (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (hs : IsSuitableStepsize T F h) :
    ∃ q : Polynomial ℝ, q.natDegree < n ∧ rkStepMatrix T F h = Polynomial.aeval F q := by
  obtain ⟨P, hP⟩ := exists_raw_poly_rkStepMatrix_eq T F h hs
  refine ⟨P %ₘ F.charpoly, ?_, ?_⟩
  · have hdeg : F.charpoly.natDegree = n := by simp
    have hne : F.charpoly ≠ 1 := fun h1 ↦ by
      have := congr_arg Polynomial.natDegree h1
      rw [hdeg, Polynomial.natDegree_one] at this
      omega
    exact (Polynomial.natDegree_modByMonic_lt P (Matrix.charpoly_monic F) hne).trans_eq hdeg
  · have hdiv := congr_arg (Polynomial.aeval F)
      (Polynomial.modByMonic_add_div P F.charpoly)
    rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero] at hdiv
    exact hP.trans hdiv.symm

/-- Under `IsSuitableStepsize T F h`, there exists a polynomial `q : Polynomial ℝ` of degree at
most `n` such that `rkStepMatrix T F h = Polynomial.aeval F q`. -/
theorem exists_poly_rkStepMatrix_eq {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (hs : IsSuitableStepsize T F h) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ n ∧ rkStepMatrix T F h = Polynomial.aeval F q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, by simp, ?_⟩
    ext i
    exact Fin.elim0 i
  · obtain ⟨q, hq_lt, hq_eq⟩ := exists_poly_rkStepMatrix_eq_natDegree_lt hn T F h hs
    exact ⟨q, hq_lt.le, hq_eq⟩

/-- Counterexample showing that the binomial expansion of `(rkStageMatrix T F h) ^ 1` requires the
alternating sign `(-1) ^ ρ`: for `s = 1`, `n = 1`, `T = backwardEulerTableau`, `F = 1`,
`h = 1 / 2`, `(rkStageMatrix T F h) ^ 1` does not equal the signless sum
`∑ ρ ∈ Finset.range 2, (Nat.choose 1 ρ : ℝ) • (h ^ ρ • ((T.matrix ^ ρ) ⊗ₖ (F ^ ρ)))`. -/
theorem remark24_binomial_sign_counterexample :
    let T := backwardEulerTableau
    let F : Matrix (Fin 1) (Fin 1) ℝ := 1
    let h : ℝ := 1 / 2
    (rkStageMatrix T F h) ^ 1 ≠
      ∑ ρ ∈ Finset.range 2, (Nat.choose 1 ρ : ℝ) • (h ^ ρ • ((T.matrix ^ ρ) ⊗ₖ (F ^ ρ))) := by
  intro T F h heq
  have h00 := congr_fun₂ heq (0, 0) (0, 0)
  simp [T, F, h, Finset.sum_range_succ] at h00
  norm_num at h00

private lemma aeval_mulVec_of_mulVec_eq_smul {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℝ} {μ : ℝ} (hv : F *ᵥ v = μ • v) (q : Polynomial ℝ) :
    Polynomial.aeval F q *ᵥ v = q.eval μ • v := by
  have hpow : ∀ k : ℕ, (F ^ k) *ᵥ v = μ ^ k • v := fun k ↦ by
    induction k with
    | zero => simp [Matrix.one_mulVec]
    | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, mul_comm,
          ← pow_succ]
  rw [aeval_eq_sum_support, Matrix.sum_mulVec, Polynomial.eval_eq_sum]
  simp only [Matrix.smul_mulVec, hpow, smul_smul, ← Finset.sum_smul]
  rfl

/-- Under `IsSuitableStepsize T F h`, every eigenvector `v` of `F` is an eigenvector of
`rkStepMatrix T F h`. -/
theorem rkStepMatrix_mulVec_of_eigenvector {s n : ℕ} {T : ButcherTableau s}
    {F : Matrix (Fin n) (Fin n) ℝ} {h : ℝ} (hs : IsSuitableStepsize T F h)
    {v : Fin n → ℝ} {μ : ℝ} (hv : F *ᵥ v = μ • v) :
    ∃ lam : ℝ, rkStepMatrix T F h *ᵥ v = lam • v := by
  obtain ⟨q, _, hq⟩ := exists_poly_rkStepMatrix_eq T F h hs
  exact ⟨q.eval μ, by rw [hq, aeval_mulVec_of_mulVec_eq_smul hv q]⟩

/-- Under `IsSuitableStepsize T F h`, if `F` is diagonalizable (`F.IsDiagonalizable`), then
`rkStepMatrix T F h` is also diagonalizable. -/
theorem rkStepMatrix_isDiagonalizable_of_isDiagonalizable {s n : ℕ} {T : ButcherTableau s}
    {F : Matrix (Fin n) (Fin n) ℝ} {h : ℝ} (hs : IsSuitableStepsize T F h)
    (hdiag : F.IsDiagonalizable) : (rkStepMatrix T F h).IsDiagonalizable := by
  obtain ⟨q, _, hq⟩ := exists_poly_rkStepMatrix_eq T F h hs
  exact hq ▸ hdiag.aeval q

/-- Under `IsSuitableStepsize T F h`, any matrix `P` that diagonalizes `F` also diagonalizes
`rkStepMatrix T F h`. -/
theorem rkStepMatrix_diagonalizes_of_diagonalizes {s n : ℕ} {T : ButcherTableau s}
    {F : Matrix (Fin n) (Fin n) ℝ} {h : ℝ} (hs : IsSuitableStepsize T F h)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P) {d : Fin n → ℝ}
    (hd : P⁻¹ * F * P = Matrix.diagonal d) :
    ∃ d' : Fin n → ℝ, P⁻¹ * rkStepMatrix T F h * P = Matrix.diagonal d' := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  obtain ⟨q, _, hq⟩ := exists_poly_rkStepMatrix_eq T F h hs
  have hconj_pow : ∀ k : ℕ, P⁻¹ * F ^ k * P = Matrix.diagonal (fun i ↦ d i ^ k) := fun k ↦ by
    induction k with
    | zero =>
        rw [pow_zero, Matrix.mul_one, Matrix.nonsing_inv_mul _ hP_det]
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    | succ k ih =>
        calc P⁻¹ * F ^ (k + 1) * P
            = P⁻¹ * (F ^ k * (1 * F)) * P := by rw [pow_succ, Matrix.one_mul]
          _ = P⁻¹ * (F ^ k * (P * P⁻¹ * F)) * P := by rw [Matrix.mul_nonsing_inv _ hP_det]
          _ = (P⁻¹ * F ^ k * P) * (P⁻¹ * F * P) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i ↦ d i ^ k) * Matrix.diagonal d := by rw [ih, hd]
          _ = Matrix.diagonal (fun i ↦ d i ^ (k + 1)) := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 1 with i
  refine ⟨fun i ↦ q.eval (d i), ?_⟩
  rw [hq, aeval_eq_sum_support, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, hconj_pow]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
    Polynomial.eval_eq_sum]
  split_ifs <;> simp [Polynomial.sum_def]

/-- Under `IsSuitableStepsize T F h`, if `F` is diagonalizable via some invertible `P`, then the
same `P` diagonalizes `rkStepMatrix T F h`. -/
theorem rkStepMatrix_diagonalizable_of_diagonalizable {s n : ℕ} {T : ButcherTableau s}
    {F : Matrix (Fin n) (Fin n) ℝ} {h : ℝ} (hs : IsSuitableStepsize T F h)
    (hdiag : ∃ P : Matrix (Fin n) (Fin n) ℝ,
      IsUnit P ∧ ∃ d : Fin n → ℝ, P⁻¹ * F * P = Matrix.diagonal d) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧
      (∃ d : Fin n → ℝ, P⁻¹ * F * P = Matrix.diagonal d) ∧
      ∃ d' : Fin n → ℝ, P⁻¹ * rkStepMatrix T F h * P = Matrix.diagonal d' := by
  obtain ⟨P, hP, d, hd⟩ := hdiag
  exact ⟨P, hP, ⟨d, hd⟩, rkStepMatrix_diagonalizes_of_diagonalizes hs hP hd⟩

end Remark24

/-! ### 2. Order of Convergence and Global Error Bounds -/

section ConvergenceOrder

/-- `(T, F)` has order `p : ℕ` if there exists `h₀ > 0` such that every `h ∈ (0, h₀]` is suitable
and for every `x₀` there is `C ≥ 0` with Euclidean local error
`‖exp(h F) x₀ - A_h x₀‖₂ ≤ C h ^ (p + 1)` on `(0, h₀]`. -/
def HasRKOrder {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) : Prop :=
  ∃ h₀ > 0, (∀ h ∈ Set.Ioc 0 h₀, IsSuitableStepsize T F h) ∧
    ∀ x₀ : Fin n → ℝ, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
      ‖WithLp.toLp 2 (linearFlow F h x₀) - WithLp.toLp 2 (rkStepMatrix T F h *ᵥ x₀)‖ ≤
        C * h ^ (p + 1)

/-- Definitional unfolding of `HasRKOrder`. -/
theorem hasRKOrder_def {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) :
    HasRKOrder T F p =
      (∃ h₀ > 0, (∀ h ∈ Set.Ioc 0 h₀, IsSuitableStepsize T F h) ∧
        ∀ x₀ : Fin n → ℝ, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
          ‖WithLp.toLp 2 (linearFlow F h x₀) - WithLp.toLp 2 (rkStepMatrix T F h *ᵥ x₀)‖ ≤
            C * h ^ (p + 1)) := rfl

/-- Characterization of `HasRKOrder`. -/
@[simp, grind =]
theorem hasRKOrder_iff {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) :
    HasRKOrder T F p ↔
      ∃ h₀ > 0, (∀ h ∈ Set.Ioc 0 h₀, IsSuitableStepsize T F h) ∧
        ∀ x₀ : Fin n → ℝ, ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀,
          ‖WithLp.toLp 2 (linearFlow F h x₀) - WithLp.toLp 2 (rkStepMatrix T F h *ᵥ x₀)‖ ≤
            C * h ^ (p + 1) := Iff.rfl

private lemma toEuclideanCLM_exp_smul {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (NormedSpace.exp (t • F)) =
      NormedSpace.exp (t • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) F) := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toFun := e, map_add' := map_add e, map_smul' := map_smul e }
  have hcont : Continuous e := by
    open scoped Matrix.Norms.Operator in
    exact L.continuous_of_finiteDimensional
  have hsum : Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (t • F) ^ k :=
    open scoped Matrix.Norms.Operator in NormedSpace.expSeries_summable' (t • F)
  have hexp_mat : NormedSpace.exp (t • F) = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (t • F) ^ k :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) (t • F)
  have hmap : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (t • e F) ^ k)
      (e (NormedSpace.exp (t • F))) := by
    have h := hsum.hasSum.map e hcont
    rw [← hexp_mat] at h
    refine h.congr_fun fun k ↦ ?_
    simp [e, map_smul, map_pow]
  exact hmap.tsum_eq.symm.trans (congrFun (NormedSpace.exp_eq_tsum ℝ) (t • e F)).symm

private lemma norm_exp_sub_finset_sum_le {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ]
    [CompleteSpace ℬ] (h1 : ‖(1 : ℬ)‖ ≤ 1) (m : ℕ) (A : ℬ) :
    ‖NormedSpace.exp A - ∑ k ∈ Finset.range m, ((k.factorial : ℝ)⁻¹) • A ^ k‖ ≤
      ‖A‖ ^ m * Real.exp ‖A‖ := by
  have hexp : NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k :=
    congrFun (NormedSpace.exp_eq_tsum ℝ) A
  have hsum : Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k :=
    NormedSpace.expSeries_summable' A
  have htail :
      (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • A ^ k) -
          ∑ k ∈ Finset.range m, ((k.factorial : ℝ)⁻¹) • A ^ k =
        ∑' k : ℕ, (((k + m).factorial : ℝ)⁻¹) • A ^ (k + m) := by
    rw [← hsum.sum_add_tsum_nat_add m, add_sub_cancel_left]
  have hsum_tail_norm : Summable fun k : ℕ ↦ ‖(((k + m).factorial : ℝ)⁻¹) • A ^ (k + m)‖ :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A).comp_injective (add_left_injective m)
  have hsum_rhs : Summable fun k : ℕ ↦ ‖A‖ ^ m * (((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖A‖).mul_left (‖A‖ ^ m) |>.congr fun k ↦ by
      simp [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg A) _)]
  have hpow_le : ∀ r : ℕ, ‖A ^ r‖ ≤ ‖A‖ ^ r := fun r ↦ by
    cases r with
    | zero => simpa using h1
    | succ r => exact norm_pow_le' A (Nat.succ_pos r)
  rw [hexp, htail]
  calc ‖∑' k : ℕ, (((k + m).factorial : ℝ)⁻¹) • A ^ (k + m)‖
      ≤ ∑' k : ℕ, ‖(((k + m).factorial : ℝ)⁻¹) • A ^ (k + m)‖ :=
        norm_tsum_le_tsum_norm hsum_tail_norm
    _ ≤ ∑' k : ℕ, ‖A‖ ^ m * (((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k) := by
        refine hsum_tail_norm.tsum_le_tsum (fun k ↦ ?_) hsum_rhs
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        have hfac : (((k + m).factorial : ℝ)⁻¹) ≤ ((k.factorial : ℝ)⁻¹) :=
          inv_anti₀ (Nat.cast_pos.mpr k.factorial_pos)
            (by exact_mod_cast Nat.factorial_le (Nat.le_add_right k m))
        calc (((k + m).factorial : ℝ)⁻¹) * ‖A ^ (k + m)‖
            ≤ ((k.factorial : ℝ)⁻¹) * ‖A‖ ^ (k + m) :=
              mul_le_mul hfac (hpow_le _) (norm_nonneg _)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
          _ = ‖A‖ ^ m * (((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k) := by rw [pow_add]; ring
    _ = ‖A‖ ^ m * ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * ‖A‖ ^ k := tsum_mul_left
    _ = ‖A‖ ^ m * Real.exp ‖A‖ := by
        congr 1; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]; rfl

private lemma norm_exp_smul_le {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℝ ℬ] [CompleteSpace ℬ]
    (h1 : ‖(1 : ℬ)‖ ≤ 1) (A : ℬ) {h : ℝ} (hh : 0 ≤ h) :
    ‖NormedSpace.exp (h • A)‖ ≤ Real.exp (h * ‖A‖) := by
  have h0 := norm_exp_sub_finset_sum_le h1 0 (h • A)
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul, norm_smul,
    Real.norm_of_nonneg hh] at h0
  exact h0

private lemma real_exp_le_one_add_mul_exp {u M : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    Real.exp u ≤ 1 + u * Real.exp M := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp (a := 0) (b := u) hu_pos
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    have hc_le : Real.exp c ≤ Real.exp M := Real.exp_le_exp.mpr (hc.2.le.trans huM)
    rw [Real.exp_zero, sub_zero, eq_div_iff hu_pos.ne'] at hslope
    linarith [mul_le_mul_of_nonneg_right hc_le hu_pos.le]

private lemma gronwallEnvelope_mono {Λ t₁ t₂ : ℝ} (hΛ : 0 ≤ Λ) (ht : t₁ ≤ t₂) :
    gronwallEnvelope Λ t₁ ≤ gronwallEnvelope Λ t₂ := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simpa [gronwallEnvelope_zero_left] using ht
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hΛ_pos.le)) 1)
      hΛ_pos.le

private lemma uniform_local_error_of_hasRKOrder {s n p : ℕ} {T : ButcherTableau s}
    {F : Matrix (Fin n) (Fin n) ℝ} (hord : HasRKOrder T F p) :
    ∃ h₀ > 0, (∀ h ∈ Set.Ioc 0 h₀, IsSuitableStepsize T F h) ∧
      ∃ C_loc ≥ 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ x₀ : Fin n → ℝ,
        ‖WithLp.toLp 2 (linearFlow F h x₀) - WithLp.toLp 2 (rkStepMatrix T F h *ᵥ x₀)‖ ≤
          C_loc * ‖WithLp.toLp 2 x₀‖ * h ^ (p + 1) := by
  obtain ⟨h₀, hh₀, hs, hpt⟩ := hord
  choose C hC_nn hC_le using fun j : Fin n ↦ hpt (Pi.single j 1)
  refine ⟨h₀, hh₀, hs, ∑ j : Fin n, C j, Finset.sum_nonneg fun j _ ↦ hC_nn j, fun h hh x₀ ↦ ?_⟩
  let E : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (h • F) - rkStepMatrix T F h
  have hdecomp : x₀ = ∑ j : Fin n, x₀ j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hE_apply : ∀ v : Fin n → ℝ,
      WithLp.toLp 2 (linearFlow F h v) - WithLp.toLp 2 (rkStepMatrix T F h *ᵥ v) =
        WithLp.toLp 2 (E *ᵥ v) := fun v ↦ by
    ext i; simp [E, linearFlow_def, Matrix.sub_mulVec]
  have hdiff : WithLp.toLp 2 (linearFlow F h x₀) - WithLp.toLp 2 (rkStepMatrix T F h *ᵥ x₀) =
      ∑ j : Fin n, x₀ j • (WithLp.toLp 2 (linearFlow F h (Pi.single j 1)) -
        WithLp.toLp 2 (rkStepMatrix T F h *ᵥ Pi.single j 1)) := by
    rw [hE_apply]; simp_rw [hE_apply]; nth_rw 1 [hdecomp]; rw [Matrix.mulVec_sum]
    ext i; simp [Matrix.mulVec_smul]
  rw [hdiff]
  calc ‖∑ j : Fin n, x₀ j • (WithLp.toLp 2 (linearFlow F h (Pi.single j 1)) -
          WithLp.toLp 2 (rkStepMatrix T F h *ᵥ Pi.single j 1))‖
      ≤ ∑ j : Fin n, ‖x₀ j • (WithLp.toLp 2 (linearFlow F h (Pi.single j 1)) -
          WithLp.toLp 2 (rkStepMatrix T F h *ᵥ Pi.single j 1))‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, |x₀ j| * ‖WithLp.toLp 2 (linearFlow F h (Pi.single j 1)) -
          WithLp.toLp 2 (rkStepMatrix T F h *ᵥ Pi.single j 1)‖ := by simp [norm_smul]
    _ ≤ ∑ j : Fin n, ‖WithLp.toLp 2 x₀‖ * (C j * h ^ (p + 1)) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ (hC_le j h hh) (norm_nonneg _)
          (norm_nonneg _)
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x₀) j
    _ = (∑ j : Fin n, C j) * ‖WithLp.toLp 2 x₀‖ * h ^ (p + 1) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- Uniform global convergence theorem: if `(T, F)` has order `p`, then on every finite time
horizon `[0, T_end]` (`T_end ≥ 0`) there exist `h₀ > 0` and `C ≥ 0` such that for all
`h ∈ (0, h₀]`, `i * h ≤ T_end`, and `x₀ : Fin n → ℝ`,
`‖x(i h; x₀) - A_h ^ i x₀‖₂ ≤ C ‖x₀‖₂ h ^ p`. -/
theorem rk_global_error_bound_uniform {s n p : ℕ} {T : ButcherTableau s}
    {F : Matrix (Fin n) (Fin n) ℝ} (hord : HasRKOrder T F p) {T_end : ℝ} (hT : 0 ≤ T_end) :
    ∃ h₀ > 0, (∀ h ∈ Set.Ioc 0 h₀, IsSuitableStepsize T F h) ∧
      ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ i : ℕ, (i : ℝ) * h ≤ T_end → ∀ x₀ : Fin n → ℝ,
        ‖WithLp.toLp 2 (linearFlow F ((i : ℝ) * h) x₀) -
          WithLp.toLp 2 (rkStepMatrix T F h ^ i *ᵥ x₀)‖ ≤
          C * ‖WithLp.toLp 2 x₀‖ * h ^ p := by
  obtain ⟨h₀, hh₀, hs, C_loc, hC_loc_nn, hloc⟩ := uniform_local_error_of_hasRKOrder hord
  let opF : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) F
  let L : ℝ := ‖opF‖
  have hL : 0 ≤ L := norm_nonneg _
  let Λ : ℝ := L * Real.exp (h₀ * L) + C_loc * h₀ ^ p
  have hΛ : 0 ≤ Λ := add_nonneg (mul_nonneg hL (Real.exp_pos _).le)
    (mul_nonneg hC_loc_nn (pow_nonneg hh₀.le p))
  let C : ℝ := C_loc * Real.exp (T_end * L) * gronwallEnvelope Λ T_end
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg hC_loc_nn (Real.exp_pos _).le) (gronwallEnvelope_nonneg hΛ hT)
  refine ⟨h₀, hh₀, hs, C, hC, fun h hh i hiT x₀ ↦ ?_⟩
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun τ z ↦ WithLp.toLp 2 (rkStepMatrix T F τ *ᵥ z.ofLp)
  let φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun τ z ↦ WithLp.toLp 2 (linearFlow F τ z.ofLp)
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ WithLp.toLp 2 (linearFlow F t x₀)
  have hiter : ∀ k : ℕ, (Φ h)^[k] (WithLp.toLp 2 x₀) =
      WithLp.toLp 2 (rkStepMatrix T F h ^ k *ᵥ x₀) := fun k ↦ by
    induction k with
    | zero => simp [Matrix.one_mulVec]
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih]; dsimp [Φ]; rw [pow_succ', Matrix.mulVec_mulVec]
  have hflow_norm : ∀ τ : ℝ, 0 ≤ τ → ∀ z : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 (linearFlow F τ z.ofLp)‖ ≤ Real.exp (τ * L) * ‖z‖ := fun τ hτ z ↦ by
    have hto : WithLp.toLp 2 (linearFlow F τ z.ofLp) = NormedSpace.exp (τ • opF) z := by
      rw [linearFlow_def, ← toEuclideanCLM_exp_smul]; rfl
    rw [hto]
    exact (ContinuousLinearMap.le_opNorm _ z).trans
      (mul_le_mul_of_nonneg_right (norm_exp_smul_le ContinuousLinearMap.norm_id_le opF hτ)
        (norm_nonneg _))
  have hstab : ∀ u v : EuclideanSpace ℝ (Fin n),
      ‖Φ h u - Φ h v‖ ≤ (1 + h * Λ) * ‖u - v‖ := fun u v ↦ by
    have hlin : Φ h u - Φ h v = WithLp.toLp 2 (rkStepMatrix T F h *ᵥ (u - v).ofLp) := by
      ext j; simp [Φ, Matrix.mulVec_sub]
    have hsplit : WithLp.toLp 2 (rkStepMatrix T F h *ᵥ (u - v).ofLp) =
        WithLp.toLp 2 (linearFlow F h (u - v).ofLp) -
          (WithLp.toLp 2 (linearFlow F h (u - v).ofLp) -
            WithLp.toLp 2 (rkStepMatrix T F h *ᵥ (u - v).ofLp)) := by abel
    have htri : ‖WithLp.toLp 2 (rkStepMatrix T F h *ᵥ (u - v).ofLp)‖ ≤
        ‖WithLp.toLp 2 (linearFlow F h (u - v).ofLp)‖ +
          ‖WithLp.toLp 2 (linearFlow F h (u - v).ofLp) -
            WithLp.toLp 2 (rkStepMatrix T F h *ᵥ (u - v).ofLp)‖ := by
      calc ‖WithLp.toLp 2 (rkStepMatrix T F h *ᵥ (u - v).ofLp)‖
          = ‖WithLp.toLp 2 (linearFlow F h (u - v).ofLp) -
              (WithLp.toLp 2 (linearFlow F h (u - v).ofLp) -
                WithLp.toLp 2 (rkStepMatrix T F h *ᵥ (u - v).ofLp))‖ := by rw [← hsplit]
        _ ≤ _ := norm_sub_le _ _
    have hexp_le : Real.exp (h * L) ≤ 1 + h * (L * Real.exp (h₀ * L)) := by
      simpa [mul_assoc] using real_exp_le_one_add_mul_exp (mul_nonneg hh.1.le hL)
        (mul_le_mul_of_nonneg_right hh.2 hL)
    have hpow_le : h ^ (p + 1) ≤ h * h₀ ^ p := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1.le hh.2 p) hh.1.le
    have h1 := (hflow_norm h hh.1.le (u - v)).trans
      (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
    have h2 := (hloc h hh (u - v).ofLp).trans
      (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC_loc_nn (norm_nonneg _)))
    rw [hlin]
    refine htri.trans ((add_le_add h1 h2).trans_eq ?_)
    dsimp [Λ]; ring
  have href : ∀ m < i, y (((m : ℝ) + 1) * h) = φ h (y (m * h)) := fun m _ ↦ by
    dsimp [y, φ]; rw [add_mul, one_mul, add_comm ((m : ℝ) * h) h, linearFlow_add]
  have hloc_traj : ∀ m < i,
      ‖localTruncationDefect Φ φ h (y (m * h))‖ ≤
        (C_loc * Real.exp (T_end * L) * ‖WithLp.toLp 2 x₀‖) * h ^ (p + 1) := fun m hm ↦ by
    rw [localTruncationDefect_apply, norm_sub_rev]
    have hm_le : (m : ℝ) * h ≤ T_end :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le) hh.1.le).trans hiT
    have hy_bound : ‖y (m * h)‖ ≤ Real.exp (T_end * L) * ‖WithLp.toLp 2 x₀‖ :=
      (hflow_norm (m * h) (mul_nonneg (Nat.cast_nonneg m) hh.1.le) (WithLp.toLp 2 x₀)).trans
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm_le hL)) (norm_nonneg _))
    calc ‖φ h (y (m * h)) - Φ h (y (m * h))‖
        ≤ C_loc * ‖y (m * h)‖ * h ^ (p + 1) := hloc h hh (linearFlow F (m * h) x₀)
      _ ≤ C_loc * (Real.exp (T_end * L) * ‖WithLp.toLp 2 x₀‖) * h ^ (p + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hy_bound hC_loc_nn) (pow_nonneg hh.1.le _)
      _ = (C_loc * Real.exp (T_end * L) * ‖WithLp.toLp 2 x₀‖) * h ^ (p + 1) := by ring
  have hC_traj_nn : 0 ≤ C_loc * Real.exp (T_end * L) * ‖WithLp.toLp 2 x₀‖ :=
    mul_nonneg (mul_nonneg hC_loc_nn (Real.exp_pos _).le) (norm_nonneg _)
  have hgron := norm_iterate_sub_le_gronwallEnvelope (Φ := Φ) (φ := φ) (y := y) (p := p) (n := i)
    (WithLp.toLp 2 x₀) hh.1.le hΛ hC_traj_nn hstab href hloc_traj
  rw [norm_sub_rev, ← hiter]
  refine hgron.trans ?_
  rw [show y 0 = WithLp.toLp 2 x₀ by simp [y], sub_self, norm_zero, mul_zero, zero_add]
  calc C_loc * Real.exp (T_end * L) * ‖WithLp.toLp 2 x₀‖ * h ^ p * gronwallEnvelope Λ (i * h)
      ≤ C_loc * Real.exp (T_end * L) * ‖WithLp.toLp 2 x₀‖ * h ^ p * gronwallEnvelope Λ T_end :=
        mul_le_mul_of_nonneg_left (gronwallEnvelope_mono hΛ hiT)
          (mul_nonneg hC_traj_nn (pow_nonneg hh.1.le p))
    _ = C * ‖WithLp.toLp 2 x₀‖ * h ^ p := by dsimp [C]; ring

/-- Pointwise global convergence theorem: if `(T, F)` has order `p`, then for any fixed
`x₀ : Fin n → ℝ` and finite horizon `T_end ≥ 0`, there exist `h₀ > 0` and `C ≥ 0` such that
`‖x(i h; x₀) - A_h ^ i x₀‖₂ ≤ C h ^ p` for all `h ∈ (0, h₀]` and `i * h ≤ T_end`. -/
theorem rk_global_error_bound {s n p : ℕ} {T : ButcherTableau s} {F : Matrix (Fin n) (Fin n) ℝ}
    (hord : HasRKOrder T F p) (x₀ : Fin n → ℝ) {T_end : ℝ} (hT : 0 ≤ T_end) :
    ∃ h₀ > 0, (∀ h ∈ Set.Ioc 0 h₀, IsSuitableStepsize T F h) ∧
      ∃ C ≥ 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ i : ℕ, (i : ℝ) * h ≤ T_end →
        ‖WithLp.toLp 2 (linearFlow F ((i : ℝ) * h) x₀) -
          WithLp.toLp 2 (rkStepMatrix T F h ^ i *ᵥ x₀)‖ ≤ C * h ^ p := by
  obtain ⟨h₀, hh₀, hs, C, hC, hbound⟩ := rk_global_error_bound_uniform hord hT
  exact ⟨h₀, hh₀, hs, C * ‖WithLp.toLp 2 x₀‖, mul_nonneg hC (norm_nonneg _),
    fun h hh i hiT ↦ hbound h hh i hiT x₀⟩

private lemma norm_exp_tail_mulVec_le {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (m : ℕ)
    {h : ℝ} (hh : h ∈ Set.Ioc 0 1) (x₀ : Fin n → ℝ) :
    let opF := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) F
    ‖(NormedSpace.exp (h • opF) -
        ∑ k ∈ Finset.range m, ((k.factorial : ℝ)⁻¹) • (h • opF) ^ k) (WithLp.toLp 2 x₀)‖ ≤
      ‖opF‖ ^ m * Real.exp ‖opF‖ * ‖WithLp.toLp 2 x₀‖ * h ^ m := by
  intro opF
  have htail := norm_exp_sub_finset_sum_le ContinuousLinearMap.norm_id_le m (h • opF)
  have hexp_le : Real.exp ‖h • opF‖ ≤ Real.exp ‖opF‖ := by
    rw [norm_smul, Real.norm_of_nonneg hh.1.le]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg _) hh.2)
  rw [norm_smul, Real.norm_of_nonneg hh.1.le] at htail hexp_le
  calc ‖(NormedSpace.exp (h • opF) -
          ∑ k ∈ Finset.range m, ((k.factorial : ℝ)⁻¹) • (h • opF) ^ k) (WithLp.toLp 2 x₀)‖
      ≤ ‖NormedSpace.exp (h • opF) -
          ∑ k ∈ Finset.range m, ((k.factorial : ℝ)⁻¹) • (h • opF) ^ k‖ * ‖WithLp.toLp 2 x₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((h * ‖opF‖) ^ m * Real.exp (h * ‖opF‖)) * ‖WithLp.toLp 2 x₀‖ :=
        mul_le_mul_of_nonneg_right htail (norm_nonneg _)
    _ ≤ ((h * ‖opF‖) ^ m * Real.exp ‖opF‖) * ‖WithLp.toLp 2 x₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (mul_nonneg hh.1.le (norm_nonneg _)) _))
          (norm_nonneg _)
    _ = ‖opF‖ ^ m * Real.exp ‖opF‖ * ‖WithLp.toLp 2 x₀‖ * h ^ m := by ring

/-- Explicit Euler (`forwardEulerTableau`) has order `1` on every continuous-time linear matrix `F`.
-/
theorem hasRKOrder_forwardEulerTableau {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    HasRKOrder forwardEulerTableau F 1 := by
  refine ⟨1, zero_lt_one, fun h _ ↦ isSuitableStepsize_forwardEuler F h, fun x₀ ↦ ?_⟩
  let opF := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) F
  refine ⟨‖opF‖ ^ 2 * Real.exp ‖opF‖ * ‖WithLp.toLp 2 x₀‖, by positivity, fun h hh ↦ ?_⟩
  have hflow : WithLp.toLp 2 (linearFlow F h x₀) =
      NormedSpace.exp (h • opF) (WithLp.toLp 2 x₀) := by
    rw [linearFlow_def, ← Matrix.toEuclideanCLM_toLp, toEuclideanCLM_exp_smul]
  have hdiff : WithLp.toLp 2 (linearFlow F h x₀) -
      WithLp.toLp 2 (rkStepMatrix forwardEulerTableau F h *ᵥ x₀) =
      (NormedSpace.exp (h • opF) -
        ∑ k ∈ Finset.range 2, ((k.factorial : ℝ)⁻¹) • (h • opF) ^ k) (WithLp.toLp 2 x₀) := by
    rw [hflow, rkStepMatrix_forwardEuler, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one,
      pow_one]
    ext i
    simp [opF, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  rw [hdiff]
  exact norm_exp_tail_mulVec_le F 2 hh x₀

/-- Heun's 2-stage explicit method (`heunTableau`) has order `2` on every continuous-time linear
matrix `F`. -/
theorem hasRKOrder_heunTableau {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    HasRKOrder heunTableau F 2 := by
  refine ⟨1, zero_lt_one, fun h _ ↦ isSuitableStepsize_heun F h, fun x₀ ↦ ?_⟩
  let opF := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) F
  refine ⟨‖opF‖ ^ 3 * Real.exp ‖opF‖ * ‖WithLp.toLp 2 x₀‖, by positivity, fun h hh ↦ ?_⟩
  have hflow : WithLp.toLp 2 (linearFlow F h x₀) =
      NormedSpace.exp (h • opF) (WithLp.toLp 2 x₀) := by
    rw [linearFlow_def, ← Matrix.toEuclideanCLM_toLp, toEuclideanCLM_exp_smul]
  have hstep : WithLp.toLp 2 (rkStepMatrix heunTableau F h *ᵥ x₀) =
      (∑ k ∈ Finset.range 3, ((k.factorial : ℝ)⁻¹) • (h • opF) ^ k) (WithLp.toLp 2 x₀) := by
    rw [rkStepMatrix_heun, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one,
      pow_one, Nat.factorial_two, Nat.cast_ofNat]
    have hpow2 : ((h • opF) ^ 2) (WithLp.toLp 2 x₀) =
        WithLp.toLp 2 ((h ^ 2) • (F ^ 2 *ᵥ x₀)) := by
      rw [smul_pow, sq opF]
      change (h ^ 2) • opF (opF (WithLp.toLp 2 x₀)) = _
      rw [Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec, ← sq]
      rfl
    have hrhs : ((1 + h • opF + (2⁻¹ : ℝ) • (h • opF) ^ 2 :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 x₀)) =
        WithLp.toLp 2 x₀ + h • opF (WithLp.toLp 2 x₀) +
          (2⁻¹ : ℝ) • ((h • opF) ^ 2) (WithLp.toLp 2 x₀) := rfl
    rw [hrhs, hpow2]
    ext i
    simp [opF, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ring
  have hdiff : WithLp.toLp 2 (linearFlow F h x₀) -
      WithLp.toLp 2 (rkStepMatrix heunTableau F h *ᵥ x₀) =
      (NormedSpace.exp (h • opF) -
        ∑ k ∈ Finset.range 3, ((k.factorial : ℝ)⁻¹) • (h • opF) ^ k) (WithLp.toLp 2 x₀) := by
    rw [hflow, hstep]; rfl
  rw [hdiff]
  exact norm_exp_tail_mulVec_le F 3 hh x₀

/-- Order sharpness witness: for `n = 1` and `F = 1`, explicit Euler (`forwardEulerTableau`) does
not have order `2`. -/
theorem not_hasRKOrder_forwardEulerTableau_two :
    ¬ HasRKOrder forwardEulerTableau (1 : Matrix (Fin 1) (Fin 1) ℝ) 2 := by
  rintro ⟨h₀, hh₀_pos, _, hpt⟩
  obtain ⟨C, hC_nn, hbound⟩ := hpt (fun _ ↦ 1)
  let h : ℝ := min h₀ (1 / (4 * (C + 1)))
  have hh_pos : 0 < h := lt_min hh₀_pos (by positivity)
  have hle := hbound h ⟨hh_pos, min_le_left _ _⟩
  have hexp : linearFlow (1 : Matrix (Fin 1) (Fin 1) ℝ) h (fun _ ↦ 1) 0 = Real.exp h := by
    have hdiag : h • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ h) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [linearFlow_def, hdiag, Matrix.exp_diagonal]
    simp [Matrix.mulVec_diagonal, Real.exp_eq_exp_ℝ]
  have heul : (rkStepMatrix forwardEulerTableau (1 : Matrix (Fin 1) (Fin 1) ℝ) h *ᵥ fun _ ↦ 1) 0 =
      1 + h := by
    rw [rkStepMatrix_forwardEuler]
    simp [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hnorm_ge : h ^ 2 / 2 ≤
      ‖WithLp.toLp 2 (linearFlow (1 : Matrix (Fin 1) (Fin 1) ℝ) h (fun _ ↦ 1)) -
        WithLp.toLp 2 (rkStepMatrix forwardEulerTableau (1 : Matrix (Fin 1) (Fin 1) ℝ) h *ᵥ
          fun _ ↦ 1)‖ := by
    have hcomp := PiLp.norm_apply_le
      (WithLp.toLp 2 (linearFlow (1 : Matrix (Fin 1) (Fin 1) ℝ) h (fun _ ↦ 1)) -
        WithLp.toLp 2 (rkStepMatrix forwardEulerTableau (1 : Matrix (Fin 1) (Fin 1) ℝ) h *ᵥ
          fun _ ↦ 1)) 0
    have hexp_sum := Real.sum_le_exp_of_nonneg hh_pos.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hexp_sum
    have h0_eq : (WithLp.toLp 2 (linearFlow (1 : Matrix (Fin 1) (Fin 1) ℝ) h (fun _ ↦ 1)) -
        WithLp.toLp 2 (rkStepMatrix forwardEulerTableau (1 : Matrix (Fin 1) (Fin 1) ℝ) h *ᵥ
          fun _ ↦ 1)) 0 = Real.exp h - (1 + h) := by simp [hexp, heul]
    rw [h0_eq, Real.norm_eq_abs] at hcomp
    exact (by linarith : h ^ 2 / 2 ≤ Real.exp h - (1 + h)).trans ((le_abs_self _).trans hcomp)
  have hch : C * h < 1 / 4 := by
    have h2 : C * h ≤ C / (4 * (C + 1)) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_nn).trans_eq (by ring)
    exact h2.trans_lt (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hfinal := hnorm_ge.trans hle
  have hpow3 : C * h ^ (2 + 1) = (C * h) * h ^ 2 := by ring
  rw [hpow3] at hfinal
  have hsq_pos : 0 < h ^ 2 := sq_pos_of_pos hh_pos
  nlinarith

end ConvergenceOrder

end Papers.arxiv_2109_06765
