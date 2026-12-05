module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Towards a Singular Value
   Decomposition and spectral theory for all rings", arXiv:2112.10247,
   https://arxiv.org/abs/2112.10247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10247.FreeMonoids
public import Papers.arxiv_2112_10247.StarRings

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Real Dual Numbers with Conjugation Involution (`arXiv:2112.10247`, §§1, 4)

Formalizes **Theorem 3 Row 5** (`svds_via_monoids.tex:96-114, 364-366, 421-423`) and
**Theorem 4 Row 5** (`svds_via_monoids.tex:447-449, 478`, twofold literal disproof and sharp
repair) of Ran Gutin, *"Towards a Singular Value Decomposition and spectral theory for all
rings"* (`arXiv:2112.10247v1`), under standard Lean axioms.

## Main declarations

- `conjDualBlock2`, `conjDualHermBlock2`, `theorem_3_row5`
- `theorem_4_row5_not_hermitian`, `theorem_4_row5_disproof`, `theorem_4_row5_repaired`

## Formalization notes

In Theorem 4 Row 5 (`svds_via_monoids.tex:447-449`, `arXiv:2112.10247v1`), the table lists
`{[x] : x > 0} ∪ {[[x, -yε], [yε, x]] : x > 0, y > 0} ∪ {[yε] : y > 0} ∪ {[0]}` for
`HermBar ConjDualNumber`. First, `[yε]` (`y > 0`) is not self-adjoint
(`theorem_4_row5_not_hermitian`); second, the remaining set omits `x ≤ 0`
(`theorem_4_row5_disproof`). The sharp generating set is proved in `theorem_4_row5_repaired`.
-/

public section

namespace Papers.arxiv_2112_10247

open Matrix

/-! ### 1. Public `2 × 2` Block Constructors and Dual-Number Matrix Algebra -/

/-- The `2 × 2` matrix `[[x, -yε], [yε, x]]` over `ConjDualNumber`. -/
def conjDualBlock2 (x y : ℝ) : Mat ConjDualNumber :=
  ⟨2, 2, Matrix.of ![![ConjDualNumber.mkPair x 0, ConjDualNumber.mkPair 0 (-y)],
    ![ConjDualNumber.mkPair 0 y, ConjDualNumber.mkPair x 0]]⟩

@[simp] theorem conjDualBlock2_rows (x y : ℝ) : (conjDualBlock2 x y).rows = 2 := by rfl
@[simp] theorem conjDualBlock2_cols (x y : ℝ) : (conjDualBlock2 x y).cols = 2 := by rfl

/-- The `2 × 2` self-adjoint matrix `[[x, -yε], [yε, x]]` in `Herm ConjDualNumber`. -/
def conjDualHermBlock2 (x y : ℝ) : Herm ConjDualNumber where
  dim := 2
  matrix := Matrix.of ![![ConjDualNumber.mkPair x 0, ConjDualNumber.mkPair 0 (-y)],
    ![ConjDualNumber.mkPair 0 y, ConjDualNumber.mkPair x 0]]
  isHermitian := by ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

@[simp] theorem conjDualHermBlock2_dim (x y : ℝ) : (conjDualHermBlock2 x y).dim = 2 := by rfl
private lemma conjDual_ext {a b : ConjDualNumber}
    (h1 : a.val.fst = b.val.fst) (h2 : a.val.snd = b.val.snd) : a = b :=
  ConjDualNumber.ext (TrivSqZeroExt.ext h1 h2)
private lemma mkPair_mul (x₁ y₁ x₂ y₂ : ℝ) :
    ConjDualNumber.mkPair x₁ y₁ * ConjDualNumber.mkPair x₂ y₂ =
      ConjDualNumber.mkPair (x₁ * x₂) (x₁ * y₂ + x₂ * y₁) :=
  conjDual_ext (by simp [TrivSqZeroExt.fst_mul]) (by simp [TrivSqZeroExt.snd_mul, mul_comm])
private lemma sum_val {ι : Type*} (s : Finset ι) (f : ι → ConjDualNumber) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  exact Finset.induction_on s rfl fun a s ha ih ↦ by simp [Finset.sum_insert ha, ih]
private lemma multiset_count_eq_sum_ite {α : Type*} [DecidableEq α] (a : α) (s : Multiset α) :
    Multiset.count a s = (s.map fun x ↦ if x = a then 1 else 0).sum := by
  refine Multiset.induction_on s (by simp) fun x t ih ↦ ?_
  rw [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ih]; by_cases h : x = a
  · subst h; simp [add_comm]
  · simp [h, Ne.symm h]
private lemma blockDiagMat_apply_split {R : Type*} [Zero R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (i : Fin (m₁ + m₂)) (j : Fin (n₁ + n₂)) :
    blockDiagMat A B i j =
      if hi : i.val < m₁ then
        if hj : j.val < n₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if hj : j.val < n₁ then 0
        else B ⟨i.val - m₁, by omega⟩ ⟨j.val - n₁, by omega⟩ := by
  rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp
private def matFst {m n : ℕ} (M : Matrix (Fin m) (Fin n) ConjDualNumber) :
    Matrix (Fin m) (Fin n) ℝ := M.map fun z ↦ z.val.fst
private def matSnd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ConjDualNumber) :
    Matrix (Fin m) (Fin n) ℝ := M.map fun z ↦ z.val.snd
private def mkCMat {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ConjDualNumber :=
  Matrix.of fun i j ↦ ConjDualNumber.mkPair (A i j) (B i j)

@[simp] private lemma matFst_mkCMat {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matFst (mkCMat A B) = A := by ext i j; simp [matFst, mkCMat]
@[simp] private lemma matSnd_mkCMat {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matSnd (mkCMat A B) = B := by ext i j; simp [matSnd, mkCMat]
private lemma mkCMat_eta {m n : ℕ} (M : Matrix (Fin m) (Fin n) ConjDualNumber) :
    mkCMat (matFst M) (matSnd M) = M := by ext i j <;> simp [mkCMat, matFst, matSnd]
private lemma mkCMat_one (n : ℕ) : mkCMat (1 : Matrix (Fin n) (Fin n) ℝ) 0 = 1 := by
  ext i j <;> (by_cases h : i = j <;> simp [mkCMat, h, Matrix.one_apply])
private lemma mkCMat_zero {m n : ℕ} :
    mkCMat (0 : Matrix (Fin m) (Fin n) ℝ) 0 = 0 := by ext i j <;> simp [mkCMat]
private lemma mkCMat_conjTranspose {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (mkCMat A B)ᴴ = mkCMat Aᵀ (-Bᵀ) := by ext i j <;> simp [mkCMat]
private lemma castMatrix_mkCMat {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A B : Matrix (Fin m₁) (Fin n₁) ℝ) :
    castMatrix hm hn (mkCMat A B) = mkCMat (castMatrix hm hn A) (castMatrix hm hn B) := by
  subst hm hn; rfl
private lemma mkCMat_blockDiagMat {m₁ n₁ m₂ n₂ : ℕ}
    (A₁ B₁ : Matrix (Fin m₁) (Fin n₁) ℝ) (A₂ B₂ : Matrix (Fin m₂) (Fin n₂) ℝ) :
    blockDiagMat (mkCMat A₁ B₁) (mkCMat A₂ B₂) =
      mkCMat (blockDiagMat A₁ A₂) (blockDiagMat B₁ B₂) := by
  ext i j <;> (rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp [mkCMat])
private lemma blockDiagMat_scalar_one (x : ℝ) (n₁ n₂ : ℕ) :
    blockDiagMat (x • (1 : Matrix (Fin n₁) (Fin n₁) ℝ))
      (x • (1 : Matrix (Fin n₂) (Fin n₂) ℝ)) = x • (1 : Matrix (Fin (n₁ + n₂)) _ ℝ) := by
  ext i j; rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;>
    simp [Matrix.one_apply, Fin.ext_iff] <;> omega
private lemma mkCMat_mul {m k n : ℕ}
    (A₁ B₁ : Matrix (Fin m) (Fin k) ℝ) (A₂ B₂ : Matrix (Fin k) (Fin n) ℝ) :
    mkCMat A₁ B₁ * mkCMat A₂ B₂ = mkCMat (A₁ * A₂) (A₁ * B₂ + B₁ * A₂) := by
  ext i j
  · simp only [Matrix.mul_apply, mkCMat, Matrix.of_apply, ConjDualNumber.mkPair_val_fst,
      sum_val, TrivSqZeroExt.fst_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [mkPair_mul]
  · simp only [Matrix.mul_apply, Matrix.add_apply, mkCMat, Matrix.of_apply,
      ConjDualNumber.mkPair_val_snd, sum_val, TrivSqZeroExt.snd_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [mkPair_mul, mul_comm]
private lemma isHermitian_conjDual_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ConjDualNumber) :
    M.IsHermitian ↔ (matFst M)ᵀ = matFst M ∧ (matSnd M)ᵀ = -(matSnd M) := by
  constructor
  · intro h; have h1 := congrArg matFst h.eq; have h2 := congrArg matSnd h.eq
    rw [← mkCMat_eta M, mkCMat_conjTranspose, matFst_mkCMat, matFst_mkCMat] at h1
    rw [← mkCMat_eta M, mkCMat_conjTranspose, matSnd_mkCMat, matSnd_mkCMat] at h2
    exact ⟨h1, by rw [← neg_inj, neg_neg, h2]⟩
  · rintro ⟨h1, h2⟩
    rw [Matrix.IsHermitian, ← mkCMat_eta M, mkCMat_conjTranspose, h1, h2, neg_neg]

/-! ### 2. Unitary Matrices over `ConjDualNumber` and Orthogonal Extension -/

private lemma orth_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff _ _).mpr (by
    rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ)
private lemma orth_row_dot {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    (fun a ↦ Q i a) ⬝ᵥ (fun a ↦ Q j a) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using
    congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp hQ) i) j
private lemma transpose_mul_self_isHermitian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp [Matrix.transpose_mul]
private lemma isUnitary_mkCMat_orth_symm {n : ℕ} (Q S : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hS : Sᵀ = S) :
    IsUnitaryMatrix (mkCMat Q (Q * S)) := by
  have hQ1 : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hQ2 : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  refine ⟨?_, ?_⟩ <;> rw [mkCMat_conjTranspose, mkCMat_mul, Matrix.transpose_mul, hS]
  · rw [hQ1, show Q * -(S * Qᵀ) + Q * S * Qᵀ = 0 by
      rw [Matrix.mul_neg, Matrix.mul_assoc, neg_add_cancel], mkCMat_one]
  · rw [hQ2, show Qᵀ * (Q * S) + -(S * Qᵀ) * Q = 0 by
      rw [← Matrix.mul_assoc, hQ2, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, hQ2,
        Matrix.mul_one, add_neg_cancel], mkCMat_one]
private lemma isUnitary_mkCMat_orth {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : IsUnitaryMatrix (mkCMat Q 0) := by
  simpa using isUnitary_mkCMat_orth_symm Q 0 hQ Matrix.transpose_zero
private lemma conjDualUnitary_decomp {n : ℕ} {U : Matrix (Fin n) (Fin n) ConjDualNumber}
    (hU : IsUnitaryMatrix U) :
    matFst U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      ((matFst U)ᵀ * matSnd U)ᵀ = (matFst U)ᵀ * matSnd U ∧
      matSnd U = matFst U * ((matFst U)ᵀ * matSnd U) := by
  have hU1 := hU.1; have hU2 := hU.2
  rw [← mkCMat_eta U, mkCMat_conjTranspose, mkCMat_mul] at hU1 hU2
  have hQ1 : matFst U * (matFst U)ᵀ = 1 := by
    have h := congrArg matFst hU1; rwa [matFst_mkCMat, ← mkCMat_one n, matFst_mkCMat] at h
  have h2 : (matFst U)ᵀ * matSnd U + -(matSnd U)ᵀ * matFst U = 0 := by
    have h := congrArg matSnd hU2; rwa [matSnd_mkCMat, ← mkCMat_one n, matSnd_mkCMat] at h
  refine ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr hQ1, ?_,
    by rw [← Matrix.mul_assoc, hQ1, Matrix.one_mul]⟩
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]; rw [Matrix.neg_mul] at h2
  exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h2)).symm
private lemma conjDualMat_conj_orth_symm {n : ℕ} (Q S A B : Matrix (Fin n) (Fin n) ℝ)
    (hS : Sᵀ = S) :
    mkCMat Q (Q * S) * mkCMat A B * (mkCMat Q (Q * S))ᴴ =
      mkCMat (Q * A * Qᵀ) (Q * (B + S * A - A * S) * Qᵀ) := by
  rw [mkCMat_conjTranspose, mkCMat_mul, mkCMat_mul, Matrix.transpose_mul, hS]
  congr 1; simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
    Matrix.sub_mul, Matrix.mul_assoc]; abel
private lemma rows_orthonormal_mem_orthogonalGroup {n : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin n)) (hu : Orthonormal ℝ u) :
    Matrix.of (fun i j : Fin n ↦ (u i).ofLp j) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  have hdot : (∑ k : Fin n, (u i).ofLp k * (u j).ofLp k) = inner ℝ (u j) (u i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
  rw [hdot, orthonormal_iff_ite.mp hu j i]; by_cases h : i = j <;> simp [h, eq_comm]
private lemma extend_orthonormal_rows {m r : ℕ}
    (u : Fin r → EuclideanSpace ℝ (Fin m)) (hu : Orthonormal ℝ u) :
    ∃ (hrm : r ≤ m) (Q : Matrix (Fin m) (Fin m) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      ∀ (i : Fin r) (j : Fin m), Q ⟨i.1, by omega⟩ j = (u i).ofLp j := by
  let S := Submodule.span ℝ (Set.range u)
  have hfinS : Module.finrank ℝ S = r := by simpa using finrank_span_eq_card hu.linearIndependent
  have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  have hrm : r ≤ m := by have := Submodule.finrank_le S; omega
  have hfinP : Module.finrank ℝ Sᗮ = m - r := by
    have := Submodule.finrank_add_finrank_orthogonal S; omega
  let b := stdOrthonormalBasis ℝ Sᗮ; let w : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦
    if hi : i.1 < r then u ⟨i.1, hi⟩ else (b ⟨i.1 - r, by omega⟩ : EuclideanSpace ℝ (Fin m))
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp only [w, hi, hj, ↓reduceDIte]
    · rw [orthonormal_iff_ite.mp hu]; by_cases h : i = j
      · subst h; simp
      · simp [h, show (⟨i.1, hi⟩ : Fin r) ≠ ⟨j.1, hj⟩ from fun hc ↦ h (Fin.ext (by injection hc))]
    · simp only [show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self _)) (b ⟨j.1 - r, by omega⟩).2
    · simp only [show i ≠ j from fun h ↦ hi (h.symm ▸ hj), ↓reduceIte]; rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self _)) (b ⟨i.1 - r, by omega⟩).2
    · rw [← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal]; by_cases h : i = j
      · subst h; simp
      · simp [h, show (⟨i.1 - r, by omega⟩ : Fin (Module.finrank ℝ Sᗮ)) ≠ ⟨j.1 - r, by omega⟩
          from fun hc ↦ h (Fin.ext (by injection hc with h'; omega))]
  exact ⟨hrm, Matrix.of fun i j ↦ (w i).ofLp j, rows_orthonormal_mem_orthogonalGroup w hw,
    fun i j ↦ by simp [w, i.2]⟩
private lemma orth_mul_apply_dot {m n : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (Q * A * Rᵀ) i j = (fun a ↦ Q i a) ⬝ᵥ (A *ᵥ (fun b ↦ R j b)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma vecMul_eq_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) : v ᵥ* A = Aᵀ *ᵥ v := by
  have h := Matrix.vecMul_transpose Aᵀ v; rwa [Matrix.transpose_transpose] at h

/-! ### 3. Real Skew-Symmetric Orthogonal Peel-Off and Block Splitting -/

private lemma skew_dot_self {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K)
    (v : Fin n → ℝ) : v ⬝ᵥ (K *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (K *ᵥ v) = -(v ⬝ᵥ (K *ᵥ v)) :=
    calc v ⬝ᵥ (K *ᵥ v) = (v ᵥ* K) ⬝ᵥ v := Matrix.dotProduct_mulVec v K v
      _ = ((-K) *ᵥ v) ⬝ᵥ v := by rw [vecMul_eq_transpose_mulVec, hK]
      _ = -(v ⬝ᵥ (K *ᵥ v)) := by rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith
private lemma skew_conj_orth {n : ℕ} (Q K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    (Q * K * Qᵀ)ᵀ = -(Q * K * Qᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hK,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
private lemma vec_eq_zero_of_dot_self {n : ℕ} {v : Fin n → ℝ} (h : v ⬝ᵥ v = 0) : v = 0 :=
  funext fun i ↦ mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp h i (Finset.mem_univ i))
private lemma skew_peel_step {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K) :
    (∃ (Q : Matrix (Fin n) (Fin n) ℝ) (K' : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ K'ᵀ = -K' ∧
        Q * K * Qᵀ = castMatrix (by omega) (by omega)
          (blockDiagMat (0 : Matrix (Fin 1) (Fin 1) ℝ) K')) ∨
    (∃ (h2 : 2 ≤ n) (y : ℝ) (_ : 0 < y)
        (Q : Matrix (Fin n) (Fin n) ℝ) (K' : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ K'ᵀ = -K' ∧
        Q * K * Qᵀ = castMatrix (by omega) (by omega)
          (blockDiagMat (Matrix.of ![![0, -y], ![y, 0]]) K')) := by
  let hG := transpose_mul_self_isHermitian K; let e := hG.eigenvectorBasis
  let i₀ : Fin n := ⟨0, hn⟩; let v := e i₀; let lam := hG.eigenvalues i₀
  have hv_eig : (Kᵀ * K) *ᵥ v.ofLp = lam • v.ofLp := by
    simpa [v, lam, e] using hG.mulVec_eigenvectorBasis i₀
  have hv_inner : inner ℝ v v = 1 := by simp [v]
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h1 := hv_inner; rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct] using h1
  have hKv_dot : (K *ᵥ v.ofLp) ⬝ᵥ (K *ᵥ v.ofLp) = lam := by
    rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.mulVec_mulVec, hv_eig,
      smul_dotProduct, smul_eq_mul, hv_dot, mul_one]
  have hlam_nn : 0 ≤ lam := by rw [← hKv_dot]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
  · left; have hKv0 : K *ᵥ v.ofLp = 0 := vec_eq_zero_of_dot_self (hKv_dot.trans hlam0.symm)
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (e i).ofLp j
    have hQKT := skew_conj_orth Q K hK
    have hcol0 : ∀ i, (Q * K * Qᵀ) i i₀ = 0 := fun i ↦ by
      rw [orth_mul_apply_dot]; change (e i).ofLp ⬝ᵥ (K *ᵥ v.ofLp) = 0; rw [hKv0, dotProduct_zero]
    have hrow0 : ∀ j, (Q * K * Qᵀ) i₀ j = 0 := fun j ↦ by
      have h := congrFun (congrFun hQKT j) i₀
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith [hcol0 j]
    let K' : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
      Matrix.of fun i j ↦ (Q * K * Qᵀ) ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
    refine ⟨Q, K', rows_orthonormal_mem_orthogonalGroup (fun i ↦ e i) e.orthonormal,
      by ext i j; simpa [K'] using
        congrFun (congrFun hQKT ⟨i.1 + 1, by omega⟩) ⟨j.1 + 1, by omega⟩, ?_⟩
    ext i j; simp only [castMatrix_apply, blockDiagMat_apply_split, Fin.val_cast]
    split_ifs with hi hj hj
    · exact (by rw [show i = i₀ from Fin.ext (by dsimp [i₀]; omega), hrow0] : (Q * K * Qᵀ) i j = 0)
    · rw [show i = i₀ from Fin.ext (by dsimp [i₀]; omega), hrow0]
    · rw [show j = i₀ from Fin.ext (by dsimp [i₀]; omega), hcol0]
    · exact congrArg₂ (Q * K * Qᵀ) (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · right; let y := Real.sqrt lam; have hy : 0 < y := Real.sqrt_pos.mpr hlam_pos
    have hy2 : y * y = lam := Real.mul_self_sqrt hlam_nn
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (y⁻¹ • (K *ᵥ v.ofLp))
    have hKv_eq : K *ᵥ v.ofLp = y • w.ofLp := by
      change K *ᵥ v.ofLp = y • (y⁻¹ • (K *ᵥ v.ofLp))
      rw [smul_smul, mul_inv_cancel₀ hy.ne', one_smul]
    have hKw_eq : K *ᵥ w.ofLp = (-y) • v.ofLp := by
      have hKK : K * K = -(Kᵀ * K) := by
        calc K * K = (-Kᵀ) * K := by conv_lhs => arg 1; rw [show K = -Kᵀ by rw [hK, neg_neg]]
          _ = -(Kᵀ * K) := Matrix.neg_mul _ _
      change K *ᵥ (y⁻¹ • (K *ᵥ v.ofLp)) = (-y) • v.ofLp
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hKK, Matrix.neg_mulVec, hv_eig,
        smul_neg, smul_smul, ← neg_smul]; congr 1
      have : y⁻¹ * lam = y := by rw [← hy2, ← mul_assoc, inv_mul_cancel₀ hy.ne', one_mul]
      linarith
    have hvw : inner ℝ v w = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; change (y⁻¹ • (K *ᵥ v.ofLp)) ⬝ᵥ v.ofLp = 0
      rw [smul_dotProduct, dotProduct_comm, skew_dot_self K hK, smul_zero]
    have hw_inner : inner ℝ w w = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (y⁻¹ • (K *ᵥ v.ofLp)) ⬝ᵥ (y⁻¹ • (K *ᵥ v.ofLp)) = 1
      rw [smul_dotProduct, dotProduct_smul, hKv_dot, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← hy2]
      field_simp [hy.ne']
    have hu2 : Orthonormal ℝ (![v, w] : Fin 2 → EuclideanSpace ℝ (Fin n)) := by
      rw [orthonormal_iff_ite]; intro a b; fin_cases a <;> fin_cases b <;>
        first | simpa using hv_inner | simpa using hvw
              | simpa [real_inner_comm] using hvw | simpa using hw_inner
    obtain ⟨h2, Q, hQ, hQrows⟩ := extend_orthonormal_rows ![v, w] hu2
    have hQ0 : (fun a ↦ Q ⟨0, by omega⟩ a) = v.ofLp := funext fun a ↦ hQrows 0 a
    have hQ1' : (fun a ↦ Q ⟨1, by omega⟩ a) = w.ofLp := funext fun a ↦ hQrows 1 a
    have hQKT := skew_conj_orth Q K hK
    have hQT : ∀ a b, (Q * K * Qᵀ) a b = -(Q * K * Qᵀ) b a := fun a b ↦ by
      simpa using congrFun (congrFun hQKT b) a
    have hcol0 : ∀ i : Fin n, (Q * K * Qᵀ) i ⟨0, by omega⟩ = if i.1 = 1 then y else 0 := fun i ↦ by
      rw [orth_mul_apply_dot, hQ0, hKv_eq, ← hQ1', dotProduct_smul, smul_eq_mul, orth_row_dot hQ]
      by_cases hi : i.1 = 1 <;> simp [hi, Fin.ext_iff]
    have hcol1 : ∀ i : Fin n, (Q * K * Qᵀ) i ⟨1, by omega⟩ = if i.1 = 0 then -y else 0 := fun i ↦ by
      rw [orth_mul_apply_dot, hQ1', hKw_eq, ← hQ0, dotProduct_smul, smul_eq_mul, orth_row_dot hQ]
      by_cases hi : i.1 = 0 <;> simp [hi, Fin.ext_iff]
    let K' : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ :=
      Matrix.of fun i j ↦ (Q * K * Qᵀ) ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
    refine ⟨h2, y, hy, Q, K', hQ,
      by ext i j; simpa [K'] using
        congrFun (congrFun hQKT ⟨i.1 + 2, by omega⟩) ⟨j.1 + 2, by omega⟩, ?_⟩
    ext i j; simp only [castMatrix_apply, blockDiagMat_apply_split, Fin.val_cast]
    split_ifs with hi hj hj
    · rcases i with ⟨i, _⟩; rcases j with ⟨j, _⟩; dsimp at hi hj ⊢
      interval_cases i <;> rw [hQT] <;> [rw [hcol0]; rw [hcol1]] <;> (interval_cases j <;> simp)
    · rcases i with ⟨i, _⟩; dsimp at hi ⊢
      interval_cases i <;> rw [hQT] <;> [rw [hcol0]; rw [hcol1]] <;>
        simp [show j.1 ≠ 1 by omega, show j.1 ≠ 0 by omega]
    · rcases j with ⟨j, _⟩; dsimp at hj ⊢
      interval_cases j <;> [rw [hcol0]; rw [hcol1]] <;>
        simp [show i.1 ≠ 1 by omega, show i.1 ≠ 0 by omega]
    · exact congrArg₂ (Q * K * Qᵀ) (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
private lemma conj_orth_scalar_skew {n : ℕ} (x : ℝ) (Q K : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    mkCMat Qᵀ 0 * mkCMat (x • 1) (Q * K * Qᵀ) * (mkCMat Qᵀ 0)ᴴ = mkCMat (x • 1) K := by
  have hQ2 : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  rw [mkCMat_conjTranspose, Matrix.transpose_transpose, Matrix.transpose_zero, neg_zero,
    mkCMat_mul, mkCMat_mul]
  simp only [Matrix.mul_zero, smul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hQ2, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Qᵀ Q, hQ2, Matrix.one_mul]
private lemma split_diag_block_perm {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : Bᵀ = -B) (hBoff : ∀ i j, d i ≠ d j → B i j = 0) :
    ∃ (n1 n2 : ℕ) (hn_eq : n = n1 + n2) (_ : 0 < n1) (e' : Fin n ≃ Fin n)
      (B1 : Matrix (Fin n1) (Fin n1) ℝ) (d2 : Fin n2 → ℝ) (B2 : Matrix (Fin n2) (Fin n2) ℝ),
      B1ᵀ = -B1 ∧ B2ᵀ = -B2 ∧ (∀ i j, d2 i ≠ d2 j → B2 i j = 0) ∧ (∀ k, ∃ j, d2 k = d j) ∧
      mkCMat (Matrix.diagonal d) B =
        permMatrix ConjDualNumber e'.symm * castMatrix hn_eq.symm hn_eq.symm
            (blockDiagMat (mkCMat (d ⟨0, hn⟩ • 1) B1) (mkCMat (Matrix.diagonal d2) B2)) *
          (permMatrix ConjDualNumber e'.symm)ᴴ := by
  classical
  let x : ℝ := d ⟨0, hn⟩; let S1 := {i : Fin n // d i = x}; let S2 := {i : Fin n // d i ≠ x}
  let n1 := Fintype.card S1; let n2 := Fintype.card S2
  let e1 : Fin n1 ≃ S1 := (Fintype.equivFin S1).symm
  let e2 : Fin n2 ≃ S2 := (Fintype.equivFin S2).symm; let e := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl fun i : Fin n ↦ d i = x))
  have hn_eq : n = n1 + n2 := by simpa [Fintype.card_fin] using Fintype.card_congr e.symm
  let B1 : Matrix (Fin n1) (Fin n1) ℝ := Matrix.of fun i j ↦ B (e1 i).1 (e1 j).1
  let d2 : Fin n2 → ℝ := fun i ↦ d (e2 i).1
  let B2 : Matrix (Fin n2) (Fin n2) ℝ := Matrix.of fun i j ↦ B (e2 i).1 (e2 j).1
  let e' : Fin n ≃ Fin n := (finCongr hn_eq).trans e
  refine ⟨n1, n2, hn_eq, Fintype.card_pos_iff.mpr ⟨⟨⟨0, hn⟩, rfl⟩⟩, e', B1, d2, B2,
    by ext i j; simpa [B1] using congrFun (congrFun hB (e1 i).1) (e1 j).1,
    by ext i j; simpa [B2] using congrFun (congrFun hB (e2 i).1) (e2 j).1,
    fun _ _ hij ↦ hBoff _ _ hij, fun k ↦ ⟨(e2 k).1, rfl⟩, ?_⟩
  rw [permMatrix_conjTranspose]
  change mkCMat (Matrix.diagonal d) B = permMatrix ConjDualNumber e'.symm *
    (blockDiagMat (mkCMat (x • 1) B1) (mkCMat (Matrix.diagonal d2) B2)).submatrix
      (Fin.cast hn_eq) (Fin.cast hn_eq) * permMatrix ConjDualNumber e'.symm.symm
  rw [permMatrix_mul_matrix_mul_symm]
  have he_sub : ∀ k : Fin n, Fin.cast hn_eq (e'.symm k) = e.symm k := fun k ↦ by simp [e', finCongr]
  have he1 : ∀ (k : Fin n) (k' : Fin n1), finSumFinEquiv (Sum.inl k') = e.symm k → k = (e1 k').1 :=
    fun k k' h ↦ by
      have := congrArg e h.symm; rw [Equiv.apply_symm_apply] at this
      exact this.trans (by dsimp [e]; simp; rfl)
  have he2 : ∀ (k : Fin n) (k' : Fin n2), finSumFinEquiv (Sum.inr k') = e.symm k → k = (e2 k').1 :=
    fun k k' h ↦ by
      have := congrArg e h.symm; rw [Equiv.apply_symm_apply] at this
      exact this.trans (by dsimp [e]; simp; rfl)
  ext i j <;> (
    simp only [Matrix.submatrix_apply, he_sub, mkCMat, Matrix.of_apply,
      ConjDualNumber.mkPair_val_fst, ConjDualNumber.mkPair_val_snd]
    rcases finSumFinEquiv.surjective (e.symm i) with ⟨i' | i', hi'⟩ <;>
      rcases finSumFinEquiv.surjective (e.symm j) with ⟨j' | j', hj'⟩ <;> rw [← hi', ← hj'] <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        blockDiagMat_apply_castAdd_castAdd, blockDiagMat_apply_castAdd_natAdd,
        blockDiagMat_apply_natAdd_castAdd, blockDiagMat_apply_natAdd_natAdd])
  · rw [he1 i i' hi', he1 j j' hj']; by_cases h : i' = j'
    · subst h; simp [(e1 i').2]
    · simp [h, show (e1 i').1 ≠ (e1 j').1 from fun hc ↦ h (e1.injective (Subtype.ext hc))]
  · simp [show i ≠ j from fun hc ↦
      (e2 j').2 (by rw [← he2 j j' hj', ← hc, he1 i i' hi']; exact (e1 i').2)]
  · simp [show i ≠ j from fun hc ↦
      (e2 i').2 (by rw [← he2 i i' hi', hc, he1 j j' hj']; exact (e1 j').2)]
  · rw [he2 i i' hi', he2 j j' hj']; by_cases h : i' = j'
    · subst h; simp [d2]
    · simp [h, show (e2 i').1 ≠ (e2 j').1 from fun hc ↦ h (e2.injective (Subtype.ext hc))]
  · rw [he1 i i' hi', he1 j j' hj']; simp [B1]
  · rw [he1 i i' hi', he2 j j' hj']
    simp [hBoff (e1 i').1 (e2 j').1 (by rw [(e1 i').2]; exact Ne.symm (e2 j').2)]
  · rw [he2 i i' hi', he1 j j' hj']
    simp [hBoff (e2 i').1 (e1 j').1 (by rw [(e1 j').2]; exact (e2 i').2)]
  · rw [he2 i i' hi', he2 j j' hj']; simp [B2]

/-! ### 4. Theorem 4 Row 5: Disproof and Sharp Repair -/

private def mkHerm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) (hB : Bᵀ = -B) :
    Herm ConjDualNumber where
  toSq := ⟨n, mkCMat A B⟩
  isHermitian := (isHermitian_conjDual_iff _).mpr ⟨by simp [hA], by simp [hB]⟩
private abbrev hermGenSetOn (S : Set ℝ) : Set (HermBar ConjDualNumber) :=
  {a | ∃ x : ℝ, x ∈ S ∧ a = (Herm.singleton (ConjDualNumber.mkPair x 0) (by simp)).toBar} ∪
  {a | ∃ (x y : ℝ), x ∈ S ∧ 0 < y ∧ a = (conjDualHermBlock2 x y).toBar}
private abbrev hermGenSet : Set (HermBar ConjDualNumber) :=
  {a | ∃ x : ℝ, a = (Herm.singleton (ConjDualNumber.mkPair x 0) (by simp)).toBar} ∪
  {a | ∃ (x y : ℝ), 0 < y ∧ a = (conjDualHermBlock2 x y).toBar}
private lemma mem_range_eval_add {M : Type*} [AddCommMonoid M] {P : Set M}
    {a b : M} (ha : a ∈ Set.range (freeAbelianEval P)) (hb : b ∈ Set.range (freeAbelianEval P)) :
    a + b ∈ Set.range (freeAbelianEval P) := by
  rcases ha with ⟨s, rfl⟩; rcases hb with ⟨t, rfl⟩; exact ⟨s + t, map_add _ s t⟩
private lemma mem_range_eval_of_mem {M : Type*} [AddCommMonoid M] {P : Set M}
    {a : M} (ha : a ∈ P) : a ∈ Set.range (freeAbelianEval P) := ⟨{⟨a, ha⟩}, by simp⟩
private lemma cast_blockDiag_scalar {n k m : ℕ} (h : k + m = n) (x : ℝ)
    (K1 : Matrix (Fin k) (Fin k) ℝ) (K2 : Matrix (Fin m) (Fin m) ℝ) :
    castMatrix h h (blockDiagMat (mkCMat (x • 1) K1) (mkCMat (x • 1) K2)) =
      mkCMat (x • 1) (castMatrix h h (blockDiagMat K1 K2)) := by
  subst h; simp only [castMatrix_rfl, mkCMat_blockDiagMat, blockDiagMat_scalar_one]
private lemma herm_toBar_eq_add {M A B : Herm ConjDualNumber} (h : Herm.UnitarySim M (A + B)) :
    M.toBar = A.toBar + B.toBar := by
  rw [← Herm.toBar_add]; exact Quotient.sound (s := Herm.unitarySimSetoid _) h
private lemma herm_peel_toBar {n k m : ℕ} (hkm : k + m = n) (x : ℝ)
    {Q K : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
    {K' : Matrix (Fin m) (Fin m) ℝ} {H : Herm ConjDualNumber}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hK : Kᵀ = -K) (hK' : K'ᵀ = -K')
    (hHdim : H.dim = k) (hHmat : castMatrix hHdim hHdim H.matrix = mkCMat (x • 1) J)
    (hQK : Q * K * Qᵀ = castMatrix hkm hkm (blockDiagMat J K')) :
    (mkHerm (x • 1) K (by simp [Matrix.transpose_smul]) hK).toBar =
      H.toBar + (mkHerm (x • 1) K' (by simp [Matrix.transpose_smul]) hK').toBar := by
  rcases H with ⟨⟨d, Hm⟩, hHm⟩; dsimp at hHdim hHmat; subst hHdim
  simp only [castMatrix_rfl] at hHmat
  refine herm_toBar_eq_add ⟨hkm.symm, mkCMat Qᵀ 0, isUnitary_mkCMat_orth Qᵀ (orth_transpose hQ), ?_⟩
  change mkCMat (x • 1) K = mkCMat Qᵀ 0 *
    castMatrix hkm hkm (blockDiagMat Hm (mkCMat (x • 1) K')) * (mkCMat Qᵀ 0)ᴴ
  rw [hHmat, cast_blockDiag_scalar, ← hQK, conj_orth_scalar_skew x Q K hQ]
private lemma herm_scalar_skew_mem_range {S : Set ℝ} (x : ℝ) (hx : x ∈ S) :
    ∀ n : ℕ, ∀ (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = -K),
      (mkHerm (x • 1) K (by simp [Matrix.transpose_smul]) hK).toBar ∈
        Set.range (freeAbelianEval (hermGenSetOn S)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hK; rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, ?_⟩; rw [map_zero]; change (0 : Herm ConjDualNumber).toBar = _
      congr 1; exact Herm.ext rfl (Matrix.ext fun i _ ↦ Fin.elim0 i)
    · rcases skew_peel_step hn K hK with
        ⟨Q, K', hQ, hK', hQK⟩ | ⟨h2, y, hy, Q, K', hQ, hK', hQK⟩
      · rw [herm_peel_toBar (k := 1) (H := Herm.singleton (ConjDualNumber.mkPair x 0) (by simp))
          (by omega) x hQ hK hK' rfl (Matrix.ext fun i j ↦ by
            fin_cases i; fin_cases j; change ConjDualNumber.mkPair x 0 =
              ConjDualNumber.mkPair ((x • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0) 0; simp) hQK]
        exact mem_range_eval_add (mem_range_eval_of_mem (Or.inl ⟨x, hx, rfl⟩))
          (ih (n - 1) (by omega) K' hK')
      · rw [herm_peel_toBar (k := 2) (H := conjDualHermBlock2 x y) (by omega) x hQ hK hK' rfl
          (Matrix.ext fun i j ↦ by
            fin_cases i <;> fin_cases j <;>
              simp [conjDualHermBlock2, mkCMat, Matrix.one_apply]) hQK]
        exact mem_range_eval_add (mem_range_eval_of_mem (Or.inr ⟨x, y, hx, hy, rfl⟩))
          (ih (n - 2) (by omega) K' hK')
private lemma herm_block_diag_mem_range {S : Set ℝ} :
    ∀ n : ℕ, ∀ (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
      (_ : ∀ k, d k ∈ S) (hB : Bᵀ = -B) (_ : ∀ i j, d i ≠ d j → B i j = 0),
      (mkHerm (Matrix.diagonal d) B (by simp) hB).toBar ∈
        Set.range (freeAbelianEval (hermGenSetOn S)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d B hd hB hBoff; rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, ?_⟩; rw [map_zero]; change (0 : Herm ConjDualNumber).toBar = _
      congr 1; exact Herm.ext rfl (Matrix.ext fun i _ ↦ Fin.elim0 i)
    · obtain ⟨n1, n2, hn_eq, hn1_pos, e', B1, d2, B2, hB1, hB2, hB2off, hd2, hmat⟩ :=
        split_diag_block_perm hn d B hB hBoff
      rw [herm_toBar_eq_add (A := mkHerm (d ⟨0, hn⟩ • 1) B1 (by simp [Matrix.transpose_smul]) hB1)
        (B := mkHerm (Matrix.diagonal d2) B2 (by simp) hB2)
        ⟨hn_eq, permMatrix ConjDualNumber e'.symm,
          isUnitaryMatrix_permMatrix ConjDualNumber e'.symm, hmat⟩]
      exact mem_range_eval_add (herm_scalar_skew_mem_range _ (hd ⟨0, hn⟩) n1 B1 hB1)
        (ih n2 (by omega) d2 B2 (fun k ↦ by rcases hd2 k with ⟨j, hj⟩; rw [hj]; exact hd j)
          hB2 hB2off)
private lemma herm_kill_off_block {n : ℕ} (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : Bᵀ = -B) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, Sᵀ = S ∧
      ∀ i j, d i ≠ d j → (B + S * Matrix.diagonal d - Matrix.diagonal d * S) i j = 0 := by
  classical
  let S : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if d i = d j then 0 else B i j / (d i - d j)
  refine ⟨S, ?_, fun i j hij ↦ ?_⟩
  · ext i j; simp only [Matrix.transpose_apply, S, Matrix.of_apply]
    by_cases h : d j = d i
    · simp only [h, ↓reduceIte]
    · have hBij : B j i = -B i j := by simpa using congrFun (congrFun hB i) j
      simp only [h, Ne.symm h, ↓reduceIte, hBij]
      rw [show d j - d i = -(d i - d j) by ring, neg_div_neg_eq]
  · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      S, Matrix.of_apply, hij, ↓reduceIte]; field_simp [sub_ne_zero.mpr hij]; ring
private lemma hermBar_exists_decomp (a : HermBar ConjDualNumber) :
    a ∈ Set.range (freeAbelianEval hermGenSet) := by
  rw [show hermGenSet = hermGenSetOn Set.univ by ext z; simp [hermGenSetOn, hermGenSet]]
  refine Quotient.inductionOn (s := Herm.unitarySimSetoid _) a fun ⟨⟨n, mat⟩, hM⟩ ↦ ?_
  obtain ⟨hA_symm, hB_skew⟩ := (isHermitian_conjDual_iff mat).mp hM
  let A := matFst mat; let B := matSnd mat
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA_symm
  let U0 : Matrix (Fin n) (Fin n) ℝ := (hA_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU0_orth : U0 ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have h := Matrix.mem_unitaryGroup_iff.mp hA_herm.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hU0_spec : A = U0 * Matrix.diagonal hA_herm.eigenvalues * U0ᵀ := by
    have h := hA_herm.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
  let d := hA_herm.eigenvalues; let B1 := U0ᵀ * B * U0
  have hB1_skew : B1ᵀ = -B1 := by
    simpa [B1, Matrix.transpose_transpose] using skew_conj_orth U0ᵀ B hB_skew
  obtain ⟨S, hS_symm, hS_kill⟩ := herm_kill_off_block d B1 hB1_skew
  let B2 := B1 + S * Matrix.diagonal d - Matrix.diagonal d * S
  have hB2_skew : B2ᵀ = -B2 := by
    simp only [B2, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.diagonal_transpose, hB1_skew, hS_symm]; abel
  let M2 := mkHerm (Matrix.diagonal d) B2 (by simp) hB2_skew
  have hU01 : U0 * U0ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hU0_orth
  have hsim : Herm.UnitarySim ⟨⟨n, mat⟩, hM⟩ M2 := by
    refine ⟨rfl, mkCMat U0 (U0 * (-S)), isUnitary_mkCMat_orth_symm U0 (-S) hU0_orth
      (by rw [Matrix.transpose_neg, hS_symm]), ?_⟩
    change mat = mkCMat U0 (U0 * (-S)) * mkCMat (Matrix.diagonal d) B2 * (mkCMat U0 (U0 * (-S)))ᴴ
    rw [conjDualMat_conj_orth_symm U0 (-S) (Matrix.diagonal d) B2
      (by rw [Matrix.transpose_neg, hS_symm]),
      show B2 + (-S) * Matrix.diagonal d - Matrix.diagonal d * (-S) = B1 by
        simp only [B2, Matrix.neg_mul, Matrix.mul_neg]; abel, ← hU0_spec,
      show U0 * B1 * U0ᵀ = B by
        simp only [B1, ← Matrix.mul_assoc, hU01, Matrix.one_mul]
        rw [Matrix.mul_assoc, hU01, Matrix.mul_one], mkCMat_eta]
  have heq : (⟨⟨n, mat⟩, hM⟩ : Herm ConjDualNumber).toBar = M2.toBar :=
    Quotient.sound (s := Herm.unitarySimSetoid _) hsim
  change (⟨⟨n, mat⟩, hM⟩ : Herm ConjDualNumber).toBar ∈ _; rw [heq]
  exact herm_block_diag_mem_range n d B2 (fun _ ↦ trivial) hB2_skew hS_kill

/-! ### 4b. Pure-Algebra Additive Subspace-Dimension Invariant on `HermBar ConjDualNumber` -/

private def quadSub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x c : ℝ) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {v | (A - x • 1) *ᵥ v = 0 ∧
    ∃ u w₁ w₂ : Fin n → ℝ, (A - x • 1) *ᵥ u = 0 ∧
      B *ᵥ v - u = (A - x • 1) *ᵥ w₁ ∧ B *ᵥ u + c • v = (A - x • 1) *ᵥ w₂}
  zero_mem' := ⟨Matrix.mulVec_zero _, 0, 0, 0, Matrix.mulVec_zero _, by simp, by simp⟩
  add_mem' := by
    rintro v₁ v₂ ⟨hv₁, u₁, w₁, z₁, hu₁, h1, h2⟩ ⟨hv₂, u₂, w₂, z₂, hu₂, h1', h2'⟩
    refine ⟨by rw [Matrix.mulVec_add, hv₁, hv₂, add_zero], u₁ + u₂, w₁ + w₂, z₁ + z₂,
      by rw [Matrix.mulVec_add, hu₁, hu₂, add_zero],
      by rw [Matrix.mulVec_add, Matrix.mulVec_add, ← h1, ← h1']; abel,
      by rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, ← h2, ← h2']; abel⟩
  smul_mem' := by
    rintro r v ⟨hv, u, w₁, z₁, hu, h1, h2⟩
    refine ⟨by rw [Matrix.mulVec_smul, hv, smul_zero], r • u, r • w₁, r • z₁,
      by rw [Matrix.mulVec_smul, hu, smul_zero],
      by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub, h1],
      by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm c r v, ← smul_add, h2]⟩
private lemma quadSub_unitary_map {n : ℕ} {Q S A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) (hA : A₁ = Q * A₂ * Qᵀ)
    (hB : B₁ = Q * (B₂ + S * A₂ - A₂ * S) * Qᵀ) (x c : ℝ)
    {v : Fin n → ℝ} (hv : v ∈ quadSub A₂ B₂ x c) :
    Q *ᵥ v ∈ quadSub A₁ B₁ x c := by
  rcases hv with ⟨hv0, u, w₁, w₂, hu0, h1, h2⟩
  have hAx : ∀ z : Fin n → ℝ, (A₁ - x • 1) *ᵥ (Q *ᵥ z) = Q *ᵥ ((A₂ - x • 1) *ᵥ z) := fun z ↦ by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec, hA, Matrix.mul_assoc, hQ2,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hA2v : A₂ *ᵥ v = x • v :=
    sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv0)
  have hA2u : A₂ *ᵥ u = x • u :=
    sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hu0)
  have hB1 : ∀ z : Fin n → ℝ, B₁ *ᵥ (Q *ᵥ z) =
      Q *ᵥ (B₂ *ᵥ z + S *ᵥ (A₂ *ᵥ z) - A₂ *ᵥ (S *ᵥ z)) := fun z ↦ by
    rw [Matrix.mulVec_mulVec, hB, Matrix.mul_assoc, hQ2, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    congr 1; ext i; simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec,
      Pi.sub_apply, Pi.add_apply]
  refine ⟨by rw [hAx, hv0, Matrix.mulVec_zero], Q *ᵥ u, Q *ᵥ (w₁ - S *ᵥ v), Q *ᵥ (w₂ - S *ᵥ u),
    by rw [hAx, hu0, Matrix.mulVec_zero], ?_, ?_⟩
  · rw [hB1, hA2v, hAx, Matrix.mulVec_sub (A₂ - x • 1), ← h1, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_sub]
    congr 1; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
  · rw [hB1, hA2u, hAx, Matrix.mulVec_sub (A₂ - x • 1), ← h2, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_smul Q c v,
      ← Matrix.mulVec_add]
    congr 1; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
private lemma conjDual_conj_parts {n : ℕ} {m₁ m₂ V : Matrix (Fin n) (Fin n) ConjDualNumber}
    (hV : IsUnitaryMatrix V) (hmat : m₁ = V * m₂ * Vᴴ) :
    let Q := matFst V; let S := Qᵀ * matSnd V
    Qᵀ * Q = 1 ∧ matFst m₁ = Q * matFst m₂ * Qᵀ ∧
      matSnd m₁ = Q * (matSnd m₂ + S * matFst m₂ - matFst m₂ * S) * Qᵀ := by
  obtain ⟨hQ, hS, hVs⟩ := conjDualUnitary_decomp hV; let Q := matFst V; let S := Qᵀ * matSnd V
  have hconj : V * m₂ * Vᴴ = mkCMat (Q * matFst m₂ * Qᵀ)
      (Q * (matSnd m₂ + S * matFst m₂ - matFst m₂ * S) * Qᵀ) := by
    have hVeta : V = mkCMat Q (Q * S) := by conv_lhs => rw [← mkCMat_eta V]; rw [hVs]
    conv_lhs => rw [hVeta, (mkCMat_eta m₂).symm]
    exact conjDualMat_conj_orth_symm Q S (matFst m₂) (matSnd m₂) hS
  refine ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mp hQ, ?_, ?_⟩
  · have h := congrArg matFst hmat; rwa [hconj, matFst_mkCMat] at h
  · have h := congrArg matSnd hmat; rwa [hconj, matSnd_mkCMat] at h
private lemma quadSub_unitary_finrank_eq {n : ℕ} {m₁ m₂ V : Matrix (Fin n) (Fin n) ConjDualNumber}
    (hV : IsUnitaryMatrix V) (hmat : m₁ = V * m₂ * Vᴴ) (x c : ℝ) :
    Module.finrank ℝ (quadSub (matFst m₁) (matSnd m₁) x c) =
      Module.finrank ℝ (quadSub (matFst m₂) (matSnd m₂) x c) := by
  have hmat' : m₂ = Vᴴ * m₁ * Vᴴᴴ := by
    rw [Matrix.conjTranspose_conjTranspose, hmat]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, Matrix.one_mul, hV.2, Matrix.mul_one]
  obtain ⟨hQ2, hA, hB⟩ := conjDual_conj_parts hV hmat
  obtain ⟨hQ'2, hA', hB'⟩ := conjDual_conj_parts hV.conjTranspose hmat'
  have hQ1 : matFst V * (matFst V)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp (conjDualUnitary_decomp hV).1
  have hQ'eq : matFst Vᴴ = (matFst V)ᵀ := by
    have h := congrArg matFst (mkCMat_conjTranspose (matFst V) (matSnd V))
    rwa [mkCMat_eta, matFst_mkCMat] at h
  let φ : quadSub (matFst m₂) (matSnd m₂) x c ≃ₗ[ℝ] quadSub (matFst m₁) (matSnd m₁) x c :=
    { toFun := fun v ↦ ⟨matFst V *ᵥ v.1, quadSub_unitary_map hQ2 hA hB x c v.2⟩
      map_add' := fun u v ↦ Subtype.ext (Matrix.mulVec_add (matFst V) u.1 v.1)
      map_smul' := fun r v ↦ Subtype.ext (Matrix.mulVec_smul (matFst V) r v.1)
      invFun := fun w ↦ ⟨matFst Vᴴ *ᵥ w.1, quadSub_unitary_map hQ'2 hA' hB' x c w.2⟩
      left_inv := fun v ↦ Subtype.ext (by
        dsimp; rw [hQ'eq, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec])
      right_inv := fun w ↦ Subtype.ext (by
        dsimp; rw [hQ'eq, Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]) }
  exact φ.finrank_eq.symm
private lemma quadSub_blockDiag_finrank {n₁ n₂ : ℕ}
    (A₁ B₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂ B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (x c : ℝ) :
    Module.finrank ℝ (quadSub (blockDiagMat A₁ A₂) (blockDiagMat B₁ B₂) x c) =
      Module.finrank ℝ (quadSub A₁ B₁ x c) + Module.finrank ℝ (quadSub A₂ B₂ x c) := by
  let s1 : (Fin (n₁ + n₂) → ℝ) →ₗ[ℝ] (Fin n₁ → ℝ) :=
    { toFun := fun v i ↦ v (Fin.castAdd n₂ i)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let s2 : (Fin (n₁ + n₂) → ℝ) →ₗ[ℝ] (Fin n₂ → ℝ) :=
    { toFun := fun v j ↦ v (Fin.natAdd n₁ j)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let jn : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → (Fin (n₁ + n₂) → ℝ) := fun v₁ v₂ k ↦
    (finSumFinEquiv.symm k).elim v₁ v₂
  have hM1 : ∀ (M₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (M₂ : Matrix (Fin n₂) (Fin n₂) ℝ) v,
      s1 (blockDiagMat M₁ M₂ *ᵥ v) = M₁ *ᵥ s1 v := fun M₁ M₂ v ↦ funext fun i ↦ by
    change ∑ k : Fin (n₁ + n₂), blockDiagMat M₁ M₂ (Fin.castAdd n₂ i) k * v k = _
    rw [Fin.sum_univ_add]; simp [Matrix.mulVec, dotProduct, s1]
  have hM2 : ∀ (M₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (M₂ : Matrix (Fin n₂) (Fin n₂) ℝ) v,
      s2 (blockDiagMat M₁ M₂ *ᵥ v) = M₂ *ᵥ s2 v := fun M₁ M₂ v ↦ funext fun j ↦ by
    change ∑ k : Fin (n₁ + n₂), blockDiagMat M₁ M₂ (Fin.natAdd n₁ j) k * v k = _
    rw [Fin.sum_univ_add]; simp [Matrix.mulVec, dotProduct, s2]
  have hsub : blockDiagMat A₁ A₂ - x • 1 = blockDiagMat (A₁ - x • 1) (A₂ - x • 1) := by
    rw [← blockDiagMat_scalar_one x n₁ n₂]; ext i j
    rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp
  have hs1_jn : ∀ a b, s1 (jn a b) = a := fun _ _ ↦ funext fun _ ↦ by simp [s1, jn]
  have hs2_jn : ∀ a b, s2 (jn a b) = b := fun _ _ ↦ funext fun _ ↦ by simp [s2, jn]
  have hmem : ∀ v, v ∈ quadSub (blockDiagMat A₁ A₂) (blockDiagMat B₁ B₂) x c ↔
      s1 v ∈ quadSub A₁ B₁ x c ∧ s2 v ∈ quadSub A₂ B₂ x c := by
    intro v; constructor
    · rintro ⟨hv, u, w₁, w₂, hu, h1, h2⟩; rw [hsub] at hv hu h1 h2
      refine ⟨⟨by have h := congrArg s1 hv; rwa [hM1, map_zero] at h, s1 u, s1 w₁, s1 w₂,
          by have h := congrArg s1 hu; rwa [hM1, map_zero] at h,
          by have h := congrArg s1 h1; rwa [map_sub, hM1, hM1] at h,
          by have h := congrArg s1 h2; rwa [map_add, map_smul, hM1, hM1] at h⟩,
        ⟨by have h := congrArg s2 hv; rwa [hM2, map_zero] at h, s2 u, s2 w₁, s2 w₂,
          by have h := congrArg s2 hu; rwa [hM2, map_zero] at h,
          by have h := congrArg s2 h1; rwa [map_sub, hM2, hM2] at h,
          by have h := congrArg s2 h2; rwa [map_add, map_smul, hM2, hM2] at h⟩⟩
    · rintro ⟨⟨hv₁, u₁, w₁, z₁, hu₁, h1, h2⟩, ⟨hv₂, u₂, w₂, z₂, hu₂, h1', h2'⟩⟩
      have heq : ∀ f g : Fin (n₁ + n₂) → ℝ, s1 f = s1 g → s2 f = s2 g → f = g := fun f g h1 h2 ↦
        funext fun k ↦ by
          rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;>
            [exact congrFun h1 i; exact congrFun h2 j]
      refine ⟨?_, jn u₁ u₂, jn w₁ w₂, jn z₁ z₂, ?_, ?_, ?_⟩
      · rw [hsub]; exact heq _ _ (by rw [hM1, map_zero, hv₁]) (by rw [hM2, map_zero, hv₂])
      · rw [hsub]; exact heq _ _ (by rw [hM1, hs1_jn, map_zero, hu₁])
          (by rw [hM2, hs2_jn, map_zero, hu₂])
      · rw [hsub]; exact heq _ _ (by rw [map_sub, hM1, hs1_jn, hM1, hs1_jn, h1])
          (by rw [map_sub, hM2, hs2_jn, hM2, hs2_jn, h1'])
      · rw [hsub]; exact heq _ _ (by rw [map_add, map_smul, hM1, hs1_jn, hM1, hs1_jn, h2])
          (by rw [map_add, map_smul, hM2, hs2_jn, hM2, hs2_jn, h2'])
  let ψ : quadSub (blockDiagMat A₁ A₂) (blockDiagMat B₁ B₂) x c ≃ₗ[ℝ]
      quadSub A₁ B₁ x c × quadSub A₂ B₂ x c :=
    { toFun := fun v ↦ (⟨s1 v.1, ((hmem v.1).mp v.2).1⟩, ⟨s2 v.1, ((hmem v.1).mp v.2).2⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ ⟨jn p.1.1 p.2.1, (hmem _).mpr
        ⟨by rw [hs1_jn]; exact p.1.2, by rw [hs2_jn]; exact p.2.2⟩⟩
      left_inv := fun v ↦ Subtype.ext (funext fun k ↦ by
        rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;> simp [jn, s1, s2])
      right_inv := fun p ↦ Prod.ext (Subtype.ext (hs1_jn _ _)) (Subtype.ext (hs2_jn _ _)) }
  rw [ψ.finrank_eq, Module.finrank_prod]
private noncomputable def hermInv (x c : ℝ) : HermBar ConjDualNumber →+ ℕ where
  toFun := Quotient.lift (s := Herm.unitarySimSetoid ConjDualNumber)
    (fun M ↦ Module.finrank ℝ (quadSub (matFst M.matrix) (matSnd M.matrix) x c))
    fun ⟨⟨n₁, m₁⟩, _⟩ ⟨⟨n₂, m₂⟩, _⟩ ⟨hdim, V, hV, hmat⟩ ↦ by
      dsimp at hdim V hV hmat; subst hdim; simp only [castMatrix_rfl] at hmat
      exact quadSub_unitary_finrank_eq hV hmat x c
  map_zero' := @Module.finrank_zero_of_subsingleton ℝ _ _ _ _ _
    ⟨fun _ _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
  map_add' a b := Quotient.inductionOn₂ a b fun A B ↦ by
    change Module.finrank ℝ (quadSub (matFst (blockDiagMat A.matrix B.matrix))
      (matSnd (blockDiagMat A.matrix B.matrix)) x c) = _
    rw [← mkCMat_eta A.matrix, ← mkCMat_eta B.matrix, mkCMat_blockDiagMat,
      matFst_mkCMat, matSnd_mkCMat]
    exact quadSub_blockDiag_finrank _ _ _ _ x c
private lemma hermInv_freeAbelianEval (x c : ℝ) (P : Set (HermBar ConjDualNumber))
    (s : Multiset P) :
    hermInv x c (freeAbelianEval P s) = (s.map fun p ↦ hermInv x c p.val).sum :=
  Multiset.induction_on s (by simp) fun p t ih ↦ by
    rw [show freeAbelianEval P (p ::ₘ t) = p.val + freeAbelianEval P t by
      rw [← Multiset.singleton_add, map_add, freeAbelianEval_singleton],
      map_add, Multiset.map_cons, Multiset.sum_cons, ih]
private lemma quadSub_scalar_ne_bot {n : ℕ} {x u : ℝ} (hxu : u ≠ x) (c : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : quadSub (u • 1) B x c = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv; ext i; have h0 := congrFun hv.1 i
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
  exact (mul_eq_zero.mp (show (u - x) * v i = 0 by linarith)).resolve_left (sub_ne_zero.mpr hxu)
private lemma hermInv_singleton (x u c : ℝ) :
    hermInv x c (Herm.singleton (ConjDualNumber.mkPair u 0) (by simp)).toBar =
      if u = x ∧ c = 0 then 1 else 0 := by
  let M : Matrix (Fin 1) (Fin 1) ConjDualNumber := Matrix.of fun _ _ ↦ ConjDualNumber.mkPair u 0
  change Module.finrank ℝ (quadSub (matFst M) (matSnd M) x c) = _
  rw [show matFst M = u • 1 from by ext i j; fin_cases i; fin_cases j; simp [M, matFst],
    show matSnd M = 0 from by ext i j; fin_cases i; fin_cases j; simp [M, matSnd]]
  by_cases hux : u = x
  · subst hux; by_cases hc : c = 0
    · subst hc; rw [show quadSub (u • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 u 0 = ⊤ from
        Submodule.eq_top_iff'.mpr fun _ ↦ ⟨by simp, 0, 0, 0, by simp, by simp, by simp⟩,
        finrank_top, Module.finrank_fin_fun]; simp
    · rw [show quadSub (u • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 u c = ⊥ from
        (Submodule.eq_bot_iff _).mpr fun _ ⟨_, _, _, _, _, _, h2⟩ ↦ by
          simp only [sub_self, Matrix.zero_mulVec, zero_add] at h2
          exact (smul_eq_zero.mp h2).resolve_left hc, finrank_bot]; simp [hc]
  · rw [quadSub_scalar_ne_bot hux, finrank_bot]; simp [hux]
private lemma hermInv_block2 (x u y c : ℝ) :
    hermInv x c (conjDualHermBlock2 u y).toBar = if u = x ∧ c = y ^ 2 then 2 else 0 := by
  let M : Matrix (Fin 2) (Fin 2) ConjDualNumber :=
    Matrix.of ![![ConjDualNumber.mkPair u 0, ConjDualNumber.mkPair 0 (-y)],
      ![ConjDualNumber.mkPair 0 y, ConjDualNumber.mkPair u 0]]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -y], ![y, 0]]
  change Module.finrank ℝ (quadSub (matFst M) (matSnd M) x c) = _
  rw [show matFst M = u • 1 from by ext i j; fin_cases i <;> fin_cases j <;> simp [M, matFst],
    show matSnd M = J from by ext i j; fin_cases i <;> fin_cases j <;> simp [M, J, matSnd]]
  by_cases hux : u = x
  · subst hux; have hJJ : ∀ v : Fin 2 → ℝ, J *ᵥ (J *ᵥ v) + c • v = (c - y ^ 2) • v := fun v ↦ by
      ext i; fin_cases i <;> (simp [J, dotProduct, Fin.sum_univ_two]; ring)
    by_cases hc : c = y ^ 2
    · subst hc; rw [show quadSub (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) J u (y ^ 2) = ⊤ from
        Submodule.eq_top_iff'.mpr fun v ↦ ⟨by simp, J *ᵥ v, 0, 0, by simp, by simp, by
          rw [hJJ, sub_self, zero_smul, sub_self, Matrix.zero_mulVec]⟩,
        finrank_top, Module.finrank_fin_fun]; simp
    · rw [show quadSub (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) J u c = ⊥ from
        (Submodule.eq_bot_iff _).mpr fun _ ⟨_, _, _, _, _, h1, h2⟩ ↦ by
          simp only [sub_self, Matrix.zero_mulVec] at h1 h2; rw [← sub_eq_zero.mp h1, hJJ] at h2
          exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hc), finrank_bot]; simp [hc]
  · rw [quadSub_scalar_ne_bot hux, finrank_bot]; simp [hux]

/-- First obstruction for Hermitian matrices over conjugated dual numbers: the `1 × 1` matrix
`[yε]` with `y > 0` is not self-adjoint under `(a + bε)* = a - bε`. -/
theorem theorem_4_row5_not_hermitian (y : ℝ) (hy : 0 < y) :
    ¬ (Mat.singleton (ConjDualNumber.mkPair 0 y)).matrix.IsHermitian := by
  intro h; change (Matrix.of fun _ _ : Fin 1 ↦ ConjDualNumber.mkPair 0 y).IsHermitian at h
  have h00 := congrFun (congrFun h.eq (0 : Fin 1)) (0 : Fin 1)
  rw [Matrix.conjTranspose_apply] at h00
  have hsnd := congrArg (fun z : ConjDualNumber ↦ z.val.snd) h00; simp at hsnd; linarith

private lemma herm_singleton_congr {x y : ConjDualNumber} (hx : star x = x) (hy : star y = y)
    (h : x = y) : Herm.singleton x hx = Herm.singleton y hy := by subst h; rfl
private lemma herm_singleton_zero_eq :
    Herm.singleton (0 : ConjDualNumber) (star_zero _) =
      Herm.singleton (ConjDualNumber.mkPair 0 0) (by simp) :=
  herm_singleton_congr (star_zero _) _ (conjDual_ext (by simp) (by simp))

/-- Second obstruction for Hermitian matrices over conjugated dual numbers: even after removing
the non-Hermitian `[yε]` entries, the remaining positive-real set fails to generate
`HermBar ConjDualNumber` (it cannot generate `[-1]`). -/
theorem theorem_4_row5_disproof :
    ¬ IsFreelyGeneratedBy (HermBar ConjDualNumber)
      ({a | ∃ x : ℝ, 0 < x ∧
          a = (Herm.singleton (ConjDualNumber.mkPair x 0) (by simp)).toBar} ∪
       {a | ∃ (x y : ℝ), 0 < x ∧ 0 < y ∧ a = (conjDualHermBlock2 x y).toBar} ∪
       {(Herm.singleton (0 : ConjDualNumber) (star_zero _)).toBar}) := by
  intro hfree
  obtain ⟨s, hs⟩ := hfree.2 (Herm.singleton (ConjDualNumber.mkPair (-1) 0) (by simp)).toBar
  have h1 := congrArg (hermInv (-1) 0) hs; rw [hermInv_freeAbelianEval, hermInv_singleton] at h1
  have hsum : (s.map fun p ↦ hermInv (-1) 0 p.val).sum = 0 := by
    refine Multiset.sum_eq_zero fun r hr ↦ ?_; rcases Multiset.mem_map.mp hr with ⟨p, _, rfl⟩
    rcases p.property with (⟨x, hx, hp⟩ | ⟨x, y, hx, _, hp⟩) | hp
    · rw [hp, hermInv_singleton]; simp [show x ≠ -1 by linarith]
    · rw [hp, hermInv_block2]; simp [show x ≠ -1 by linarith]
    · rw [hp, herm_singleton_zero_eq, hermInv_singleton]; norm_num
  rw [hsum] at h1; norm_num at h1
private lemma count_eq_of_separating_inv {M : Type*} [AddCommMonoid M] {P : Set M}
    [DecidableEq P] (f : M →+ ℕ) (p : P) (k : ℕ) (hk : 0 < k) (hp : f p.val = k)
    (hall : ∀ r : P, f r.val = 0 ∨ r = p)
    {s t : Multiset P} (hst : freeAbelianEval P s = freeAbelianEval P t) :
    Multiset.count p s = Multiset.count p t := by
  have hev : ∀ u : Multiset P, f (freeAbelianEval P u) = k * Multiset.count p u := fun u ↦ by
    rw [multiset_count_eq_sum_ite, ← Multiset.sum_map_mul_left]
    refine Multiset.induction_on u (by simp) fun r v ih ↦ ?_
    rw [show freeAbelianEval P (r ::ₘ v) = r.val + freeAbelianEval P v by
      rw [← Multiset.singleton_add, map_add, freeAbelianEval_singleton],
      map_add, Multiset.map_cons, Multiset.sum_cons, ih]
    rcases hall r with hr0 | rfl
    · simp [hr0, show r ≠ p from fun hc ↦ by rw [hc] at hr0; omega]
    · simp [hp]
  have h1 := congrArg f hst; rw [hev, hev] at h1; exact Nat.eq_of_mul_eq_mul_left hk h1

/-- Sharp classification of Hermitian matrices over conjugated dual numbers:
`HermBar ConjDualNumber` is freely generated by
`{[x] : x ∈ ℝ} ∪ {conjDualHermBlock2 x y : x ∈ ℝ, y > 0}`. -/
theorem theorem_4_row5_repaired :
    IsFreelyGeneratedBy (HermBar ConjDualNumber)
      ({a | ∃ x : ℝ,
          a = (Herm.singleton (ConjDualNumber.mkPair x 0) (by simp)).toBar} ∪
       {a | ∃ (x y : ℝ), 0 < y ∧ a = (conjDualHermBlock2 x y).toBar}) := by
  classical
  change IsFreelyGeneratedBy (HermBar ConjDualNumber) hermGenSet
  refine ⟨fun s t hst ↦ ?_, hermBar_exists_decomp⟩; rw [Multiset.ext]; intro p
  rcases p.property with ⟨x, hp⟩ | ⟨x, y, hy, hp⟩
  · refine count_eq_of_separating_inv (hermInv x 0) p 1 one_pos
      (by rw [hp, hermInv_singleton]; simp) (fun q ↦ ?_) hst
    rcases q.property with ⟨u', hq⟩ | ⟨u', y', hy', hq⟩
    · by_cases hux : u' = x
      · exact Or.inr (Subtype.ext (by rw [hq, hp, hux]))
      · left; rw [hq, hermInv_singleton]; simp [hux]
    · left; rw [hq, hermInv_block2]; simp [show (0 : ℝ) ≠ y' ^ 2 by nlinarith]
  · refine count_eq_of_separating_inv (hermInv x (y ^ 2)) p 2 (by omega)
      (by rw [hp, hermInv_block2]; simp) (fun q ↦ ?_) hst
    rcases q.property with ⟨u', hq⟩ | ⟨u', y', hy', hq⟩
    · left; rw [hq, hermInv_singleton]; simp [show y ^ 2 ≠ 0 by nlinarith]
    · by_cases hcond : u' = x ∧ y ^ 2 = y' ^ 2
      · exact Or.inr (Subtype.ext (by rw [hq, hp, hcond.1, show y' = y by nlinarith [hcond.2]]))
      · left; rw [hq, hermInv_block2]; simp [hcond]

/-! ### 5. Theorem 3 Row 5: Singular Value Classification -/

private abbrev matGenSet : Set (MatBar ConjDualNumber) :=
  {a | ∃ x : ℝ, 0 < x ∧ a = (Mat.singleton (ConjDualNumber.mkPair x 0)).toBar} ∪
  {a | ∃ (x y : ℝ), 0 < x ∧ 0 < y ∧ a = (conjDualBlock2 x y).toBar} ∪
  {a | ∃ y : ℝ, 0 < y ∧ a = (Mat.singleton (ConjDualNumber.mkPair 0 y)).toBar} ∪
  {(Mat.zeroOneZero ConjDualNumber).toBar, (Mat.zeroZeroOne ConjDualNumber).toBar}
private def rectDiagMat (m n : ℕ) {r : ℕ} (σ : Fin r → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i.1 < r ∧ i.1 = j.1 then σ ⟨i.1, h.1⟩ else 0
private lemma real_svd_exists {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (r : ℕ) (_ : r ≤ m) (_ : r ≤ n) (σ : Fin r → ℝ) (_ : ∀ k, 0 < σ k)
      (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        U * A * Vᵀ = rectDiagMat m n σ := by
  classical
  let hG := transpose_mul_self_isHermitian A; let e := hG.eigenvectorBasis; let μ := hG.eigenvalues
  have hGt : (Aᵀ * A)ᵀ = Aᵀ * A := by simp
  have hdot_Av : ∀ i j : Fin n, (A *ᵥ (e i).ofLp) ⬝ᵥ (A *ᵥ (e j).ofLp) =
      if i = j then μ j else 0 := fun i j ↦
    calc (A *ᵥ (e i).ofLp) ⬝ᵥ (A *ᵥ (e j).ofLp) = (e i).ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ (e j).ofLp) := by
          rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec, hGt]
      _ = μ j * inner ℝ (e j) (e i) := by
          dsimp [e, μ]; rw [hG.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul,
            EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
      _ = if i = j then μ j else 0 := by
          rw [orthonormal_iff_ite.mp e.orthonormal j i]; by_cases h : i = j <;> simp [h, eq_comm]
  have hμ_nn : ∀ j : Fin n, 0 ≤ μ j := fun j ↦ by
    rw [show μ j = (A *ᵥ (e j).ofLp) ⬝ᵥ (A *ᵥ (e j).ofLp) by simpa using (hdot_Av j j).symm]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  let Pos := {j : Fin n // 0 < μ j}; let Z := {j : Fin n // ¬ 0 < μ j}
  let r := Fintype.card Pos; let z := Fintype.card Z
  let eP : Fin r ≃ Pos := (Fintype.equivFin Pos).symm; let eZ : Fin z ≃ Z :=
    (Fintype.equivFin Z).symm
  let ev : Fin (r + z) ≃ Fin n := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr eP eZ).trans (Equiv.sumCompl fun j : Fin n ↦ 0 < μ j))
  have hrz : r + z = n := by simpa [Fintype.card_fin] using Fintype.card_congr ev
  let ev' : Fin n ≃ Fin n := (finCongr hrz.symm).trans ev
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (e (ev' i)).ofLp j
  let σ : Fin r → ℝ := fun k ↦ Real.sqrt (μ (eP k).1)
  have hσ_pos : ∀ k : Fin r, 0 < σ k := fun k ↦ Real.sqrt_pos.mpr (eP k).2
  let u : Fin r → EuclideanSpace ℝ (Fin m) := fun k ↦
    WithLp.toLp 2 ((σ k)⁻¹ • (A *ᵥ (e (eP k).1).ofLp))
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro i j; rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ((σ j)⁻¹ • (A *ᵥ (e (eP j).1).ofLp)) ⬝ᵥ ((σ i)⁻¹ • (A *ᵥ (e (eP i).1).ofLp)) = _
    rw [smul_dotProduct, dotProduct_smul, hdot_Av, smul_eq_mul, smul_eq_mul]; by_cases hij : i = j
    · subst hij; have hsq : σ i * σ i = μ (eP i).1 := Real.mul_self_sqrt (le_of_lt (eP i).2)
      simp only [↓reduceIte, ← mul_assoc, ← hsq]; field_simp [(hσ_pos i).ne']
    · simp [hij, show (eP j).1 ≠ (eP i).1 from fun h ↦ hij (eP.injective (Subtype.ext h)).symm]
  obtain ⟨hrm, U, hU, hUrows⟩ := extend_orthonormal_rows u hu
  refine ⟨r, hrm, by omega, σ, hσ_pos, U, V, hU,
    rows_orthonormal_mem_orthogonalGroup (fun i ↦ e (ev' i))
      (e.orthonormal.comp ev' ev'.injective), ?_⟩
  ext i j; rw [orth_mul_apply_dot]; simp only [rectDiagMat, Matrix.of_apply]
  by_cases hj : j.1 < r
  · have hevj : ev' j = (eP ⟨j.1, hj⟩).1 := by
      simp only [ev', ev, Equiv.trans_apply, finCongr_apply,
        show Fin.cast hrz.symm j = Fin.castAdd z ⟨j.1, hj⟩ by ext; simp,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl]; rfl
    have hAv : A *ᵥ (fun b ↦ V j b) = σ ⟨j.1, hj⟩ • (fun a ↦ U ⟨j.1, by omega⟩ a) := by
      rw [show (fun b ↦ V j b) = (e (eP ⟨j.1, hj⟩).1).ofLp from funext fun b ↦ by simp [V, hevj]]
      ext a; change (A *ᵥ _) a = σ ⟨j.1, hj⟩ * U ⟨j.1, by omega⟩ a; rw [hUrows ⟨j.1, hj⟩ a]
      change (A *ᵥ _) a = σ ⟨j.1, hj⟩ * ((σ ⟨j.1, hj⟩)⁻¹ * _)
      rw [← mul_assoc, mul_inv_cancel₀ (hσ_pos ⟨j.1, hj⟩).ne', one_mul]
    rw [hAv, dotProduct_smul, smul_eq_mul, orth_row_dot hU]; by_cases hij : i.1 = j.1
    · rw [show i = ⟨j.1, by omega⟩ from Fin.ext hij]; simp [hj]
    · simp [show i ≠ ⟨j.1, by omega⟩ from fun h ↦ hij (congrArg Fin.val h), hij]
  · have hevj : ev' j = (eZ ⟨j.1 - r, by omega⟩).1 := by
      simp only [ev', ev, Equiv.trans_apply, finCongr_apply,
        show Fin.cast hrz.symm j = Fin.natAdd r ⟨j.1 - r, by omega⟩ by ext; simp; omega,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr]; rfl
    have hμ0 : μ (eZ ⟨j.1 - r, by omega⟩).1 = 0 :=
      le_antisymm (le_of_not_gt (eZ ⟨j.1 - r, by omega⟩).2) (hμ_nn _)
    have hAv0 : A *ᵥ (fun b ↦ V j b) = 0 := by
      rw [show (fun b ↦ V j b) = (e (eZ ⟨j.1 - r, by omega⟩).1).ofLp from
        funext fun b ↦ by simp [V, hevj]]
      exact vec_eq_zero_of_dot_self
        (by simpa [hμ0] using hdot_Av (eZ ⟨j.1 - r, by omega⟩).1 (eZ ⟨j.1 - r, by omega⟩).1)
    rw [hAv0, dotProduct_zero, dite_eq_right_iff.mpr fun h ↦ (hj (by omega)).elim]
private lemma rect_kill_off_block {m n r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n)
    (σ : Fin r → ℝ) (hσ : ∀ k, 0 < σ k) (B : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (S_U : Matrix (Fin m) (Fin m) ℝ) (S_V : Matrix (Fin n) (Fin n) ℝ),
      S_Uᵀ = S_U ∧ S_Vᵀ = S_V ∧
      let B' := B + S_U * rectDiagMat m n σ - rectDiagMat m n σ * S_V
      (∀ (i : Fin m) (j : Fin n) (hi : i.1 < r) (hj : j.1 < r),
        σ ⟨i.1, hi⟩ ≠ σ ⟨j.1, hj⟩ → B' i j = 0) ∧
      (∀ (i j : Fin r), B' ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
        -B' ⟨j.1, by omega⟩ ⟨i.1, by omega⟩) ∧
      (∀ (i : Fin m) (j : Fin n), i.1 < r → ¬ j.1 < r → B' i j = 0) ∧
      (∀ (i : Fin m) (j : Fin n), ¬ i.1 < r → j.1 < r → B' i j = 0) := by
  classical
  let S_U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    if hi : i.1 < r then if hj : j.1 < r then
        if σ ⟨i.1, hi⟩ = σ ⟨j.1, hj⟩ then
          -(B i ⟨j.1, by omega⟩ + B j ⟨i.1, by omega⟩) / (2 * σ ⟨i.1, hi⟩)
        else (σ ⟨i.1, hi⟩ * B j ⟨i.1, by omega⟩ - σ ⟨j.1, hj⟩ * B i ⟨j.1, by omega⟩) /
          (σ ⟨j.1, hj⟩ ^ 2 - σ ⟨i.1, hi⟩ ^ 2)
      else -B j ⟨i.1, by omega⟩ / σ ⟨i.1, hi⟩
    else if hj : j.1 < r then -B i ⟨j.1, by omega⟩ / σ ⟨j.1, hj⟩ else 0
  let S_V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if hi : i.1 < r then if hj : j.1 < r then
        if σ ⟨i.1, hi⟩ = σ ⟨j.1, hj⟩ then 0
        else (σ ⟨j.1, hj⟩ * B ⟨j.1, by omega⟩ i - σ ⟨i.1, hi⟩ * B ⟨i.1, by omega⟩ j) /
          (σ ⟨j.1, hj⟩ ^ 2 - σ ⟨i.1, hi⟩ ^ 2)
      else B ⟨i.1, by omega⟩ j / σ ⟨i.1, hi⟩
    else if hj : j.1 < r then B ⟨j.1, by omega⟩ i / σ ⟨j.1, hj⟩ else 0
  have hneg : ∀ a b c d : ℝ, (a - b) / (c - d) = (b - a) / (d - c) := fun a b c d ↦ by
    rw [show a - b = -(b - a) by ring, show c - d = -(d - c) by ring, neg_div_neg_eq]
  have hSU : S_Uᵀ = S_U := by
    ext i j; simp only [Matrix.transpose_apply, S_U, Matrix.of_apply]
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp only [hi, hj, ↓reduceDIte]
    by_cases h1 : σ ⟨j.1, hj⟩ = σ ⟨i.1, hi⟩
    · simp only [h1, ↓reduceIte]; rw [add_comm]
    · simp only [h1, Ne.symm h1, ↓reduceIte]; exact hneg _ _ _ _
  have hSV : S_Vᵀ = S_V := by
    ext i j; simp only [Matrix.transpose_apply, S_V, Matrix.of_apply]
    by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp only [hi, hj, ↓reduceDIte]
    by_cases h1 : σ ⟨j.1, hj⟩ = σ ⟨i.1, hi⟩
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Ne.symm h1, ↓reduceIte]; exact hneg _ _ _ _
  have hmulL : ∀ (i : Fin m) (j : Fin n), (S_U * rectDiagMat m n σ) i j =
      if hj : j.1 < r then S_U i ⟨j.1, by omega⟩ * σ ⟨j.1, hj⟩ else 0 := fun i j ↦ by
    simp only [Matrix.mul_apply, rectDiagMat, Matrix.of_apply]; split_ifs with hj
    · rw [Finset.sum_eq_single_of_mem ⟨j.1, by omega⟩ (Finset.mem_univ _) fun k _ hk ↦ by
        rw [dite_eq_right_iff.mpr fun h ↦ (hk (Fin.ext h.2)).elim, mul_zero]]; simp [hj]
    · exact Finset.sum_eq_zero fun k _ ↦ by
        rw [dite_eq_right_iff.mpr fun h ↦ (hj (by omega)).elim]; ring
  have hmulR : ∀ (i : Fin m) (j : Fin n), (rectDiagMat m n σ * S_V) i j =
      if hi : i.1 < r then σ ⟨i.1, hi⟩ * S_V ⟨i.1, by omega⟩ j else 0 := fun i j ↦ by
    simp only [Matrix.mul_apply, rectDiagMat, Matrix.of_apply]; split_ifs with hi
    · rw [Finset.sum_eq_single_of_mem ⟨i.1, by omega⟩ (Finset.mem_univ _) fun k _ hk ↦ by
        rw [dite_eq_right_iff.mpr fun h ↦ (hk (Fin.ext h.2.symm)).elim, zero_mul]]; simp [hi]
    · exact Finset.sum_eq_zero fun k _ ↦ by rw [dite_eq_right_iff.mpr fun h ↦ (hi h.1).elim]; ring
  have hoff : ∀ (i : Fin m) (j : Fin n) (hi : i.1 < r) (hj : j.1 < r), σ ⟨i.1, hi⟩ ≠ σ ⟨j.1, hj⟩ →
      (B + S_U * rectDiagMat m n σ - rectDiagMat m n σ * S_V) i j = 0 := fun i j hi hj hne ↦ by
    have hsq : σ ⟨j.1, hj⟩ ^ 2 - σ ⟨i.1, hi⟩ ^ 2 ≠ 0 := fun h0 ↦
      hne (by have := hσ ⟨i.1, hi⟩; have := hσ ⟨j.1, hj⟩; nlinarith)
    simp only [Matrix.sub_apply, Matrix.add_apply, hmulL, hmulR, hi, hj, ↓reduceDIte,
      S_U, S_V, Matrix.of_apply, hne, ↓reduceIte]
    change B i j + _ - _ = 0; field_simp [hsq]; ring
  refine ⟨S_U, S_V, hSU, hSV, hoff, fun i j ↦ ?_, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_⟩
  · by_cases h : σ i = σ j
    · simp only [Matrix.sub_apply, Matrix.add_apply, hmulL, hmulR, i.2, j.2, ↓reduceDIte,
        S_U, S_V, Matrix.of_apply, h, ↓reduceIte]
      field_simp [(hσ j).ne']; ring
    · rw [hoff _ _ i.2 j.2 h, hoff _ _ j.2 i.2 (Ne.symm h), neg_zero]
  · simp only [Matrix.sub_apply, Matrix.add_apply, hmulL, hmulR, hi, hj, ↓reduceDIte, add_zero,
      S_V, Matrix.of_apply]
    change B i j - σ ⟨i.1, hi⟩ * (B i j / σ ⟨i.1, hi⟩) = 0
    rw [mul_div_cancel₀ _ (hσ ⟨i.1, hi⟩).ne', sub_self]
  · simp only [Matrix.sub_apply, Matrix.add_apply, hmulL, hmulR, hi, hj, ↓reduceDIte, sub_zero,
      S_U, Matrix.of_apply]
    change B i j + -B i j / σ ⟨j.1, hj⟩ * σ ⟨j.1, hj⟩ = 0
    rw [div_mul_cancel₀ _ (hσ ⟨j.1, hj⟩).ne', add_neg_cancel]
private def hermToMatBar : HermBar ConjDualNumber →+ MatBar ConjDualNumber where
  toFun := Quotient.map (sa := Herm.unitarySimSetoid _) (sb := Mat.unitaryEquivSetoid _)
    (fun H ↦ ⟨H.dim, H.dim, H.matrix⟩) fun _ _ ⟨h, V, hV, hm⟩ ↦ ⟨h, h, V, V, hV, hV, hm⟩
  map_zero' := rfl; map_add' a b := Quotient.inductionOn₂ a b fun _ _ ↦ rfl
private lemma rectDiagMat_cast_blockDiag_zero {m₁ n₁ m₂ n₂ m n r : ℕ}
    (hm : m = m₁ + m₂) (hn : n = n₁ + n₂) (hr : r ≤ m₁ ∧ r ≤ n₁) (τ : Fin r → ℝ) :
    castMatrix hm hn (mkCMat 0 (rectDiagMat m n τ)) =
      blockDiagMat (mkCMat 0 (rectDiagMat m₁ n₁ τ))
        (mkCMat (0 : Matrix (Fin m₂) (Fin n₂) ℝ) 0) := by
  rw [mkCMat_blockDiagMat, castMatrix_mkCMat, castMatrix_zero]; congr 1
  · ext i j; rw [blockDiagMat_apply_split]; split_ifs <;> rfl
  · ext i j; rw [castMatrix_apply, blockDiagMat_apply_split]
    simp only [Fin.val_cast, rectDiagMat, Matrix.of_apply, Matrix.zero_apply]
    split_ifs <;> first | rfl | omega
private lemma mat_eps_rect_mem_range (r a b : ℕ) (τ : Fin r → ℝ) (hτ : ∀ k, 0 < τ k) :
    (⟨r + a, r + b, mkCMat 0 (rectDiagMat (r + a) (r + b) τ)⟩ : Mat ConjDualNumber).toBar ∈
      Set.range (freeAbelianEval matGenSet) := by
  induction b with
  | succ b ihb =>
    rw [show (⟨r + a, r + (b + 1), mkCMat 0 (rectDiagMat _ _ τ)⟩ : Mat ConjDualNumber) =
        ⟨r + a, r + b, mkCMat 0 (rectDiagMat _ _ τ)⟩ + Mat.zeroZeroOne ConjDualNumber from
      Mat.ext (Nat.add_zero _).symm (Nat.add_assoc _ _ _).symm (by
        rw [Mat.add_matrix, show (Mat.zeroZeroOne ConjDualNumber).matrix = mkCMat 0 0 from
          Matrix.ext fun i _ ↦ Fin.elim0 i]
        exact rectDiagMat_cast_blockDiag_zero (m₁ := r + a) (n₁ := r + b) _ _
          ⟨by omega, by omega⟩ τ), Mat.toBar_add]
    exact mem_range_eval_add ihb (mem_range_eval_of_mem (Or.inr (Set.mem_insert_of_mem _ rfl)))
  | zero =>
    induction a with
    | succ a iha =>
      rw [show (⟨r + (a + 1), r + 0, mkCMat 0 (rectDiagMat _ _ τ)⟩ : Mat ConjDualNumber) =
          ⟨r + a, r + 0, mkCMat 0 (rectDiagMat _ _ τ)⟩ + Mat.zeroOneZero ConjDualNumber from
        Mat.ext (Nat.add_assoc _ _ _).symm (Nat.add_zero _).symm (by
          rw [Mat.add_matrix, show (Mat.zeroOneZero ConjDualNumber).matrix = mkCMat 0 0 from
            Matrix.ext fun _ j ↦ Fin.elim0 j]
          exact rectDiagMat_cast_blockDiag_zero (m₁ := r + a) (n₁ := r + 0) _ _
            ⟨by omega, by omega⟩ τ), Mat.toBar_add]
      exact mem_range_eval_add iha (mem_range_eval_of_mem (Or.inr (Set.mem_insert _ _)))
    | zero =>
      induction r with
      | zero =>
        refine ⟨0, ?_⟩; rw [map_zero]; change (0 : Mat ConjDualNumber).toBar = _
        congr 1; exact Mat.ext rfl rfl (Matrix.ext fun i _ ↦ Fin.elim0 i)
      | succ r ihr =>
        have hrc : r + 1 + 0 = r + 0 + 1 := by omega
        have hadd : (⟨r + 1 + 0, r + 1 + 0, mkCMat 0 (rectDiagMat _ _ τ)⟩ : Mat ConjDualNumber) =
            ⟨r + 0, r + 0, mkCMat 0 (rectDiagMat _ _ (fun k : Fin r ↦ τ ⟨k.1, by omega⟩))⟩ +
            Mat.singleton (ConjDualNumber.mkPair 0 (τ ⟨r, by omega⟩)) := by
          refine Mat.ext hrc hrc ?_; change castMatrix hrc hrc (mkCMat 0 (rectDiagMat _ _ τ)) =
            blockDiagMat (mkCMat 0 (rectDiagMat _ _ (fun k : Fin r ↦ τ ⟨k.1, by omega⟩)))
              (mkCMat 0 (Matrix.of fun _ _ : Fin 1 ↦ τ ⟨r, by omega⟩))
          rw [mkCMat_blockDiagMat, castMatrix_mkCMat, castMatrix_zero]; congr 1
          · ext i j; rw [blockDiagMat_apply_split]; split_ifs <;> rfl
          · ext i j; have hi := i.2; have hj := j.2
            rw [castMatrix_apply, blockDiagMat_apply_split]
            simp only [rectDiagMat, Matrix.of_apply, Fin.val_cast]
            by_cases hi' : i.1 < r <;> by_cases hj' : j.1 < r <;> simp only [hi', hj', ↓reduceDIte]
            · by_cases hij : i.1 = j.1 <;> [simp [hij]; simp [hij]]
              omega
            · rw [dite_eq_right_iff.mpr fun h ↦ by omega]
            · rw [dite_eq_right_iff.mpr fun h ↦ by omega]
            · rw [dite_eq_left (⟨by omega, by omega⟩ : i.1 < r + 1 ∧ i.1 = j.1)]
              exact congrArg τ (Fin.ext (by dsimp; omega))
        rw [hadd, Mat.toBar_add]; exact mem_range_eval_add (ihr _ fun k ↦ hτ _)
          (mem_range_eval_of_mem (Or.inl (Or.inr ⟨τ ⟨r, by omega⟩, hτ _, rfl⟩)))
private lemma matBar_exists_decomp (a : MatBar ConjDualNumber) :
    a ∈ Set.range (freeAbelianEval matGenSet) := by
  refine Quotient.inductionOn (s := Mat.unitaryEquivSetoid _) a fun ⟨m, n, mat⟩ ↦ ?_
  let A := matFst mat; let B := matSnd mat
  obtain ⟨r, hrm, hrn, σ, hσ, U0, V0, hU0, hV0, hSVD⟩ := real_svd_exists A; let B1 := U0 * B * V0ᵀ
  obtain ⟨S_U, S_V, hSU, hSV, hoff, hskew, htr, hbl⟩ := rect_kill_off_block hrm hrn σ hσ B1
  let B2 := B1 + S_U * rectDiagMat m n σ - rectDiagMat m n σ * S_V
  let B11 : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ B2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  let B22 : Matrix (Fin (m - r)) (Fin (n - r)) ℝ :=
    Matrix.of fun i j ↦ B2 ⟨i.1 + r, by omega⟩ ⟨j.1 + r, by omega⟩
  have hB11_skew : B11ᵀ = -B11 := by ext i j; exact hskew j i
  let M1H := mkHerm (Matrix.diagonal σ) B11 (by simp) hB11_skew
  let M1 : Mat ConjDualNumber := ⟨r, r, M1H.matrix⟩
  let M2 : Mat ConjDualNumber := ⟨m - r, n - r, mkCMat 0 B22⟩
  have hU02 : U0ᵀ * U0 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU0
  have hV02 : V0ᵀ * V0 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hV0
  have hmr : r + (m - r) = m := by omega
  have hnr : r + (n - r) = n := by omega
  have hM2_eq : castMatrix hmr hnr (blockDiagMat M1.matrix M2.matrix) =
      mkCMat (rectDiagMat m n σ) B2 := by
    change castMatrix hmr hnr (blockDiagMat (mkCMat (Matrix.diagonal σ) B11) (mkCMat 0 B22)) = _
    rw [mkCMat_blockDiagMat, castMatrix_mkCMat]; congr 1
    · ext i j; rw [castMatrix_apply, blockDiagMat_apply_split]
      simp only [Fin.val_cast, rectDiagMat, Matrix.of_apply, Matrix.zero_apply,
        Matrix.diagonal_apply]
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;>
        simp only [hi, hj, ↓reduceDIte, true_and, false_and]
      · by_cases hij : i.1 = j.1 <;> simp [hij, Fin.ext_iff]
      · exact (dite_eq_right_iff.mpr fun h ↦ (hj (by omega)).elim).symm
    · ext i j; rw [castMatrix_apply, blockDiagMat_apply_split]
      simp only [Fin.val_cast, B11, B22, Matrix.of_apply]
      by_cases hi : i.1 < r <;> by_cases hj : j.1 < r <;> simp only [hi, hj, ↓reduceDIte]
      · exact (htr i j hi hj).symm
      · exact (hbl i j hi hj).symm
      · exact congrArg₂ B2 (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have hUE : Mat.UnitaryEquiv ⟨m, n, mat⟩ (M1 + M2) := by
    refine ⟨hmr.symm, hnr.symm, mkCMat U0ᵀ (U0ᵀ * (-S_U)), mkCMat V0ᵀ (V0ᵀ * (-S_V)),
      isUnitary_mkCMat_orth_symm U0ᵀ (-S_U) (orth_transpose hU0) (by rw [Matrix.transpose_neg,
        hSU]),
      isUnitary_mkCMat_orth_symm V0ᵀ (-S_V) (orth_transpose hV0) (by rw [Matrix.transpose_neg,
        hSV]),
      ?_⟩
    change mat = mkCMat U0ᵀ (U0ᵀ * (-S_U)) *
      castMatrix hmr hnr (blockDiagMat M1.matrix M2.matrix) * (mkCMat V0ᵀ (V0ᵀ * (-S_V)))ᴴ
    rw [hM2_eq, mkCMat_conjTranspose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_neg, hSV, mkCMat_mul, mkCMat_mul,
      show U0ᵀ * rectDiagMat m n σ * V0 = A by
        rw [← hSVD]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U0ᵀ U0, hU02, Matrix.one_mul,
          hV02, Matrix.mul_one],
      show U0ᵀ * rectDiagMat m n σ * -((-S_V) * V0) +
          (U0ᵀ * B2 + U0ᵀ * (-S_U) * rectDiagMat m n σ) * V0 = B by
        rw [show U0ᵀ * rectDiagMat m n σ * -((-S_V) * V0) +
            (U0ᵀ * B2 + U0ᵀ * (-S_U) * rectDiagMat m n σ) * V0 =
            U0ᵀ * (B2 + (-S_U) * rectDiagMat m n σ - rectDiagMat m n σ * (-S_V)) * V0 by
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add, Matrix.mul_sub,
            Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]; abel,
          show B2 + (-S_U) * rectDiagMat m n σ - rectDiagMat m n σ * (-S_V) = B1 by
            simp only [B2, Matrix.neg_mul, Matrix.mul_neg]; abel]
        simp only [B1, Matrix.mul_assoc, ← Matrix.mul_assoc U0ᵀ U0, hU02, Matrix.one_mul,
          hV02, Matrix.mul_one], mkCMat_eta]
  change (⟨m, n, mat⟩ : Mat ConjDualNumber).toBar ∈ _
  rw [show (⟨m, n, mat⟩ : Mat ConjDualNumber).toBar = M1.toBar + M2.toBar by
    rw [← Mat.toBar_add]; exact Quotient.sound (s := Mat.unitaryEquivSetoid _) hUE]
  refine mem_range_eval_add ?_ ?_
  · obtain ⟨sH, hsH⟩ := herm_block_diag_mem_range (S := {x : ℝ | 0 < x}) r σ B11 hσ hB11_skew
      fun i j hne ↦ hoff _ _ i.2 j.2 hne
    rw [show M1.toBar = hermToMatBar M1H.toBar from rfl, ← hsH]; clear hsH
    refine Multiset.induction_on sH ⟨0, by simp⟩ fun p t ih ↦ ?_
    rw [show freeAbelianEval (hermGenSetOn {x : ℝ | 0 < x}) (p ::ₘ t) =
        p.val + freeAbelianEval _ t by
      rw [← Multiset.singleton_add, map_add, freeAbelianEval_singleton], map_add]
    refine mem_range_eval_add ?_ ih
    rcases p.property with ⟨x, hx, hp⟩ | ⟨x, y, hx, hy, hp⟩ <;> rw [hp]
    · exact mem_range_eval_of_mem (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)))
    · exact mem_range_eval_of_mem (Or.inl (Or.inl (Or.inr ⟨x, y, hx, hy, rfl⟩)))
  · obtain ⟨s, hsm, hsn, τ, hτ, UL, VR, hUL, hVR, hSVDL⟩ := real_svd_exists B22
    have hUL2 : ULᵀ * UL = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hUL
    have hVR2 : VRᵀ * VR = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hVR
    let M2' : Mat ConjDualNumber := ⟨s + (m - r - s), s + (n - r - s), mkCMat 0 (rectDiagMat _ _ τ)⟩
    have hUE2 : Mat.UnitaryEquiv M2 M2' := by
      refine ⟨by change m - r = s + (m - r - s); omega, by change n - r = s + (n - r - s); omega,
        mkCMat ULᵀ 0, mkCMat VRᵀ 0, isUnitary_mkCMat_orth ULᵀ (orth_transpose hUL),
        isUnitary_mkCMat_orth VRᵀ (orth_transpose hVR), ?_⟩
      change mkCMat 0 B22 = mkCMat ULᵀ 0 * castMatrix _ _ (mkCMat 0 (rectDiagMat _ _ τ)) *
        (mkCMat VRᵀ 0)ᴴ
      rw [castMatrix_mkCMat, castMatrix_zero, mkCMat_conjTranspose, Matrix.transpose_transpose,
        Matrix.transpose_zero, neg_zero, mkCMat_mul, mkCMat_mul]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [show castMatrix (show s + (m - r - s) = m - r by omega)
          (show s + (n - r - s) = n - r by omega) (rectDiagMat _ _ τ) = rectDiagMat _ _ τ by
        ext i j; simp [castMatrix_apply, rectDiagMat], ← hSVDL]
      congr 1; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc ULᵀ UL, hUL2, Matrix.one_mul,
        hVR2, Matrix.mul_one]
    have heq2 : M2.toBar = M2'.toBar := Quotient.sound (s := Mat.unitaryEquivSetoid _) hUE2
    rw [heq2]; exact mat_eps_rect_mem_range s (m - r - s) (n - r - s) τ hτ

/-! ### 5b. Jordan-Wielandt Homomorphism and Uniqueness for `MatBar` -/

private lemma reindex_fromBlocks_apply {m n : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin n) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) (i j : Fin (m + n)) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D) i j =
      if hi : i.1 < m then
        if hj : j.1 < m then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else B ⟨i.1, hi⟩ ⟨j.1 - m, by omega⟩
      else if hj : j.1 < m then C ⟨i.1 - m, by omega⟩ ⟨j.1, hj⟩
        else D ⟨i.1 - m, by omega⟩ ⟨j.1 - m, by omega⟩ := by
  rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp
private noncomputable def jwMat (M : Mat ConjDualNumber) :
    @Herm ConjDualNumber StarRing.toStarAddMonoid.toStar where
  dim := M.cols + M.rows
  matrix := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 M.matrixᴴ M.matrix 0)
  isHermitian := by
    ext i j <;> (rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp)
private noncomputable def jwBar : MatBar ConjDualNumber →+ HermBar ConjDualNumber where
  toFun := Quotient.map (sa := Mat.unitaryEquivSetoid _) (sb := Herm.unitarySimSetoid _) jwMat
    fun ⟨r₁, c₁, m₁⟩ ⟨r₂, c₂, m₂⟩ ⟨hr, hc, U, V, hU, hV, hmat⟩ ↦ by
      dsimp at hr hc U V hU hV hmat; subst hr hc; simp only [castMatrix_rfl] at hmat
      refine ⟨rfl, blockDiagMat V U, hV.blockDiagMat hU, ?_⟩; dsimp [jwMat]
      change Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 m₁ᴴ m₁ 0) =
        blockDiagMat V U * Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks 0 m₂ᴴ m₂ 0) * (blockDiagMat V U)ᴴ
      rw [blockDiagMat_conjTranspose, blockDiagMat_def, blockDiagMat_def]
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      congr 1; ext i j <;> rcases i with i | i <;> rcases j with j | j <;>
        simp [hmat, Matrix.mul_assoc]
  map_zero' := by
    change (jwMat 0).toBar = (0 : Herm ConjDualNumber).toBar
    congr 1; exact Herm.ext rfl (Matrix.ext fun i _ ↦ Fin.elim0 i)
  map_add' a b := Quotient.inductionOn₂ a b fun A B ↦ by
    change (jwMat (A + B)).toBar = (jwMat A + jwMat B).toBar
    apply Quotient.sound (s := Herm.unitarySimSetoid _)
    have hdim : (A.cols + B.cols) + (A.rows + B.rows) = (A.cols + A.rows) + (B.cols + B.rows) :=
      by omega
    let e0 := finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm
      finSumFinEquiv.symm).trans ((Equiv.sumSumSumComm (Fin A.cols) (Fin B.cols) (Fin A.rows)
        (Fin B.rows)).trans ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)))
    let e := e0.trans (finCongr hdim.symm)
    refine ⟨hdim, permMatrix ConjDualNumber e, isUnitaryMatrix_permMatrix ConjDualNumber e, ?_⟩
    change (jwMat (A + B)).matrix = permMatrix ConjDualNumber e *
      (jwMat A + jwMat B).matrix.submatrix (Fin.cast hdim) (Fin.cast hdim) *
      (permMatrix ConjDualNumber e)ᴴ
    rw [permMatrix_conjTranspose, permMatrix_mul_matrix_mul_symm]
    let f : Fin (A.cols + B.cols) ⊕ Fin (A.rows + B.rows) →
        Fin ((A.cols + A.rows) + (B.cols + B.rows)) := fun x ↦ e0 (finSumFinEquiv x)
    have hf_ll (a : Fin A.cols) : f (Sum.inl (Fin.castAdd B.cols a)) =
        Fin.castAdd (B.cols + B.rows) (Fin.castAdd A.rows a) := by
      ext; simp [f, e0, finSumFinEquiv_symm_apply_castAdd]
    have hf_lr (b : Fin B.cols) : f (Sum.inl (Fin.natAdd A.cols b)) =
        Fin.natAdd (A.cols + A.rows) (Fin.castAdd B.rows b) := by
      ext; simp [f, e0, finSumFinEquiv_symm_apply_natAdd]
    have hf_rl (c : Fin A.rows) : f (Sum.inr (Fin.castAdd B.rows c)) =
        Fin.castAdd (B.cols + B.rows) (Fin.natAdd A.cols c) := by
      ext; simp [f, e0, finSumFinEquiv_symm_apply_castAdd]
    have hf_rr (d : Fin B.rows) : f (Sum.inr (Fin.natAdd A.rows d)) =
        Fin.natAdd (A.cols + A.rows) (Fin.natAdd B.cols d) := by
      ext; simp [f, e0, finSumFinEquiv_symm_apply_natAdd]
    have hev : ∀ x, Fin.cast hdim (e (finSumFinEquiv x)) = f x := fun x ↦
      Fin.ext (by simp only [e, f, Equiv.trans_apply, finCongr_apply, Fin.val_cast])
    change (jwMat ⟨A.rows + B.rows, A.cols + B.cols, blockDiagMat A.matrix B.matrix⟩).matrix =
      (blockDiagMat (jwMat A).matrix (jwMat B).matrix).submatrix
        (Fin.cast hdim ∘ e) (Fin.cast hdim ∘ e)
    refine Matrix.ext fun i j ↦ ?_
    obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i; obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    simp only [jwMat, Matrix.submatrix_apply, Function.comp_apply, hev]
    conv_lhs => rw [Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases i' with i' | i' <;> rcases j' with j' | j' <;>
      rcases finSumFinEquiv.surjective i' with ⟨i' | i', rfl⟩ <;>
      rcases finSumFinEquiv.surjective j' with ⟨j' | j', rfl⟩ <;>
      simp [hf_ll, hf_lr, hf_rl, hf_rr, Matrix.reindex_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.conjTranspose_apply]
private lemma jwMat_mkCMat {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (jwMat ⟨m, n, mkCMat A B⟩).matrix =
      mkCMat (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 Aᵀ A 0))
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 (-Bᵀ) B 0)) := by
  ext i j <;> (rcases finSumFinEquiv.surjective i with ⟨i | i, rfl⟩ <;>
    rcases finSumFinEquiv.surjective j with ⟨j | j, rfl⟩ <;> simp [jwMat, mkCMat])
private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
private lemma inv_sqrt_two_mul_add (t : ℝ) :
    (Real.sqrt 2)⁻¹ * t * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * t * (Real.sqrt 2)⁻¹ = t := by
  rw [show (Real.sqrt 2)⁻¹ * t * (Real.sqrt 2)⁻¹ = t * (2 : ℝ)⁻¹ by
    rw [mul_comm _ t, mul_assoc, inv_sqrt_two_mul_self]]; ring
private lemma inv_sqrt_two_mul_neg_add (t : ℝ) :
    -((Real.sqrt 2)⁻¹ * t * (Real.sqrt 2)⁻¹) + -((Real.sqrt 2)⁻¹ * t * (Real.sqrt 2)⁻¹) = -t := by
  rw [← neg_add, inv_sqrt_two_mul_add]
private lemma jwBar_orth_sim {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    {A' B' V : Matrix (Fin (n + n)) (Fin (n + n)) ℝ} {H : Herm ConjDualNumber}
    (hV : V ∈ Matrix.orthogonalGroup (Fin (n + n)) ℝ) (hdim : H.dim = n + n)
    (hH : castMatrix hdim hdim H.matrix = mkCMat A' B')
    (h1 : Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 Aᵀ A 0) = V * A' * Vᵀ)
    (h2 : Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 (-Bᵀ) B 0) =
      V * B' * Vᵀ) :
    jwBar (⟨n, n, mkCMat A B⟩ : Mat ConjDualNumber).toBar = H.toBar := by
  rcases H with ⟨⟨d, Hm⟩, hHm⟩; dsimp at hdim hH; subst hdim; simp only [castMatrix_rfl] at hH
  apply Quotient.sound (s := Herm.unitarySimSetoid _)
  refine ⟨rfl, mkCMat V 0, isUnitary_mkCMat_orth V hV, ?_⟩
  change (jwMat ⟨n, n, mkCMat A B⟩).matrix = mkCMat V 0 * Hm * (mkCMat V 0)ᴴ
  rw [jwMat_mkCMat, hH, mkCMat_conjTranspose, Matrix.transpose_zero, neg_zero,
    mkCMat_mul, mkCMat_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [h1, h2]
private lemma jwBar_singleton_real (x : ℝ) :
    jwBar (Mat.singleton (ConjDualNumber.mkPair x 0)).toBar =
      (Herm.singleton (ConjDualNumber.mkPair x 0) (by simp)).toBar +
      (Herm.singleton (ConjDualNumber.mkPair (-x) 0) (by simp)).toBar := by
  rw [show Mat.singleton (ConjDualNumber.mkPair x 0) = ⟨1, 1, mkCMat (Matrix.of ![![x]]) 0⟩ from
    Mat.ext rfl rfl (by change (Mat.singleton _).matrix = _; ext i j <;>
      (fin_cases i; fin_cases j; simp [mkCMat])), ← Herm.toBar_add]
  let c : ℝ := (Real.sqrt 2)⁻¹; let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, c], ![c, -c]]
  have hH : ∀ u : ℝ, ((Herm.singleton (ConjDualNumber.mkPair u 0) (by simp)).matrix :
      Matrix (Fin 1) (Fin 1) ConjDualNumber) = mkCMat (Matrix.of ![![u]]) 0 := fun u ↦ by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
    change ConjDualNumber.mkPair u 0 = mkCMat (Matrix.of ![![u]]) 0 0 0; simp [mkCMat]
  refine jwBar_orth_sim (V := V) (A' := Matrix.of ![![x, 0], ![0, -x]]) (B' := 0)
    (by rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [V, c, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_self] <;> norm_num)
    rfl (by change blockDiagMat (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 1) _ _ = _
            rw [hH x, hH (-x), mkCMat_blockDiagMat]; congr 1 <;>
              (ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiagMat_apply_split]))
    (by ext i j; rw [reindex_fromBlocks_apply]; fin_cases i <;> fin_cases j <;>
          simp [V, c, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_add])
    (by ext i j; rw [reindex_fromBlocks_apply]; fin_cases i <;> fin_cases j <;> simp)
private lemma jwBar_block2 (x y : ℝ) :
    jwBar (conjDualBlock2 x y).toBar =
      (conjDualHermBlock2 x y).toBar + (conjDualHermBlock2 (-x) y).toBar := by
  rw [show conjDualBlock2 x y =
      ⟨2, 2, mkCMat (Matrix.of ![![x, 0], ![0, x]]) (Matrix.of ![![0, -y], ![y, 0]])⟩ from
    Mat.ext rfl rfl (by change (conjDualBlock2 x y).matrix = _; ext i j <;>
      (fin_cases i <;> fin_cases j <;> simp [conjDualBlock2, mkCMat])), ← Herm.toBar_add]
  let c : ℝ := (Real.sqrt 2)⁻¹; let V : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![c, 0, c, 0], ![0, c, 0, -c], ![c, 0, -c, 0], ![0, c, 0, c]]
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![x, 0, 0, 0], ![0, x, 0, 0], ![0, 0, -x, 0], ![0, 0, 0, -x]]
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, -y, 0, 0], ![y, 0, 0, 0], ![0, 0, 0, -y], ![0, 0, y, 0]]
  have hHb : ∀ u : ℝ, ((conjDualHermBlock2 u y).matrix : Matrix (Fin 2) (Fin 2) ConjDualNumber) =
      mkCMat (Matrix.of ![![u, 0], ![0, u]]) (Matrix.of ![![0, -y], ![y, 0]]) := fun u ↦ by
    ext i j <;> (fin_cases i <;> fin_cases j <;> simp [conjDualHermBlock2, mkCMat])
  refine jwBar_orth_sim (V := V) (A' := A) (B' := B)
    (by rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [V, c, Matrix.mul_apply, Fin.sum_univ_four, inv_sqrt_two_mul_self] <;> norm_num)
    rfl (by change blockDiagMat (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 2) _ _ = _
            rw [hHb x, hHb (-x), mkCMat_blockDiagMat]; congr 1 <;>
              (ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiagMat_apply_split, A, B]))
    (by ext i j; rw [reindex_fromBlocks_apply]; fin_cases i <;> fin_cases j <;>
          simp [V, c, A, Matrix.mul_apply, Fin.sum_univ_four, inv_sqrt_two_mul_add])
    (by ext i j; rw [reindex_fromBlocks_apply]; fin_cases i <;> fin_cases j <;>
          simp [V, c, B, Matrix.mul_apply, Fin.sum_univ_four,
            inv_sqrt_two_mul_add, inv_sqrt_two_mul_neg_add])
private lemma jwBar_singleton_eps (y : ℝ) :
    jwBar (Mat.singleton (ConjDualNumber.mkPair 0 y)).toBar = (conjDualHermBlock2 0 y).toBar := by
  rw [show Mat.singleton (ConjDualNumber.mkPair 0 y) = ⟨1, 1, mkCMat 0 (Matrix.of ![![y]])⟩ from
    Mat.ext rfl rfl (by change (Mat.singleton _).matrix = _; ext i j <;>
      (fin_cases i; fin_cases j; simp [mkCMat]))]
  change (jwMat _).toBar = _; congr 1; refine Herm.ext rfl ?_
  have hR : (conjDualHermBlock2 0 y).matrix = mkCMat 0 (Matrix.of ![![0, -y], ![y, 0]]) := by
    ext i j <;> (fin_cases i <;> fin_cases j <;> simp [conjDualHermBlock2, mkCMat])
  change (jwMat ⟨1, 1, mkCMat 0 (Matrix.of ![![y]])⟩).matrix = (conjDualHermBlock2 0 y).matrix
  rw [jwMat_mkCMat, hR]; congr 1 <;>
    (ext i j; rw [reindex_fromBlocks_apply]; fin_cases i <;> fin_cases j <;> simp)
private lemma jwBar_zero_of_empty (M : Mat ConjDualNumber)
    (hd : (jwMat M).dim = (Herm.singleton (0 : ConjDualNumber) (star_zero _)).dim)
    (h : M.rows = 0 ∨ M.cols = 0) :
    jwBar M.toBar = (Herm.singleton (ConjDualNumber.mkPair 0 0) (by simp)).toBar := by
  rw [← herm_singleton_zero_eq]; refine congrArg Herm.toBar (Herm.ext hd ?_)
  rcases M with ⟨m, n, M⟩; dsimp at h
  have hfb : Matrix.fromBlocks 0 Mᴴ M 0 = (0 : Matrix (Fin n ⊕ Fin m) _ ConjDualNumber) :=
    Matrix.ext fun i j ↦ by
      rcases h with rfl | rfl <;> rcases i with i | i <;> rcases j with j | j <;>
        first | exact Fin.elim0 i | exact Fin.elim0 j | simp
  have hL : (jwMat ⟨m, n, M⟩).matrix = 0 := by
    change Matrix.reindex finSumFinEquiv finSumFinEquiv _ = 0
    rw [hfb]; exact Matrix.ext fun _ _ ↦ rfl
  rw [hL, castMatrix_zero]; rfl
private lemma jwBar_zeroOneZero :
    jwBar (Mat.zeroOneZero ConjDualNumber).toBar =
      (Herm.singleton (ConjDualNumber.mkPair 0 0) (by simp)).toBar :=
  jwBar_zero_of_empty (Mat.zeroOneZero _) rfl (Or.inr rfl)
private lemma jwBar_zeroZeroOne :
    jwBar (Mat.zeroZeroOne ConjDualNumber).toBar =
      (Herm.singleton (ConjDualNumber.mkPair 0 0) (by simp)).toBar :=
  jwBar_zero_of_empty (Mat.zeroZeroOne _) rfl (Or.inl rfl)
private lemma matGen_count_sq_eq [DecidableEq matGenSet] {s t : Multiset matGenSet}
    (hst : freeAbelianEval matGenSet s = freeAbelianEval matGenSet t) (p : matGenSet)
    (hp10 : p.val ≠ (Mat.zeroOneZero ConjDualNumber).toBar)
    (hp01 : p.val ≠ (Mat.zeroZeroOne ConjDualNumber).toBar) :
    Multiset.count p s = Multiset.count p t := by
  have hsep : ∀ (x c : ℝ) (k : ℕ), 0 < k → hermInv x c (jwBar p.val) = k →
      (∀ r : matGenSet, hermInv x c (jwBar r.val) = 0 ∨ r = p) →
      Multiset.count p s = Multiset.count p t := fun x c k hk hpk hall ↦
    count_eq_of_separating_inv ((hermInv x c).comp jwBar) p k hk hpk hall hst
  have hz0 : ∀ (x c : ℝ), (0 : ℝ) ≠ x ∨ c ≠ 0 →
      hermInv x c (jwBar (Mat.zeroOneZero ConjDualNumber).toBar) = 0 ∧
      hermInv x c (jwBar (Mat.zeroZeroOne ConjDualNumber).toBar) = 0 := fun x c h ↦ by
    rw [jwBar_zeroOneZero, jwBar_zeroZeroOne, hermInv_singleton]; rcases h with h | h <;> simp [h]
  rcases p.property with ((⟨x, hx, hp⟩ | ⟨x, y, hx, hy, hp⟩) | ⟨y, hy, hp⟩) | hp | hp
  · refine hsep x 0 1 one_pos (by
        rw [hp, jwBar_singleton_real, map_add, hermInv_singleton, hermInv_singleton]
        simp [show -x ≠ x by linarith]) fun r ↦ ?_
    rcases r.property with ((⟨x', _, hr⟩ | ⟨_, y', _, hy', hr⟩) | ⟨y', hy', hr⟩) | hr | hr
    · by_cases hxx : x' = x
      · exact Or.inr (Subtype.ext (by rw [hr, hp, hxx]))
      · left; rw [hr, jwBar_singleton_real, map_add, hermInv_singleton, hermInv_singleton]
        simp [hxx, show -x' ≠ x by linarith]
    · left; rw [hr, jwBar_block2, map_add, hermInv_block2, hermInv_block2]
      simp [show (0 : ℝ) ≠ y' ^ 2 by nlinarith]
    · left; rw [hr, jwBar_singleton_eps, hermInv_block2]; simp [show (0 : ℝ) ≠ y' ^ 2 by nlinarith]
    · exact Or.inl (hr ▸ (hz0 x 0 (Or.inl (by linarith))).1)
    · exact Or.inl (hr ▸ (hz0 x 0 (Or.inl (by linarith))).2)
  · refine hsep x (y ^ 2) 2 (by omega) (by
        rw [hp, jwBar_block2, map_add, hermInv_block2, hermInv_block2]
        simp [show -x ≠ x by linarith]) fun r ↦ ?_
    rcases r.property with ((⟨_, _, hr⟩ | ⟨x', y', _, hy', hr⟩) | ⟨_, _, hr⟩) | hr | hr
    · left; rw [hr, jwBar_singleton_real, map_add, hermInv_singleton, hermInv_singleton]
      simp [show y ^ 2 ≠ 0 by nlinarith]
    · by_cases hxy : x' = x ∧ y ^ 2 = y' ^ 2
      · exact Or.inr (Subtype.ext (by rw [hr, hp, hxy.1, show y' = y by nlinarith [hxy.2]]))
      · left; rw [hr, jwBar_block2, map_add, hermInv_block2, hermInv_block2]
        simp [hxy, show -x' ≠ x by linarith]
    · left; rw [hr, jwBar_singleton_eps, hermInv_block2]; simp [show (0 : ℝ) ≠ x by linarith]
    · exact Or.inl (hr ▸ (hz0 x (y ^ 2) (Or.inr (by nlinarith))).1)
    · exact Or.inl (hr ▸ (hz0 x (y ^ 2) (Or.inr (by nlinarith))).2)
  · refine hsep 0 (y ^ 2) 2 (by omega)
      (by rw [hp, jwBar_singleton_eps, hermInv_block2]; simp) fun r ↦ ?_
    rcases r.property with ((⟨_, _, hr⟩ | ⟨x', _, hx', _, hr⟩) | ⟨y', hy', hr⟩) | hr | hr
    · left; rw [hr, jwBar_singleton_real, map_add, hermInv_singleton, hermInv_singleton]
      simp [show y ^ 2 ≠ 0 by nlinarith]
    · left; rw [hr, jwBar_block2, map_add, hermInv_block2, hermInv_block2]
      simp [show x' ≠ 0 by linarith, show -x' ≠ 0 by linarith]
    · by_cases hyy : y ^ 2 = y' ^ 2
      · exact Or.inr (Subtype.ext (by rw [hr, hp, show y' = y by nlinarith]))
      · left; rw [hr, jwBar_singleton_eps, hermInv_block2]; simp [hyy]
    · exact Or.inl (hr ▸ (hz0 0 (y ^ 2) (Or.inr (by nlinarith))).1)
    · exact Or.inl (hr ▸ (hz0 0 (y ^ 2) (Or.inr (by nlinarith))).2)
  · exact (hp10 hp).elim
  · exact (hp01 hp).elim

/-- Singular value classification over conjugated dual numbers: `MatBar ConjDualNumber` is freely
generated by `{[x] : x > 0} ∪ {conjDualBlock2 x y : x > 0, y > 0} ∪ {[yε] : y > 0} ∪
{0_{1,0}, 0_{0,1}}`. -/
theorem theorem_3_row5 :
    IsFreelyGeneratedBy (MatBar ConjDualNumber)
      ({a | ∃ x : ℝ, 0 < x ∧ a = (Mat.singleton (ConjDualNumber.mkPair x 0)).toBar} ∪
       {a | ∃ (x y : ℝ), 0 < x ∧ 0 < y ∧ a = (conjDualBlock2 x y).toBar} ∪
       {a | ∃ y : ℝ, 0 < y ∧ a = (Mat.singleton (ConjDualNumber.mkPair 0 y)).toBar} ∪
       {(Mat.zeroOneZero ConjDualNumber).toBar, (Mat.zeroZeroOne ConjDualNumber).toBar}) := by
  classical
  change IsFreelyGeneratedBy (MatBar ConjDualNumber) matGenSet
  refine ⟨fun s t hst ↦ ?_, matBar_exists_decomp⟩
  let g10 : matGenSet := ⟨(Mat.zeroOneZero _).toBar, Or.inr (Set.mem_insert _ _)⟩
  let g01 : matGenSet := ⟨(Mat.zeroZeroOne _).toBar, Or.inr (Set.mem_insert_of_mem _ rfl)⟩
  have h10_ne_01 : g10 ≠ g01 := fun h ↦ by
    have := congrArg (fun p : matGenSet ↦ (MatBar.dimsHom ConjDualNumber p.val).1) h
    simp [g10, g01] at this
  have hsq : ∀ p : matGenSet, p ≠ g10 → p ≠ g01 → Multiset.count p s = Multiset.count p t :=
    fun p h1 h2 ↦ matGen_count_sq_eq hst p (fun h ↦ h1 (Subtype.ext h)) (fun h ↦ h2 (Subtype.ext h))
  have hzero : ∀ (f : MatBar ConjDualNumber →+ ℕ) (g h : matGenSet), g ≠ h →
      f g.val = 1 → f h.val = 0 →
      (∀ p, p ≠ g → p ≠ h → Multiset.count p s = Multiset.count p t) →
      Multiset.count g s = Multiset.count g t := fun f g h hgh hg hh hrest ↦ by
    have hsum : ∀ u : Multiset matGenSet, f (freeAbelianEval matGenSet u) = Multiset.count g u +
        ((u.filter fun p ↦ p ≠ g ∧ p ≠ h).map fun p ↦ f p.val).sum := fun u ↦ by
      refine Multiset.induction_on u (by simp) fun p v ih ↦ ?_
      rw [show freeAbelianEval matGenSet (p ::ₘ v) = p.val + freeAbelianEval matGenSet v by
        rw [← Multiset.singleton_add, map_add, freeAbelianEval_singleton],
        map_add, Multiset.count_cons, Multiset.filter_cons, ih]
      by_cases hpg : p = g
      · subst hpg; simp [hg]; omega
      · by_cases hph : p = h
        · subst hph; simp [hh, hgh]
        · simp [hpg, hph, Ne.symm hpg]; omega
    have hfilt : s.filter (fun p ↦ p ≠ g ∧ p ≠ h) = t.filter (fun p ↦ p ≠ g ∧ p ≠ h) := by
      rw [Multiset.ext]; intro p; rw [Multiset.count_filter, Multiset.count_filter]
      split_ifs with hp <;> [exact hrest p hp.1 hp.2; rfl]
    have heq := congrArg f hst; rw [hsum s, hsum t, hfilt] at heq; omega
  rw [Multiset.ext]; intro p; by_cases hp10 : p = g10
  · subst hp10; exact hzero ((AddMonoidHom.fst ℕ ℕ).comp (MatBar.dimsHom _)) g10 g01 h10_ne_01
      (by simp [g10]) (by simp [g01]) hsq
  · by_cases hp01 : p = g01
    · subst hp01; exact hzero ((AddMonoidHom.snd ℕ ℕ).comp (MatBar.dimsHom _)) g01 g10
        h10_ne_01.symm (by simp [g01]) (by simp [g10]) fun q h1 h2 ↦ hsq q h2 h1
    · exact hsq p hp10 hp01

end Papers.arxiv_2112_10247
