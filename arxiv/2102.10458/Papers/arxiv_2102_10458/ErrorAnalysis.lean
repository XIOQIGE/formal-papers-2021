module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, "Efficient
   Tomography of Non-Interacting Fermion States", arXiv:2102.10458,
   https://arxiv.org/abs/2102.10458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2102_10458.Defs

import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RootBound
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.POVM
import CslibFrontier.Foundations.Quantum.POVM.Density
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Section 3.1 & Lemma 3.5: Variation Distance and Procrustes Error Bounds

This module formalizes Lemmas 3.1–3.5 of Section 3 (`sec:error-analysis`) of Scott Aaronson and
Sabee Grewal, *"Efficient Learning of Non-Interacting Fermion Distributions"* (`arXiv:2102.10458`):

* **Lemma 3.3 (`lemma:sing-vals`, `main.tex:771`)**: `norm_fermionState_eq_prod_singVal` proves
  `‖φ(A)‖₂ = ∏ᵢ σᵢ(A)` for arbitrary `m × n` complex matrices (`n ≤ m`), with `lemma_sing_vals`
  specializing to column-orthonormal matrices.
* **Lemma 3.2 (`lemma:operator-norm-max-sing`, `main.tex:745`)**: literal statement
  `‖A - B‖₂ = maxᵢ |σᵢ(Aᴴ B) - 1|` is disproved both in the rectangular case (`m = 2, n = 1`,
  `counterexample_lemma_operator_norm_max_sing_rect`) and the unitary case (`m = n = 1`,
  `counterexample_lemma_operator_norm_max_sing_unitary`). Sharp repairs prove the universal lower
  bound (`abs_singVal_sub_one_le_spectralOpNorm_sub`), the exact aligned formula
  `‖A - B‖₂ = √(2 (1 - σ_min(Aᴴ B)))` when `Aᴴ B` is positive semidefinite
  (`spectralOpNorm_sub_eq_sqrt_two_sub_min_singVal_of_posSemidef`), and unitary left invariance
  (`spectralOpNorm_sub_eq_spectralOpNorm_one_sub_of_unitary`).
* **Lemma 3.4 (`lemma:n-to-one-bound`, `main.tex:820`)**: `lemma_n_to_one_bound` proves
  `‖φ(Â) - φ(A)‖₂ ≤ n ‖Â - A‖₂` unconditionally via column multilinearity, Cauchy–Binet, and
  Hadamard's determinant inequality (`hadamard_norm_fermionState_le_prod_col_norm`), bypassing
  Lemma 3.2.
* **Lemma 3.1 (`lemma:variation-bound`, `main.tex:729`)**: `lemma_variation_bound` proves
  `d_TV(𝒟_{K̂}, 𝒟_K) ≤ D_tr(|Ψ̂⟩⟨Ψ̂|, |Ψ⟩⟨Ψ|) ≤ ‖|Ψ̂⟩ - |Ψ⟩‖₂ ≤ n ‖Â - A‖₂`.
* **Lemma 3.5 (`lemma:operator-bound`, `main.tex:874`)**: `lemma_operator_bound` proves the
  Procrustes equivalence `∃ R ∈ U(n), ½ ‖Â R - A‖₂ ≤ ‖K̂ - K‖₂ ≤ 2 ‖Â R - A‖₂`, yielding
  `dist_fermionDist_le_two_mul_spectralOpNorm` (`d_TV(𝒟_{K̂}, 𝒟_K) ≤ 2 n ‖K̂ - K‖₂`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10458

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators
open scoped Cslib.Probability.PMF

/-! ### Shared unitary-permutation and vector-action helpers -/

/-- The unitary permutation matrix associated to `σ : Equiv.Perm (Fin n)`. -/
def permUnitMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

/-- `permUnitMat σ` is a unitary matrix. -/
theorem permUnitMat_mem_unitaryGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permUnitMat σ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  simp only [permUnitMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j ≠ i := Ne.symm hij
      simp [hij, hne]
  · intro x _ hx
    have hne : i ≠ σ x := fun h => hx ((Equiv.symm_apply_eq σ).mpr h).symm
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Bundled unitary permutation matrix in `Matrix.unitaryGroup (Fin n) ℂ`. -/
def permUnit {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨permUnitMat σ, permUnitMat_mem_unitaryGroup σ⟩

/-- Conjugating a square `rectDiag` by `permUnit σ` permutes its diagonal entries by `σ.symm`. -/
theorem permUnit_conj_rectDiag {n : ℕ} (σ : Equiv.Perm (Fin n))
    (d : Fin (min n n) → ℝ) :
    (permUnit σ : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.OrderedSVD.rectDiag n n (fun k => (d k : ℂ)) *
        (permUnit σ : Matrix (Fin n) (Fin n) ℂ)ᴴ =
      Matrix.diagonal (fun i : Fin n =>
        (d ⟨(σ.symm i).val, lt_min (σ.symm i).isLt (σ.symm i).isLt⟩ : ℂ)) := by
  ext i j
  have hrect : ∀ a b : Fin n,
      Matrix.OrderedSVD.rectDiag n n (fun k => (d k : ℂ)) a b =
        if a = b then (d ⟨a.val, lt_min a.isLt a.isLt⟩ : ℂ) else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl]
      exact Matrix.OrderedSVD.rectDiag_apply_of_eq n n _ rfl
    · rw [ite_eq_right hab]
      exact Matrix.OrderedSVD.rectDiag_apply_of_ne n n _ (fun h => hab (Fin.ext h))
  change (permUnitMat σ * Matrix.OrderedSVD.rectDiag n n (fun k => (d k : ℂ)) *
    (permUnitMat σ)ᴴ) i j = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permUnitMat, Matrix.of_apply,
    Matrix.diagonal_apply]
  have hinner : ∀ x : Fin n,
      (∑ k : Fin n, (if i = σ k then (1 : ℂ) else 0) *
        Matrix.OrderedSVD.rectDiag n n (fun r => (d r : ℂ)) k x) =
      (if i = σ x then (1 : ℂ) else 0) * (d ⟨x.val, lt_min x.isLt x.isLt⟩ : ℂ) := by
    intro x
    rw [Finset.sum_eq_single x]
    · rw [hrect x x, ite_eq_left rfl]
    · intro k _ hkx
      rw [hrect k x, ite_eq_right hkx, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hinner]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j ≠ i := Ne.symm hij
      simp [hij, hne]
  · intro x _ hx
    have hne : i ≠ σ x := fun h => hx ((Equiv.symm_apply_eq σ).mpr h).symm
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private theorem toEuclideanLin_ofLp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin M x).ofLp i = ∑ j : Fin n, M i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private theorem sum_fin_telesc {E : Type*} [AddCommGroup E] :
    ∀ {n : ℕ} (f : Fin (n + 1) → E),
      ∑ k : Fin n, (f k.castSucc - f k.succ) = f 0 - f ⟨n, Nat.lt_succ_self n⟩
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_telesc (fun r : Fin (n + 1) => f r.castSucc)
    have hlast : (Fin.last n).castSucc = ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ := rfl
    have hlast_succ : (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
    have hcast0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
    have hcast_eq : ∀ k : Fin n, k.castSucc.succ = k.succ.castSucc := fun k => by ext; simp
    have hsum_eq :
        ∑ k : Fin n, (f k.castSucc.castSucc - f k.castSucc.succ) =
          ∑ k : Fin n, (f k.castSucc.castSucc - f k.succ.castSucc) :=
      Finset.sum_congr rfl fun k _ => by rw [hcast_eq]
    rw [hsum_eq, ih, hcast0, hlast, hlast_succ]
    change (f 0 - f ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) +
      (f ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ - f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = _
    abel

/-! ### Lemma 3.3 (`lemma:sing-vals`): `‖φ(A)‖₂ = ∏ σᵢ(A)` -/

/-- General form of Lemma 3.3 (`lemma:sing-vals`, `main.tex:771`): for any `m × n` complex matrix
`A` with `n ≤ m`, the Euclidean norm of `φ(A)` equals the product of the `n` ordered singular
values of `A`. -/
theorem norm_fermionState_eq_prod_singVal {m n : ℕ} (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖fermionState A‖ =
      ∏ k : Fin n,
        Matrix.OrderedSVD.singVal A ⟨k.val, lt_of_lt_of_le k.isLt (le_min hnm le_rfl)⟩ := by
  obtain ⟨U, V, hSVD⟩ := Matrix.OrderedSVD.exists_svd_factorization A
  set D : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.OrderedSVD.rectDiag m n (fun k => (Matrix.OrderedSVD.singVal A k : ℂ))
  have hUU : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.property
  have hVV : (V : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp V.property
  have hAtA : Aᴴ * A = (V : Matrix (Fin n) (Fin n) ℂ) * (Dᴴ * D) *
      (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hSVD' : A = (U : Matrix (Fin m) (Fin m) ℂ) * D * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := hSVD
    rw [hSVD', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc (V : Matrix (Fin n) (Fin n) ℂ) * (Dᴴ * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) *
            ((U : Matrix (Fin m) (Fin m) ℂ) * D * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ)
        = (V : Matrix (Fin n) (Fin n) ℂ) *
            (Dᴴ * (((U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ)) * D)) *
            (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (V : Matrix (Fin n) (Fin n) ℂ) * (Dᴴ * D) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
            rw [hUU, Matrix.one_mul]
  have hdet_V :
      ((V : Matrix (Fin n) (Fin n) ℂ) * (Dᴴ * D) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ).det =
        (Dᴴ * D).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (Dᴴ * D).det, ← mul_assoc,
      ← Matrix.det_mul, hVV, Matrix.det_one, one_mul]
  have hDD : Dᴴ * D = Matrix.diagonal fun k : Fin n =>
      ((Matrix.OrderedSVD.singVal A ⟨k.val, lt_of_lt_of_le k.isLt (le_min hnm le_rfl)⟩ ^ 2 : ℝ) :
        ℂ) := by
    ext i j
    simp only [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hi : (i : ℕ) < min m n := lt_of_lt_of_le i.isLt (le_min hnm le_rfl)
      have hterm : ∀ r : Fin m,
          star (Matrix.OrderedSVD.rectDiag m n
            (fun k => (Matrix.OrderedSVD.singVal A k : ℂ)) r i) *
          Matrix.OrderedSVD.rectDiag m n
            (fun k => (Matrix.OrderedSVD.singVal A k : ℂ)) r i =
          if r = Fin.castLE hnm i then
            ((Matrix.OrderedSVD.singVal A ⟨i.val, hi⟩ ^ 2 : ℝ) : ℂ)
          else 0 := by
        intro r
        by_cases hr : r = Fin.castLE hnm i
        · subst hr
          have hval : (Fin.castLE hnm i : ℕ) = (i : ℕ) := rfl
          rw [ite_eq_left rfl, Matrix.OrderedSVD.rectDiag_apply_of_eq m n _ hval]
          simp [sq]
        · have hne : (r : ℕ) ≠ (i : ℕ) := fun h => hr (Fin.ext h)
          rw [ite_eq_right hr, Matrix.OrderedSVD.rectDiag_apply_of_ne m n _ hne]
          simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hri : (r : ℕ) = (i : ℕ)
      · have hrj : (r : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext (hri.symm.trans h))
        rw [Matrix.OrderedSVD.rectDiag_apply_of_ne m n _ hrj, mul_zero]
      · rw [Matrix.OrderedSVD.rectDiag_apply_of_ne m n _ hri, star_zero, zero_mul]
  have hsq :
      ‖fermionState A‖ ^ 2 =
        (∏ k : Fin n,
          Matrix.OrderedSVD.singVal A ⟨k.val, lt_of_lt_of_le k.isLt (le_min hnm le_rfl)⟩) ^ 2 := by
    rw [norm_sq_fermionState, hAtA, hdet_V, hDD, Matrix.det_diagonal, ← Finset.prod_pow]
    have hprod_cast :
        (∏ k : Fin n,
          ((Matrix.OrderedSVD.singVal A ⟨k.val, lt_of_lt_of_le k.isLt (le_min hnm le_rfl)⟩ ^ 2 :
            ℝ) : ℂ)) =
        (((∏ k : Fin n,
          Matrix.OrderedSVD.singVal A ⟨k.val, lt_of_lt_of_le k.isLt (le_min hnm le_rfl)⟩ ^ 2) :
            ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod_cast, Complex.ofReal_re]
  have hnn_rhs :
      0 ≤ ∏ k : Fin n,
        Matrix.OrderedSVD.singVal A ⟨k.val, lt_of_lt_of_le k.isLt (le_min hnm le_rfl)⟩ :=
    Finset.prod_nonneg fun k _ => Matrix.OrderedSVD.singVal_nonneg A _
  nlinarith [norm_nonneg (fermionState A)]

/-- Lemma 3.3 (`lemma:sing-vals`, `main.tex:771`): for an `m × n` column-orthonormal matrix `A`,
`‖φ(A)‖₂` equals the product of the singular values of `A` (both equal `1`). -/
theorem lemma_sing_vals {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A) :
    ‖fermionState A‖ =
      ∏ k : Fin n,
        Matrix.OrderedSVD.singVal A ⟨k.val, lt_of_lt_of_le k.isLt (le_min hA.le_rows le_rfl)⟩ :=
  norm_fermionState_eq_prod_singVal hA.le_rows A

/-! ### Lemma 3.2 (`lemma:operator-norm-max-sing`): counterexamples and sharp repairs -/

/-- Counterexample 1 to Lemma 3.2 (`lemma:operator-norm-max-sing`, `main.tex:745`) in the
rectangular case (`m = 2, n = 1`): `A = [1, 0]ᵀ` and `B = [0, 1]ᵀ` are column-orthonormal with
`Aᴴ B = 0` (positive semidefinite, singular value `σ₁ = 0`), so `|σ₁ - 1| = 1`, whereas
`‖A - B‖₂ = √2 ≠ 1`. -/
theorem counterexample_lemma_operator_norm_max_sing_rect :
    ∃ A B : Matrix (Fin 2) (Fin 1) ℂ,
      IsColOrthonormal A ∧ IsColOrthonormal B ∧ (Aᴴ * B).PosSemidef ∧
        Matrix.OrderedSVD.spectralOpNorm (A - B) ≠
          |Matrix.OrderedSVD.singVal (Aᴴ * B) ⟨0, by omega⟩ - 1| := by
  let A : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ => if i = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ => if i = 1 then 1 else 0
  have hA : IsColOrthonormal A := by
    rw [isColOrthonormal_iff]
    ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hB : IsColOrthonormal B := by
    rw [isColOrthonormal_iff]
    ext i j; fin_cases i; fin_cases j
    simp [B, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hAB : Aᴴ * B = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [A, B, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine ⟨A, B, hA, hB, hAB ▸ Matrix.PosSemidef.zero, ?_⟩
  rw [hAB, Matrix.OrderedSVD.singVal_zero]
  have hnorm : Matrix.OrderedSVD.spectralOpNorm (A - B) = Real.sqrt 2 := by
    have hsq : Matrix.OrderedSVD.spectralOpNorm (A - B) ^ 2 = 2 := by
      have h1 : Matrix.OrderedSVD.spectralOpNorm (A - B) ^ 2 =
          ∑ k : Fin (min 2 1), Matrix.OrderedSVD.singVal (A - B) k ^ 2 := by
        rw [Matrix.OrderedSVD.spectralOpNorm_eq_singVal_zero (A - B) (by omega)]
        symm
        exact Fin.sum_univ_one (fun k : Fin 1 => Matrix.OrderedSVD.singVal (A - B) k ^ 2)
      rw [h1, Matrix.OrderedSVD.sum_sq_singVal_eq_re_trace_conjTranspose_mul]
      simp [A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]
      norm_num
    have hnn := Matrix.OrderedSVD.spectralOpNorm_nonneg (A - B)
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  rw [hnorm]
  intro h
  have hsq : Real.sqrt 2 ^ 2 = (|(0 : ℝ) - 1|) ^ 2 := congrArg (fun x => x ^ 2) h
  norm_num at hsq

/-- Counterexample 2 to Lemma 3.2 (`lemma:operator-norm-max-sing`, `main.tex:745`) in the square
unitary case (`m = n = 1`): `A = (1)` and `B = (-1)` are unitary with `Aᴴ B = (-1)` whose singular
value is `σ₁ = 1`, so `|σ₁ - 1| = 0`, whereas `‖A - B‖₂ = 2 ≠ 0`. -/
theorem counterexample_lemma_operator_norm_max_sing_unitary :
    ∃ A B : Matrix (Fin 1) (Fin 1) ℂ,
      IsColOrthonormal A ∧ IsColOrthonormal B ∧
        Matrix.OrderedSVD.spectralOpNorm (A - B) ≠
          |Matrix.OrderedSVD.singVal (Aᴴ * B) ⟨0, by omega⟩ - 1| := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := 1
  let B : Matrix (Fin 1) (Fin 1) ℂ := -1
  have hA : IsColOrthonormal A := by rw [isColOrthonormal_iff]; simp [A]
  have hB : IsColOrthonormal B := by rw [isColOrthonormal_iff]; simp [B]
  refine ⟨A, B, hA, hB, ?_⟩
  have hAB : Aᴴ * B = -(1 : Matrix (Fin 1) (Fin 1) ℂ) := by simp [A, B]
  have hsing : Matrix.OrderedSVD.singVal (Aᴴ * B) ⟨0, by omega⟩ = 1 := by
    rw [hAB, Matrix.OrderedSVD.singVal_neg]
    exact hA.singVal_eq_one ⟨0, by omega⟩
  have hsub : A - B = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [A, B]; ring
  rw [hsing, hsub, Matrix.OrderedSVD.spectralOpNorm_smul, hA.spectralOpNorm_eq_one (by omega)]
  norm_num

/-- Weyl's Lipschitz bound for ordered singular values with respect to the spectral operator norm:
`|σ_k(A) - σ_k(B)| ≤ ‖A - B‖₂`. -/
theorem abs_singVal_sub_le_spectralOpNorm {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℂ) (k : Fin (min m n)) :
    |Matrix.OrderedSVD.singVal A k - Matrix.OrderedSVD.singVal B k| ≤
      Matrix.OrderedSVD.spectralOpNorm (A - B) := by
  rw [Matrix.OrderedSVD.singVal_def, Matrix.OrderedSVD.singVal_def,
    Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin, map_sub]
  exact LinearMap.abs_singularValues_sub_singularValues_le
    (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) (k : ℕ)

/-- Sharp repair (part 1) of Lemma 3.2: for any column-orthonormal `A, B : Matrix (Fin m) (Fin n) ℂ`
and every singular value `σ_k` of `Aᴴ * B`, the lower bound `|σ_k - 1| ≤ ‖A - B‖₂` always holds. -/
theorem abs_singVal_sub_one_le_spectralOpNorm_sub {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A) (k : Fin (min n n)) :
    |Matrix.OrderedSVD.singVal (Aᴴ * B) k - 1| ≤ Matrix.OrderedSVD.spectralOpNorm (A - B) := by
  have h1 : Matrix.OrderedSVD.singVal (1 : Matrix (Fin n) (Fin n) ℂ) k = 1 :=
    (show IsColOrthonormal (1 : Matrix (Fin n) (Fin n) ℂ) by
      rw [isColOrthonormal_iff]; simp).singVal_eq_one k
  have hAh : Matrix.OrderedSVD.spectralOpNorm Aᴴ ≤ 1 := by
    rw [Matrix.OrderedSVD.spectralOpNorm_conjTranspose]
    exact hA.spectralOpNorm_le_one
  have hnn : 0 ≤ Matrix.OrderedSVD.spectralOpNorm (B - A) :=
    Matrix.OrderedSVD.spectralOpNorm_nonneg _
  calc |Matrix.OrderedSVD.singVal (Aᴴ * B) k - 1|
      = |Matrix.OrderedSVD.singVal (Aᴴ * B) k -
          Matrix.OrderedSVD.singVal (1 : Matrix (Fin n) (Fin n) ℂ) k| := by rw [h1]
    _ ≤ Matrix.OrderedSVD.spectralOpNorm (Aᴴ * B - 1) :=
        abs_singVal_sub_le_spectralOpNorm (Aᴴ * B) 1 k
    _ = Matrix.OrderedSVD.spectralOpNorm (Aᴴ * (B - A)) := by
        rw [Matrix.mul_sub, hA.conjTranspose_mul_self]
    _ ≤ Matrix.OrderedSVD.spectralOpNorm Aᴴ * Matrix.OrderedSVD.spectralOpNorm (B - A) :=
        Matrix.OrderedSVD.spectralOpNorm_mul_le Aᴴ (B - A)
    _ ≤ 1 * Matrix.OrderedSVD.spectralOpNorm (B - A) :=
        mul_le_mul_of_nonneg_right hAh hnn
    _ = Matrix.OrderedSVD.spectralOpNorm (A - B) := by
        rw [one_mul, ← neg_sub A B, Matrix.OrderedSVD.spectralOpNorm_neg]

/-- Sharp repair (part 2) of Lemma 3.2 (Procrustes-aligned case): when `A, B` are
column-orthonormal (`0 < n`) and `Aᴴ * B` is positive semidefinite,
`‖A - B‖₂ = √(2 * (1 - σ_min(Aᴴ * B)))`. -/
theorem spectralOpNorm_sub_eq_sqrt_two_sub_min_singVal_of_posSemidef {m n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A) (hB : IsColOrthonormal B)
    (hPSD : (Aᴴ * B).PosSemidef) :
    Matrix.OrderedSVD.spectralOpNorm (A - B) =
      Real.sqrt (2 * (1 - Matrix.OrderedSVD.singVal (Aᴴ * B) ⟨n - 1, by omega⟩)) := by
  have hM : (A - B)ᴴ * (A - B) = (2 : ℂ) • (1 - Aᴴ * B) := by
    have hHerm := hPSD.isHermitian
    have hBA : Bᴴ * A = Aᴴ * B := by
      calc Bᴴ * A = (Aᴴ * B)ᴴ := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        _ = Aᴴ * B := hHerm.eq
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hA.conjTranspose_mul_self, hB.conjTranspose_mul_self, hBA]
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply]
    ring
  have hsing_le_one : ∀ k : Fin (min n n), Matrix.OrderedSVD.singVal (Aᴴ * B) k ≤ 1 := fun k => by
    have hAh : Matrix.OrderedSVD.spectralOpNorm Aᴴ ≤ 1 := by
      rw [Matrix.OrderedSVD.spectralOpNorm_conjTranspose]; exact hA.spectralOpNorm_le_one
    have hBn : 0 ≤ Matrix.OrderedSVD.spectralOpNorm B := Matrix.OrderedSVD.spectralOpNorm_nonneg _
    calc Matrix.OrderedSVD.singVal (Aᴴ * B) k
        ≤ Matrix.OrderedSVD.spectralOpNorm (Aᴴ * B) :=
          Matrix.OrderedSVD.singVal_le_spectralOpNorm _ k
      _ ≤ Matrix.OrderedSVD.spectralOpNorm Aᴴ * Matrix.OrderedSVD.spectralOpNorm B :=
          Matrix.OrderedSVD.spectralOpNorm_mul_le Aᴴ B
      _ ≤ 1 * 1 := mul_le_mul hAh hB.spectralOpNorm_le_one hBn zero_le_one
      _ = 1 := one_mul 1
  have hHerm := hPSD.isHermitian
  let U : Matrix.unitaryGroup (Fin n) ℂ := hHerm.eigenvectorUnitary
  let perm : Equiv.Perm (Fin n) := Tuple.sort (fun i : Fin n => -hHerm.eigenvalues i)
  let d : Fin (min n n) → ℝ := fun k =>
    hHerm.eigenvalues (perm ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left n n)⟩)
  have hd_nn : ∀ k, 0 ≤ d k := fun k => hPSD.eigenvalues_nonneg _
  have hd_anti : Antitone d := by
    intro a b hab
    have hmono := Tuple.monotone_sort (fun i : Fin n => -hHerm.eigenvalues i)
    have hle : -hHerm.eigenvalues (perm ⟨a.val, lt_of_lt_of_le a.isLt (Nat.min_le_left n n)⟩) ≤
        -hHerm.eigenvalues (perm ⟨b.val, lt_of_lt_of_le b.isLt (Nat.min_le_left n n)⟩) :=
      hmono hab
    linarith
  let W : Matrix.unitaryGroup (Fin n) ℂ := U * permUnit perm
  have hAB_svd : Aᴴ * B =
      (W : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.OrderedSVD.rectDiag n n (fun k => (d k : ℂ)) *
        (W : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hSpec : Aᴴ * B = (U : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i : Fin n => (hHerm.eigenvalues i : ℂ)) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hHerm.spectral_theorem
    have hPconj : (permUnit perm : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.OrderedSVD.rectDiag n n (fun k => (d k : ℂ)) *
        (permUnit perm : Matrix (Fin n) (Fin n) ℂ)ᴴ =
        Matrix.diagonal (fun i : Fin n => (hHerm.eigenvalues i : ℂ)) := by
      rw [permUnit_conj_rectDiag]
      congr 1; ext i; simp [d]
    rw [hSpec, ← hPconj]
    change (U : Matrix (Fin n) (Fin n) ℂ) * _ * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ =
      ((U : Matrix (Fin n) (Fin n) ℂ) * (permUnit perm : Matrix (Fin n) (Fin n) ℂ)) * _ *
      ((U : Matrix (Fin n) (Fin n) ℂ) * (permUnit perm : Matrix (Fin n) (Fin n) ℂ))ᴴ
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hsing_eq : Matrix.OrderedSVD.singVal (Aᴴ * B) = d :=
    Matrix.OrderedSVD.singVal_eq_of_svd_factorization (Aᴴ * B) d hd_nn hd_anti W W hAB_svd
  have hsq_eq : Matrix.OrderedSVD.spectralOpNorm (A - B) ^ 2 =
      2 * (1 - Matrix.OrderedSVD.singVal (Aᴴ * B) ⟨n - 1, by omega⟩) := by
    have hnorm_sq : Matrix.OrderedSVD.spectralOpNorm (A - B) ^ 2 =
        Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B)) := by
      have hle1 : Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B)) ≤
          Matrix.OrderedSVD.spectralOpNorm (A - B) ^ 2 := by
        calc Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B))
            ≤ Matrix.OrderedSVD.spectralOpNorm (A - B)ᴴ *
                Matrix.OrderedSVD.spectralOpNorm (A - B) :=
              Matrix.OrderedSVD.spectralOpNorm_mul_le _ _
          _ = Matrix.OrderedSVD.spectralOpNorm (A - B) ^ 2 := by
              rw [Matrix.OrderedSVD.spectralOpNorm_conjTranspose, sq]
      have hle2 : Matrix.OrderedSVD.spectralOpNorm (A - B) ^ 2 ≤
          Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B)) := by
        rw [Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
        have hbound : ∀ x : EuclideanSpace ℂ (Fin n),
            ‖Matrix.toEuclideanLin (A - B) x‖ ≤
              Real.sqrt (Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B))) * ‖x‖ := by
          intro x
          have hinner : ‖Matrix.toEuclideanLin (A - B) x‖ ^ 2 ≤
              Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B)) * ‖x‖ ^ 2 := by
            have h1 : (‖Matrix.toEuclideanLin (A - B) x‖ ^ 2 : ℝ) =
                RCLike.re (inner ℂ x (Matrix.toEuclideanLin ((A - B)ᴴ * (A - B)) x)) := by
              have hcomp :
                  Matrix.toEuclideanLin ((A - B)ᴴ * (A - B)) x =
                    LinearMap.adjoint (Matrix.toEuclideanLin (A - B))
                      (Matrix.toEuclideanLin (A - B) x) := by
                rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
                change Matrix.toLpLin 2 2 ((A - B)ᴴ * (A - B)) x = _
                rw [Matrix.toLpLin_mul_same]
                rfl
              rw [hcomp, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
            rw [h1]
            calc RCLike.re (inner ℂ x (Matrix.toEuclideanLin ((A - B)ᴴ * (A - B)) x))
                ≤ ‖inner ℂ x (Matrix.toEuclideanLin ((A - B)ᴴ * (A - B)) x)‖ :=
                  RCLike.re_le_norm _
              _ ≤ ‖x‖ * ‖Matrix.toEuclideanLin ((A - B)ᴴ * (A - B)) x‖ :=
                  norm_inner_le_norm _ _
              _ ≤ ‖x‖ * (Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B)) * ‖x‖) := by
                  gcongr
                  exact Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul _ _
              _ = Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B)) * ‖x‖ ^ 2 := by ring
          have hnn := Matrix.OrderedSVD.spectralOpNorm_nonneg ((A - B)ᴴ * (A - B))
          have hsq2 :
              (Real.sqrt (Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B))) * ‖x‖) ^ 2 =
                Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B)) * ‖x‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hnn]
          have hrhs_nn :
              0 ≤ Real.sqrt (Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B))) * ‖x‖ :=
            mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
          nlinarith [norm_nonneg (Matrix.toEuclideanLin (A - B) x)]
        have hop := ContinuousLinearMap.opNorm_le_bound
          (Matrix.toEuclideanLin (A - B)).toContinuousLinearMap (Real.sqrt_nonneg _) hbound
        have hnn := Matrix.OrderedSVD.spectralOpNorm_nonneg ((A - B)ᴴ * (A - B))
        nlinarith [norm_nonneg (Matrix.toEuclideanLin (A - B)).toContinuousLinearMap,
          Real.sq_sqrt hnn,
          Real.sqrt_nonneg (Matrix.OrderedSVD.spectralOpNorm ((A - B)ᴴ * (A - B)))]
      exact le_antisymm hle2 hle1
    rw [hnorm_sq, hM, Matrix.OrderedSVD.spectralOpNorm_smul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    congr 1
    let rev : Equiv.Perm (Fin n) :=
      { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
        invFun := fun i => ⟨n - 1 - i.val, by omega⟩
        left_inv := fun i => Fin.ext (by dsimp; omega)
        right_inv := fun i => Fin.ext (by dsimp; omega) }
    let e : Fin (min n n) → ℝ := fun k => 1 - d ⟨n - 1 - k.val, by omega⟩
    have he_nn : ∀ k, 0 ≤ e k := fun k => by
      have hle := hsing_le_one ⟨n - 1 - k.val, by omega⟩
      rw [hsing_eq] at hle
      dsimp only [e]; linarith
    have he_anti : Antitone e := by
      intro a b hab
      dsimp only [e]
      have hab_val : a.val ≤ b.val := Fin.le_iff_val_le_val.mp hab
      have hidx : (⟨n - 1 - b.val, by omega⟩ : Fin (min n n)) ≤ ⟨n - 1 - a.val, by omega⟩ :=
        Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      have hle : d ⟨n - 1 - a.val, by omega⟩ ≤ d ⟨n - 1 - b.val, by omega⟩ := hd_anti hidx
      linarith
    let W' : Matrix.unitaryGroup (Fin n) ℂ := W * permUnit rev
    have h1_sub : (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * B =
        (W' : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.OrderedSVD.rectDiag n n (fun k => (e k : ℂ)) *
          (W' : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      have hWW : (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp W.property
      have hmid :
          (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.OrderedSVD.rectDiag n n (fun k => (d k : ℂ)) =
            (permUnit rev : Matrix (Fin n) (Fin n) ℂ) *
              Matrix.OrderedSVD.rectDiag n n (fun k => (e k : ℂ)) *
              (permUnit rev : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [permUnit_conj_rectDiag]
        ext i j
        by_cases hij : i = j
        · subst hij
          rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
            Matrix.OrderedSVD.rectDiag_apply_of_eq n n _ rfl]
          have hidx : (⟨n - 1 - (rev.symm i).val, by omega⟩ : Fin (min n n)) =
              ⟨i.val, lt_min i.isLt i.isLt⟩ := by
            ext
            change n - 1 - (n - 1 - i.val) = i.val
            omega
          simp only [e, Complex.ofReal_sub, Complex.ofReal_one]
          rw [hidx]
        · rw [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij,
            Matrix.OrderedSVD.rectDiag_apply_of_ne n n _ (fun h => hij (Fin.ext h)), sub_zero]
      calc (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * B
          = (W : Matrix (Fin n) (Fin n) ℂ) *
              ((1 : Matrix (Fin n) (Fin n) ℂ) -
                Matrix.OrderedSVD.rectDiag n n (fun k => (d k : ℂ))) *
              (W : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
            rw [hAB_svd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWW]
        _ = (W : Matrix (Fin n) (Fin n) ℂ) *
              ((permUnit rev : Matrix (Fin n) (Fin n) ℂ) *
                Matrix.OrderedSVD.rectDiag n n (fun k => (e k : ℂ)) *
                (permUnit rev : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
              (W : Matrix (Fin n) (Fin n) ℂ)ᴴ := by rw [hmid]
        _ = (W' : Matrix (Fin n) (Fin n) ℂ) *
              Matrix.OrderedSVD.rectDiag n n (fun k => (e k : ℂ)) *
              (W' : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
            change _ = ((W : Matrix (Fin n) (Fin n) ℂ) *
              (permUnit rev : Matrix (Fin n) (Fin n) ℂ)) * _ *
              ((W : Matrix (Fin n) (Fin n) ℂ) * (permUnit rev : Matrix (Fin n) (Fin n) ℂ))ᴴ
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
    have hsing_e := Matrix.OrderedSVD.singVal_eq_of_svd_factorization
      (1 - Aᴴ * B) e he_nn he_anti W' W' h1_sub
    have hmin_pos : 0 < min n n := by omega
    rw [Matrix.OrderedSVD.spectralOpNorm_eq_singVal_zero _ hmin_pos, hsing_e, hsing_eq]
    dsimp only [e]
    simp
  have hnn_lhs := Matrix.OrderedSVD.spectralOpNorm_nonneg (A - B)
  have hnn_inner : 0 ≤ 2 * (1 - Matrix.OrderedSVD.singVal (Aᴴ * B) ⟨n - 1, by omega⟩) := by
    linarith [hsing_le_one ⟨n - 1, by omega⟩]
  have hsq_rhs := Real.sq_sqrt hnn_inner
  nlinarith [Real.sqrt_nonneg (2 * (1 - Matrix.OrderedSVD.singVal (Aᴴ * B) ⟨n - 1, by omega⟩))]

/-- Sharp repair (part 3) of Lemma 3.2 (square unitary case): when `A, B` are `n × n` unitary
matrices, `‖A - B‖₂ = ‖1 - Aᴴ * B‖₂`. -/
theorem spectralOpNorm_sub_eq_spectralOpNorm_one_sub_of_unitary {n : ℕ}
    (A B : Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix.OrderedSVD.spectralOpNorm
        ((A : Matrix (Fin n) (Fin n) ℂ) - (B : Matrix (Fin n) (Fin n) ℂ)) =
      Matrix.OrderedSVD.spectralOpNorm
        (1 - (A : Matrix (Fin n) (Fin n) ℂ)ᴴ * (B : Matrix (Fin n) (Fin n) ℂ)) := by
  have hA : (A : Matrix (Fin n) (Fin n) ℂ)ᴴ * (A : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp A.property
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) -
      (A : Matrix (Fin n) (Fin n) ℂ)ᴴ * (B : Matrix (Fin n) (Fin n) ℂ) =
      ((star A : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        ((A : Matrix (Fin n) (Fin n) ℂ) - (B : Matrix (Fin n) (Fin n) ℂ)) *
        ((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    change _ = (A : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      ((A : Matrix (Fin n) (Fin n) ℂ) - (B : Matrix (Fin n) (Fin n) ℂ)) * 1
    rw [Matrix.mul_one, Matrix.mul_sub, hA]
  rw [h1, Matrix.OrderedSVD.spectralOpNorm_unitary_mul_mul_unitary]

/-! ### Lemma 3.4 (`lemma:n-to-one-bound`): `‖φ(Â) - φ(A)‖₂ ≤ n ‖Â - A‖₂` -/

/-- Hadamard's inequality for rectangular compound vectors `φ(W)`: `‖φ(W)‖₂` is at most the product
of the Euclidean norms of the `n` columns of `W`. -/
theorem hadamard_norm_fermionState_le_prod_col_norm {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℂ) :
    ‖fermionState W‖ ≤ ∏ j : Fin n, Real.sqrt (∑ i : Fin m, ‖W i j‖ ^ 2) := by
  let G : Matrix (Fin n) (Fin n) ℂ := Wᴴ * W
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self W
  let B : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt G
  have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hB_herm : Bᴴ = B := hB_psd.isHermitian.eq
  have hBB : B * B = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hdet_sq : ‖fermionState W‖ ^ 2 = ‖B.det‖ ^ 2 := by
    have hdet_G : G.det = B.det * B.det := by rw [← Matrix.det_mul, hBB]
    have hdet_nonneg : (0 : ℂ) ≤ G.det := hG.det_nonneg
    have hdet_re : 0 ≤ G.det.re := (Complex.nonneg_iff.mp hdet_nonneg).1
    have hdet_im : G.det.im = 0 := (Complex.nonneg_iff.mp hdet_nonneg).2.symm
    have hnorm_G : ‖G.det‖ = G.det.re := by
      rw [Complex.norm_def, Complex.normSq_apply, hdet_im, mul_zero, add_zero, ← sq,
        Real.sqrt_sq hdet_re]
    rw [norm_sq_fermionState, ← hnorm_G, hdet_G, norm_mul, sq]
  have hrow_sq : ∀ j : Fin n, ∑ k : Fin n, ‖B j k‖ ^ 2 = ∑ i : Fin m, ‖W i j‖ ^ 2 := by
    intro j
    have h1 : (B * Bᴴ) j j = G j j := by rw [hB_herm, hBB]
    have hLHS : ((B * Bᴴ) j j).re = ∑ k : Fin n, ‖B j k‖ ^ 2 := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    have hRHS : (G j j).re = ∑ i : Fin m, ‖W i j‖ ^ 2 := by
      dsimp only [G]
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [← hLHS, h1, hRHS]
  have hhad := Matrix.hadamard_det_sq_le B
  simp_rw [hrow_sq] at hhad
  rw [← hdet_sq] at hhad
  have hrhs_sq : (∏ j : Fin n, Real.sqrt (∑ i : Fin m, ‖W i j‖ ^ 2)) ^ 2 =
      ∏ j : Fin n, ∑ i : Fin m, ‖W i j‖ ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hrhs_nn : 0 ≤ ∏ j : Fin n, Real.sqrt (∑ i : Fin m, ‖W i j‖ ^ 2) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  nlinarith [norm_nonneg (fermionState W)]

private theorem det_updateCol_sub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k : Fin n)
    (u v : Fin n → ℂ) :
    (M.updateCol k (u - v)).det = (M.updateCol k u).det - (M.updateCol k v).det := by
  rw [sub_eq_add_neg, Matrix.det_updateCol_add,
    show -v = (-1 : ℂ) • v by ext i; simp, Matrix.det_updateCol_smul]
  ring

/-- Lemma 3.4 (`lemma:n-to-one-bound`, `main.tex:820`): for any `m × n` column-orthonormal matrices
`A` and `Â`, `‖φ(Â) - φ(A)‖₂ ≤ n ‖Â - A‖₂`. Proved unconditionally via column multilinearity,
Cauchy–Binet, and Hadamard's inequality. -/
theorem lemma_n_to_one_bound {m n : ℕ} {A Ahat : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (hAhat : IsColOrthonormal Ahat) :
    ‖fermionState Ahat - fermionState A‖ ≤
      (n : ℝ) * Matrix.OrderedSVD.spectralOpNorm (Ahat - A) := by
  let V : Fin (n + 1) → Matrix (Fin m) (Fin n) ℂ := fun r i j =>
    if (j : ℕ) < (r : ℕ) then A i j else Ahat i j
  have hV0 : V 0 = Ahat := by ext i j; simp [V]
  have hVn : V ⟨n, Nat.lt_succ_self n⟩ = A := by ext i j; simp [V, j.isLt]
  have htelesc :
      fermionState Ahat - fermionState A =
        ∑ k : Fin n, (fermionState (V k.castSucc) - fermionState (V k.succ)) := by
    rw [← hV0, ← hVn]
    exact (sum_fin_telesc (fun r : Fin (n + 1) => fermionState (V r))).symm
  rw [htelesc]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc ∑ k : Fin n, ‖fermionState (V k.castSucc) - fermionState (V k.succ)‖
      ≤ ∑ _k : Fin n, Matrix.OrderedSVD.spectralOpNorm (Ahat - A) := by
        refine Finset.sum_le_sum fun k _ => ?_
        let W : Matrix (Fin m) (Fin n) ℂ :=
          Matrix.updateCol (V k.castSucc) k (fun i => Ahat i k - A i k)
        have hdiff_eq : fermionState (V k.castSucc) - fermionState (V k.succ) = fermionState W := by
          ext S
          simp only [PiLp.sub_apply, fermionState_apply]
          have hsub1 : (V k.castSucc).submatrix (configEnum S) id =
              Matrix.updateCol ((V k.castSucc).submatrix (configEnum S) id) k
                (fun r => Ahat (configEnum S r) k) := by
            ext r j
            by_cases hjk : j = k
            · subst hjk
              rw [Matrix.updateCol_self, Matrix.submatrix_apply]
              change (if (j : ℕ) < (j : ℕ) then A _ _ else Ahat _ _) = _
              simp
            · rw [Matrix.updateCol_ne hjk]
          have hsub2 : (V k.succ).submatrix (configEnum S) id =
              Matrix.updateCol ((V k.castSucc).submatrix (configEnum S) id) k
                (fun r => A (configEnum S r) k) := by
            ext r j
            by_cases hjk : j = k
            · subst hjk
              rw [Matrix.updateCol_self, Matrix.submatrix_apply]
              change (if (j : ℕ) < (j : ℕ) + 1 then A _ _ else Ahat _ _) = _
              simp
            · rw [Matrix.updateCol_ne hjk, Matrix.submatrix_apply, Matrix.submatrix_apply]
              change (if (j : ℕ) < (k : ℕ) + 1 then A _ _ else Ahat _ _) =
                (if (j : ℕ) < (k : ℕ) then A _ _ else Ahat _ _)
              have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hjk (Fin.ext h)
              have hlt : ((j : ℕ) < (k : ℕ) + 1) ↔ ((j : ℕ) < (k : ℕ)) := by omega
              simp [hlt]
          have hsubW : W.submatrix (configEnum S) id =
              Matrix.updateCol ((V k.castSucc).submatrix (configEnum S) id) k
                ((fun r => Ahat (configEnum S r) k) - (fun r => A (configEnum S r) k)) := by
            ext r j
            by_cases hjk : j = k
            · subst hjk; simp [W]
            · simp [W, Matrix.updateCol_ne hjk]
          rw [hsubW]
          conv_lhs => rw [hsub1, hsub2]
          exact (det_updateCol_sub _ k _ _).symm
        rw [hdiff_eq]
        refine (hadamard_norm_fermionState_le_prod_col_norm W).trans ?_
        have hprod :
            ∏ j : Fin n, Real.sqrt (∑ i : Fin m, ‖W i j‖ ^ 2) =
              Real.sqrt (∑ i : Fin m, ‖(Ahat - A) i k‖ ^ 2) := by
          rw [Finset.prod_eq_single k]
          · congr 1
            refine Finset.sum_congr rfl fun i _ => by simp [W]
          · intro j _ hjk
            have hcol : ∑ i : Fin m, ‖W i j‖ ^ 2 = 1 := by
              have hWj : ∀ i, W i j = if (j : ℕ) < (k : ℕ) then A i j else Ahat i j := fun i => by
                dsimp only [W]
                rw [Matrix.updateCol_ne hjk]
                rfl
              simp_rw [hWj]
              by_cases hlt : (j : ℕ) < (k : ℕ)
              · simp only [hlt, ↓reduceIte]; exact hA.col_norm_sq j
              · simp only [hlt, ↓reduceIte]; exact hAhat.col_norm_sq j
            rw [hcol, Real.sqrt_one]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        rw [hprod]
        let ek : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single k (1 : ℂ)
        have hek_norm : ‖ek‖ = 1 := by simp [ek]
        have hcol_vec : Real.sqrt (∑ i : Fin m, ‖(Ahat - A) i k‖ ^ 2) =
            ‖Matrix.toEuclideanLin (Ahat - A) ek‖ := by
          have happly : ∀ i : Fin m,
              (Matrix.toEuclideanLin (Ahat - A) ek).ofLp i = (Ahat - A) i k := by
            intro i
            rw [toEuclideanLin_ofLp]
            have hsingle : ∀ j : Fin n, ek.ofLp j = if j = k then (1 : ℂ) else 0 := fun j => by
              change (EuclideanSpace.single k (1 : ℂ)).ofLp j = _
              rw [PiLp.ofLp_single]
              simp [Pi.single_apply]
            simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
          rw [EuclideanSpace.norm_eq]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by rw [happly i]
        rw [hcol_vec]
        simpa [hek_norm] using
          Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul (Ahat - A) ek
    _ = (n : ℝ) * Matrix.OrderedSVD.spectralOpNorm (Ahat - A) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-! ### Lemma 3.1 (`lemma:variation-bound`): `d_TV(𝒟_{K̂}, 𝒟_K) ≤ n ‖Â - A‖₂` -/

private theorem traceNorm_vecMulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℂ ι) :
    (Matrix.vecMulVec u.ofLp (star v.ofLp)).traceNorm ≤ ‖u‖ * ‖v‖ := by
  obtain ⟨U, hU, htr, _⟩ :=
    Matrix.traceNorm_eq_max_re_trace (Matrix.vecMulVec u.ofLp (star v.ofLp))
  have htr_inner :
      (Uᴴ * Matrix.vecMulVec u.ofLp (star v.ofLp)).trace =
        inner ℂ v (Matrix.toEuclideanLin Uᴴ u) := by
    rw [Matrix.trace, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      RCLike.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by
      simp only [Complex.star_def]
      ring
  have hU_norm : ‖Matrix.toEuclideanLin Uᴴ u‖ = ‖u‖ := by
    have hUU : (Uᴴ)ᴴ * Uᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff).mp hU
    have hsq : ‖Matrix.toEuclideanLin Uᴴ u‖ ^ 2 = ‖u‖ ^ 2 := by
      have hinner :
          inner ℂ (Matrix.toEuclideanLin Uᴴ u) (Matrix.toEuclideanLin Uᴴ u) = inner ℂ u u := by
        rw [← LinearMap.adjoint_inner_right (Matrix.toEuclideanLin Uᴴ)]
        have hcomp :
            LinearMap.adjoint (Matrix.toEuclideanLin Uᴴ) (Matrix.toEuclideanLin Uᴴ u) =
              Matrix.toEuclideanLin ((Uᴴ)ᴴ * Uᴴ) u := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
          change (Matrix.toLpLin 2 2 (Uᴴ)ᴴ) (Matrix.toLpLin 2 2 Uᴴ u) = _
          rw [Matrix.toLpLin_mul_same]; rfl
        rw [hcomp, hUU]
        simp [Matrix.toEuclideanLin]
      have hre : RCLike.re (inner ℂ (Matrix.toEuclideanLin Uᴴ u) (Matrix.toEuclideanLin Uᴴ u)) =
          RCLike.re (inner ℂ u u) := congrArg RCLike.re hinner
      rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
    nlinarith [norm_nonneg (Matrix.toEuclideanLin Uᴴ u), norm_nonneg u]
  rw [← htr, htr_inner]
  calc (inner ℂ v (Matrix.toEuclideanLin Uᴴ u)).re
      ≤ ‖inner ℂ v (Matrix.toEuclideanLin Uᴴ u)‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin Uᴴ u‖ := norm_inner_le_norm _ _
    _ = ‖u‖ * ‖v‖ := by rw [hU_norm, mul_comm]

/-- Basic property of trace distance (`main.tex:863`): for any two pure states `|ψ⟩, |φ⟩` (unit
vectors), `D_tr(|ψ⟩⟨ψ|, |φ⟩⟨φ|) ≤ ‖|ψ⟩ - |φ⟩‖₂`. -/
theorem traceDistance_pureState_le_norm_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ) (Cslib.Quantum.pureState φ) ≤
      ‖ψ - φ‖ := by
  have hdecomp :
      Cslib.Quantum.pureState ψ - Cslib.Quantum.pureState φ =
        Matrix.vecMulVec (ψ - φ).ofLp (star ψ.ofLp) +
          Matrix.vecMulVec φ.ofLp (star (ψ - φ).ofLp) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Cslib.Quantum.pureState_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, PiLp.sub_apply, star_sub]
    ring
  rw [Cslib.Quantum.traceDistance, hdecomp]
  have htri := Matrix.traceNorm_add_le
    (Matrix.vecMulVec (ψ - φ).ofLp (star ψ.ofLp))
    (Matrix.vecMulVec φ.ofLp (star (ψ - φ).ofLp))
  have h1 := traceNorm_vecMulVec_le (ψ - φ) ψ
  have h2 := traceNorm_vecMulVec_le φ (ψ - φ)
  rw [hψ, mul_one] at h1
  rw [hφ, one_mul] at h2
  linarith

/-- Measurement inequality (`main.tex:861`): the total variation distance between two
non-interacting fermion distributions is bounded by the trace distance between their pure states. -/
theorem dist_fermionDist_le_traceDistance {m n : ℕ} {A Ahat : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (hAhat : IsColOrthonormal Ahat) :
    dist (fermionDist Ahat hAhat) (fermionDist A hA) ≤
      Cslib.Quantum.traceDistance
        (Cslib.Quantum.pureState (fermionState Ahat))
        (Cslib.Quantum.pureState (fermionState A)) := by
  have hprob : ∀ (B : Matrix (Fin m) (Fin n) ℂ) (hB : IsColOrthonormal B)
      (S : FermionConfig m n),
      (Cslib.Quantum.POVM.basis (ι := FermionConfig m n)).densityProb
        (Cslib.Quantum.pureState (fermionState B)) S = (fermionDist B hB S).toReal := by
    intro B hB S
    rw [Cslib.Quantum.POVM.densityProb_basis, Cslib.Quantum.pureState_apply, fermionDist_toReal,
      fermionState_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have htv :=
    Cslib.Quantum.POVM.half_sum_abs_densityProb_sub_le_traceDistance
      (Cslib.Quantum.POVM.basis (ι := FermionConfig m n))
      (Cslib.Quantum.pureState (fermionState Ahat)) (Cslib.Quantum.pureState (fermionState A))
  have hsum :
      ∑ S : FermionConfig m n,
        |(Cslib.Quantum.POVM.basis (ι := FermionConfig m n)).densityProb
            (Cslib.Quantum.pureState (fermionState Ahat)) S -
          (Cslib.Quantum.POVM.basis (ι := FermionConfig m n)).densityProb
            (Cslib.Quantum.pureState (fermionState A)) S| =
      ∑ S : FermionConfig m n,
        |(fermionDist Ahat hAhat S).toReal - (fermionDist A hA S).toReal| :=
    Finset.sum_congr rfl fun S _ => by rw [hprob Ahat hAhat S, hprob A hA S]
  rw [hsum] at htv
  rw [Cslib.Probability.PMF.dist_eq]
  linarith

/-- Lemma 3.1 (`lemma:variation-bound`, `main.tex:729–735`): for non-interacting fermion
distributions `𝒟_K` and `𝒟_{K̂}` with `K = A Aᴴ` and `K̂ = Â Âᴴ`,
`d_TV(𝒟_{K̂}, 𝒟_K) ≤ n ‖Â - A‖₂`. -/
theorem lemma_variation_bound {m n : ℕ} {A Ahat : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (hAhat : IsColOrthonormal Ahat) :
    dist (fermionDist Ahat hAhat) (fermionDist A hA) ≤
      (n : ℝ) * Matrix.OrderedSVD.spectralOpNorm (Ahat - A) :=
  (dist_fermionDist_le_traceDistance hA hAhat).trans
    ((traceDistance_pureState_le_norm_sub hAhat.norm_fermionState hA.norm_fermionState).trans
      (lemma_n_to_one_bound hA hAhat))

/-! ### Lemma 3.5 (`lemma:operator-bound`): Procrustes equivalence -/

/-- Lemma 3.5 (`lemma:operator-bound`, `main.tex:874–923`): for any `m × n` column-orthonormal
matrices `A, Â` with `K = A Aᴴ` and `K̂ = Â Âᴴ`, there exists a unitary `R ∈ U(n)` such that
`½ ‖Â R - A‖₂ ≤ ‖K̂ - K‖₂ ≤ 2 ‖Â R - A‖₂`. -/
theorem lemma_operator_bound {m n : ℕ} {A Ahat : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (hAhat : IsColOrthonormal Ahat) :
    ∃ R : Matrix.unitaryGroup (Fin n) ℂ,
      (1 / 2 : ℝ) * Matrix.OrderedSVD.spectralOpNorm (Ahat * (R : Matrix (Fin n) (Fin n) ℂ) - A) ≤
        Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) ∧
      Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) ≤
        2 * Matrix.OrderedSVD.spectralOpNorm (Ahat * (R : Matrix (Fin n) (Fin n) ℂ) - A) := by
  obtain ⟨Q, V, hSVD⟩ := Matrix.OrderedSVD.exists_svd_factorization (Ahatᴴ * A)
  set Smat : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.OrderedSVD.rectDiag n n (fun k => (Matrix.OrderedSVD.singVal (Ahatᴴ * A) k : ℂ))
  have hSVD' : Ahatᴴ * A =
      (Q : Matrix (Fin n) (Fin n) ℂ) * Smat * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := hSVD
  have hSdiag : Smat = Matrix.diagonal (fun k : Fin n =>
      (Matrix.OrderedSVD.singVal (Ahatᴴ * A) ⟨k.val, lt_min k.isLt k.isLt⟩ : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq]
      exact Matrix.OrderedSVD.rectDiag_apply_of_eq n n _ rfl
    · rw [Matrix.diagonal_apply_ne _ hab]
      exact Matrix.OrderedSVD.rectDiag_apply_of_ne n n _ (fun h => hab (Fin.ext h))
  let R : Matrix.unitaryGroup (Fin n) ℂ := Q * star V
  refine ⟨R, ?_, ?_⟩
  · have hsplit :
        Ahat * (R : Matrix (Fin n) (Fin n) ℂ) - A =
          (Ahat * Ahatᴴ - A * Aᴴ) * A + Ahat * ((R : Matrix (Fin n) (Fin n) ℂ) - Ahatᴴ * A) := by
      have hAA : A * Aᴴ * A = A := by
        rw [Matrix.mul_assoc, hA.conjTranspose_mul_self, Matrix.mul_one]
      rw [Matrix.sub_mul, Matrix.mul_sub, hAA, ← Matrix.mul_assoc Ahat Ahatᴴ A]
      abel
    have hstep1 :
        Matrix.OrderedSVD.spectralOpNorm (Ahat * (R : Matrix (Fin n) (Fin n) ℂ) - A) ≤
          Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) +
            Matrix.OrderedSVD.spectralOpNorm ((R : Matrix (Fin n) (Fin n) ℂ) - Ahatᴴ * A) := by
      rw [hsplit]
      refine (Matrix.OrderedSVD.spectralOpNorm_add_le _ _).trans ?_
      refine add_le_add ?_ ?_
      · calc Matrix.OrderedSVD.spectralOpNorm ((Ahat * Ahatᴴ - A * Aᴴ) * A)
            ≤ Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) *
                Matrix.OrderedSVD.spectralOpNorm A :=
              Matrix.OrderedSVD.spectralOpNorm_mul_le _ _
          _ ≤ Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) * 1 :=
              mul_le_mul_of_nonneg_left hA.spectralOpNorm_le_one
                (Matrix.OrderedSVD.spectralOpNorm_nonneg _)
          _ = Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) := mul_one _
      · calc Matrix.OrderedSVD.spectralOpNorm
              (Ahat * ((R : Matrix (Fin n) (Fin n) ℂ) - Ahatᴴ * A))
            ≤ Matrix.OrderedSVD.spectralOpNorm Ahat *
                Matrix.OrderedSVD.spectralOpNorm ((R : Matrix (Fin n) (Fin n) ℂ) - Ahatᴴ * A) :=
              Matrix.OrderedSVD.spectralOpNorm_mul_le _ _
          _ ≤ 1 * Matrix.OrderedSVD.spectralOpNorm ((R : Matrix (Fin n) (Fin n) ℂ) - Ahatᴴ * A) :=
              mul_le_mul_of_nonneg_right hAhat.spectralOpNorm_le_one
                (Matrix.OrderedSVD.spectralOpNorm_nonneg _)
          _ = Matrix.OrderedSVD.spectralOpNorm ((R : Matrix (Fin n) (Fin n) ℂ) - Ahatᴴ * A) :=
              one_mul _
    have hR_sub :
        Matrix.OrderedSVD.spectralOpNorm ((R : Matrix (Fin n) (Fin n) ℂ) - Ahatᴴ * A) =
          Matrix.OrderedSVD.spectralOpNorm (1 - Smat) := by
      have hfactor :
          (R : Matrix (Fin n) (Fin n) ℂ) - Ahatᴴ * A =
            (Q : Matrix (Fin n) (Fin n) ℂ) * (1 - Smat) *
              ((star V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
        change (Q : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ - Ahatᴴ * A =
          (Q : Matrix (Fin n) (Fin n) ℂ) * (1 - Smat) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ
        rw [hSVD', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      rw [hfactor, Matrix.OrderedSVD.spectralOpNorm_unitary_mul_mul_unitary]
    have hS_le_S2 :
        Matrix.OrderedSVD.spectralOpNorm (1 - Smat) ≤
          Matrix.OrderedSVD.spectralOpNorm (1 - Smat * Smat) := by
      have hsing_le_one : ∀ k : Fin (min n n), Matrix.OrderedSVD.singVal (Ahatᴴ * A) k ≤ 1 := by
        intro k
        have hAh : Matrix.OrderedSVD.spectralOpNorm Ahatᴴ ≤ 1 := by
          rw [Matrix.OrderedSVD.spectralOpNorm_conjTranspose]; exact hAhat.spectralOpNorm_le_one
        calc Matrix.OrderedSVD.singVal (Ahatᴴ * A) k
            ≤ Matrix.OrderedSVD.spectralOpNorm (Ahatᴴ * A) :=
              Matrix.OrderedSVD.singVal_le_spectralOpNorm _ k
          _ ≤ Matrix.OrderedSVD.spectralOpNorm Ahatᴴ * Matrix.OrderedSVD.spectralOpNorm A :=
              Matrix.OrderedSVD.spectralOpNorm_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul hAh hA.spectralOpNorm_le_one
              (Matrix.OrderedSVD.spectralOpNorm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hdiag_norm : ∀ (d : Fin n → ℝ), (∀ i, 0 ≤ d i) →
          (Matrix.OrderedSVD.spectralOpNorm (Matrix.diagonal (fun i : Fin n => (d i : ℂ))) ≤
            Matrix.OrderedSVD.spectralOpNorm (1 - Smat * Smat) ↔
            ∀ i : Fin n, d i ≤ Matrix.OrderedSVD.spectralOpNorm (1 - Smat * Smat)) := by
        intro d hd
        constructor
        · intro h i
          let ei : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i (1 : ℂ)
          have hei : ‖ei‖ = 1 := by simp [ei]
          have happly : ‖Matrix.toEuclideanLin (Matrix.diagonal fun j : Fin n => (d j : ℂ)) ei‖ =
              d i := by
            rw [EuclideanSpace.norm_eq]
            have hterm : ∀ j : Fin n,
                ‖(Matrix.toEuclideanLin (Matrix.diagonal fun r : Fin n => (d r : ℂ)) ei).ofLp j‖ ^
                  2 = if j = i then d i ^ 2 else 0 := by
              intro j
              rw [toEuclideanLin_ofLp]
              have hsingle : ∀ r : Fin n, ei.ofLp r = if r = i then (1 : ℂ) else 0 := fun r => by
                change (EuclideanSpace.single i (1 : ℂ)).ofLp r = _
                rw [PiLp.ofLp_single]
                simp [Pi.single_apply]
              simp_rw [hsingle]
              by_cases hji : j = i
              · subst hji
                simp [Matrix.diagonal_apply, Real.norm_of_nonneg (hd j)]
              · simp [Matrix.diagonal_apply, hji]
            simp_rw [hterm]
            rw [Finset.sum_ite_eq']
            simp [Real.sqrt_sq (hd i)]
          have hle := Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul
            (Matrix.diagonal fun j : Fin n => (d j : ℂ)) ei
          rw [happly, hei, mul_one] at hle
          exact hle.trans h
        · intro hall
          rw [Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
          refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.OrderedSVD.spectralOpNorm_nonneg _)
            fun x => ?_
          have hsq : ‖Matrix.toEuclideanLin (Matrix.diagonal fun j : Fin n => (d j : ℂ)) x‖ ^ 2 ≤
              (Matrix.OrderedSVD.spectralOpNorm (1 - Smat * Smat) * ‖x‖) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            have hxj :
                (Matrix.toEuclideanLin (Matrix.diagonal fun r : Fin n => (d r : ℂ)) x).ofLp j =
                  (d j : ℂ) * x.ofLp j := by
              rw [toEuclideanLin_ofLp]
              simp [Matrix.diagonal_apply]
            rw [hxj, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (hd j)]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hd j) (hall j) 2) (sq_nonneg _)
          have hrhs_nn : 0 ≤ Matrix.OrderedSVD.spectralOpNorm (1 - Smat * Smat) * ‖x‖ :=
            mul_nonneg (Matrix.OrderedSVD.spectralOpNorm_nonneg _) (norm_nonneg x)
          change ‖Matrix.toEuclideanLin (Matrix.diagonal fun j : Fin n => (d j : ℂ)) x‖ ≤ _
          nlinarith [norm_nonneg
            (Matrix.toEuclideanLin (Matrix.diagonal fun j : Fin n => (d j : ℂ)) x)]
      have h1sub : 1 - Smat = Matrix.diagonal (fun i : Fin n =>
          ((1 - Matrix.OrderedSVD.singVal (Ahatᴴ * A) ⟨i.val, lt_min i.isLt i.isLt⟩ : ℝ) : ℂ)) := by
        rw [hSdiag]
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
      have h1sub2 : 1 - Smat * Smat = Matrix.diagonal (fun i : Fin n =>
          ((1 - Matrix.OrderedSVD.singVal (Ahatᴴ * A) ⟨i.val, lt_min i.isLt i.isLt⟩ ^ 2 : ℝ) :
            ℂ)) := by
        rw [hSdiag, Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij; simp [sq]
        · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
      rw [h1sub, hdiag_norm _ (fun i => by linarith [hsing_le_one ⟨i.val, lt_min i.isLt i.isLt⟩])]
      intro i
      have hsi_nn : 0 ≤ Matrix.OrderedSVD.singVal (Ahatᴴ * A) ⟨i.val, lt_min i.isLt i.isLt⟩ :=
        Matrix.OrderedSVD.singVal_nonneg _ _
      have hsi_le : Matrix.OrderedSVD.singVal (Ahatᴴ * A) ⟨i.val, lt_min i.isLt i.isLt⟩ ≤ 1 :=
        hsing_le_one ⟨i.val, lt_min i.isLt i.isLt⟩
      have hle_sq : 1 - Matrix.OrderedSVD.singVal (Ahatᴴ * A) ⟨i.val, lt_min i.isLt i.isLt⟩ ≤
          1 - Matrix.OrderedSVD.singVal (Ahatᴴ * A) ⟨i.val, lt_min i.isLt i.isLt⟩ ^ 2 := by
        nlinarith
      have hev : 1 - Matrix.OrderedSVD.singVal (Ahatᴴ * A) ⟨i.val, lt_min i.isLt i.isLt⟩ ^ 2 ≤
          Matrix.OrderedSVD.spectralOpNorm (1 - Smat * Smat) := by
        exact (hdiag_norm
          (fun j : Fin n =>
            1 - Matrix.OrderedSVD.singVal (Ahatᴴ * A) ⟨j.val, lt_min j.isLt j.isLt⟩ ^ 2)
          (fun j => by
            have h1 := Matrix.OrderedSVD.singVal_nonneg (Ahatᴴ * A) ⟨j.val, lt_min j.isLt j.isLt⟩
            have h2 := hsing_le_one ⟨j.val, lt_min j.isLt j.isLt⟩
            nlinarith)).mp (by rw [← h1sub2]) i
      exact hle_sq.trans hev
    have hS2_le_K :
        Matrix.OrderedSVD.spectralOpNorm (1 - Smat * Smat) ≤
          Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) := by
      have hQQ : (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Q : Matrix (Fin n) (Fin n) ℂ) = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp Q.property
      have hVV : (V : Matrix (Fin n) (Fin n) ℂ) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp V.property
      have hSh : Smatᴴ = Smat := by
        rw [hSdiag, Matrix.diagonal_conjTranspose]
        congr 1; ext i; simp
      have hprod : Aᴴ * ((Ahat * Ahatᴴ - A * Aᴴ) * A) =
          (V : Matrix (Fin n) (Fin n) ℂ) * (Smat * Smat - 1) *
            ((star V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
        have hAtAAtA : Aᴴ * (Ahat * Ahatᴴ * A) =
            (V : Matrix (Fin n) (Fin n) ℂ) * (Smat * Smat) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
          have h1 : Aᴴ * (Ahat * Ahatᴴ * A) = (Ahatᴴ * A)ᴴ * (Ahatᴴ * A) := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
          rw [h1, hSVD', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, hSh]
          calc (V : Matrix (Fin n) (Fin n) ℂ) * (Smat * (Q : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
                  ((Q : Matrix (Fin n) (Fin n) ℂ) * Smat * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ)
              = (V : Matrix (Fin n) (Fin n) ℂ) *
                  (Smat * (((Q : Matrix (Fin n) (Fin n) ℂ)ᴴ * (Q : Matrix (Fin n) (Fin n) ℂ)) *
                    Smat)) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
            _ = (V : Matrix (Fin n) (Fin n) ℂ) * (Smat * Smat) *
                  (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by rw [hQQ, Matrix.one_mul]
        have hAA : Aᴴ * (A * Aᴴ * A) = 1 := by
          rw [Matrix.mul_assoc A Aᴴ A, hA.conjTranspose_mul_self, Matrix.mul_one,
            hA.conjTranspose_mul_self]
        change Aᴴ * ((Ahat * Ahatᴴ - A * Aᴴ) * A) =
          (V : Matrix (Fin n) (Fin n) ℂ) * (Smat * Smat - 1) * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ
        rw [Matrix.sub_mul, Matrix.mul_sub, hAtAAtA, hAA, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, hVV]
      have hAh : Matrix.OrderedSVD.spectralOpNorm Aᴴ ≤ 1 := by
        rw [Matrix.OrderedSVD.spectralOpNorm_conjTranspose]; exact hA.spectralOpNorm_le_one
      calc Matrix.OrderedSVD.spectralOpNorm (1 - Smat * Smat)
          = Matrix.OrderedSVD.spectralOpNorm (Smat * Smat - 1) := by
            rw [← neg_sub (Smat * Smat) 1, Matrix.OrderedSVD.spectralOpNorm_neg]
        _ = Matrix.OrderedSVD.spectralOpNorm (Aᴴ * ((Ahat * Ahatᴴ - A * Aᴴ) * A)) := by
            rw [hprod, Matrix.OrderedSVD.spectralOpNorm_unitary_mul_mul_unitary]
        _ ≤ Matrix.OrderedSVD.spectralOpNorm Aᴴ *
              Matrix.OrderedSVD.spectralOpNorm ((Ahat * Ahatᴴ - A * Aᴴ) * A) :=
            Matrix.OrderedSVD.spectralOpNorm_mul_le _ _
        _ ≤ 1 * Matrix.OrderedSVD.spectralOpNorm ((Ahat * Ahatᴴ - A * Aᴴ) * A) :=
            mul_le_mul_of_nonneg_right hAh (Matrix.OrderedSVD.spectralOpNorm_nonneg _)
        _ ≤ 1 * (Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) *
              Matrix.OrderedSVD.spectralOpNorm A) := by
            rw [one_mul, one_mul]
            exact Matrix.OrderedSVD.spectralOpNorm_mul_le _ _
        _ ≤ 1 * (Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) * 1) := by
            rw [one_mul, one_mul]
            exact mul_le_mul_of_nonneg_left hA.spectralOpNorm_le_one
              (Matrix.OrderedSVD.spectralOpNorm_nonneg _)
        _ = Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) := by ring
    linarith
  · let B : Matrix (Fin m) (Fin n) ℂ := Ahat * (R : Matrix (Fin n) (Fin n) ℂ)
    have hB : IsColOrthonormal B := hAhat.mul_unitary R
    have hBK : B * Bᴴ = Ahat * Ahatᴴ := mul_unitary_gram_eq Ahat R
    have hBh : Matrix.OrderedSVD.spectralOpNorm Bᴴ ≤ 1 := by
      rw [Matrix.OrderedSVD.spectralOpNorm_conjTranspose]; exact hB.spectralOpNorm_le_one
    have hsub_h : Matrix.OrderedSVD.spectralOpNorm (Bᴴ - Aᴴ) =
        Matrix.OrderedSVD.spectralOpNorm (B - A) := by
      rw [← Matrix.conjTranspose_sub, Matrix.OrderedSVD.spectralOpNorm_conjTranspose]
    have hsplit : Ahat * Ahatᴴ - A * Aᴴ = (B - A) * Bᴴ + A * (Bᴴ - Aᴴ) := by
      rw [← hBK, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hsplit]
    calc Matrix.OrderedSVD.spectralOpNorm ((B - A) * Bᴴ + A * (Bᴴ - Aᴴ))
        ≤ Matrix.OrderedSVD.spectralOpNorm ((B - A) * Bᴴ) +
            Matrix.OrderedSVD.spectralOpNorm (A * (Bᴴ - Aᴴ)) :=
          Matrix.OrderedSVD.spectralOpNorm_add_le _ _
      _ ≤ Matrix.OrderedSVD.spectralOpNorm (B - A) * Matrix.OrderedSVD.spectralOpNorm Bᴴ +
            Matrix.OrderedSVD.spectralOpNorm A * Matrix.OrderedSVD.spectralOpNorm (Bᴴ - Aᴴ) :=
          add_le_add (Matrix.OrderedSVD.spectralOpNorm_mul_le _ _)
            (Matrix.OrderedSVD.spectralOpNorm_mul_le _ _)
      _ ≤ Matrix.OrderedSVD.spectralOpNorm (B - A) * 1 +
            1 * Matrix.OrderedSVD.spectralOpNorm (B - A) := by
          rw [hsub_h]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hBh (Matrix.OrderedSVD.spectralOpNorm_nonneg _))
            (mul_le_mul_of_nonneg_right hA.spectralOpNorm_le_one
              (Matrix.OrderedSVD.spectralOpNorm_nonneg _))
      _ = 2 * Matrix.OrderedSVD.spectralOpNorm (B - A) := by ring

/-- Corollary of Lemmas 3.1 and 3.5: total variation distance between two non-interacting fermion
distributions is bounded by `2 n ‖K̂ - K‖₂` (`main.tex:949`). -/
theorem dist_fermionDist_le_two_mul_spectralOpNorm {m n : ℕ} {A Ahat : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (hAhat : IsColOrthonormal Ahat) :
    dist (fermionDist Ahat hAhat) (fermionDist A hA) ≤
      2 * (n : ℝ) * Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) := by
  obtain ⟨R, hlower, _⟩ := lemma_operator_bound hA hAhat
  have hAR : IsColOrthonormal (Ahat * (R : Matrix (Fin n) (Fin n) ℂ)) := hAhat.mul_unitary R
  have hdist_eq :
      fermionDist Ahat hAhat = fermionDist (Ahat * (R : Matrix (Fin n) (Fin n) ℂ)) hAR :=
    fermionDist_eq_of_kernel_eq hAhat hAR (mul_unitary_gram_eq Ahat R).symm
  rw [hdist_eq]
  have h1 := lemma_variation_bound hA hAR
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end Papers.arxiv_2102_10458
