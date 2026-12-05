module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h, "Entropy of
   Mersenne-Twisters", arXiv:2101.11350, https://arxiv.org/abs/2101.11350. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2101_11350.Charpoly
public import Papers.arxiv_2101_11350.Defs

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kolmogorov Entropy, Matrix Powers, and Mersenne-Twister State Evolution

This module formalizes the spectral entropy properties and Mersenne-Twister state-evolution
identities from Sections 2 and 3 of Fabien Le Floc'h, *"Entropy of Mersenne-Twisters"*
(`arXiv:2101.11350`):

## Main results

- `Papers.arxiv_2101_11350.roots_charpoly_pow` and `mem_spectrum_pow_iff`: over an
  algebraically closed field, the eigenvalues (with algebraic multiplicity) of $B^k$ are the
  $k$-th powers of the eigenvalues of $B$ (Section 3, `main.tex:215`).
- `Papers.arxiv_2101_11350.kolmogorovEntropy_transpose`, `kolmogorovEntropy_nonneg`,
  `kolmogorovEntropy_pos_iff`, `kolmogorovEntropy_pow`: transpose invariance, non-negativity,
  strict positivity criterion, and scaling $h(B^k) = k \cdot h(B)$ (Sections 2–3,
  `main.tex:76-78, 215`).
- `Papers.arxiv_2101_11350.kolmogorovEntropy_eq_logMahlerMeasure`: for any complex matrix
  with $|\det B| = 1$, the Kolmogorov entropy equals the logarithmic Mahler measure of its
  characteristic polynomial (and equals $\sum_{|\lambda_k| > 1} \ln |\lambda_k|$).
- `Papers.arxiv_2101_11350.kolmogorovEntropy_mt19937_eq_logMahlerMeasure`,
  `kolmogorovEntropy_mt19937_pos`, and `kolmogorovEntropy_mt19937_pow_624`: specialization to
  MT19937, strict positivity of its Kolmogorov entropy, and its $624$-th power (Section 3,
  `main.tex:200, 215`, Figure 2).
- `Papers.arxiv_2101_11350.mtMatrixB_vecMul_shift`, `mtMatrixB_vecMul_head`,
  `mtMatrixB_vecMul_pow_retains_outputs`, `mt19937Generator`: Equation (2) and Equation (3)
  (`eqn:consecutive`, `main.tex:99-132`), the $n$-th power output-retention property
  (`main.tex:215`), and instantiation of MT19937 as an `F2LinearGenerator`.
- `Papers.arxiv_2101_11350.recover_matrix_row_from_basis`: standard-basis row/column
  recovery underlying Algorithms 1 and 2 (`main.tex:139`, `alg:state`, `alg:state_well`).
-/

public section

namespace Papers.arxiv_2101_11350

open Matrix Polynomial Finset

/-! ### Eigenvalues of matrix powers over algebraically closed fields -/

private lemma fromBlocks_pow_zero₂₁ {R : Type*} [CommRing R] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) (D : Matrix n n R) (k : ℕ) :
    ∃ B' : Matrix m n R,
      (Matrix.fromBlocks A B 0 D) ^ k = Matrix.fromBlocks (A ^ k) B' 0 (D ^ k) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp [Matrix.fromBlocks_one]
  | succ k ih =>
    rcases ih with ⟨B', hB'⟩
    refine ⟨A ^ k * B + B' * D, ?_⟩
    rw [pow_succ, hB', Matrix.fromBlocks_multiply]
    simp [pow_succ]

private lemma det_updateCol_one {K : Type*} [CommRing K] {d : ℕ}
    (i₀ : Fin d) (v : Fin d → K) :
    (Matrix.updateCol (1 : Matrix (Fin d) (Fin d) K) i₀ v).det = v i₀ := by
  let Q : Matrix (Fin d) (Fin d) K := Matrix.updateCol 1 i₀ v
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id_eq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h1 : Q i₀ i₀ = v i₀ := by simp [Q]
    have h2 : ∏ x ∈ Finset.univ.erase i₀, Q x x = 1 := by
      refine Finset.prod_eq_one fun x hx ↦ ?_
      have hne : x ≠ i₀ := (Finset.mem_erase.mp hx).1
      simp [Q, Matrix.updateCol_ne hne]
    change Q i₀ i₀ * ∏ x ∈ Finset.univ.erase i₀, Q x x = v i₀
    rw [h1, h2, mul_one]
  · intro σ _ hσ
    have h_exists : ∃ j : Fin d, j ≠ i₀ ∧ σ j ≠ j := by
      by_contra h
      push Not at h
      apply hσ
      refine Equiv.ext fun j ↦ ?_
      by_cases hj : j = i₀
      · rw [hj]
        by_contra hne
        have h1 : σ (σ i₀) = σ i₀ := h (σ i₀) hne
        exact hne (σ.injective h1)
      · exact h j hj
    rcases h_exists with ⟨j, hji₀, hσj⟩
    have hzero : Q (σ j) j = 0 := by
      simp [Q, Matrix.updateCol_ne hji₀, hσj]
    have hprod : ∏ i : Fin d, Q (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hzero
    rw [hprod, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma charpoly_pow_fin {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (d : ℕ) (B : Matrix (Fin d) (Fin d) K) (k : ℕ),
      (B ^ k).charpoly.roots = B.charpoly.roots.map (· ^ k)
  | 0, B, k => by simp
  | d + 1, B, k => by
    let f : Module.End K (Fin (d + 1) → K) := Matrix.toLin' B
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    rw [Module.End.hasEigenvalue_iff] at hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    have hBv : B.mulVec v = μ • v := by
      have h1 : f v = μ • v := (Module.End.mem_eigenspace_iff.mp hv_mem)
      simpa [f, Matrix.toLin'_apply] using h1
    have hv_nz : ∃ i₀ : Fin (d + 1), v i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    obtain ⟨i₀, hi₀⟩ := hv_nz
    let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.updateCol 1 i₀ v
    let τ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i₀
    let P : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Q.submatrix id τ
    have hP_det : P.det ≠ 0 := by
      have h1 : P.det = ((τ.sign : ℤ) : K) * Q.det := by
        simpa [P] using Matrix.det_permute' τ Q
      rw [h1, det_updateCol_one]
      have hsign_ne : ((τ.sign : ℤ) : K) ≠ 0 := by
        rcases Int.units_eq_one_or τ.sign with hs | hs <;> simp [hs]
      exact mul_ne_zero hsign_ne hi₀
    have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
    have hP_inv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_unit
    have hP_mul_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_unit
    have hP_col0 : P.mulVec (Pi.single 0 1) = v := by
      ext r
      simp [Matrix.mulVec_single, P, Q, τ]
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K := P⁻¹ * B * P
    have hM_col0 : ∀ r : Fin (d + 1), M r 0 = if r = 0 then μ else 0 := by
      intro r
      have hmul : M.mulVec (Pi.single 0 1) = μ • Pi.single 0 1 := by
        calc M.mulVec (Pi.single 0 1)
            = (P⁻¹ * B).mulVec (P.mulVec (Pi.single 0 1)) := by
                change (P⁻¹ * B * P).mulVec _ = _
                rw [Matrix.mulVec_mulVec]
          _ = P⁻¹.mulVec (B.mulVec v) := by rw [hP_col0, Matrix.mulVec_mulVec]
          _ = P⁻¹.mulVec (μ • v) := by rw [hBv]
          _ = μ • P⁻¹.mulVec (P.mulVec (Pi.single 0 1)) := by
                rw [Matrix.mulVec_smul, hP_col0]
          _ = μ • Pi.single 0 1 := by
                rw [Matrix.mulVec_mulVec, hP_inv_mul, Matrix.one_mulVec]
      have h1 : M r 0 = (μ • (Pi.single 0 1 : Fin (d + 1) → K)) r := by
        have h0 := congrFun hmul r
        simpa [Matrix.mulVec_single] using h0
      by_cases hr : r = 0
      · subst hr; simp [h1]
      · simp [h1, hr]
    let e : Fin (d + 1) ≃ Fin 1 ⊕ Fin d :=
      (finCongr (by omega : 1 + d = d + 1)).symm.trans finSumFinEquiv.symm
    let Mblk : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) K := Matrix.reindex e e M
    let A11 : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ μ
    let A12 : Matrix (Fin 1) (Fin d) K := Mblk.toBlocks₁₂
    let A22 : Matrix (Fin d) (Fin d) K := Mblk.toBlocks₂₂
    have hMblk_eq : Mblk = Matrix.fromBlocks A11 A12 0 A22 := by
      ext (i | i) (j | j)
      · have hi : e.symm (Sum.inl i) = 0 := by apply Fin.ext; simp [e]
        have hj : e.symm (Sum.inl j) = 0 := by apply Fin.ext; simp [e]
        simp [Mblk, A11, hi, hj, hM_col0]
      · rfl
      · have hi_ne : e.symm (Sum.inr i) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp [e] at this
        have hj : e.symm (Sum.inl j) = 0 := by apply Fin.ext; simp [e]
        simp [Mblk, hj, hM_col0, hi_ne]
      · rfl
    have hM_pow : M ^ k = P⁻¹ * B ^ k * P := by
      induction k with
      | zero => simp [hP_inv_mul]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        calc P⁻¹ * B ^ k * P * (P⁻¹ * B * P)
            = P⁻¹ * B ^ k * (P * P⁻¹) * B * P := by simp only [Matrix.mul_assoc]
          _ = P⁻¹ * (B ^ k * B) * P := by
                rw [hP_mul_inv, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
    have hchar_sim : ∀ X : Matrix (Fin (d + 1)) (Fin (d + 1)) K,
        (P⁻¹ * X * P).charpoly = X.charpoly := by
      intro X
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hP_mul_inv, Matrix.one_mul]
    have hM_char : B.charpoly = (X - C μ) * A22.charpoly := by
      rw [← hchar_sim B, ← Matrix.charpoly_reindex e M]
      change Mblk.charpoly = _
      rw [hMblk_eq, Matrix.charpoly_fromBlocks_zero₂₁]
      congr 1
      have hA11 : A11 = Matrix.diagonal (fun _ : Fin 1 ↦ μ) := by
        ext i j; simp [A11, Fin.eq_zero i, Fin.eq_zero j]
      rw [hA11, Matrix.charpoly_diagonal]
      simp
    obtain ⟨B12, hpow_blk⟩ := fromBlocks_pow_zero₂₁ A11 A12 A22 k
    have hMblk_pow : ∀ m : ℕ, Matrix.reindex e e (M ^ m) = Mblk ^ m := by
      intro m
      induction m with
      | zero => simp [Matrix.reindex_apply]
      | succ m ih =>
        rw [pow_succ, pow_succ, ← ih]
        simp [Mblk, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    have hMk_char : (B ^ k).charpoly = (X - C (μ ^ k)) * (A22 ^ k).charpoly := by
      rw [← hchar_sim (B ^ k), ← hM_pow, ← Matrix.charpoly_reindex e (M ^ k), hMblk_pow k,
        hMblk_eq, hpow_blk, Matrix.charpoly_fromBlocks_zero₂₁]
      congr 1
      have hA11_pow : A11 ^ k = Matrix.diagonal (fun _ : Fin 1 ↦ μ ^ k) := by
        have hA11 : A11 = Matrix.diagonal (fun _ : Fin 1 ↦ μ) := by
          ext i j; simp [A11, Fin.eq_zero i, Fin.eq_zero j]
        rw [hA11, Matrix.diagonal_pow]
        rfl
      rw [hA11_pow, Matrix.charpoly_diagonal]
      simp
    have hne1 : (X - C μ) * A22.charpoly ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero μ) A22.charpoly_monic.ne_zero
    have hne2 : (X - C (μ ^ k)) * (A22 ^ k).charpoly ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero (μ ^ k)) (A22 ^ k).charpoly_monic.ne_zero
    rw [hMk_char, hM_char, Polynomial.roots_mul hne2, Polynomial.roots_mul hne1,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.map_add,
      charpoly_pow_fin d A22 k]
    simp

/-- **Section 3 (`main.tex:215`)**: Over any algebraically closed field `K`, the characteristic
polynomial roots (eigenvalues counted with algebraic multiplicity) of $B^k$ are precisely the
$k$-th powers of the roots of $B$'s characteristic polynomial. -/
theorem roots_charpoly_pow {K : Type*} [Field K] [IsAlgClosed K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι K) (k : ℕ) :
    (B ^ k).charpoly.roots = B.charpoly.roots.map (· ^ k) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hpow : Matrix.reindex e e (B ^ k) = (Matrix.reindex e e B) ^ k := by
    induction k with
    | zero => simp [Matrix.reindex_apply]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [← Matrix.charpoly_reindex e (B ^ k), hpow, charpoly_pow_fin, Matrix.charpoly_reindex e B]

/-- **Section 3 (`main.tex:215`)**: Over an algebraically closed field `K`, the spectrum
(eigenvalues) of $B^k$ consists exactly of the $k$-th powers of the eigenvalues of $B$. -/
theorem mem_spectrum_pow_iff {K : Type*} [Field K] [IsAlgClosed K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι K) (k : ℕ) (z : K) :
    z ∈ spectrum K (B ^ k) ↔ ∃ lam ∈ spectrum K B, lam ^ k = z := by
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hne : B.charpoly ≠ 0 := B.charpoly_monic.ne_zero
  have hne_k : (B ^ k).charpoly ≠ 0 := (B ^ k).charpoly_monic.ne_zero
  rw [← Polynomial.mem_roots hne_k, roots_charpoly_pow, Multiset.mem_map]
  simp only [Polynomial.mem_roots hne]

/-! ### Properties of Kolmogorov entropy and Mahler measure -/

/-- A matrix and its transpose have identical Kolmogorov entropy
(reconciling the $B^T$ convention of Section 2, `main.tex:103` with the $B$ convention of
Appendix B, `main.tex:407`). -/
theorem kolmogorovEntropy_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) :
    kolmogorovEntropy Bᵀ = kolmogorovEntropy B := by
  simp [kolmogorovEntropy_eq_neg_sum_log_min, Matrix.charpoly_transpose]

private lemma multiset_sum_nonpos {s : Multiset ℝ} (h : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons]
    have ha : a ≤ 0 := h a (Multiset.mem_cons_self a s)
    have hs : s.sum ≤ 0 := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    linarith

/-- The Kolmogorov entropy of any complex matrix is nonnegative. -/
theorem kolmogorovEntropy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) :
    0 ≤ kolmogorovEntropy B := by
  rw [kolmogorovEntropy_eq_neg_sum_log_min, neg_nonneg]
  have hle : ∀ x ∈ B.charpoly.roots.map (fun z : ℂ ↦ Real.log (min 1 ‖z‖)), x ≤ 0 := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
    exact Real.log_nonpos (le_min zero_le_one (norm_nonneg z)) (min_le_left 1 ‖z‖)
  exact multiset_sum_nonpos hle

/-- For an invertible complex matrix ($\det B \neq 0$), the Kolmogorov entropy is strictly
positive if and only if $B$ has at least one eigenvalue strictly inside the unit circle
($|\lambda| < 1$). -/
theorem kolmogorovEntropy_pos_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hdet : B.det ≠ 0) :
    0 < kolmogorovEntropy B ↔ ∃ z ∈ B.charpoly.roots, ‖z‖ < 1 := by
  have hnz : ∀ z ∈ B.charpoly.roots, z ≠ 0 := by
    intro z hz h0
    subst h0
    apply hdet
    rw [Matrix.det_eq_prod_roots_charpoly]
    exact Multiset.prod_eq_zero hz
  rw [kolmogorovEntropy_eq_neg_sum_log_min, neg_pos]
  constructor
  · intro hlt
    by_contra hall
    push Not at hall
    have hzero : (B.charpoly.roots.map (fun z : ℂ ↦ Real.log (min 1 ‖z‖))).sum = 0 := by
      have hmap : B.charpoly.roots.map (fun z : ℂ ↦ Real.log (min 1 ‖z‖)) =
          B.charpoly.roots.map (fun _ ↦ (0 : ℝ)) := by
        refine Multiset.map_congr rfl fun z hz ↦ ?_
        rw [min_eq_left (hall z hz), Real.log_one]
      rw [hmap]
      simp
    linarith
  · rintro ⟨z₀, hz₀, hlt₀⟩
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hz₀
    rw [hs, Multiset.map_cons, Multiset.sum_cons]
    have hpos_norm : 0 < ‖z₀‖ := norm_pos_iff.mpr (hnz z₀ hz₀)
    have hneg_z0 : Real.log (min 1 ‖z₀‖) < 0 := by
      rw [min_eq_right hlt₀.le]
      exact Real.log_neg hpos_norm hlt₀
    have hs_nonpos : (s.map (fun z : ℂ ↦ Real.log (min 1 ‖z‖))).sum ≤ 0 := by
      refine multiset_sum_nonpos fun x hx ↦ ?_
      rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
      exact Real.log_nonpos (le_min zero_le_one (norm_nonneg z)) (min_le_left 1 ‖z‖)
    linarith

/-- **Section 3 (`main.tex:215`)**: Scaling of Kolmogorov entropy under matrix powers:
$h(B^k) = k \cdot h(B)$ for every $k \in \mathbb{N}$ and every complex matrix $B$. -/
theorem kolmogorovEntropy_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (k : ℕ) :
    kolmogorovEntropy (B ^ k) = (k : ℝ) * kolmogorovEntropy B := by
  rcases k with _ | k'
  · simp only [pow_zero, Nat.cast_zero, zero_mul, kolmogorovEntropy_eq_neg_sum_log_min]
    have hchar : (1 : Matrix ι ι ℂ).charpoly = (X - 1) ^ Fintype.card ι := Matrix.charpoly_one
    have hroots : (1 : Matrix ι ι ℂ).charpoly.roots = Multiset.replicate (Fintype.card ι) 1 := by
      rw [hchar, Polynomial.roots_pow, show (X - 1 : ℂ[X]) = X - C 1 by simp,
        Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
    rw [hroots]
    simp
  · let k := k' + 1
    rw [kolmogorovEntropy_eq_neg_sum_log_min, kolmogorovEntropy_eq_neg_sum_log_min,
      roots_charpoly_pow, Multiset.map_map]
    have hcongr : ∀ z : ℂ, Real.log (min 1 ‖z ^ k‖) = (k : ℝ) * Real.log (min 1 ‖z‖) := by
      intro z
      rw [norm_pow]
      have hmin : min (1 : ℝ) (‖z‖ ^ k) = (min (1 : ℝ) ‖z‖) ^ k := by
        rcases le_total ‖z‖ 1 with h | h
        · rw [min_eq_right h, min_eq_right (pow_le_one₀ (norm_nonneg z) h)]
        · rw [min_eq_left h, min_eq_left (one_le_pow₀ h), one_pow]
      rw [hmin, Real.log_pow]
    have hmap : (B.charpoly.roots.map ((fun z : ℂ ↦ Real.log (min 1 ‖z‖)) ∘ (· ^ k))) =
        (B.charpoly.roots.map (fun z : ℂ ↦ Real.log (min 1 ‖z‖))).map ((k : ℝ) * ·) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun z _ ↦ hcongr z
    rw [hmap, Multiset.sum_map_mul_left, Multiset.map_id']
    dsimp [k]
    ring

/-- For any unimodular complex matrix ($|\det B| = 1$), the Kolmogorov entropy equals the
logarithmic Mahler measure of its characteristic polynomial:
$h(B) = -\sum_{|\lambda| < 1} \ln |\lambda| = \sum_{|\lambda| > 1} \ln |\lambda|
  = \mathrm{logMahlerMeasure}(\phi_B)$. -/
theorem kolmogorovEntropy_eq_logMahlerMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hdet : ‖B.det‖ = 1) :
    kolmogorovEntropy B = B.charpoly.logMahlerMeasure := by
  have hnz : ∀ z ∈ B.charpoly.roots, z ≠ 0 := by
    intro z hz h0
    subst h0
    have hprod0 : B.det = 0 := by
      rw [Matrix.det_eq_prod_roots_charpoly]
      exact Multiset.prod_eq_zero hz
    simp [hprod0] at hdet
  have hlog_prod : (B.charpoly.roots.map (fun z : ℂ ↦ Real.log ‖z‖)).sum = 0 := by
    have hnorm_ne : ∀ r ∈ B.charpoly.roots.map (fun z : ℂ ↦ ‖z‖), r ≠ 0 := by
      intro r hr
      rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
      exact norm_ne_zero_iff.mpr (hnz z hz)
    have h1 : (B.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).prod = 1 := by
      have hdet_prod : B.det = B.charpoly.roots.prod := Matrix.det_eq_prod_roots_charpoly B
      have hnorm : ‖B.charpoly.roots.prod‖ = (B.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).prod := by
        induction B.charpoly.roots using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [ih]
      rw [← hnorm, ← hdet_prod, hdet]
    have hlog := Real.log_multiset_prod hnorm_ne
    rw [h1, Real.log_one, Multiset.map_map] at hlog
    exact hlog.symm
  have hsplit : (B.charpoly.roots.map (fun z : ℂ ↦ Real.log (min 1 ‖z‖))).sum +
      (B.charpoly.roots.map (fun z : ℂ ↦ Real.posLog ‖z‖)).sum =
      (B.charpoly.roots.map (fun z : ℂ ↦ Real.log ‖z‖)).sum := by
    induction B.charpoly.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have ha : Real.log (min 1 ‖a‖) + Real.posLog ‖a‖ = Real.log ‖a‖ := by
        rw [Real.posLog_eq_log_max_one (norm_nonneg a)]
        rcases le_total ‖a‖ 1 with h | h
        · rw [min_eq_right h, max_eq_left h, Real.log_one, add_zero]
        · rw [min_eq_left h, max_eq_right h, Real.log_one, zero_add]
      linarith
  rw [Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,
    B.charpoly_monic.leadingCoeff, norm_one, Real.log_one, zero_add,
    kolmogorovEntropy_eq_neg_sum_log_min]
  linarith

/-- For MT19937, since $\det(B_{\mathrm{MT19937}}) = 1$, its Kolmogorov entropy equals the
logarithmic Mahler measure of its degree-$19937$ characteristic polynomial. -/
theorem kolmogorovEntropy_mt19937_eq_logMahlerMeasure :
    kolmogorovEntropy (mt19937MatrixB ℂ) = (mt19937MatrixB ℂ).charpoly.logMahlerMeasure := by
  apply kolmogorovEntropy_eq_logMahlerMeasure
  rw [det_mt19937, norm_one]

/-- **Section 3 (`main.tex:215`, Figure 2)**: The Kolmogorov entropy of the $624$-th power of the
MT19937 state transition matrix (one full state-vector update) is $624$ times the single-step
entropy. -/
theorem kolmogorovEntropy_mt19937_pow_624 :
    kolmogorovEntropy ((mt19937MatrixB ℂ) ^ 624) = 624 * kolmogorovEntropy (mt19937MatrixB ℂ) := by
  simpa using kolmogorovEntropy_pow (mt19937MatrixB ℂ) 624

private lemma reflect_one_X_sub_C (z : ℂ) :
    Polynomial.reflect 1 (X - C z) = 1 - C z * X := by
  ext n
  rw [Polynomial.coeff_reflect]
  rcases n with _ | _ | n
  · rw [Polynomial.revAt_le (by omega : 0 ≤ 1)]
    simp
  · rw [Polynomial.revAt_le (by omega : 1 ≤ 1)]
    simp [Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < n + 2)]
    simp [Polynomial.coeff_X_of_ne_one (by omega : n + 2 ≠ 1), Polynomial.coeff_one]

private lemma natDegree_multiset_prod_X_sub_C_le (s : Multiset ℂ) :
    (s.map (fun z : ℂ ↦ X - C z)).prod.natDegree ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    calc ((X - C a) * (s.map (fun z : ℂ ↦ X - C z)).prod).natDegree
        ≤ (X - C a).natDegree + (s.map (fun z : ℂ ↦ X - C z)).prod.natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 1 + s.card := add_le_add (Polynomial.natDegree_X_sub_C_le a) ih
      _ = s.card + 1 := add_comm _ _

private lemma reflect_prod_X_sub_C (s : Multiset ℂ) :
    Polynomial.reflect s.card (s.map (fun z : ℂ ↦ X - C z)).prod =
      (s.map (fun z : ℂ ↦ 1 - C z * X)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.card_zero, Multiset.map_zero, Multiset.prod_zero]
    ext n
    rw [Polynomial.coeff_reflect]
    rcases n with _ | n <;> simp [Polynomial.revAt]
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
    rw [add_comm s.card 1,
      Polynomial.reflect_mul (X - C a) (s.map (fun z : ℂ ↦ X - C z)).prod
        (Polynomial.natDegree_X_sub_C_le a) (natDegree_multiset_prod_X_sub_C_le s),
      reflect_one_X_sub_C, ih]

private lemma coeff_mt19937_term_19710 {R : Type*} [CommRing R] {k : ℕ} (hk : k ≤ 30) :
    ((X ^ 624 - X ^ 397 : R[X]) * (X ^ 623 - X ^ 396) ^ k).coeff 19710 = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h1 : (X ^ 624 - X ^ 397 : R[X]).natDegree ≤ 624 :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (Polynomial.natDegree_X_pow_le 624)
        (le_trans (Polynomial.natDegree_X_pow_le 397) (by omega)))
  have h2 : (X ^ 623 - X ^ 396 : R[X]).natDegree ≤ 623 :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (Polynomial.natDegree_X_pow_le 623)
        (le_trans (Polynomial.natDegree_X_pow_le 396) (by omega)))
  calc ((X ^ 624 - X ^ 397 : R[X]) * (X ^ 623 - X ^ 396) ^ k).natDegree
      ≤ (X ^ 624 - X ^ 397 : R[X]).natDegree + ((X ^ 623 - X ^ 396 : R[X]) ^ k).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ 624 + k * (X ^ 623 - X ^ 396 : R[X]).natDegree :=
          add_le_add h1 Polynomial.natDegree_pow_le
    _ ≤ 624 + k * 623 := Nat.add_le_add_left (Nat.mul_le_mul_left k h2) 624
    _ < 19710 := by omega

private lemma coeff_mt19937_lead_19710 {R : Type*} [CommRing R] :
    ((X ^ 624 - X ^ 397 : R[X]) * (X ^ 623 - X ^ 396) ^ 31).coeff 19710 = -32 := by
  have hfac : (X ^ 624 - X ^ 397 : R[X]) * (X ^ 623 - X ^ 396) ^ 31 =
      X ^ 12673 * (X ^ 227 + C (-1 : R)) ^ 32 := by
    have h1 : (X ^ 624 - X ^ 397 : R[X]) = X ^ 397 * (X ^ 227 + C (-1 : R)) := by
      simp only [map_neg, map_one]; ring
    have h2 : (X ^ 623 - X ^ 396 : R[X]) = X ^ 396 * (X ^ 227 + C (-1 : R)) := by
      simp only [map_neg, map_one]; ring
    rw [h1, h2, mul_pow]
    ring
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → R[X]),
      (∑ j ∈ s, f j).coeff 7037 = ∑ j ∈ s, (f j).coeff 7037 :=
    fun s f ↦ map_sum (Polynomial.lcoeff R 7037) f s
  rw [hfac, show (19710 : ℕ) = 12673 + 7037 by norm_num, Polynomial.coeff_X_pow_mul, add_pow,
    hcoeff_sum]
  rw [Finset.sum_eq_single 31]
  · have hterm : (X ^ 227 : R[X]) ^ 31 * (C (-1 : R)) ^ (32 - 31) * ((32).choose 31 : R[X]) =
        C ((-1 : R) * ((32).choose 31 : R)) * X ^ 7037 := by
      rw [← pow_mul, map_mul, map_natCast]
      ring
    rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
      show Nat.choose 32 31 = 32 by decide]
    simp
  · intro j _ hne
    have hterm : (X ^ 227 : R[X]) ^ j * (C (-1 : R)) ^ (32 - j) * ((32).choose j : R[X]) =
        C (((-1 : R) ^ (32 - j)) * ((32).choose j : R)) * X ^ (227 * j) := by
      rw [← pow_mul, ← map_pow, map_mul, map_natCast]
      ring
    rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega : 7037 ≠ 227 * j)]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma kolmogorovEntropy_pos_of_reflect_ne_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hdet : B.det = 1) (hodd : Odd (Fintype.card ι))
    (hconj : B.charpoly.map (starRingEnd ℂ) = B.charpoly)
    (hne : B.charpoly.reflect (Fintype.card ι) ≠ -B.charpoly) :
    0 < kolmogorovEntropy B := by
  by_contra hnot
  have hdet_ne : B.det ≠ 0 := by rw [hdet]; exact one_ne_zero
  set P : ℂ[X] := B.charpoly
  have hge1 : ∀ z ∈ P.roots, 1 ≤ ‖z‖ := by
    intro z hz
    by_contra hlt
    exact hnot ((kolmogorovEntropy_pos_iff hdet_ne).mpr ⟨z, hz, not_le.mp hlt⟩)
  have hprod_norm : (P.roots.map (fun z : ℂ ↦ ‖z‖)).prod = 1 := by
    have hnorm : ‖P.roots.prod‖ = (P.roots.map (fun z : ℂ ↦ ‖z‖)).prod := by
      induction P.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [← hnorm, ← Matrix.det_eq_prod_roots_charpoly, hdet, norm_one]
  have hnorm1 : ∀ z ∈ P.roots, ‖z‖ = 1 := by
    intro z hz
    apply le_antisymm _ (hge1 z hz)
    by_contra hgt
    have hgt1 : 1 < ‖z‖ := not_le.mp hgt
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hz
    have hs_ge : 1 ≤ (s.map (fun w : ℂ ↦ ‖w‖)).prod := by
      refine Multiset.one_le_prod fun r hr ↦ ?_
      rcases Multiset.mem_map.mp hr with ⟨w, hw, rfl⟩
      exact hge1 w (hs.symm ▸ Multiset.mem_cons_of_mem hw)
    rw [hs, Multiset.map_cons, Multiset.prod_cons] at hprod_norm
    nlinarith
  have hP_eq_prod : P = (P.roots.map (fun z : ℂ ↦ X - C z)).prod :=
    Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits P) B.charpoly_monic
  have hcard : P.roots.card = Fintype.card ι :=
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans (Matrix.charpoly_natDegree_eq_dim B)
  have hQ_eq_neg_P : (P.roots.map (fun z : ℂ ↦ 1 - C z * X)).prod = -P := by
    have hcongr : P.roots.map (fun z : ℂ ↦ 1 - C z * X) =
        P.roots.map (fun z : ℂ ↦ (-C z) * (X - C (starRingEnd ℂ z))) := by
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      have hmul : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1 z hz]
        norm_num
      calc (1 - C z * X : ℂ[X])
          = C (z * starRingEnd ℂ z) - C z * X := by rw [hmul, map_one]
        _ = (-C z) * (X - C (starRingEnd ℂ z)) := by rw [map_mul]; ring
    rw [hcongr]
    have hprod_mul : ∀ s : Multiset ℂ,
        (s.map (fun z : ℂ ↦ (-C z) * (X - C (starRingEnd ℂ z)))).prod =
          (s.map (fun z : ℂ ↦ -C z)).prod *
            (s.map (fun z : ℂ ↦ X - C (starRingEnd ℂ z))).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih]; ring
    rw [hprod_mul]
    have hleft : (P.roots.map (fun z : ℂ ↦ -C z)).prod = -1 := by
      have haux : ∀ s : Multiset ℂ,
          (s.map (fun z : ℂ ↦ -C z)).prod = (-1 : ℂ[X]) ^ s.card * C s.prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, map_mul,
            pow_succ]
          ring
      rw [haux, hcard, ← Matrix.det_eq_prod_roots_charpoly, hdet, map_one, mul_one,
        hodd.neg_one_pow]
    have hright : (P.roots.map (fun z : ℂ ↦ X - C (starRingEnd ℂ z))).prod = P := by
      have hmap_prod : (P.roots.map (fun z : ℂ ↦ X - C z)).prod.map (starRingEnd ℂ) =
          (P.roots.map (fun z : ℂ ↦ X - C (starRingEnd ℂ z))).prod := by
        induction P.roots using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [Polynomial.map_mul, Polynomial.map_sub, ih]
      rw [← hmap_prod, ← hP_eq_prod, hconj]
    rw [hleft, hright, neg_one_mul]
  apply hne
  change P.reflect (Fintype.card ι) = -P
  rw [← hcard]
  conv_lhs => arg 2; rw [hP_eq_prod]
  rw [reflect_prod_X_sub_C, hQ_eq_neg_P]

private lemma mt19937MatrixB_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (mt19937MatrixB R).map f = mt19937MatrixB S := by
  ext i j
  simp only [Matrix.map_apply, mt19937MatrixB_eq]
  by_cases hj : j.val < 32
  · by_cases hi : i.val < 624 * 32 - 31 - 32
    · rw [mtMatrixB_apply_top_left _ _ _ _ hi hj, mtMatrixB_apply_top_left _ _ _ _ hi hj]
      split_ifs <;> simp
    · let p : Fin 32 := ⟨i.val - (624 * 32 - 31 - 32), by omega⟩
      have hi_eq : i.val = 624 * 32 - 31 - 32 + p.val := by dsimp [p]; omega
      rw [mtMatrixB_apply_bot_left (q := ⟨j.val, hj⟩) _ _ _ _ hi_eq rfl,
        mtMatrixB_apply_bot_left (q := ⟨j.val, hj⟩) _ _ _ _ hi_eq rfl, map_add]
      congr 1
      · split_ifs <;> simp
      · rw [mtMatrixS_apply (by decide : 31 ≤ 32), mtMatrixS_apply (by decide : 31 ≤ 32)]
        let r0 := mtSwapPerm 32 31 (by decide) p
        by_cases hr0 : r0.val + 1 < 32
        · rw [mtMatrixA_apply_of_lt _ hr0, mtMatrixA_apply_of_lt _ hr0]
          split_ifs <;> simp
        · have hlast : r0.val + 1 = 32 := by omega
          rw [mtMatrixA_apply_last _ hlast, mtMatrixA_apply_last _ hlast,
            mt19937ParamA_apply, mt19937ParamA_apply]
          split_ifs <;> simp
  · rw [mtMatrixB_apply_col_ge _ _ _ _ (not_lt.mp hj),
      mtMatrixB_apply_col_ge _ _ _ _ (not_lt.mp hj)]
    split_ifs <;> simp

private lemma charpoly_map_eq {R S : Type*} [CommRing R] [CommRing S] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (f : R →+* S) (M : Matrix ι ι R) :
    M.charpoly.map f = (M.map f).charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly]
  change (Polynomial.mapRingHom f) M.charmatrix.det = (M.map f).charmatrix.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]
  · simp [Matrix.charmatrix_apply_ne _ _ _ hij]

private lemma coeff_charpoly_mt19937_19710 {R : Type*} [CommRing R] :
    (mt19937MatrixB R).charpoly.coeff 19710 = -32 := by
  have hcoeff_sum : ∀ (s : Finset (Fin 32)) (f : Fin 32 → R[X]),
      (∑ i ∈ s, f i).coeff 19710 = ∑ i ∈ s, (f i).coeff 19710 :=
    fun s f ↦ map_sum (Polynomial.lcoeff R 19710) f s
  rw [mt19937MatrixB_eq,
    charpoly_mtMatrixB (w := 32) (n := 624) (m := 397) (r := 31)
      (by decide) (by decide) (by decide) (mt19937ParamA R)]
  rw [show (32 - 31 : ℕ) = 1 by decide, pow_one,
    Nat.sub_eq_of_eq_add (by norm_num : (624 : ℕ) = 623 + 1),
    Nat.sub_eq_of_eq_add (by norm_num : (397 : ℕ) = 396 + 1),
    show (31 - 1 : ℕ) = 30 by decide]
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Finset.mul_sum]
  have hsum1 : (∑ i ∈ Finset.univ.filter (fun i : Fin 32 ↦ i.val + 1 < 31),
      (X ^ 624 - X ^ 397 : R[X]) *
        (C (mt19937ParamA R i) * (X ^ 623 - X ^ 396) ^ (30 - i.val))).coeff 19710 = 0 := by
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show (X ^ 624 - X ^ 397 : R[X]) *
        (C (mt19937ParamA R i) * (X ^ 623 - X ^ 396) ^ (30 - i.val)) =
        C (mt19937ParamA R i) *
          ((X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ (30 - i.val)) by ring,
      Polynomial.coeff_C_mul, coeff_mt19937_term_19710 (by omega : 30 - i.val ≤ 30), mul_zero]
  have hsum2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 32 ↦ 31 ≤ i.val + 1),
      C (mt19937ParamA R i) * (X ^ 624 - X ^ 397 : R[X]) ^ (31 - i.val)).coeff 19710 = 0 := by
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : (X ^ 624 - X ^ 397 : R[X]).natDegree ≤ 624 :=
      le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (Polynomial.natDegree_X_pow_le 624)
          (le_trans (Polynomial.natDegree_X_pow_le 397) (by omega)))
    calc (C (mt19937ParamA R i) * (X ^ 624 - X ^ 397 : R[X]) ^ (31 - i.val)).natDegree
        ≤ ((X ^ 624 - X ^ 397 : R[X]) ^ (31 - i.val)).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
      _ ≤ (31 - i.val) * (X ^ 624 - X ^ 397 : R[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ (31 - i.val) * 624 := Nat.mul_le_mul_left _ h1
      _ < 19710 := by omega
  rw [coeff_mt19937_lead_19710, hsum1, hsum2, sub_zero, sub_zero]

private lemma coeff_charpoly_mt19937_227 {R : Type*} [CommRing R] :
    (mt19937MatrixB R).charpoly.coeff 227 = 0 := by
  have hcoeff_sum : ∀ (s : Finset (Fin 32)) (f : Fin 32 → R[X]),
      (∑ i ∈ s, f i).coeff 227 = ∑ i ∈ s, (f i).coeff 227 :=
    fun s f ↦ map_sum (Polynomial.lcoeff R 227) f s
  have hmul227 : ∀ q : R[X], ((X ^ 624 - X ^ 397 : R[X]) * q).coeff 227 = 0 := by
    intro q
    have hfac : (X ^ 624 - X ^ 397 : R[X]) * q = X ^ 397 * ((X ^ 227 - 1) * q) := by ring
    rw [hfac, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega : ¬397 ≤ 227)]
  rw [mt19937MatrixB_eq,
    charpoly_mtMatrixB (w := 32) (n := 624) (m := 397) (r := 31)
      (by decide) (by decide) (by decide) (mt19937ParamA R)]
  rw [show (32 - 31 : ℕ) = 1 by decide, pow_one,
    Nat.sub_eq_of_eq_add (by norm_num : (624 : ℕ) = 623 + 1),
    Nat.sub_eq_of_eq_add (by norm_num : (397 : ℕ) = 396 + 1),
    show (31 - 1 : ℕ) = 30 by decide]
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hmul227, hmul227]
  have hsum2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 32 ↦ 31 ≤ i.val + 1),
      C (mt19937ParamA R i) * (X ^ 624 - X ^ 397 : R[X]) ^ (31 - i.val)).coeff 227 = 0 := by
    rw [hcoeff_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hival : i.val = 30 ∨ i.val = 31 := by omega
    rcases hival with h30 | h31
    · have ha : mt19937ParamA R i = 0 := by
        rw [mt19937ParamA_apply, h30]
        norm_num [Nat.testBit]
      rw [ha, map_zero, zero_mul, Polynomial.coeff_zero]
    · rw [show 31 - i.val = 0 by omega, pow_zero, mul_one, Polynomial.coeff_C,
        ite_eq_right (by omega : (227 : ℕ) ≠ 0)]
  rw [hsum2, sub_zero, sub_zero]

private lemma false_of_reflect_eq_neg {R : Type*} [CommRing R] {P : R[X]}
    (heq : P.reflect 19937 = -P)
    (h1 : P.coeff 19710 = -32) (h2 : P.coeff 227 = 0) (hne : (-32 : R) ≠ 0) : False := by
  have hcoeff := congrArg (fun q : R[X] ↦ q.coeff 227) heq
  have hsub : 19937 - 227 = 19710 := Nat.sub_eq_of_eq_add (by norm_num)
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega : 227 ≤ 19937),
    Polynomial.coeff_neg, hsub, h1, h2, neg_zero] at hcoeff
  exact hne hcoeff

private lemma mt19937_charpoly_reflect_ne_neg {R : Type*} [CommRing R] (hne : (-32 : R) ≠ 0) :
    (mt19937MatrixB R).charpoly.reflect (Fintype.card (Fin (624 * 32 - 31))) ≠
      -(mt19937MatrixB R).charpoly := by
  intro heq
  have hN : 624 * 32 - 31 = 19937 := Nat.sub_eq_of_eq_add (by norm_num)
  have hcard : Fintype.card (Fin (624 * 32 - 31)) = 19937 := (Fintype.card_fin _).trans hN
  rw [hcard] at heq
  exact false_of_reflect_eq_neg heq coeff_charpoly_mt19937_19710 coeff_charpoly_mt19937_227 hne

/-- **Section 3 (`main.tex:200`)**: The Kolmogorov entropy of the 32-bit Mersenne-Twister MT19937
is strictly positive. Proof: because $\det(B_{\mathrm{MT19937}}) = 1$, vanishing entropy would
force every eigenvalue to lie on the unit circle, making the real characteristic polynomial
$\phi_{\mathrm{MT19937}}$ anti-palindromic, contradicting
$[t^{19710}]\phi_{\mathrm{MT19937}} = -32 \neq 0 = -[t^{227}]\phi_{\mathrm{MT19937}}$. -/
theorem kolmogorovEntropy_mt19937_pos :
    0 < kolmogorovEntropy (mt19937MatrixB ℂ) := by
  have hN : 624 * 32 - 31 = 19937 := Nat.sub_eq_of_eq_add (by norm_num)
  have hodd : Odd (Fintype.card (Fin (624 * 32 - 31))) := by
    rw [Fintype.card_fin, hN]
    exact ⟨9968, by norm_num⟩
  have hconj : (mt19937MatrixB ℂ).charpoly.map (starRingEnd ℂ) =
      (mt19937MatrixB ℂ).charpoly := by
    rw [charpoly_map_eq, mt19937MatrixB_map]
  exact kolmogorovEntropy_pos_of_reflect_ne_neg det_mt19937 hodd hconj
    (mt19937_charpoly_reflect_ne_neg (by norm_num))

/-! ### Mersenne-Twister consecutive-word shift property (Section 2, Eq. (2)–(3); Section 3) -/

/-- **Section 2, Eq. (2)–(3) (`eqn:consecutive`, `main.tex:99-132`)**: Under one Mersenne-Twister
row-vector transition $\mathbf{x}_i = \mathbf{x}_{i-1} B^T$, every coordinate at index $j \ge w$
is copied directly from index $j - w$ of the previous state. In word coordinates, this states
$\mathbf{x}_{i,j}^w = \mathbf{x}_{i-1,j+1}^w$ for $j = n - 2, \dots, 1$ and
$\overline{\mathbf{x}}_{i,0}^w = \overline{\mathbf{x}}_{i-1,1}^w$. -/
theorem mtMatrixB_vecMul_shift {R : Type*} [Semiring R] {w n m r : ℕ} (a : Fin w → R)
    (x : Fin (n * w - r) → R) {j : Fin (n * w - r)} (hj : w ≤ j.val) :
    (x ᵥ* mtMatrixB n m r a) j = x ⟨j.val - w, by omega⟩ := by
  rw [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single ⟨j.val - w, by omega⟩]
  · rw [mtMatrixB_apply_col_ge n m r a hj]
    have heq : j.val - w + w = j.val := Nat.sub_add_cancel hj
    simp [heq]
  · intro i _ hi
    rw [mtMatrixB_apply_col_ge n m r a hj]
    have hne : i.val + w ≠ j.val := by
      intro h; exact hi (Fin.ext (by dsimp; omega))
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Section 2, Eq. (2) (`main.tex:99-117`)**: Under one Mersenne-Twister row-vector transition
$\mathbf{x}_i = \mathbf{x}_{i-1} B^T$ (with $1 \le m < n$ and $r \le w$), the newly generated
leading word (coordinates $q < w$) equals the middle word at block $(n - 1 - m)$ plus the twist
block $S$ applied to the trailing $w$ coordinates of $\mathbf{x}_{i-1}$. -/
theorem mtMatrixB_vecMul_head {R : Type*} [Semiring R] {w n m r : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) (hr : r ≤ w) (a : Fin w → R)
    (x : Fin (n * w - r) → R) (q : Fin w) :
    (x ᵥ* mtMatrixB n m r a)
        ⟨q.val, by
          have : 2 * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
          omega⟩ =
      x ⟨(n - 1 - m) * w + q.val, by
          have h1 : (n - 1 - m + 1) * w ≤ (n - 1) * w := Nat.mul_le_mul_right w (by omega)
          have h2 : (n - 1) * w + w = n * w := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          rw [Nat.add_one_mul] at h1
          omega⟩ +
        ∑ p : Fin w,
          x ⟨n * w - r - w + p.val, by
            have : 2 * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
            omega⟩ * mtMatrixS r a p q := by
  have hN : w ≤ n * w - r := by
    have : 2 * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
    omega
  have hm_lt : (n - 1 - m) * w + q.val < n * w - r := by
    have h1 : (n - 1 - m + 1) * w ≤ (n - 1) * w := Nat.mul_le_mul_right w (by omega)
    have h2 : (n - 1) * w + w = n * w := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    rw [Nat.add_one_mul] at h1
    omega
  rw [Matrix.vecMul, dotProduct]
  let idxM : Fin (n * w - r) := ⟨(n - 1 - m) * w + q.val, hm_lt⟩
  have hsplit : ∀ i : Fin (n * w - r),
      x i * mtMatrixB n m r a i ⟨q.val, lt_of_lt_of_le q.isLt hN⟩ =
        (if i = idxM then x i else 0) +
        (if h : n * w - r - w ≤ i.val then
          x i * mtMatrixS r a ⟨i.val - (n * w - r - w), by omega⟩ q
        else 0) := by
    intro i
    by_cases hbot : n * w - r - w ≤ i.val
    · let p : Fin w := ⟨i.val - (n * w - r - w), by omega⟩
      have hi_eq : i.val = n * w - r - w + p.val := by dsimp [p]; omega
      rw [mtMatrixB_apply_bot_left n m r a hi_eq rfl, mul_add]
      have hiff : i.val = (n - 1 - m) * w + q.val ↔ i = idxM := by rw [Fin.ext_iff]
      simp [hbot, hiff, p]
    · have htop : i.val < n * w - r - w := not_le.mp hbot
      rw [mtMatrixB_apply_top_left n m r a htop q.isLt]
      have hiff : i.val = (n - 1 - m) * w + q.val ↔ i = idxM := by rw [Fin.ext_iff]
      simp [hbot, hiff]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · simp [idxM]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (n * w - r) ↦ n * w - r - w ≤ i.val)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (n * w - r) ↦ ¬n * w - r - w ≤ i.val),
        (if h : n * w - r - w ≤ i.val then
          x i * mtMatrixS r a ⟨i.val - (n * w - r - w), by omega⟩ q
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact dite_eq_right hi
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val - (n * w - r - w), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hval := congrArg Fin.val heq
      dsimp at hval
      exact Fin.ext (by omega)
    · intro p _
      refine ⟨⟨n * w - r - w + p.val, by omega⟩, by simp; omega, ?_⟩
      apply Fin.ext; dsimp; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [dite_eq_left hi]
      congr 2
      apply Fin.ext
      dsimp
      omega

/-- **Section 3 (`main.tex:215`)**: After $t$ iterations of the Mersenne-Twister transition
matrix, every coordinate at index $j \ge t w$ equals coordinate $j - t w$ of the initial state. -/
theorem mtMatrixB_vecMul_pow_shift {R : Type*} [Semiring R] {w n m r : ℕ} (a : Fin w → R)
    (x : Fin (n * w - r) → R) :
    ∀ (t : ℕ) {j : Fin (n * w - r)} (_ : t * w ≤ j.val),
      (x ᵥ* (mtMatrixB n m r a) ^ t) j = x ⟨j.val - t * w, by omega⟩
  | 0, j, _ => by simp
  | t + 1, j, hj => by
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    have hjw : w ≤ j.val := by
      have : 1 * w ≤ (t + 1) * w := Nat.mul_le_mul_right w (by omega)
      omega
    rw [mtMatrixB_vecMul_shift a _ hjw]
    have hjt : t * w ≤ j.val - w := by
      rw [Nat.add_one_mul] at hj; omega
    rw [mtMatrixB_vecMul_pow_shift a x t hjt]
    congr 1
    apply Fin.ext
    dsimp
    rw [Nat.add_one_mul]
    omega

/-- **Section 3 (`main.tex:215`)**: Consequence of Equation (3) for $t$-step powers (in
particular $t = n$): for every earlier step $s \le t$ and bit offset $b < w$ with
$(t - s) w + b < nw - r$, the bit at position $(t - s) w + b$ of the $t$-th state
$\mathbf{x}_0 (B^T)^t$ equals bit $b$ of the leading output word at step $s$. -/
theorem mtMatrixB_vecMul_pow_retains_outputs {R : Type*} [Semiring R] {w n m r : ℕ}
    (a : Fin w → R) (x : Fin (n * w - r) → R) {s t : ℕ} (hst : s ≤ t) {b : ℕ}
    (hb : (t - s) * w + b < n * w - r) :
    (x ᵥ* (mtMatrixB n m r a) ^ t) ⟨(t - s) * w + b, hb⟩ =
      (x ᵥ* (mtMatrixB n m r a) ^ s) ⟨b, by omega⟩ := by
  have hpow : (mtMatrixB n m r a) ^ t =
      (mtMatrixB n m r a) ^ s * (mtMatrixB n m r a) ^ (t - s) := by
    rw [← pow_add, Nat.add_sub_of_le hst]
  rw [hpow, ← Matrix.vecMul_vecMul, mtMatrixB_vecMul_pow_shift a _ (t - s) (by dsimp; omega)]
  congr 1
  apply Fin.ext
  simp

/-! ### Standard-basis recovery of transition matrices (Section 2, Algorithms 1–2) -/

/-- **Section 2 (`main.tex:139`, Algorithms 1–2)**: Applying a row-vector linear transition map
$v \mapsto v M$ to the $i$-th standard basis vector `Pi.single i 1` recovers the $i$-th row of
$M$. Together with `F2LinearGenerator.stateSeq_one_single`, this justifies Algorithms 1 and 2
(`alg:state`, `alg:state_well`). -/
theorem recover_matrix_row_from_basis {R : Type*} [Semiring R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    (Pi.single i (1 : R) ᵥ* M) j = M i j := by
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Concrete instantiation of the `F2LinearGenerator` framework on the 32-bit Mersenne-Twister
MT19937 ($k = 624 \cdot 32 - 31 = 19937$, $w = 32$), with transition matrix
`(mt19937MatrixB (ZMod 2))ᵀ` and untempered first-word output projection (`main.tex:85-128`). -/
def mt19937Generator : F2LinearGenerator (624 * 32 - 31) 32 where
  transition := (mt19937MatrixB (ZMod 2))ᵀ
  output := Matrix.of fun j i ↦ if j.val = i.val then 1 else 0

/-- One state transition of `mt19937Generator` agrees with row-vector multiplication by
`mt19937MatrixB (ZMod 2)` (Eq. (2), `main.tex:99`). -/
theorem mt19937Generator_stateSeq_succ (x₀ : Fin (624 * 32 - 31) → ZMod 2) (t : ℕ) :
    mt19937Generator.stateSeq x₀ (t + 1) =
      mt19937Generator.stateSeq x₀ t ᵥ* mt19937MatrixB (ZMod 2) := by
  rw [F2LinearGenerator.stateSeq_succ]
  exact Matrix.mulVec_transpose (mt19937MatrixB (ZMod 2)) (mt19937Generator.stateSeq x₀ t)

end Papers.arxiv_2101_11350
