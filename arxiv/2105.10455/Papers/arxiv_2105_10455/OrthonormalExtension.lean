module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "An analogue of the relationship
   between SVD and pseudoinverse over double-complex matrices", arXiv:2105.10455,
   https://arxiv.org/abs/2105.10455. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10455.JordanSVD
public import Papers.arxiv_2105_10455.Pseudoinverse

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Section 7 Counterexample, Matrix Square Roots, and Double-Complex Orthonormal Extension

This module formalizes the first part of Section 7
(`\label{relationship-between-the-pseudoinverse-and-the-jordan-svd}`, lines 641–740) of Ran Gutin,
*"An analogue of the relationship between SVD and pseudoinverse over double-complex matrices"*
(`arXiv:2105.10455`).

## Main definitions and results

- `hasJordanSVD_and_not_hasDoublePseudoinverse_upperJordanBlock_two_zero` (Section 7, L641–643):
  $[J, J]$ with $J = J_2(0)$ has a Jordan SVD but no Moore–Penrose pseudoinverse.
- `HasNoNontrivialNilpotentJordanBlocks`,
  `exists_sqrt_mul_with_noNontrivialNilpotentJordanBlocks` (**Lemma 7.1**,
  L645–662): if $M = [A, B]$ has a pseudoinverse, then $\sqrt{AB}$ exists and can be chosen so that
  its Jordan Normal Form has no non-trivially nilpotent Jordan blocks.
- `doubleInner`, `IsDoubleOrthonormalSet`, `doubleGramSchmidt`, `colFamilyMatrix`,
  `nonzero_vector_with_zero_doubleInner` (L718), `mul_ne_one_of_card_lt` (L739),
  `exists_doubleGramSchmidt_doubleInner_eq_one`,
  `eq_sum_doubleInner_smul_of_isDoubleOrthonormalSet`,
  `linearIndependent_and_span_of_isDoubleOrthonormalSet`, `exists_orthonormalBasis_extension`,
  and `exists_isDoubleUnitary_mul_diagonal_eq` (**Lemma 7.2**, L710–740):
  double-complex Gram–Schmidt, extension of any orthonormal set to an orthonormal basis of
  $\mathrm{DoubleComplex}^d$ (linearly independent and spanning), and completion of partial
  unitary matrices.
-/

public section

namespace Papers.arxiv_2105_10455

open Matrix QuadraticAlgebra
open scoped Polynomial

/-! ### Section 7 counterexample (L641–643) and Lemma 7.1 (`\label{square-root}`, L645–662) -/

/-- For a $d \times d$ complex matrix $J$, `HasNoNontrivialNilpotentJordanBlocks J` means that $J$
is a complex Jordan matrix `Matrix.jordanNormalMatrix r μ hsum` ($r_i > 0$) in which every Jordan
block has either nonzero eigenvalue $\mu_i \neq 0$ or size $r_i = 1$ (Section 7, L639 & L645). -/
def HasNoNontrivialNilpotentJordanBlocks {d : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d),
    (∀ i, 0 < r i) ∧ (∀ i, μ i ≠ 0 ∨ r i = 1) ∧ J = Matrix.jordanNormalMatrix r μ hsum

theorem hasNoNontrivialNilpotentJordanBlocks_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℂ) :
    HasNoNontrivialNilpotentJordanBlocks J =
      ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d),
        (∀ i, 0 < r i) ∧ (∀ i, μ i ≠ 0 ∨ r i = 1) ∧
          J = Matrix.jordanNormalMatrix r μ hsum := by rfl

@[simp]
theorem hasNoNontrivialNilpotentJordanBlocks_iff {d : ℕ} {J : Matrix (Fin d) (Fin d) ℂ} :
    HasNoNontrivialNilpotentJordanBlocks J ↔
      ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d),
        (∀ i, 0 < r i) ∧ (∀ i, μ i ≠ 0 ∨ r i = 1) ∧
          J = Matrix.jordanNormalMatrix r μ hsum := Iff.rfl

/-- Every matrix satisfying `HasNoNontrivialNilpotentJordanBlocks` is a complex Jordan matrix. -/
theorem HasNoNontrivialNilpotentJordanBlocks.isComplexJordanMatrix {d : ℕ}
    {J : Matrix (Fin d) (Fin d) ℂ} (hJ : HasNoNontrivialNilpotentJordanBlocks J) :
    IsComplexJordanMatrix J := by
  rcases hJ with ⟨p, r, μ, hsum, hr, _, hJ⟩
  exact isComplexJordanMatrix_iff.mpr ⟨p, r, μ, hsum, hr, hJ⟩

private theorem ker_mul_sq_eq_ker_mul_of_hasDoublePseudoinverse {K n : Type*}
    [Field K] [NeZero (2 : K)] [Fintype n] [DecidableEq n]
    {A B : Matrix n n K} (h : HasDoublePseudoinverse (doubleMatrix A B)) :
    LinearMap.ker (((A * B) ^ 2).mulVecLin) = LinearMap.ker (A * B).mulVecLin := by
  have hFwd := matchesForwardDiagram_iff.mp (matchesForwardDiagram_of_range_eq
    (range_mul_left_eq_of_hasDoublePseudoinverse h) (rank_eq_of_hasDoublePseudoinverse h)
    (range_mul_right_eq_of_hasDoublePseudoinverse h))
  ext x; simp only [LinearMap.mem_ker, sq, mulVecLin_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [← mulVec_mulVec, hx, mulVec_zero]⟩
  have hyA : (A * B) *ᵥ x ∈ LinearMap.range A.mulVecLin := ⟨B *ᵥ x, by simp [mulVec_mulVec]⟩
  have hBy_ker : B *ᵥ ((A * B) *ᵥ x) ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec]; exact hx
  have hBy0 : B *ᵥ ((A * B) *ᵥ x) = 0 :=
    Submodule.disjoint_def.mp hFwd.1.1 _ ⟨(A * B) *ᵥ x, rfl⟩ hBy_ker
  exact Submodule.disjoint_def.mp hFwd.2.1.1 _ hyA hBy0

/-- If $m \ge 2$, the nilpotent Jordan block $J = J_m(0)$ of size $m \times m$ with eigenvalue $0$
is such that $[J, J]$ does not have a Moore–Penrose pseudoinverse (Section 7, L641–643 & L780). -/
theorem not_hasDoublePseudoinverse_doubleMatrix_upperJordanBlock_zero {m : ℕ} (hm : 2 ≤ m) :
    ¬ HasDoublePseudoinverse
      (doubleMatrix (Matrix.upperJordanBlock m (0 : ℂ)) (Matrix.upperJordanBlock m (0 : ℂ))) := by
  intro h
  let J := Matrix.upperJordanBlock m (0 : ℂ)
  have hFwd := matchesForwardDiagram_iff.mp (matchesForwardDiagram_of_range_eq
    (range_mul_left_eq_of_hasDoublePseudoinverse h) (rank_eq_of_hasDoublePseudoinverse h)
    (range_mul_right_eq_of_hasDoublePseudoinverse h))
  have hker : LinearMap.ker ((J ^ 2).mulVecLin) = LinearMap.ker J.mulVecLin := by
    ext x; simp only [LinearMap.mem_ker, sq, mulVecLin_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [← mulVec_mulVec, hx, mulVec_zero]⟩
    rw [← mulVec_mulVec] at hx
    exact Submodule.disjoint_def.mp hFwd.1.1 _ ⟨x, rfl⟩ hx
  have h1 := Matrix.finrank_ker_upperJordanBlock_sub_pow m (0 : ℂ) (0 : ℂ) 1
  have h2 := Matrix.finrank_ker_upperJordanBlock_sub_pow m (0 : ℂ) (0 : ℂ) 2
  rw [_root_.map_zero, sub_zero, pow_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h1
  rw [_root_.map_zero, sub_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hker, h1] at h2
  omega

/-- **Section 7 counterexample (L641–643)**: For $J = J_2(0)$, the double-complex matrix $[J, J]$
has a Jordan SVD (`HasJordanSVD`) but does not have a Moore–Penrose pseudoinverse
(`¬ HasDoublePseudoinverse`). -/
theorem hasJordanSVD_and_not_hasDoublePseudoinverse_upperJordanBlock_two_zero :
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.upperJordanBlock 2 0
    HasJordanSVD (doubleMatrix J J) ∧ ¬ HasDoublePseudoinverse (doubleMatrix J J) :=
  ⟨hasJordanSVD_doubleMatrix_self _,
    not_hasDoublePseudoinverse_doubleMatrix_upperJordanBlock_zero (by decide)⟩

private theorem upperJordanBlock_eq_zero_of_eq_one {R : Type*} [Semiring R] {r : ℕ} (hr : r = 1) :
    Matrix.upperJordanBlock r (0 : R) = 0 := by
  subst hr; refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
  simp [Matrix.upperJordanBlock_apply]

private theorem isSimilar_upperJordanBlock_sq_of_ne_zero_or_eq_one {r : ℕ} {μ : ℂ}
    (h : μ ≠ 0 ∨ r = 1) :
    Matrix.IsSimilar ((Matrix.upperJordanBlock r μ) ^ 2) (Matrix.upperJordanBlock r (μ ^ 2)) := by
  by_cases hμ : μ ≠ 0
  · let p : ℂ[X] := Polynomial.X ^ 2
    have haeval : Polynomial.aeval (Matrix.upperJordanBlock r μ) p =
        (Matrix.upperJordanBlock r μ) ^ 2 := by simp [p]
    have htri : ((Matrix.upperJordanBlock r μ) ^ 2).IsUpperTriangular :=
      haeval ▸ Matrix.aeval_upperJordanBlock_isUpperTriangular r μ p
    have hdiag (k : Fin r) : ((Matrix.upperJordanBlock r μ) ^ 2) k k = μ ^ 2 := by
      rw [← haeval, Matrix.aeval_upperJordanBlock_diag]; simp [p]
    have hsuper (k l : Fin r) (hkl : (l : ℕ) = (k : ℕ) + 1) :
        ((Matrix.upperJordanBlock r μ) ^ 2) k l = 2 * μ := by
      rw [← haeval, Matrix.aeval_upperJordanBlock_superdiag r μ p hkl]
      simp [p, Polynomial.derivative_pow]
    exact Matrix.isSimilar_upperJordanBlock_of_superdiag_ne_zero
      ((Matrix.upperJordanBlock r μ) ^ 2) htri (μ ^ 2) (2 * μ) hdiag hsuper
      (mul_ne_zero two_ne_zero hμ)
  · push Not at hμ
    rcases h with hne | hr1
    · exact absurd hμ hne
    · subst hμ; rw [zero_pow (by decide), upperJordanBlock_eq_zero_of_eq_one hr1, sq, zero_mul]

/-- **Lemma 7.1 (`\label{square-root}`, L645–662)**: If $M = [A, B]$ has a Moore–Penrose
pseudoinverse, then $\sqrt{AB}$ exists ($R^2 = AB$), and $R$ can be chosen so that its Jordan
Normal Form $J$ ($R = P J P^{-1}$) has no non-trivially nilpotent Jordan blocks. -/
theorem exists_sqrt_mul_with_noNontrivialNilpotentJordanBlocks {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (h : HasDoublePseudoinverse (doubleMatrix A B)) :
    ∃ R P J : Matrix (Fin d) (Fin d) ℂ,
      R ^ 2 = A * B ∧ IsUnit P ∧ HasNoNontrivialNilpotentJordanBlocks J ∧ R = P * J * P⁻¹ := by
  obtain ⟨p, r, lam, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix (A * B)
  have hker_eq := ker_mul_sq_eq_ker_mul_of_hasDoublePseudoinverse h
  have hsim1 := hsim.finrank_ker_sub_pow_eq 0 1
  have hsim2 := hsim.finrank_ker_sub_pow_eq 0 2
  have hJ1 := Matrix.finrank_ker_jordanNormalMatrix_sub_pow r lam hsum 0 1
  have hJ2 := Matrix.finrank_ker_jordanNormalMatrix_sub_pow r lam hsum 0 2
  rw [_root_.map_zero, sub_zero, pow_one, sub_zero, pow_one] at hsim1
  rw [_root_.map_zero, sub_zero, sub_zero] at hsim2
  rw [_root_.map_zero, sub_zero, pow_one] at hJ1
  rw [_root_.map_zero, sub_zero] at hJ2
  have hsum_eq : (∑ i with lam i = 0, min 2 (r i)) = ∑ i with lam i = 0, min 1 (r i) := by
    rw [← hJ2, ← hsim2, hker_eq, hsim1, hJ1]
  have hmin_eq : ∀ i ∈ Finset.univ.filter (fun i : Fin p ↦ lam i = 0),
      min 2 (r i) = min 1 (r i) := by
    have hle : ∀ i ∈ Finset.univ.filter (fun i : Fin p ↦ lam i = 0),
        min 1 (r i) ≤ min 2 (r i) := fun i _ ↦ by omega
    exact fun i hi ↦ ((Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq.symm i hi).symm
  choose μ hμ using fun i : Fin p ↦ IsAlgClosed.exists_pow_nat_eq (lam i) (by decide : 0 < 2)
  have hμ_or (i : Fin p) : μ i ≠ 0 ∨ r i = 1 := by
    by_cases h0 : lam i = 0
    · have hm := hmin_eq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
      have hri := hr i; exact Or.inr (by omega)
    · exact Or.inl fun hμ0 ↦ h0 (by rw [← hμ i, hμ0, zero_pow (by decide)])
  let J : Matrix (Fin d) (Fin d) ℂ := Matrix.jordanNormalMatrix r μ hsum
  have hJ_sq_sim : Matrix.IsSimilar (J ^ 2) (Matrix.jordanNormalMatrix r lam hsum) := by
    change Matrix.IsSimilar
      ((Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.upperJordanBlock (r i) (μ i))) ^ 2)
      (Matrix.sigmaBlockDiag r hsum (fun i ↦ Matrix.upperJordanBlock (r i) (lam i)))
    rw [← Matrix.sigmaBlockDiag_pow]
    exact Matrix.isSimilar_sigmaBlockDiag r hsum fun i ↦
      hμ i ▸ isSimilar_upperJordanBlock_sq_of_ne_zero_or_eq_one (hμ_or i)
  obtain ⟨P, hP, hAB⟩ := (isSimilar_iff_exists_isUnit_conj (A * B) (J ^ 2)).mp
    (hJ_sq_sim.trans hsim.symm)
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  refine ⟨P * J * P⁻¹, P, J, ?_, hP, ⟨p, r, μ, hsum, hr, hμ_or, rfl⟩, rfl⟩
  calc (P * J * P⁻¹) ^ 2 = P * J * (P⁻¹ * P) * J * P⁻¹ := by rw [sq]; simp only [Matrix.mul_assoc]
    _ = P * J ^ 2 * P⁻¹ := by
      rw [P.nonsing_inv_mul hPdet, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]
    _ = A * B := hAB.symm

/-! ### Lemma 7.2 (`\label{orthonormal}`, L710–740): Double-complex Gram–Schmidt and completion -/

/-- The double-complex inner product $\langle u, v \rangle = \sum_{k=1}^d u_k^* v_k$ on
$\mathrm{DoubleComplex}^d$ (Section 7, L671 & L722–727). -/
def doubleInner {d : ℕ} (u v : Fin d → DoubleComplex) : DoubleComplex :=
  ∑ k : Fin d, star (u k) * v k

theorem doubleInner_def {d : ℕ} (u v : Fin d → DoubleComplex) :
    doubleInner u v = ∑ k : Fin d, star (u k) * v k := by rfl

/-- Explicit nonzero vector $(1, j)^T \in \mathrm{DoubleComplex}^2$ with zero square norm
$\langle (1, j)^T, (1, j)^T \rangle = 0$ (Section 7, L718). -/
theorem nonzero_vector_with_zero_doubleInner :
    let v : Fin 2 → DoubleComplex := ![1, splitUnitJ]
    v ≠ 0 ∧ doubleInner v v = 0 := by
  intro v
  refine ⟨fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
  rw [doubleInner, Fin.sum_univ_two]
  simp [v]

/-- An indexed family $u : \iota \to \mathrm{DoubleComplex}^d$ of $d$-dimensional double-complex
vectors is orthonormal if $\langle u_i, u_j \rangle = \delta_{ij}$ for all $i, j \in \iota$
(Section 7, L712). -/
def IsDoubleOrthonormalSet {d : ℕ} {ι : Type*} [DecidableEq ι]
    (u : ι → (Fin d → DoubleComplex)) : Prop :=
  ∀ i j : ι, doubleInner (u i) (u j) = if i = j then 1 else 0

theorem isDoubleOrthonormalSet_def {d : ℕ} {ι : Type*} [DecidableEq ι]
    (u : ι → (Fin d → DoubleComplex)) :
    IsDoubleOrthonormalSet u =
      (∀ i j : ι, doubleInner (u i) (u j) = if i = j then 1 else 0) := by rfl

@[simp]
theorem isDoubleOrthonormalSet_iff {d : ℕ} {ι : Type*} [DecidableEq ι]
    {u : ι → (Fin d → DoubleComplex)} :
    IsDoubleOrthonormalSet u ↔
      ∀ i j : ι, doubleInner (u i) (u j) = if i = j then 1 else 0 := Iff.rfl

/-- The Gram–Schmidt orthogonalization step $w' = w - \sum_{i} \langle u_i, w \rangle u_i$ over
$\mathrm{DoubleComplex}^d$ (Section 7, L671, L693 & L722). -/
def doubleGramSchmidt {d : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → (Fin d → DoubleComplex)) (w : Fin d → DoubleComplex) : Fin d → DoubleComplex :=
  w - ∑ i : ι, doubleInner (u i) w • u i

theorem doubleGramSchmidt_def {d : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → (Fin d → DoubleComplex)) (w : Fin d → DoubleComplex) :
    doubleGramSchmidt u w = w - ∑ i : ι, doubleInner (u i) w • u i := by rfl

@[simp]
theorem doubleGramSchmidt_apply {d : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → (Fin d → DoubleComplex)) (w : Fin d → DoubleComplex) (k : Fin d) :
    doubleGramSchmidt u w k = w k - ∑ i : ι, doubleInner (u i) w * u i k := by
  simp [doubleGramSchmidt, Finset.sum_apply, smul_eq_mul]

/-- The matrix of columns of a family $u : \iota \to \mathrm{DoubleComplex}^d$, with entry
$U_{k, i} = u_i(k)$. -/
def colFamilyMatrix {d : ℕ} {ι : Type*} (u : ι → (Fin d → DoubleComplex)) :
    Matrix (Fin d) ι DoubleComplex :=
  Matrix.of fun k i ↦ u i k

theorem colFamilyMatrix_def {d : ℕ} {ι : Type*} (u : ι → (Fin d → DoubleComplex)) :
    colFamilyMatrix u = Matrix.of fun k i ↦ u i k := by rfl

@[simp]
theorem colFamilyMatrix_apply {d : ℕ} {ι : Type*}
    (u : ι → (Fin d → DoubleComplex)) (k : Fin d) (i : ι) :
    colFamilyMatrix u k i = u i k := by rfl

/-- A family $u : \iota \to \mathrm{DoubleComplex}^d$ is orthonormal if and only if its column
matrix $U$ satisfies $U^* U = I_\iota$. -/
theorem isDoubleOrthonormalSet_iff_conjTranspose_mul_self {d : ℕ} {ι : Type*}
    [DecidableEq ι] (u : ι → (Fin d → DoubleComplex)) :
    IsDoubleOrthonormalSet u ↔ (colFamilyMatrix u)ᴴ * colFamilyMatrix u = 1 := by
  rw [isDoubleOrthonormalSet_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply]; rfl

/-- A $d$-tuple of vectors $u : \mathrm{Fin}\,d \to \mathrm{DoubleComplex}^d$ is an orthonormal
basis if and only if its column matrix is double-unitary. -/
theorem isDoubleOrthonormalSet_iff_isDoubleUnitary {d : ℕ}
    (u : Fin d → (Fin d → DoubleComplex)) :
    IsDoubleOrthonormalSet u ↔ IsDoubleUnitary (colFamilyMatrix u) :=
  (isDoubleOrthonormalSet_iff_conjTranspose_mul_self u).trans isDoubleUnitary_iff.symm

/-- Every orthonormal $d$-tuple $u : \mathrm{Fin}\,d \to \mathrm{DoubleComplex}^d$ expands every
vector $x \in \mathrm{DoubleComplex}^d$ as $x = \sum_{i=1}^d \langle u_i, x \rangle u_i$. -/
theorem eq_sum_doubleInner_smul_of_isDoubleOrthonormalSet {d : ℕ}
    {u : Fin d → (Fin d → DoubleComplex)} (hu : IsDoubleOrthonormalSet u)
    (x : Fin d → DoubleComplex) :
    x = ∑ i : Fin d, doubleInner (u i) x • u i := by
  have hunit : IsDoubleUnitary (colFamilyMatrix u) :=
    (isDoubleOrthonormalSet_iff_isDoubleUnitary u).mp hu
  have hUUh : colFamilyMatrix u * (colFamilyMatrix u)ᴴ = 1 := hunit.mul_conjTranspose_self
  have hx : (colFamilyMatrix u * (colFamilyMatrix u)ᴴ) *ᵥ x = x := by rw [hUUh, Matrix.one_mulVec]
  funext k
  have hxk := (congrFun hx k).symm
  rw [← Matrix.mulVec_mulVec] at hxk
  rw [hxk, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, colFamilyMatrix_apply, mul_comm]
  rfl

/-- Every orthonormal $d$-tuple $u : \mathrm{Fin}\,d \to \mathrm{DoubleComplex}^d$ is a basis
of the free $\mathrm{DoubleComplex}$-module $\mathrm{DoubleComplex}^d$: it is linearly independent
over $\mathrm{DoubleComplex}$ and spans the entire space (Section 7, L712). -/
theorem linearIndependent_and_span_of_isDoubleOrthonormalSet {d : ℕ}
    {u : Fin d → (Fin d → DoubleComplex)} (hu : IsDoubleOrthonormalSet u) :
    LinearIndependent DoubleComplex u ∧ Submodule.span DoubleComplex (Set.range u) = ⊤ := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hinner : doubleInner (u i) (∑ j : Fin d, c j • u j) = 0 := by
      rw [hc]; simp [doubleInner]
    have hexpand : doubleInner (u i) (∑ j : Fin d, c j • u j) =
        ∑ j : Fin d, c j * doubleInner (u i) (u j) := by
      simp only [doubleInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexpand] at hinner
    simp_rw [hu i] at hinner
    simpa using hinner
  · rw [eq_top_iff]
    intro x _
    rw [eq_sum_doubleInner_smul_of_isDoubleOrthonormalSet hu x]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- In terms of the column matrix $U = \mathrm{colFamilyMatrix}\,u$, the Gram–Schmidt step is
$w' = (I_d - U U^*) w$. -/
theorem doubleGramSchmidt_eq_one_sub_mul_conjTranspose_mulVec {d : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → (Fin d → DoubleComplex)) (w : Fin d → DoubleComplex) :
    doubleGramSchmidt u w = (1 - colFamilyMatrix u * (colFamilyMatrix u)ᴴ) *ᵥ w := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  funext k; rw [doubleGramSchmidt_apply, Pi.sub_apply]
  exact congrArg (w k - ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm (doubleInner (u i) w) (u i k))

/-- **Rank inequality in the proof of Lemma 7.2 (L739)**: If
$U_1 \in M_{d \times \iota}(\mathbb{C})$ and $U_2 \in M_{\iota \times d}(\mathbb{C})$ with
$|\iota| < d$, then $U_1 U_2 \neq I_d$ (and equivalently $(U^{(2)})^T U^{(1)} \neq I_d$). -/
theorem mul_ne_one_of_card_lt {K : Type*} [Field K] {d : ℕ} {ι : Type*} [Fintype ι]
    (U₁ : Matrix (Fin d) ι K) (U₂ : Matrix ι (Fin d) K) (hcard : Fintype.card ι < d) :
    U₁ * U₂ ≠ 1 := by
  intro h
  have h1 : (1 : Matrix (Fin d) (Fin d) K).rank = d := by simp
  have h2 : (U₁ * U₂).rank ≤ U₂.rank := Matrix.rank_mul_le_right U₁ U₂
  have h3 : U₂.rank ≤ Fintype.card ι := by
    simpa [Matrix.rank] using Submodule.finrank_le (LinearMap.range U₂.mulVecLin)
  rw [h, h1] at h2; omega

/-- If $u : \iota \to \mathrm{DoubleComplex}^d$ is orthonormal, then the Gram–Schmidt vector
$w' = \mathrm{doubleGramSchmidt}\,u\,w$ is orthogonal to every $u_i$, and its double-complex
self-inner product satisfies $\langle w', w' \rangle = \langle w, w' \rangle$ (L724–726). -/
theorem doubleInner_doubleGramSchmidt_of_isDoubleOrthonormalSet {d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {u : ι → (Fin d → DoubleComplex)}
    (hu : IsDoubleOrthonormalSet u) (w : Fin d → DoubleComplex) :
    (∀ i : ι, doubleInner (u i) (doubleGramSchmidt u w) = 0) ∧
      (∀ i : ι, doubleInner (doubleGramSchmidt u w) (u i) = 0) ∧
      doubleInner (doubleGramSchmidt u w) (doubleGramSchmidt u w) =
        doubleInner w (doubleGramSchmidt u w) := by
  let U := colFamilyMatrix u
  have hUU : Uᴴ * U = 1 := (isDoubleOrthonormalSet_iff_conjTranspose_mul_self u).mp hu
  have hUP : Uᴴ * (1 - U * Uᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUU, Matrix.one_mul, sub_self]
  have hGS : doubleGramSchmidt u w = (1 - U * Uᴴ) *ᵥ w :=
    doubleGramSchmidt_eq_one_sub_mul_conjTranspose_mulVec u w
  have hleft (i : ι) : doubleInner (u i) (doubleGramSchmidt u w) = 0 := by
    have hi : doubleInner (u i) (doubleGramSchmidt u w) = (Uᴴ *ᵥ doubleGramSchmidt u w) i := rfl
    rw [hi, hGS, Matrix.mulVec_mulVec, hUP, Matrix.zero_mulVec, Pi.zero_apply]
  have hstar_inner (x y : Fin d → DoubleComplex) : star (doubleInner x y) = doubleInner y x := by
    simp only [doubleInner, star_sum, star_mul, star_star, mul_comm]
  have hright (i : ι) : doubleInner (doubleGramSchmidt u w) (u i) = 0 := by
    rw [← hstar_inner, hleft i, star_zero]
  refine ⟨hleft, hright, ?_⟩
  have hsub (k : Fin d) :
      star (doubleGramSchmidt u w k) * doubleGramSchmidt u w k =
        star (w k) * doubleGramSchmidt u w k -
          ∑ i : ι, star (doubleInner (u i) w) * (star (u i k) * doubleGramSchmidt u w k) := by
    conv_lhs => arg 1; rw [doubleGramSchmidt_apply]
    rw [star_sub, sub_mul, star_sum, Finset.sum_mul]
    refine congrArg (star (w k) * doubleGramSchmidt u w k - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [star_mul, mul_assoc, mul_left_comm]
  rw [doubleInner, doubleInner]; simp_rw [hsub]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  have hzero : ∑ i : ι, star (doubleInner (u i) w) *
      (∑ k : Fin d, star (u i k) * doubleGramSchmidt u w k) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      change _ * doubleInner (u i) (doubleGramSchmidt u w) = 0; rw [hleft i, mul_zero]
  rw [hzero, sub_zero]

/-- **Core algebraic-geometry step of Lemma 7.2 (L720–739)**: If $u : \iota \to
\mathrm{DoubleComplex}^d$ is an orthonormal set with $|\iota| < d$, there exists a vector
$w \in \mathrm{DoubleComplex}^d$ such that the Gram–Schmidt residual
$w' = \mathrm{doubleGramSchmidt}\,u\,w$ satisfies $\langle w', w' \rangle = 1$ (and in particular
`IsUnit (doubleInner (doubleGramSchmidt u w) (doubleGramSchmidt u w))`). -/
theorem exists_doubleGramSchmidt_doubleInner_eq_one {d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {u : ι → (Fin d → DoubleComplex)}
    (hu : IsDoubleOrthonormalSet u) (hcard : Fintype.card ι < d) :
    ∃ w : Fin d → DoubleComplex,
      doubleInner (doubleGramSchmidt u w) (doubleGramSchmidt u w) = 1 ∧
        IsUnit (doubleInner (doubleGramSchmidt u w) (doubleGramSchmidt u w)) := by
  let U := colFamilyMatrix u
  let A₁ : Matrix (Fin d) ι ℂ := fstMat U; let B₁ : Matrix ι (Fin d) ℂ := sndMat U
  let P : Matrix (Fin d) (Fin d) ℂ := 1 - A₁ * B₁
  have hP_ne : P ≠ 0 := sub_ne_zero.mpr (mul_ne_one_of_card_lt A₁ B₁ hcard).symm
  have hex : ∃ j₀ k₀ : Fin d, P j₀ k₀ ≠ 0 := by
    by_contra! hall; exact hP_ne (Matrix.ext fun j k ↦ hall j k)
  rcases hex with ⟨j₀, k₀, hjk⟩
  let w₁ : Fin d → ℂ := Pi.single j₀ 1; let w₂ : Fin d → ℂ := Pi.single k₀ (P j₀ k₀)⁻¹
  let w : Fin d → DoubleComplex :=
    fun k ↦ SplitComplex.toNullCoordsFieldAlgEquiv.symm (w₁ k, w₂ k)
  have hw1 : doubleInner (doubleGramSchmidt u w) (doubleGramSchmidt u w) = 1 := by
    rw [(doubleInner_doubleGramSchmidt_of_isDoubleOrthonormalSet hu w).2.2]
    have hP_double : 1 - U * Uᴴ = doubleMatrix P P := by
      have hU : doubleMatrix A₁ B₁ = U := doubleMatrix_fstMat_sndMat U
      rw [← doubleMatrix_one, ← hU, doubleMatrix_conjTranspose, doubleMatrix_mul, doubleMatrix_sub]
    rw [doubleGramSchmidt_eq_one_sub_mul_conjTranspose_mulVec, hP_double]
    apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
    rw [doubleInner, map_sum, map_one]
    simp_rw [map_mul, SplitComplex.toNullCoordsFieldAlgEquiv_star, w, AlgEquiv.apply_symm_apply,
      Prod.swap_prod_mk, toNullCoordsFieldAlgEquiv_doubleMatrix_mulVec]
    have hPw₁ : (Pᵀ *ᵥ w₁) k₀ = P j₀ k₀ := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
      · simp [w₁]
      · intro b _ hb; simp [w₁, hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
    have hPw₂ : (P *ᵥ w₂) j₀ = 1 := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k₀]
      · simp [w₂, mul_inv_cancel₀ hjk]
      · intro b _ hb; simp [w₂, hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ k₀))
    have hdot₁ : ∑ k : Fin d, w₂ k * (Pᵀ *ᵥ w₁) k = 1 := by
      rw [Finset.sum_eq_single k₀]
      · simp [w₂, hPw₁, inv_mul_cancel₀ hjk]
      · intro b _ hb; simp [w₂, hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ k₀))
    have hdot₂ : ∑ k : Fin d, w₁ k * (P *ᵥ w₂) k = 1 := by
      rw [Finset.sum_eq_single j₀]
      · simp [w₁, hPw₂]
      · intro b _ hb; simp [w₁, hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
    ext <;> [simpa only [Prod.fst_sum, Prod.mk_mul_mk, Prod.fst_one] using hdot₁;
      simpa only [Prod.snd_sum, Prod.mk_mul_mk, Prod.snd_one] using hdot₂]
  exact ⟨w, hw1, hw1 ▸ isUnit_one⟩

private theorem exists_orthonormalSet_snoc {d n : ℕ} {u : Fin n → (Fin d → DoubleComplex)}
    (hu : IsDoubleOrthonormalSet u) (hn : n < d) :
    ∃ v : Fin d → DoubleComplex, IsDoubleOrthonormalSet (Fin.snoc u v) := by
  have hcard : Fintype.card (Fin n) < d := by simpa using hn
  obtain ⟨w, hw1, _⟩ := exists_doubleGramSchmidt_doubleInner_eq_one hu hcard
  have hortho := doubleInner_doubleGramSchmidt_of_isDoubleOrthonormalSet hu w
  refine ⟨doubleGramSchmidt u w, fun i j ↦ ?_⟩
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · simp [Fin.snoc_last, hw1]
  · simp [Fin.snoc_last, Fin.snoc_castSucc, hortho.2.1 j₀, Fin.ne_of_gt (Fin.castSucc_lt_last j₀)]
  · simp [Fin.snoc_castSucc, Fin.snoc_last, hortho.1 i₀, Fin.ne_of_lt (Fin.castSucc_lt_last i₀)]
  · simp [Fin.snoc_castSucc, hu i₀ j₀]

private theorem exists_orthonormalBasis_extension_aux {d : ℕ} :
    ∀ (k n : ℕ) (h : n ≤ d), d - n = k →
      ∀ {u : Fin n → (Fin d → DoubleComplex)}, IsDoubleOrthonormalSet u →
        ∃ u' : Fin d → (Fin d → DoubleComplex),
          IsDoubleOrthonormalSet u' ∧ (∀ i : Fin n, u' (Fin.castLE h i) = u i) ∧
            IsDoubleUnitary (colFamilyMatrix u') := by
  intro k; induction k with
  | zero =>
    intro n h hsub u hu; have hnd : n = d := by omega
    subst hnd; exact ⟨u, hu, fun _ ↦ rfl, (isDoubleOrthonormalSet_iff_isDoubleUnitary u).mp hu⟩
  | succ k ih =>
    intro n h hsub u hu; have hlt : n < d := by omega
    obtain ⟨v, hv⟩ := exists_orthonormalSet_snoc hu hlt
    obtain ⟨u', hu', hcast, hunit⟩ := ih (n + 1) hlt (by omega) hv
    refine ⟨u', hu', fun i ↦ ?_, hunit⟩
    have hle : Fin.castLE h i = Fin.castLE hlt (Fin.castSucc i) := rfl
    rw [hle, hcast (Fin.castSucc i), Fin.snoc_castSucc]

/-- **Lemma 7.2 (`\label{orthonormal}`, L710–740)**: Any orthonormal set
$\{u_1, \dots, u_n\}$ of $d$-dimensional double-complex vectors with $n \le d$ can be extended to
an orthonormal basis $\{u_1, \dots, u_d\}$ of $\mathrm{DoubleComplex}^d$ (linearly independent,
spanning $\mathrm{DoubleComplex}^d$, with double-unitary column matrix). -/
theorem exists_orthonormalBasis_extension {d n : ℕ} (h : n ≤ d)
    {u : Fin n → (Fin d → DoubleComplex)} (hu : IsDoubleOrthonormalSet u) :
    ∃ u' : Fin d → (Fin d → DoubleComplex),
      IsDoubleOrthonormalSet u' ∧ (∀ i : Fin n, u' (Fin.castLE h i) = u i) ∧
        LinearIndependent DoubleComplex u' ∧
        Submodule.span DoubleComplex (Set.range u') = ⊤ ∧
        IsDoubleUnitary (colFamilyMatrix u') := by
  obtain ⟨u', hu', hcast, hunit⟩ := exists_orthonormalBasis_extension_aux (d - n) n h rfl hu
  obtain ⟨hli, hspan⟩ := linearIndependent_and_span_of_isDoubleOrthonormalSet hu'
  exact ⟨u', hu', hcast, hli, hspan, hunit⟩

private theorem doubleMatrix_diagonal_apply {d : ℕ} (e : Fin d → ℂ) (a b : Fin d) :
    doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) a b =
      if a = b then algebraMap ℂ DoubleComplex (e a) else 0 := by
  apply SplitComplex.toNullCoordsFieldAlgEquiv.injective
  rw [toNullCoordsFieldAlgEquiv_doubleMatrix_apply]
  by_cases hab : a = b
  · subst hab; simp [Matrix.diagonal, AlgEquiv.commutes]
  · simp [Matrix.diagonal, hab, Ne.symm hab]

private theorem doubleMatrix_diagonal_eq {d : ℕ} (e : Fin d → ℂ) :
    doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) =
      Matrix.diagonal (fun a ↦ algebraMap ℂ DoubleComplex (e a)) :=
  Matrix.ext fun a b ↦ by rw [doubleMatrix_diagonal_apply, Matrix.diagonal_apply]

private theorem exists_isDoubleUnitary_mul_diagonal_eq_aux {d : ℕ} :
    ∀ (k : ℕ) (U' : Matrix (Fin d) (Fin d) DoubleComplex) (e : Fin d → ℂ),
      (Finset.univ.filter (fun a : Fin d ↦ e a ≠ 1)).card = k → (∀ a, e a = 1 ∨ e a = 0) →
      (U')ᴴ * U' = doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) →
      U' * doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) = U' →
      ∃ U : Matrix (Fin d) (Fin d) DoubleComplex,
        IsDoubleUnitary U ∧ U * doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) = U' := by
  intro k; induction k with
  | zero =>
    intro U' e hcard _ hU'1 hU'2
    have he1 : e = fun _ ↦ 1 := funext fun a ↦ by
      by_contra hne
      exact Finset.card_ne_zero.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩⟩ hcard
    have hdiag1 : doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) = 1 := by
      rw [he1, Matrix.diagonal_one, doubleMatrix_one]
    exact ⟨U', isDoubleUnitary_iff.mpr (hdiag1 ▸ hU'1), hU'2⟩
  | succ k ih =>
    intro U' e hcard he hU'1 hU'2
    have hpos : 0 < (Finset.univ.filter (fun a : Fin d ↦ e a ≠ 1)).card := by omega
    obtain ⟨a₀, ha₀_mem⟩ := Finset.card_pos.mp hpos
    have ha₀_ne1 : e a₀ ≠ 1 := (Finset.mem_filter.mp ha₀_mem).2
    have ha₀_eq0 : e a₀ = 0 := (he a₀).resolve_left ha₀_ne1
    let S := {a : Fin d // e a = 1}
    let u : S → (Fin d → DoubleComplex) := fun a r ↦ U' r a.1
    have hu : IsDoubleOrthonormalSet u := fun a b ↦ by
      have hentry := congr_fun (congr_fun hU'1 a.1) b.1
      change doubleInner (u a) (u b) =
        doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) a.1 b.1 at hentry
      rw [hentry, doubleMatrix_diagonal_apply]
      by_cases hab : a = b
      · subst hab; simp [a.2]
      · have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h); simp [hab, hab']
    have hS_lt : Fintype.card S < d := by
      have hlt : (Finset.univ.filter (fun a : Fin d ↦ e a = 1)).card <
          (Finset.univ : Finset (Fin d)).card :=
        Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦
          ha₀_ne1 (Finset.mem_filter.mp (hsub (Finset.mem_univ a₀))).2⟩
      simpa [S, Fintype.card_subtype] using hlt
    obtain ⟨w, hw1, _⟩ := exists_doubleGramSchmidt_doubleInner_eq_one hu hS_lt
    have hortho := doubleInner_doubleGramSchmidt_of_isDoubleOrthonormalSet hu w
    let v : Fin d → DoubleComplex := doubleGramSchmidt u w
    let U₁ : Matrix (Fin d) (Fin d) DoubleComplex :=
      Matrix.of fun r c ↦ if c = a₀ then v r else U' r c
    let e₁ : Fin d → ℂ := Function.update e a₀ 1
    have he₁ (a : Fin d) : e₁ a = 1 ∨ e₁ a = 0 := by
      by_cases ha : a = a₀
      · rw [ha]; exact Or.inl (Function.update_self a₀ 1 e)
      · dsimp [e₁]; rw [Function.update_of_ne ha]; exact he a
    have hcard₁ : (Finset.univ.filter (fun a : Fin d ↦ e₁ a ≠ 1)).card = k := by
      have hfilter : Finset.univ.filter (fun a : Fin d ↦ e₁ a ≠ 1) =
          (Finset.univ.filter (fun a : Fin d ↦ e a ≠ 1)).erase a₀ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, e₁]
        by_cases ha : a = a₀ <;> [ (subst a; simp); simp [ha] ]
      rw [hfilter, Finset.card_erase_of_mem ha₀_mem, hcard, Nat.add_sub_cancel]
    have hU'col0 (c : Fin d) (hc : e c = 0) (r : Fin d) : U' r c = 0 := by
      have h := congr_fun (congr_fun hU'2 r) c
      rw [doubleMatrix_diagonal_eq, Matrix.mul_diagonal, hc, _root_.map_zero, mul_zero] at h
      exact h.symm
    have hU₁_1 : U₁ᴴ * U₁ = doubleMatrix (Matrix.diagonal e₁) (Matrix.diagonal e₁) := by
      refine Matrix.ext fun a b ↦ ?_
      change doubleInner (fun r ↦ U₁ r a) (fun r ↦ U₁ r b) =
        doubleMatrix (Matrix.diagonal e₁) (Matrix.diagonal e₁) a b
      by_cases ha : a = a₀ <;> by_cases hb : b = a₀
      · subst a b; simpa [U₁, doubleMatrix_diagonal_apply, e₁] using hw1
      · subst a; rw [doubleMatrix_diagonal_apply]
        simp only [U₁, Matrix.of_apply, ↓reduceIte, hb, Ne.symm hb]
        rcases he b with hb1 | hb0
        · exact hortho.2.1 ⟨b, hb1⟩
        · simp [doubleInner, hU'col0 b hb0]
      · subst b; rw [doubleMatrix_diagonal_apply]
        simp only [U₁, Matrix.of_apply, ha, ↓reduceIte]
        rcases he a with ha1 | ha0
        · exact hortho.1 ⟨a, ha1⟩
        · simp [doubleInner, hU'col0 a ha0]
      · simp only [U₁, Matrix.of_apply, ha, hb, ↓reduceIte]
        have horig := congr_fun (congr_fun hU'1 a) b
        change doubleInner (fun r ↦ U' r a) (fun r ↦ U' r b) = _ at horig
        rw [horig, doubleMatrix_diagonal_apply, doubleMatrix_diagonal_apply]; simp [e₁, ha]
    have hU₁_e : U₁ * doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) = U' := by
      refine Matrix.ext fun r c ↦ ?_
      rw [← hU'2, doubleMatrix_diagonal_eq, Matrix.mul_diagonal, Matrix.mul_diagonal]
      by_cases hc : c = a₀ <;> [ (subst c; simp [ha₀_eq0]); simp [U₁, hc] ]
    have hU₁_2 : U₁ * doubleMatrix (Matrix.diagonal e₁) (Matrix.diagonal e₁) = U₁ := by
      refine Matrix.ext fun r c ↦ ?_
      rw [doubleMatrix_diagonal_eq, Matrix.mul_diagonal]
      by_cases hc : c = a₀
      · subst c; simp [e₁]
      · rcases he c with hc1 | hc0 <;>
          [simp [e₁, hc, hc1]; simp [U₁, e₁, hc, hc0, hU'col0 c hc0 r]]
    obtain ⟨U, hU_unit, hU_eq⟩ := ih U₁ e₁ hcard₁ he₁ hU₁_1 hU₁_2
    refine ⟨U, hU_unit, ?_⟩
    have he₁_e : Matrix.diagonal e₁ * Matrix.diagonal e = Matrix.diagonal e := by
      refine Matrix.ext fun a b ↦ ?_
      by_cases hab : a = b
      · subst b; simp only [Matrix.diagonal_apply_eq, Matrix.mul_diagonal]
        by_cases ha : a = a₀
        · subst a; simp [e₁, ha₀_eq0]
        · rcases he a with ha1 | ha0 <;> [simp [e₁, ha, ha1]; simp [e₁, ha, ha0]]
      · simp [Matrix.diagonal_apply_ne _ hab]
    have he_e₁ : Matrix.diagonal e * Matrix.diagonal e₁ = Matrix.diagonal e := by
      rw [Matrix.diagonal_mul_diagonal, ← he₁_e, Matrix.diagonal_mul_diagonal]
      congr 1; funext a; exact mul_comm _ _
    have hmul_diag : doubleMatrix (Matrix.diagonal e₁) (Matrix.diagonal e₁) *
        doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) =
        doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) := by
      rw [doubleMatrix_mul, he₁_e, he_e₁]
    rw [← hmul_diag, ← Matrix.mul_assoc, hU_eq, hU₁_e]

/-- **Column-completion corollary of Lemma 7.2 (used in Theorem 7.6, L802–805 & L808)**:
If $U' \in M_d(\mathrm{DoubleComplex})$ and $e : \mathrm{Fin}\,d \to \mathbb{C}$ with
$e_a \in \{0, 1\}$ satisfy $(U')^* U' = [\mathrm{diag}(e), \mathrm{diag}(e)]$ and
$U' [\mathrm{diag}(e), \mathrm{diag}(e)] = U'$, then there exists a unitary double-complex matrix
$U$ such that $U [\mathrm{diag}(e), \mathrm{diag}(e)] = U'$. -/
theorem exists_isDoubleUnitary_mul_diagonal_eq {d : ℕ}
    (U' : Matrix (Fin d) (Fin d) DoubleComplex) (e : Fin d → ℂ)
    (he : ∀ a, e a = 1 ∨ e a = 0)
    (hU'1 : (U')ᴴ * U' = doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e))
    (hU'2 : U' * doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) = U') :
    ∃ U : Matrix (Fin d) (Fin d) DoubleComplex,
      IsDoubleUnitary U ∧ U * doubleMatrix (Matrix.diagonal e) (Matrix.diagonal e) = U' :=
  exists_isDoubleUnitary_mul_diagonal_eq_aux _ U' e rfl he hU'1 hU'2

end Papers.arxiv_2105_10455
