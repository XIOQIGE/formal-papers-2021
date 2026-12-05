module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Mickelin, Sertac Karaman, "Recovering
   orthogonal tensors under arbitrarily strong, but locally correlated, noise",
   arXiv:2102.09661, https://arxiv.org/abs/2102.09661. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09661.Defs
public import Papers.arxiv_2102_09661.Genericity
public import Papers.arxiv_2102_09661.Step1Sylvester
public import Papers.arxiv_2102_09661.Step1Count
public import Papers.arxiv_2102_09661.Step1CountBounds
public import Papers.arxiv_2102_09661.AlternatingRowBlock
public import Papers.arxiv_2102_09661.AlternatingSolver
public import Papers.arxiv_2102_09661.AlternatingFlops
public import Papers.arxiv_2102_09661.Step3Unique
public import Papers.arxiv_2102_09661.Step4to5

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Main Recovery Theorem and End-to-End 5-Step Pipeline

This module combines Steps 1–5 into the constructive recovery algorithm `recoverTensorFactors` /
`recoverTensor` and formalizes:
1. The explicit matrix system and Moore–Penrose pseudoinverse solver for Step 3 (`step3Solve`).
2. Accounting of the overall operation count `totalRecoveryFlops` at level
   `O(max(n^3, n^2 r^2, n^2 b^2 N))`.
3. Theorem `\ref{thm:main}` (`draft.tex:249-260`, `thm_main`), its specialization to the
   cross-covariance corruption model `\eqref{eq:motivaton_unknown}`
   (`thm_main_noiseModelCorrupted`), non-vacuity at concrete admissible parameters
   (`thm_main_nonvacuous`), and the verified part and sharp rank repair of
   `\eqref{eq:main_bounds}` (`draft.tex:264-269`, `main_bounds_repaired`).
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators Matrix
open Filter

/-! ### Section 1: Distinguished Slices and Constructive Step 1–5 Pipeline -/

/-- Default subset `I = {0, 2, 4} ⊆ Fin 5` (`{1, 3, 5}` in 1-based notation, `draft.tex:463`)
used in Step 3. -/
def step3Slices : Finset (Fin 5) := {0, 2, 4}

theorem step3Slices_card : step3Slices.card = 3 := by decide

theorem zero_mem_step3Slices : (0 : Fin 5) ∈ step3Slices := by decide

theorem two_mem_step3Slices : (2 : Fin 5) ∈ step3Slices := by decide

theorem step3Slices_disjoint (n b : ℕ) :
    ∀ i ∈ step3Slices, ∀ j ∈ step3Slices, i ≠ j →
      Disjoint (intervalSet n (sliceIndex b i.1) (2 * b))
        (intervalSet n (sliceIndex b j.1) (2 * b)) := by
  intro i hi j hj hij
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  rw [mem_intervalSet_iff, natDist_def, sliceIndex_def] at hc1 hc2
  fin_cases i <;> fin_cases j <;> simp_all [step3Slices] <;> omega

theorem step1SliceLt {n b : ℕ} (hn : 8 * b + 5 ≤ n) (i : Fin 5) :
    sliceIndex b i.1 < n := by
  fin_cases i <;> simp only [sliceIndex_def] <;> omega

/-- Extract the `m` distinguished slices `S(·, ·, k_i)` from an observed 3-tensor `S`. -/
def chosenSlices {n : ℕ} (b m : ℕ) (hi_lt : ∀ i : Fin m, sliceIndex b i.1 < n)
    (S : (Fin 3 → Fin n) → ℝ) : Fin m → Matrix (Fin n) (Fin n) ℝ :=
  fun i ↦ tensorSlice S ⟨sliceIndex b i.1, hi_lt i⟩

/-- Step 1–2 normal-equations estimator for the outer rows `outerRowsPart` of each distinguished
slice, equal to the unique global limit of `alternatingRowSweep`. -/
noncomputable def step1OuterEstimate {n : ℕ} (b m : ℕ)
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) : Fin m → Matrix (Fin n) (Fin n) ℝ :=
  varVecToMatrices ((sylvesterGramMatrix b M)⁻¹ *ᵥ sylvesterNormalRhs b M)

/-- Map a Step 3 coordinate vector `x : SecondSylvesterVarIdx n b m I → ℝ` to a family of
inner-row matrices supported on `unknownInnerRowsSubmodule`. -/
def secondVarVecToMatrices {n b m : ℕ} {I : Finset (Fin m)}
    (x : SecondSylvesterVarIdx n b m I → ℝ) (i : Fin m) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if h : i ∈ I ∧ r ∈ intervalSet n (sliceIndex b i.1) (2 * b) ∧
        (r, c) ∈ unknownSliceSupport n b (sliceIndex b i.1)
    then x ⟨(i, r, c), h⟩ else 0

private lemma secondVarVecToMatrices_apply {n b m : ℕ} {I : Finset (Fin m)}
    (x : SecondSylvesterVarIdx n b m I → ℝ) (i : Fin m) (r c : Fin n) :
    secondVarVecToMatrices x i r c =
      if h : i ∈ I ∧ r ∈ intervalSet n (sliceIndex b i.1) (2 * b) ∧
          (r, c) ∈ unknownSliceSupport n b (sliceIndex b i.1)
      then x ⟨(i, r, c), h⟩ else 0 := rfl

/-- Extract Step 3 inner-row coordinates from a family of matrices `X`. -/
def secondMatricesToVarVec {n : ℕ} (b : ℕ) {m : ℕ} (I : Finset (Fin m))
    (X : Fin m → Matrix (Fin n) (Fin n) ℝ) (v : SecondSylvesterVarIdx n b m I) : ℝ :=
  X v.1.1 v.1.2.1 v.1.2.2

/-- Explicit linear system matrix of the Step 3 equations `\eqref{eq:solve_N2nd}` on `I`. -/
def secondSylvesterMatrix {n : ℕ} (b : ℕ) {m : ℕ} (I : Finset (Fin m))
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (SecondSylvesterEqIdx n m I) (SecondSylvesterVarIdx n b m I) ℝ :=
  Matrix.of fun e v ↦
    let i := e.1.1; let j := e.1.2.1; let p := e.1.2.2.1; let q := e.1.2.2.2
    let iv := v.1.1; let r := v.1.2.1; let c := v.1.2.2
    (if iv = j then (if c = q then M i r p else 0) - (if c = p then M i r q else 0) else 0) +
    (if iv = i then (if c = p then M j r q else 0) - (if c = q then M j r p else 0) else 0)

/-- Right-hand side vector of the Step 3 system `\eqref{eq:solve_N2nd}` on `I`. -/
def secondSylvesterRhsVec {n m : ℕ} (I : Finset (Fin m))
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) : SecondSylvesterEqIdx n m I → ℝ :=
  fun e ↦ secondSylvesterRhs (M e.1.1) (M e.1.2.1) e.1.2.2.1 e.1.2.2.2

/-- Constructive Step 3 inner-row estimator via the Moore–Penrose pseudoinverse of
`secondSylvesterMatrix b I M`. -/
noncomputable def step3InnerEstimate {n m : ℕ} (b : ℕ) (I : Finset (Fin m))
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) : Fin m → Matrix (Fin n) (Fin n) ℝ :=
  secondVarVecToMatrices ((secondSylvesterMatrix b I M).pinv *ᵥ secondSylvesterRhsVec I M)

private lemma secondVarVecToMatrices_apply_of_mem {n b m : ℕ} {I : Finset (Fin m)}
    (x : SecondSylvesterVarIdx n b m I → ℝ) (v : SecondSylvesterVarIdx n b m I) :
    secondVarVecToMatrices x v.1.1 v.1.2.1 v.1.2.2 = x v := by
  rw [secondVarVecToMatrices_apply]
  split_ifs
  · rfl
  · exact absurd v.2 (by assumption)

private lemma secondVarVecToMatrices_apply_of_not_mem {n b m : ℕ} {I : Finset (Fin m)}
    (x : SecondSylvesterVarIdx n b m I → ℝ) {i : Fin m} {r c : Fin n}
    (h : ¬ (i ∈ I ∧ r ∈ intervalSet n (sliceIndex b i.1) (2 * b) ∧
      (r, c) ∈ unknownSliceSupport n b (sliceIndex b i.1))) :
    secondVarVecToMatrices x i r c = 0 := by
  rw [secondVarVecToMatrices_apply]
  split_ifs
  rfl

private lemma secondVarVecToMatrices_mem {n b m : ℕ} {I : Finset (Fin m)}
    (x : SecondSylvesterVarIdx n b m I → ℝ) (i : Fin m) :
    secondVarVecToMatrices x i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1) := by
  rw [mem_unknownInnerRowsSubmodule_iff, mem_unknownMatSubmodule_iff]
  refine ⟨fun r c hrc ↦ ?_, fun r hr c ↦ ?_⟩
  · exact secondVarVecToMatrices_apply_of_not_mem x fun h ↦ hrc h.2.2
  · exact secondVarVecToMatrices_apply_of_not_mem x fun h ↦ hr h.2.1

private lemma secondVarVecToMatrices_secondMatricesToVarVec {n : ℕ} (b : ℕ) {m : ℕ}
    {I : Finset (Fin m)} {X : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ i ∈ I, X i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1))
    {i : Fin m} (hi : i ∈ I) :
    secondVarVecToMatrices (secondMatricesToVarVec b I X) i = X i := by
  ext r c
  rw [secondVarVecToMatrices_apply]
  split_ifs with h
  · rfl
  · have hmem := mem_unknownInnerRowsSubmodule_iff.mp (hX i hi)
    by_cases hr : r ∈ intervalSet n (sliceIndex b i.1) (2 * b)
    · exact (mem_unknownMatSubmodule_iff.mp hmem.1 r c fun hc ↦ h ⟨hi, hr, hc⟩).symm
    · exact (hmem.2 r hr c).symm

private lemma sum_secondSylvesterVarIdx_eq {n b m : ℕ} (I : Finset (Fin m))
    (f : Fin m × Fin n × Fin n → ℝ)
    (hf : ∀ (iv : Fin m) (r c : Fin n),
      ¬ (iv ∈ I ∧ r ∈ intervalSet n (sliceIndex b iv.1) (2 * b) ∧
          (r, c) ∈ unknownSliceSupport n b (sliceIndex b iv.1)) →
      f (iv, r, c) = 0) :
    (∑ v : SecondSylvesterVarIdx n b m I, f v.1) =
      ∑ iv : Fin m, ∑ r : Fin n, ∑ c : Fin n, f (iv, r, c) := by
  classical
  let q : Fin m × Fin n × Fin n → Prop := fun u ↦
    u.1 ∈ I ∧ u.2.1 ∈ intervalSet n (sliceIndex b u.1.1) (2 * b) ∧
      (u.2.1, u.2.2) ∈ unknownSliceSupport n b (sliceIndex b u.1.1)
  have hsub : (∑ v : SecondSylvesterVarIdx n b m I, f v.1) =
      ∑ u ∈ Finset.univ.filter q, f u :=
    (Finset.sum_subtype (Finset.univ.filter q) (fun _ ↦ by simp [q]) f).symm
  rw [hsub, Finset.sum_filter]
  have hfilt : (∑ u : Fin m × Fin n × Fin n, if q u then f u else 0) =
      ∑ u : Fin m × Fin n × Fin n, f u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases u with ⟨iv, r, c⟩
    split_ifs with h
    · rfl
    · exact (hf iv r c h).symm
  rw [hfilt, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun iv _ ↦ by rw [Fintype.sum_prod_type]

private lemma secondSylvesterMatrix_mulVec_apply {n b m : ℕ} (I : Finset (Fin m))
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : SecondSylvesterVarIdx n b m I → ℝ)
    (e : SecondSylvesterEqIdx n m I) :
    (secondSylvesterMatrix b I M *ᵥ x) e =
      secondSylvesterPair (M e.1.1) (M e.1.2.1)
        (secondVarVecToMatrices x e.1.1) (secondVarVecToMatrices x e.1.2.1)
        e.1.2.2.1 e.1.2.2.2 := by
  classical
  rcases e with ⟨⟨i, j, p, q⟩, hiI, hjI, hij, hpq⟩
  let f : Fin m × Fin n × Fin n → ℝ := fun u ↦
    (if u.1 = j then
      (if u.2.2 = q then M i u.2.1 p * secondVarVecToMatrices x j u.2.1 q else 0) -
      (if u.2.2 = p then M i u.2.1 q * secondVarVecToMatrices x j u.2.1 p else 0) else 0) +
    (if u.1 = i then
      (if u.2.2 = p then M j u.2.1 q * secondVarVecToMatrices x i u.2.1 p else 0) -
      (if u.2.2 = q then M j u.2.1 p * secondVarVecToMatrices x i u.2.1 q else 0) else 0)
  have hf_val : ∀ v : SecondSylvesterVarIdx n b m I,
      secondSylvesterMatrix b I M ⟨(i, j, p, q), hiI, hjI, hij, hpq⟩ v * x v = f v.1 := by
    rintro ⟨⟨iv, r, c⟩, hivI, hr, hrc⟩
    have hx_eq : secondVarVecToMatrices x iv r c = x ⟨(iv, r, c), hivI, hr, hrc⟩ :=
      secondVarVecToMatrices_apply_of_mem x ⟨(iv, r, c), hivI, hr, hrc⟩
    simp only [f, secondSylvesterMatrix, Matrix.of_apply]
    by_cases hvj : iv = j
    · subst hvj
      have hvi : iv ≠ i := hij.ne'
      simp only [hvi, ↓reduceIte, add_zero]
      by_cases hcq : c = q
      · subst hcq
        have hcp : c ≠ p := hpq.ne'
        simp only [hcp, ↓reduceIte, sub_zero, hx_eq]
      · by_cases hcp : c = p
        · subst hcp
          simp only [hcq, ↓reduceIte, zero_sub, hx_eq]; ring
        · simp [hcq, hcp]
    · by_cases hvi : iv = i
      · subst hvi
        simp only [hvj, ↓reduceIte, zero_add]
        by_cases hcp : c = p
        · subst hcp
          have hcq : c ≠ q := hpq.ne
          simp only [hcq, ↓reduceIte, sub_zero, hx_eq]
        · by_cases hcq : c = q
          · subst hcq
            simp only [hcp, ↓reduceIte, zero_sub, hx_eq]; ring
          · simp [hcp, hcq]
      · simp [hvj, hvi]
  have hf_zero : ∀ (iv : Fin m) (r c : Fin n),
      ¬ (iv ∈ I ∧ r ∈ intervalSet n (sliceIndex b iv.1) (2 * b) ∧
          (r, c) ∈ unknownSliceSupport n b (sliceIndex b iv.1)) →
      f (iv, r, c) = 0 := by
    intro iv r c hnot
    simp only [f]
    by_cases hvj : iv = j
    · subst hvj
      have hvi : iv ≠ i := hij.ne'
      by_cases hcq : c = q
      · subst hcq
        rw [secondVarVecToMatrices_apply_of_not_mem x hnot]; simp [hvi, hpq.ne']
      · by_cases hcp : c = p
        · subst hcp
          rw [secondVarVecToMatrices_apply_of_not_mem x hnot]; simp [hvi, hcq]
        · simp [hvi, hcq, hcp]
    · by_cases hvi : iv = i
      · subst hvi
        by_cases hcp : c = p
        · subst hcp
          rw [secondVarVecToMatrices_apply_of_not_mem x hnot]; simp [hvj, hpq.ne]
        · by_cases hcq : c = q
          · subst hcq
            rw [secondVarVecToMatrices_apply_of_not_mem x hnot]; simp [hvj, hcp]
          · simp [hvj, hcp, hcq]
      · simp [hvj, hvi]
  change secondSylvesterMatrix b I M ⟨(i, j, p, q), hiI, hjI, hij, hpq⟩ ⬝ᵥ x = _
  rw [dotProduct]
  simp_rw [hf_val]
  rw [sum_secondSylvesterVarIdx_eq I f hf_zero, secondSylvesterPair_def]
  simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply, f]
  simp_rw [Finset.sum_add_distrib]
  have hj_term :
      (∑ iv : Fin m, ∑ r : Fin n, ∑ c : Fin n,
        if iv = j then
          (if c = q then M i r p * secondVarVecToMatrices x j r q else 0) -
          (if c = p then M i r q * secondVarVecToMatrices x j r p else 0) else 0) =
      ∑ r : Fin n, (M i r p * secondVarVecToMatrices x j r q -
        M i r q * secondVarVecToMatrices x j r p) := by
    rw [Finset.sum_eq_single j (fun iv _ hiv ↦ by simp [hiv])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hi_term :
      (∑ iv : Fin m, ∑ r : Fin n, ∑ c : Fin n,
        if iv = i then
          (if c = p then M j r q * secondVarVecToMatrices x i r p else 0) -
          (if c = q then M j r p * secondVarVecToMatrices x i r q else 0) else 0) =
      ∑ r : Fin n, (M j r q * secondVarVecToMatrices x i r p -
        M j r p * secondVarVecToMatrices x i r q) := by
    rw [Finset.sum_eq_single i (fun iv _ hiv ↦ by simp [hiv])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  rw [hj_term, hi_term, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma secondSylvesterPair_skew {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n) :
    secondSylvesterPair M₁ M₂ X₁ X₂ q p = - secondSylvesterPair M₁ M₂ X₁ X₂ p q := by
  simp only [secondSylvesterPair_def, Matrix.sub_apply, Matrix.transpose_apply]; ring

private lemma secondSylvesterPair_diag {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n) : secondSylvesterPair M₁ M₂ X₁ X₂ p p = 0 := by
  have h := secondSylvesterPair_skew M₁ M₂ X₁ X₂ p p; linarith

private lemma secondSylvesterPair_self {n : ℕ} (M₁ X₁ : Matrix (Fin n) (Fin n) ℝ) :
    secondSylvesterPair M₁ M₁ X₁ X₁ = 0 := by
  simp [secondSylvesterPair_def]

private lemma secondSylvesterPair_swap {n : ℕ} (M₁ M₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) :
    secondSylvesterPair M₂ M₁ X₂ X₁ = - secondSylvesterPair M₁ M₂ X₁ X₂ := by
  ext p q
  simp only [secondSylvesterPair_def, Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply]
  ring

private lemma secondSylvesterRhs_skew {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    secondSylvesterRhs M₁ M₂ q p = - secondSylvesterRhs M₁ M₂ p q := by
  simp only [secondSylvesterRhs_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma secondSylvesterRhs_diag {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) :
    secondSylvesterRhs M₁ M₂ p p = 0 := by
  have h := secondSylvesterRhs_skew M₁ M₂ p p; linarith

private lemma secondSylvesterRhs_self {n : ℕ} (M₁ : Matrix (Fin n) (Fin n) ℝ) :
    secondSylvesterRhs M₁ M₁ = 0 := by
  simp [secondSylvesterRhs_def]

private lemma secondSylvesterRhs_swap {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) :
    secondSylvesterRhs M₂ M₁ = - secondSylvesterRhs M₁ M₂ := by
  ext p q
  simp only [secondSylvesterRhs_def, Matrix.sub_apply, Matrix.neg_apply]
  ring

private lemma secondSylvesterEqsHold_iff_matrix_mulVec {n : ℕ} (b : ℕ) {m : ℕ}
    (I : Finset (Fin m)) (M : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : SecondSylvesterVarIdx n b m I → ℝ) :
    secondSylvesterEqsHold I M (secondVarVecToMatrices x) ↔
      secondSylvesterMatrix b I M *ᵥ x = secondSylvesterRhsVec I M := by
  rw [secondSylvesterEqsHold_iff]
  constructor
  · intro h
    ext e
    rw [secondSylvesterMatrix_mulVec_apply, secondSylvesterRhsVec, h e.1.1 e.2.1 e.1.2.1 e.2.2.1]
  · intro h i hi j hj
    ext p q
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases lt_trichotomy p q with hpq | rfl | hqp
      · have he := congr_fun h ⟨(i, j, p, q), hi, hj, hij, hpq⟩
        rwa [secondSylvesterMatrix_mulVec_apply, secondSylvesterRhsVec] at he
      · rw [secondSylvesterPair_diag, secondSylvesterRhs_diag]
      · have he := congr_fun h ⟨(i, j, q, p), hi, hj, hij, hqp⟩
        rw [secondSylvesterMatrix_mulVec_apply, secondSylvesterRhsVec] at he
        rw [secondSylvesterPair_skew (M i) (M j) _ _ q p,
          secondSylvesterRhs_skew (M i) (M j) q p, he]
    · simp [secondSylvesterPair_self, secondSylvesterRhs_self]
    · rw [secondSylvesterPair_swap, secondSylvesterRhs_swap]
      simp only [Matrix.neg_apply, neg_inj]
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · have he := congr_fun h ⟨(j, i, p, q), hj, hi, hji, hpq⟩
        rwa [secondSylvesterMatrix_mulVec_apply, secondSylvesterRhsVec] at he
      · rw [secondSylvesterPair_diag, secondSylvesterRhs_diag]
      · have he := congr_fun h ⟨(j, i, q, p), hj, hi, hji, hqp⟩
        rw [secondSylvesterMatrix_mulVec_apply, secondSylvesterRhsVec] at he
        rw [secondSylvesterPair_skew (M j) (M i) _ _ q p,
          secondSylvesterRhs_skew (M j) (M i) q p, he]

private lemma secondSylvesterMatrix_injective_of_kernel {n : ℕ} (b : ℕ) {m : ℕ}
    (I : Finset (Fin m)) {M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hker : ∀ X : Fin m → Matrix (Fin n) (Fin n) ℝ,
      (∀ i ∈ I, X i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1)) →
      (∀ i ∈ I, ∀ j ∈ I, secondSylvesterPair (M i) (M j) (X i) (X j) = 0) →
      ∀ i ∈ I, X i = 0) :
    Function.Injective (secondSylvesterMatrix b I M).mulVec := by
  intro x₁ x₂ hxy
  let x := x₁ - x₂
  have hx : secondSylvesterMatrix b I M *ᵥ x = 0 := by
    dsimp [x]; rw [Matrix.mulVec_sub, hxy, sub_self]
  have hmem : ∀ i ∈ I, secondVarVecToMatrices x i ∈
      unknownInnerRowsSubmodule n b (sliceIndex b i.1) :=
    fun i _ ↦ secondVarVecToMatrices_mem x i
  have hpair : ∀ i ∈ I, ∀ j ∈ I, secondSylvesterPair (M i) (M j)
      (secondVarVecToMatrices x i) (secondVarVecToMatrices x j) = 0 := by
    intro i hi j hj
    ext p q
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases lt_trichotomy p q with hpq | rfl | hqp
      · have he := congr_fun hx ⟨(i, j, p, q), hi, hj, hij, hpq⟩
        rwa [secondSylvesterMatrix_mulVec_apply, Pi.zero_apply] at he
      · rw [secondSylvesterPair_diag]; rfl
      · have he := congr_fun hx ⟨(i, j, q, p), hi, hj, hij, hqp⟩
        rw [secondSylvesterMatrix_mulVec_apply, Pi.zero_apply] at he
        dsimp only at he
        rw [secondSylvesterPair_skew, he, neg_zero]; rfl
    · simp [secondSylvesterPair_self]
    · rw [secondSylvesterPair_swap]
      simp only [Matrix.neg_apply, Matrix.zero_apply, neg_eq_zero]
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · have he := congr_fun hx ⟨(j, i, p, q), hj, hi, hji, hpq⟩
        rwa [secondSylvesterMatrix_mulVec_apply, Pi.zero_apply] at he
      · rw [secondSylvesterPair_diag]
      · have he := congr_fun hx ⟨(j, i, q, p), hj, hi, hji, hqp⟩
        rw [secondSylvesterMatrix_mulVec_apply, Pi.zero_apply] at he
        dsimp only at he
        rw [secondSylvesterPair_skew, he, neg_zero]
  have hzero := hker (secondVarVecToMatrices x) hmem hpair
  apply sub_eq_zero.mp
  ext ⟨⟨i, r, c⟩, hiI, hr, hrc⟩
  change x ⟨(i, r, c), hiI, hr, hrc⟩ = 0
  rw [← secondVarVecToMatrices_apply_of_mem x ⟨(i, r, c), hiI, hr, hrc⟩]
  exact congrFun (congrFun (hzero i hiI) r) c

/-- End-to-end 5-step constructive recovery of `(A_hat, B_hat, C_hat)` from a noisy tensor `S`. -/
noncomputable def recoverTensorFactors (b : ℕ) {n : ℕ} (r : ℕ) (S : (Fin 3 → Fin n) → ℝ) :
    Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ :=
  if hn : 8 * b + 5 ≤ n then
    let M_raw := chosenSlices b 5 (step1SliceLt hn) S
    let Y_out := step1OuterEstimate b 5 M_raw
    let M_mid := fun i ↦ M_raw i - Y_out i
    let Y_in := step3InnerEstimate b step3Slices M_mid
    let M_clean := fun i ↦ M_mid i - Y_in i
    let AB := PaperLib.Matrix.jennrichDecomp r (M_clean 0) (M_clean 2)
    (AB.1, AB.2, recoverThirdFactor AB.1 AB.2 b S)
  else
    (0, 0, 0)

/-- End-to-end 5-step constructive tensor estimator `cpTensor A_hat B_hat C_hat`. -/
noncomputable def recoverTensor (b : ℕ) {n : ℕ} (r : ℕ) (S : (Fin 3 → Fin n) → ℝ) :
    (Fin 3 → Fin n) → ℝ :=
  let factors := recoverTensorFactors b r S
  cpTensor factors.1 factors.2.1 factors.2.2

/-! ### Section 2: Overall Flop Accounting `O(max(n^3, n^2 r^2, n^2 b^2 N))` -/

/-- Step 4 flop budget (`O(n^3)` for SVD/pseudoinverse/eigendecomposition on `n × n` slices). -/
def step4Flops (n : ℕ) : ℕ := 20 * n ^ 3

/-- Step 5 flop budget: `n` slices each solving a `(2n) × r` least-squares system from the
restricted linear system in Lemma `\ref{lemma:solve3d}` (`draft.tex:527-558`). -/
def step5Flops (n r : ℕ) : ℕ := n * blockLeastSquaresFlops (2 * n) r

/-- Total operation count of the constructive 5-step recovery algorithm with `N` Step 2
alternating sweeps (plus Step 3 alternating sweeps over the `3` distinguished slices in `I`). -/
def totalRecoveryFlops (n r b N : ℕ) : ℕ :=
  alternatingTotalFlops n b 5 N + alternatingTotalFlops n b 3 N + step4Flops n + step5Flops n r

theorem totalRecoveryFlops_bound :
    ∃ C_iter C_step5 C_total : ℕ, 0 < C_iter ∧ 0 < C_step5 ∧ 0 < C_total ∧
      (∀ n b N : ℕ, 4 * b + 2 ≤ n →
        alternatingTotalFlops n b 5 N + alternatingTotalFlops n b 3 N ≤
          C_iter * n ^ 2 * (b + 1) ^ 2 * N) ∧
      (∀ n r : ℕ, 1 ≤ r → r ≤ n → step5Flops n r ≤ C_step5 * n ^ 2 * r ^ 2) ∧
      (∀ n r b N : ℕ, 4 * b + 2 ≤ n → 1 ≤ r → r ≤ n →
        totalRecoveryFlops n r b N ≤
          C_total * max (n ^ 3) (max (n ^ 2 * r ^ 2) (n ^ 2 * (b + 1) ^ 2 * N))) := by
  obtain ⟨_, C₂, _, hC₂, _, htot⟩ := alternatingRowSweep_flop_bound
  refine ⟨34 * C₂, 27, 34 * C₂ + 47, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro n b N hn
    have h5 := htot n b 5 N hn
    have h3 := htot n b 3 N hn
    calc alternatingTotalFlops n b 5 N + alternatingTotalFlops n b 3 N
        ≤ C₂ * 5 ^ 2 * n ^ 2 * (b + 1) ^ 2 * N + C₂ * 3 ^ 2 * n ^ 2 * (b + 1) ^ 2 * N :=
          Nat.add_le_add h5 h3
      _ = (34 * C₂) * n ^ 2 * (b + 1) ^ 2 * N := by ring
  · intro n r hr1 hrn
    have hr3 : r ^ 3 ≤ n * r ^ 2 := by
      calc r ^ 3 = r * r ^ 2 := by ring
        _ ≤ n * r ^ 2 := Nat.mul_le_mul_right _ hrn
    have hr10 : 20 * n * r ≤ 20 * n * r ^ 2 := by
      have hr_sq : r ≤ r ^ 2 := by nlinarith
      calc 20 * n * r = (20 * n) * r := by ring
        _ ≤ (20 * n) * r ^ 2 := Nat.mul_le_mul_left _ hr_sq
        _ = 20 * n * r ^ 2 := by ring
    have hr2 : 2 * r ^ 2 ≤ 2 * n * r ^ 2 := by
      have hn1 : 1 ≤ n := by omega
      calc 2 * r ^ 2 = 2 * 1 * r ^ 2 := by ring
        _ ≤ 2 * n * r ^ 2 := by gcongr
    have hblk : blockLeastSquaresFlops (2 * n) r ≤ 27 * n * r ^ 2 := by
      calc blockLeastSquaresFlops (2 * n) r
          = 4 * n * r ^ 2 + 20 * n * r + r ^ 3 + 2 * r ^ 2 := by
            rw [blockLeastSquaresFlops_def]; ring
        _ ≤ 4 * n * r ^ 2 + 20 * n * r ^ 2 + n * r ^ 2 + 2 * n * r ^ 2 := by gcongr
        _ = 27 * n * r ^ 2 := by ring
    calc step5Flops n r = n * blockLeastSquaresFlops (2 * n) r := rfl
      _ ≤ n * (27 * n * r ^ 2) := Nat.mul_le_mul_left n hblk
      _ = 27 * n ^ 2 * r ^ 2 := by ring
  · intro n r b N hn hr1 hrn
    have hiter : alternatingTotalFlops n b 5 N + alternatingTotalFlops n b 3 N ≤
        (34 * C₂) * n ^ 2 * (b + 1) ^ 2 * N := by
      calc alternatingTotalFlops n b 5 N + alternatingTotalFlops n b 3 N
          ≤ C₂ * 5 ^ 2 * n ^ 2 * (b + 1) ^ 2 * N + C₂ * 3 ^ 2 * n ^ 2 * (b + 1) ^ 2 * N :=
            Nat.add_le_add (htot n b 5 N hn) (htot n b 3 N hn)
        _ = (34 * C₂) * n ^ 2 * (b + 1) ^ 2 * N := by ring
    have h5 : step5Flops n r ≤ 27 * n ^ 2 * r ^ 2 := by
      have hr3 : r ^ 3 ≤ n * r ^ 2 := by nlinarith
      have hr_sq : r ≤ r ^ 2 := by nlinarith
      have hn1 : 1 ≤ n := by omega
      have hblk : blockLeastSquaresFlops (2 * n) r ≤ 27 * n * r ^ 2 := by
        calc blockLeastSquaresFlops (2 * n) r
            = 4 * n * r ^ 2 + 20 * n * r + r ^ 3 + 2 * r ^ 2 := by
              rw [blockLeastSquaresFlops_def]; ring
          _ ≤ 4 * n * r ^ 2 + 20 * n * r ^ 2 + n * r ^ 2 + 2 * n * r ^ 2 := by
            gcongr; · nlinarith
          _ = 27 * n * r ^ 2 := by ring
      calc step5Flops n r = n * blockLeastSquaresFlops (2 * n) r := rfl
        _ ≤ n * (27 * n * r ^ 2) := Nat.mul_le_mul_left n hblk
        _ = 27 * n ^ 2 * r ^ 2 := by ring
    let M : ℕ := max (n ^ 3) (max (n ^ 2 * r ^ 2) (n ^ 2 * (b + 1) ^ 2 * N))
    have hM1 : n ^ 3 ≤ M := le_max_left _ _
    have hM2 : n ^ 2 * r ^ 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM3 : n ^ 2 * (b + 1) ^ 2 * N ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hiter' : alternatingTotalFlops n b 5 N + alternatingTotalFlops n b 3 N ≤
        (34 * C₂) * (n ^ 2 * (b + 1) ^ 2 * N) := by
      simpa [mul_assoc] using hiter
    have h4 : step4Flops n ≤ 20 * n ^ 3 := le_rfl
    have h5' : step5Flops n r ≤ 27 * (n ^ 2 * r ^ 2) := by
      simpa [mul_assoc] using h5
    calc totalRecoveryFlops n r b N
        = (alternatingTotalFlops n b 5 N + alternatingTotalFlops n b 3 N) +
            step4Flops n + step5Flops n r := rfl
      _ ≤ (34 * C₂) * (n ^ 2 * (b + 1) ^ 2 * N) + 20 * n ^ 3 + 27 * (n ^ 2 * r ^ 2) :=
          Nat.add_le_add (Nat.add_le_add hiter' h4) h5'
      _ ≤ (34 * C₂) * M + 20 * M + 27 * M := by gcongr
      _ = (34 * C₂ + 47) * M := by ring

/-- Explicit-constants form of Theorem `\ref{thm:main}` (`draft.tex:249-260`) with
`α₁ = 32, β₁ = 16, α₂ = 12, β₂ = 6`:
1. `recoverTensorFactors` and `recoverTensor` uniquely and exactly recover the CP tensor
   `cpTensor A B C` and its factors `(A, B, C)` up to column permutation and scaling from any
   corrupted observation `S` agreeing with `cpTensor A B C` outside `noiseSupport n b`.
2. Step 2 alternating least squares (`alternatingRowSweep`) converges globally at a geometric
   (Q-linear) rate from every initialization to the true Step 1 outer-rows vector.
3. The total recovery flop count scales as `O(max(n^3, n^2 r^2, n^2 b^2 N))`. -/
theorem thm_main_explicit :
    ∃ C_total : ℕ, 0 < C_total ∧
      ∀ b n r : ℕ, (hn : 32 * b + 16 ≤ n) → 12 * b + 6 ≤ r → r ≤ n →
        IsGenericOnStiefel n r fun x ↦
          (∀ S : (Fin 3 → Fin n) → ℝ,
            (∀ θ : Fin 3 → Fin n, θ ∉ noiseSupport n b → S θ = cpTensor x.1 x.2.1 x.2.2 θ) →
            recoverTensor b r S = cpTensor x.1 x.2.1 x.2.2 ∧
            (∃ (σ : Equiv.Perm (Fin r)) (α β : Fin r → ℝ),
              (∀ j, α j ≠ 0) ∧ (∀ j, β j ≠ 0) ∧
              (∀ i j, (recoverTensorFactors b r S).1 i j = x.1 i (σ j) * α j) ∧
              (∀ i j, (recoverTensorFactors b r S).2.1 i j = x.2.1 i (σ j) * β j) ∧
              (∀ l j, (recoverTensorFactors b r S).2.2 l j =
                x.2.2 l (σ j) / (α j * β j))) ∧
            (let hi_lt : ∀ i : Fin 5, sliceIndex b i.1 < n := fun i ↦
              step1SliceLt (by omega) i
             let M_raw := chosenSlices b 5 hi_lt S
             let x_star : SylvesterVarIdx n b 5 → ℝ := matricesToVarVec b fun i ↦
               outerRowsPart n (sliceIndex b i.1) b
                 (tensorSlice (S - cpTensor x.1 x.2.1 x.2.2) ⟨sliceIndex b i.1, hi_lt i⟩)
             Function.Injective (sylvesterMatrix b M_raw).mulVec ∧
             ∀ v₀ : SylvesterVarIdx n b 5 → ℝ,
               Tendsto (fun t : ℕ ↦ (alternatingRowSweep b M_raw)^[t] v₀) atTop (nhds x_star) ∧
               ∃ C ≥ 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℕ,
                 ‖WithLp.toLp 2 ((alternatingRowSweep b M_raw)^[t] v₀ - x_star)‖ ≤
                   C * ρ ^ t * ‖WithLp.toLp 2 (v₀ - x_star)‖)) ∧
          (∀ N : ℕ, totalRecoveryFlops n r b N ≤
            C_total * max (n ^ 3) (max (n ^ 2 * r ^ 2) (n ^ 2 * (b + 1) ^ 2 * N))) := by
  obtain ⟨_, _, C_total, _, _, hC_tot, _, _, hflops⟩ := totalRecoveryFlops_bound
  refine ⟨C_total, hC_tot, ?_⟩
  intro b n r hn hr1 hr2
  have h8n : 8 * b + 5 ≤ n := by omega
  have hi_lt : ∀ i : Fin 5, sliceIndex b i.1 < n := step1SliceLt h8n
  have hi_lt_I : ∀ i ∈ step3Slices, sliceIndex b i.1 < n := fun i _ ↦ hi_lt i
  have hdisj := step3Slices_disjoint n b
  have hl02 : (⟨sliceIndex b 0, hi_lt 0⟩ : Fin n) ≠ ⟨sliceIndex b 2, hi_lt 2⟩ := by
    intro h
    have hval := congrArg Fin.val h
    simp only [sliceIndex_def] at hval
    omega
  have hg1 := isGenericOnStiefel_sylvesterMatrix_injective (by omega : 5 ≤ 5) hi_lt
    (by omega : 8 * (4 * b + 2) ≤ n) (by omega : 3 * (4 * b + 2) ≤ r) hr2
  have hg3 := isGenericOnStiefel_secondSylvester_injective step3Slices step3Slices_card.ge
    hdisj hi_lt_I (by omega : 16 * b + 4 ≤ n) (by omega : 8 * b + 4 ≤ r) hr2
  have hg4 := isGenericOnStiefel_jennrich_ready hr2 hl02
  have hg5 := isGenericOnStiefel_step5Matrix_injective_all (by omega : 8 * b + 4 ≤ n) hr2
  refine (((hg1.and hg3).and hg4).and hg5).mono ?_
  rintro ⟨A, B, C⟩ hON ⟨⟨⟨hs1_inj, hs3_inj⟩, hj0, hj2, hjrat⟩, hs5_inj⟩
  refine ⟨fun S hS ↦ ?_, fun N ↦ hflops n r b N (by omega) (by omega) hr2⟩
  let E : (Fin 3 → Fin n) → ℝ := S - cpTensor A B C
  have hE_supp : ∀ θ : Fin 3 → Fin n, θ ∉ noiseSupport n b → E θ = 0 := fun θ hθ ↦ by
    dsimp [E]; rw [hS θ hθ, sub_self]
  let X : Fin n → Matrix (Fin n) (Fin n) ℝ := fun l ↦ tensorSlice E l
  have hX_mem : ∀ l : Fin n, X l ∈ unknownMatSubmodule n b l.1 :=
    fun l ↦ tensorSlice_mem_unknownMatSubmodule hE_supp l
  have hS_slice : ∀ l : Fin n, tensorSlice S l = cpSliceMatrix A B C l + X l := by
    intro l; ext p q
    simp only [X, E, tensorSlice_apply, Pi.sub_apply, Matrix.add_apply]
    rw [← tensorSlice_cpTensor A B C l, tensorSlice_apply]
    ring
  let M_raw := chosenSlices b 5 hi_lt S
  let X_slice : Fin 5 → Matrix (Fin n) (Fin n) ℝ := fun i ↦ X ⟨sliceIndex b i.1, hi_lt i⟩
  have hX_slice : ∀ i : Fin 5, X_slice i ∈ unknownMatSubmodule n b (sliceIndex b i.1) :=
    fun i ↦ hX_mem ⟨sliceIndex b i.1, hi_lt i⟩
  have hM_raw : ∀ i : Fin 5,
      M_raw i = cpSliceMatrix A B C ⟨sliceIndex b i.1, hi_lt i⟩ + X_slice i :=
    fun i ↦ hS_slice ⟨sliceIndex b i.1, hi_lt i⟩
  have hM_eq : sylvesterMatrix b M_raw =
      sylvesterMatrix b (fun i : Fin 5 ↦ cpSliceMatrix A B C ⟨sliceIndex b i.1, hi_lt i⟩) :=
    sylvesterMatrix_add_unknownMatSubmodule hX_slice hM_raw
  have hinj1 : Function.Injective (sylvesterMatrix b M_raw).mulVec := by
    rwa [hM_eq]
  have hcons := (sylvesterEqsHold_of_corrupted hON.right hi_lt hX_slice hM_raw).2
  let Y_out := step1OuterEstimate b 5 M_raw
  have hgram_det : IsUnit (sylvesterGramMatrix b M_raw).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (sylvesterGramMatrix_isUnit hinj1)
  have hnorm_rhs : sylvesterGramMatrix b M_raw *ᵥ
      matricesToVarVec b (fun i ↦ outerRowsPart n (sliceIndex b i.1) b (X_slice i)) =
      sylvesterNormalRhs b M_raw := by
    rw [sylvesterGramMatrix_def, sylvesterNormalRhs_def, ← Matrix.mulVec_mulVec, hcons]
  have hvec_star : (sylvesterGramMatrix b M_raw)⁻¹ *ᵥ sylvesterNormalRhs b M_raw =
      matricesToVarVec b (fun i ↦ outerRowsPart n (sliceIndex b i.1) b (X_slice i)) := by
    rw [← hnorm_rhs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hgram_det, Matrix.one_mulVec]
  have hY_out : Y_out = fun i ↦ outerRowsPart n (sliceIndex b i.1) b (X_slice i) := by
    dsimp [Y_out, step1OuterEstimate]
    rw [hvec_star, varVecToMatrices_matricesToVarVec]
    exact fun i ↦ outerRowsPart_mem_unknownOuterRowsSubmodule (hX_slice i)
  let M_mid : Fin 5 → Matrix (Fin n) (Fin n) ℝ := fun i ↦ M_raw i - Y_out i
  let N_in : Fin 5 → Matrix (Fin n) (Fin n) ℝ :=
    fun i ↦ innerRowsPart n (sliceIndex b i.1) b (X_slice i)
  have hN_in : ∀ i ∈ step3Slices, N_in i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1) :=
    fun i _ ↦ innerRowsPart_mem_unknownInnerRowsSubmodule (hX_slice i)
  have hM_mid : ∀ (i : Fin 5) (hi : i ∈ step3Slices),
      M_mid i = cpSliceMatrix A B C ⟨sliceIndex b i.1, hi_lt_I i hi⟩ + N_in i := by
    intro i _
    dsimp [M_mid, N_in]
    rw [hM_raw i, hY_out, add_sub_assoc,
      sub_eq_of_eq_add (innerRowsPart_add_outerRowsPart n (sliceIndex b i.1) b (X_slice i)).symm]
  have hM_mid_ker : ∀ W : Fin 5 → Matrix (Fin n) (Fin n) ℝ,
      (∀ i ∈ step3Slices, W i ∈ unknownInnerRowsSubmodule n b (sliceIndex b i.1)) →
      (∀ i ∈ step3Slices, ∀ j ∈ step3Slices,
        secondSylvesterPair (M_mid i) (M_mid j) (W i) (W j) = 0) →
      ∀ i ∈ step3Slices, W i = 0 := by
    intro W hW hPair
    let T_fun : Fin 5 → Matrix (Fin n) (Fin n) ℝ := fun w ↦
      if hw : w ∈ step3Slices then cpSliceMatrix A B C ⟨sliceIndex b w.1, hi_lt_I w hw⟩ else 0
    refine hs3_inj W hW fun i hi j hj ↦ ?_
    have hEq := hPair i hi j hj
    have hdisj_ij : ∀ a ∈ step3Slices, ∀ c ∈ step3Slices, a ≠ c →
        (N_in a)ᵀ * W c = 0 := by
      intro a ha c hc hac
      ext r s
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht : t ∈ intervalSet n (sliceIndex b a.1) (2 * b)
      · have hnot : t ∉ intervalSet n (sliceIndex b c.1) (2 * b) :=
          Finset.disjoint_left.mp (hdisj a ha c hc hac) ht
        rw [(mem_unknownInnerRowsSubmodule_iff.mp (hW c hc)).2 t hnot s, mul_zero]
      · rw [Matrix.transpose_apply,
          (mem_unknownInnerRowsSubmodule_iff.mp (hN_in a ha)).2 t ht r, zero_mul]
    have hNW : secondSylvesterPair (M_mid i) (M_mid j) (W i) (W j) =
        secondSylvesterPair (T_fun i) (T_fun j) (W i) (W j) := by
      by_cases hij : i = j
      · subst hij; simp [secondSylvesterPair_def]
      · have h1 := hdisj_ij i hi j hj hij
        have h2 := hdisj_ij j hj i hi (Ne.symm hij)
        have hTi : M_mid i = T_fun i + N_in i := by simp [T_fun, hi, hM_mid i hi]
        have hTj : M_mid j = T_fun j + N_in j := by simp [T_fun, hj, hM_mid j hj]
        rw [hTi, hTj]
        simp only [secondSylvesterPair_def, Matrix.transpose_add, Matrix.add_mul, h1, h2,
          add_zero]
    rw [hNW] at hEq
    simpa only [T_fun, hi, hj, ↓reduceDIte] using hEq
  have hinj3 : Function.Injective (secondSylvesterMatrix b step3Slices M_mid).mulVec :=
    secondSylvesterMatrix_injective_of_kernel b step3Slices hM_mid_ker
  have hEqN := secondSylvesterEqsHold_of_corrupted_inner hON.left step3Slices hdisj hi_lt_I hN_in
    hM_mid
  have hmul3 : secondSylvesterMatrix b step3Slices M_mid *ᵥ
      secondMatricesToVarVec b step3Slices N_in = secondSylvesterRhsVec step3Slices M_mid := by
    rw [← secondSylvesterEqsHold_iff_matrix_mulVec]
    rw [secondSylvesterEqsHold_iff] at hEqN ⊢
    intro i hi j hj
    have hsi : secondVarVecToMatrices (secondMatricesToVarVec b step3Slices N_in) i = N_in i :=
      secondVarVecToMatrices_secondMatricesToVarVec b hN_in hi
    have hsj : secondVarVecToMatrices (secondMatricesToVarVec b step3Slices N_in) j = N_in j :=
      secondVarVecToMatrices_secondMatricesToVarVec b hN_in hj
    rw [hsi, hsj]
    exact hEqN i hi j hj
  have hpinv3 : (secondSylvesterMatrix b step3Slices M_mid).pinv *
      secondSylvesterMatrix b step3Slices M_mid = 1 :=
    Matrix.pinv_mul_self_eq_one_of_mulVec_injective hinj3
  have hsol3 : (secondSylvesterMatrix b step3Slices M_mid).pinv *ᵥ
      secondSylvesterRhsVec step3Slices M_mid = secondMatricesToVarVec b step3Slices N_in := by
    rw [← hmul3, Matrix.mulVec_mulVec, hpinv3, Matrix.one_mulVec]
  let Y_in := step3InnerEstimate b step3Slices M_mid
  have hY_in : ∀ i ∈ step3Slices, Y_in i = N_in i := fun i hi ↦ by
    dsimp [Y_in, step3InnerEstimate]
    rw [hsol3]
    exact secondVarVecToMatrices_secondMatricesToVarVec b hN_in hi
  let M_clean : Fin 5 → Matrix (Fin n) (Fin n) ℝ := fun i ↦ M_mid i - Y_in i
  have hclean0 : M_clean 0 = cpSliceMatrix A B C ⟨sliceIndex b 0, hi_lt 0⟩ := by
    dsimp [M_clean]
    rw [hM_mid 0 zero_mem_step3Slices, hY_in 0 zero_mem_step3Slices, add_sub_cancel_right]
    simp only [Fin.val_zero]
  have hclean2 : M_clean 2 = cpSliceMatrix A B C ⟨sliceIndex b 2, hi_lt 2⟩ := by
    dsimp [M_clean]
    rw [hM_mid 2 two_mem_step3Slices, hY_in 2 two_mem_step3Slices, add_sub_cancel_right]
    rfl
  have hstep4 := step4_jennrich_recovery hON hj0 hj2 hjrat
  dsimp only at hstep4
  rw [← hclean0, ← hclean2] at hstep4
  obtain ⟨σ, α, β, hα, hβ, _, hA_hat, hB_hat, _, _⟩ := hstep4
  let AB := PaperLib.Matrix.jennrichDecomp r (M_clean 0) (M_clean 2)
  have hfactors : recoverTensorFactors b r S =
      (AB.1, AB.2, recoverThirdFactor AB.1 AB.2 b S) := by
    dsimp only [recoverTensorFactors]
    split_ifs
    rfl
  have hstep5 := step5_recoverThirdFactor_exact (fun l ↦ ⟨X l, hX_mem l, hS_slice l⟩)
    hs5_inj hα hβ hA_hat hB_hat
  refine ⟨?_, ⟨σ, α, β, hα, hβ, ?_, ?_, ?_⟩, hinj1, fun v₀ ↦ ?_⟩
  · simpa [recoverTensor, hfactors] using hstep5.2
  · simpa [hfactors] using hA_hat
  · simpa [hfactors] using hB_hat
  · simpa [hfactors] using hstep5.1
  · exact tendsto_alternatingRowSweep_of_consistent hinj1 hcons v₀

/-- **Theorem `\ref{thm:main}` (`draft.tex:249-260`)**:
Existential-constants statement asserting positive constants `α₁, β₁, α₂, β₂, C_total > 0`
for generic polynomial-time tensor recovery, linear convergence of alternating least squares, and
operation count `O(max(n^3, n^2 r^2, n^2 b^2 N))`. -/
theorem thm_main :
    ∃ α₁ β₁ α₂ β₂ C_total : ℕ,
      0 < α₁ ∧ 0 < β₁ ∧ 0 < α₂ ∧ 0 < β₂ ∧ 0 < C_total ∧
      ∀ b n r : ℕ, α₁ * b + β₁ ≤ n → α₂ * b + β₂ ≤ r → r ≤ n →
        (∀ i : Fin 5, sliceIndex b i.1 < n) ∧
        IsGenericOnStiefel n r fun x ↦
          (∀ S : (Fin 3 → Fin n) → ℝ,
            (∀ θ : Fin 3 → Fin n, θ ∉ noiseSupport n b → S θ = cpTensor x.1 x.2.1 x.2.2 θ) →
            recoverTensor b r S = cpTensor x.1 x.2.1 x.2.2 ∧
            (∃ (σ : Equiv.Perm (Fin r)) (α β : Fin r → ℝ),
              (∀ j, α j ≠ 0) ∧ (∀ j, β j ≠ 0) ∧
              (∀ i j, (recoverTensorFactors b r S).1 i j = x.1 i (σ j) * α j) ∧
              (∀ i j, (recoverTensorFactors b r S).2.1 i j = x.2.1 i (σ j) * β j) ∧
              (∀ l j, (recoverTensorFactors b r S).2.2 l j =
                x.2.2 l (σ j) / (α j * β j))) ∧
            (∀ hi_lt : ∀ i : Fin 5, sliceIndex b i.1 < n,
              let M_raw := chosenSlices b 5 hi_lt S
              let x_star : SylvesterVarIdx n b 5 → ℝ := matricesToVarVec b fun i ↦
                outerRowsPart n (sliceIndex b i.1) b
                  (tensorSlice (S - cpTensor x.1 x.2.1 x.2.2) ⟨sliceIndex b i.1, hi_lt i⟩)
              Function.Injective (sylvesterMatrix b M_raw).mulVec ∧
              ∀ v₀ : SylvesterVarIdx n b 5 → ℝ,
                Tendsto (fun t : ℕ ↦ (alternatingRowSweep b M_raw)^[t] v₀) atTop (nhds x_star) ∧
                ∃ C ≥ 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℕ,
                  ‖WithLp.toLp 2 ((alternatingRowSweep b M_raw)^[t] v₀ - x_star)‖ ≤
                    C * ρ ^ t * ‖WithLp.toLp 2 (v₀ - x_star)‖)) ∧
          (∀ N : ℕ, totalRecoveryFlops n r b N ≤
            C_total * max (n ^ 3) (max (n ^ 2 * r ^ 2) (n ^ 2 * (b + 1) ^ 2 * N))) := by
  obtain ⟨C_total, hC_tot, hmain⟩ := thm_main_explicit
  refine ⟨32, 16, 12, 6, C_total, by omega, by omega, by omega, by omega, hC_tot, ?_⟩
  intro b n r hn hr1 hr2
  refine ⟨step1SliceLt (by omega), (hmain b n r hn hr1 hr2).mono ?_⟩
  rintro ⟨A, B, C⟩ _ ⟨hrec, hfl⟩
  refine ⟨fun S hS ↦ ?_, hfl⟩
  obtain ⟨hr1, hr2, hinj1, hconv⟩ := hrec S hS
  exact ⟨hr1, hr2, fun _ ↦ ⟨hinj1, hconv⟩⟩

/-- Specialization of `thm_main` to the cross-covariance corruption model
`noiseModelCorrupted` (`\eqref{eq:motivaton_unknown}`, `draft.tex:206-213`). -/
theorem thm_main_noiseModelCorrupted :
    ∃ α₁ β₁ α₂ β₂ : ℕ, 0 < α₁ ∧ 0 < β₁ ∧ 0 < α₂ ∧ 0 < β₂ ∧
      ∀ b n r : ℕ, α₁ * b + β₁ ≤ n → α₂ * b + β₂ ≤ r → r ≤ n →
        IsGenericOnStiefel n r fun x ↦
          ∀ Q12 Q13 Q23 : Fin r → Matrix (Fin n) (Fin n) ℝ,
            (∀ k r' c', natDist r'.1 c'.1 > b → Q12 k r' c' = 0) →
            (∀ k r' c', natDist r'.1 c'.1 > b → Q13 k r' c' = 0) →
            (∀ k r' c', natDist r'.1 c'.1 > b → Q23 k r' c' = 0) →
            recoverTensor b r (noiseModelCorrupted x.1 x.2.1 x.2.2 Q12 Q13 Q23) =
              cpTensor x.1 x.2.1 x.2.2 := by
  obtain ⟨α₁, β₁, α₂, β₂, _, hα₁, hβ₁, hα₂, hβ₂, _, hmain⟩ := thm_main
  refine ⟨α₁, β₁, α₂, β₂, hα₁, hβ₁, hα₂, hβ₂, fun b n r hn hr1 hr2 ↦ ?_⟩
  refine (hmain b n r hn hr1 hr2).2.mono ?_
  rintro ⟨A, B, C⟩ _ ⟨hrec, _⟩ Q12 Q13 Q23 h12 h13 h23
  refine (hrec (noiseModelCorrupted A B C Q12 Q13 Q23) fun θ hθ ↦ ?_).1
  have hsub := noiseModelCorrupted_sub_mem_noiseSupport A B C h12 h13 h23 hθ
  rw [Pi.sub_apply, sub_eq_zero] at hsub
  exact hsub

/-- Non-unit pairwise-orthogonal specialization (`draft.tex:241-245`): any CP factors `(A, B, C)`
with pairwise orthogonal nonzero columns reparameterize to `(A', B', C')` with `AssumpON A' B'`,
so if `(A', B', C')` satisfies the generic recovery property, `recoverTensor` recovers
`cpTensor A B C`. -/
theorem thm_main_of_pairwise_orthogonal {b n r : ℕ} (hn : 32 * b + 16 ≤ n)
    (hr1 : 12 * b + 6 ≤ r) (hr2 : r ≤ n) {A B C : Matrix (Fin n) (Fin r) ℝ}
    (hA_orth : Pairwise fun k l : Fin r ↦ A.col k ⬝ᵥ A.col l = 0)
    (hB_orth : Pairwise fun k l : Fin r ↦ B.col k ⬝ᵥ B.col l = 0)
    (hA_nz : ∀ k : Fin r, A.col k ≠ 0) (hB_nz : ∀ k : Fin r, B.col k ≠ 0) :
    (∃ A' B' C' : Matrix (Fin n) (Fin r) ℝ,
      AssumpON A' B' ∧ cpTensor A' B' C' = cpTensor A B C) ∧
    IsGenericOnStiefel n r fun x ↦
      ∀ S : (Fin 3 → Fin n) → ℝ,
        (∀ θ : Fin 3 → Fin n, θ ∉ noiseSupport n b → S θ = cpTensor x.1 x.2.1 x.2.2 θ) →
        recoverTensor b r S = cpTensor x.1 x.2.1 x.2.2 := by
  obtain ⟨A', B', C', hON', hcp'⟩ :=
    exists_unit_reparam_of_pairwise_orthogonal hA_orth hB_orth hA_nz hB_nz
  obtain ⟨_, _, hmain⟩ := thm_main_explicit
  refine ⟨⟨A', B', C', hON', hcp'⟩, (hmain b n r hn hr1 hr2).mono ?_⟩
  rintro ⟨A₁, B₁, C₁⟩ _ ⟨hrec, _⟩ S hS
  exact (hrec S hS).1

/-- Public non-vacuity witness for `thm_main_explicit` / `thm_main` at concrete admissible
dimensions `(b = 0, n = 16, r = 12)` (`16 ≥ 32*0 + 16`, `12 ≥ 12*0 + 6`, `12 ≤ 16`). -/
theorem thm_main_nonvacuous :
    ∃ x ∈ StiefelFactorSet 16 12,
      AssumpON x.1 x.2.1 ∧
      (∀ S : (Fin 3 → Fin 16) → ℝ,
        (∀ θ : Fin 3 → Fin 16, θ ∉ noiseSupport 16 0 → S θ = cpTensor x.1 x.2.1 x.2.2 θ) →
        recoverTensor 0 12 S = cpTensor x.1 x.2.1 x.2.2) ∧
      (∀ N : ℕ, ∃ C_total > 0, totalRecoveryFlops 16 12 0 N ≤
        C_total * max (16 ^ 3) (max (16 ^ 2 * 12 ^ 2) (16 ^ 2 * (0 + 1) ^ 2 * N))) := by
  obtain ⟨C_total, hC_tot, hmain⟩ := thm_main_explicit
  obtain ⟨x, hx_st, hrec, hflops⟩ :=
    (hmain 0 16 12 (by omega) (by omega) (by omega)).exists (by omega : 12 ≤ 16)
  refine ⟨x, mem_stiefelFactorSet_iff.mpr hx_st, hx_st,
    fun S hS ↦ (hrec S hS).1, fun N ↦ ⟨C_total, hC_tot, hflops N⟩⟩

/-- Verified and repaired bounds corresponding to `\eqref{eq:main_bounds}` (`draft.tex:264-269`):
1. The constructive sufficient constants satisfy `32*b + 16 = 8*(4b + 2)` and
   `12*b + 6 = 3*(4b + 2)`.
2. For `r ≤ 4b + 1` (contradicting the necessary rank threshold `r ≥ 4b + 2`), the Step 1
   coupled Sylvester matrix has a nontrivial kernel for every `(A, B, C)` (`m ≥ 5`).
   (See `Step1CountBounds.lean` for the Case-2 refutation of the lower bound on `n` in
   `\eqref{eq:main_bounds}`, `draft.tex:266`, inherited from Lemma `\ref{lemma:count}` Part 2.) -/
theorem main_bounds_repaired :
    (∀ b : ℕ, 32 * b + 16 ≤ 8 * (4 * b + 2) ∧ 12 * b + 6 ≤ 3 * (4 * b + 2)) ∧
    (∀ {n r b m : ℕ}, 5 ≤ m → ∀ (hi_lt : ∀ i : Fin m, sliceIndex b i.1 < n), r ≤ 4 * b + 1 →
      ∀ (A B C : Matrix (Fin n) (Fin r) ℝ) {X M : Fin m → Matrix (Fin n) (Fin n) ℝ},
        (∀ i : Fin m, X i ∈ unknownMatSubmodule n b (sliceIndex b i)) →
        (∀ i : Fin m, M i = cpSliceMatrix A B C ⟨sliceIndex b i.1, hi_lt i⟩ + X i) →
        ∃ v : SylvesterVarIdx n b m → ℝ, v ≠ 0 ∧ sylvesterMatrix b M *ᵥ v = 0) :=
  ⟨fun b ↦ ⟨by omega, by omega⟩,
   fun hm hi_lt hr A B C _ _ hX hM ↦
     sylvesterMatrix_not_injective_of_rank_le_corrupted hm hi_lt hr A B C hX hM⟩

end Papers.arxiv_2102_09661

