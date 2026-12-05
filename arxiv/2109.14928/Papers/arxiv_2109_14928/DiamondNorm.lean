module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Takeuchi, Yasuhiro Takahashi, Tomoyuki
   Morimae, Seiichiro Tani, "Divide-and-conquer verification method for noisy intermediate-scale
   quantum computation", arXiv:2109.14928, https://arxiv.org/abs/2109.14928, DOI:
   https://doi.org/10.22331/q-2022-07-07-758. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14928.TimeDivision
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing

import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Matrix.Spectrum

/-!
# CPTP Channels, Diamond Norm, and Noisy Expectation Bounds

This module formalizes the superoperator and diamond-norm machinery used in Section III.D
(`main.tex:342-386`, Eq. `(\ref{diamond})`) and Section IV (`main.tex:490-491`) of
Takeuchi–Takahashi–Morimae–Tani (`arXiv:2109.14928`):

* Completely positive trace-preserving (CPTP) superoperators (`IsCPTP`) and their Choi–Kraus
  representation (`IsCPTP.exists_kraus`, `isCPTP_of_kraus`).
* Exact multiplicativity of the Schatten 1-norm under Kronecker products (`traceNorm_kronecker`)
  and invariance under index reindexing (`traceNorm_reindexedMatrix`).
* The diamond norm `diamondNorm Φ` defined as the supremum of `‖(Φ ⊗ id_k)(X)‖_1` over all
  ancilla dimensions `k : ℕ` and operators `X` with `‖X‖_1 ≤ 1`, together with subadditivity,
  submultiplicativity under composition, exact multiplicativity under tensor products
  (`diamondNorm_tensor`, `[F09]`), unit norm for CPTP channels (`diamondNorm_eq_one_of_isCPTP`),
  and telescoping error bounds (`diamondNorm_tensor_sub_le`, `diamondNorm_comp_sub_le`).
* Eq. `(\ref{diamond})` (`abs_expect_beta_sub_le_two_mul_diamond`): if noisy CPTP implementations
  `ℰ₁`, `ℰ₂` approximate the ideal divided subcircuits `𝒟₁`, `𝒟₂` within diamond distance `ε_⋄`,
  then the actual expectation of `B = Π_{β=1} - Π_{β=-1}` differs from the ideal expectation by
  at most `2 ε_⋄`.
-/

namespace Papers.arxiv_2109_14928

open scoped Matrix Kronecker BigOperators ComplexOrder MatrixOrder
open Cslib.Quantum Finset

public section

/-! ### Trace norm properties: reindexing, Kronecker multiplicativity, and block extraction -/

/-- The trace norm of a density matrix equals `1`. -/
theorem traceNorm_eq_one_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ρ.traceNorm = 1 := by
  have h0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ.posSemidef
  have hsq : CFC.sqrt (ρᴴ * ρ) = ρ := by
    rw [CFC.sqrt_eq_iff (ρᴴ * ρ) ρ
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self ρ)) h0]
    rw [hρ.posSemidef.isHermitian.eq]
  rw [Matrix.traceNorm, hsq, hρ.trace_eq_one, Complex.one_re]

/-- Reindexing a matrix by an equivalence preserves its Schatten 1-norm. -/
theorem traceNorm_reindexedMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (reindexedMatrix e A).traceNorm = A.traceNorm := by
  let P : Matrix κ ι ℂ := Matrix.of fun k i ↦ if e.symm k = i then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single (e i)]
    · simp
    · intro k _ hk
      have hne : e.symm k ≠ i := fun h ↦ hk (e.symm.injective (by simpa using h))
      simp [hne]
    · intro h; exact absurd (mem_univ (e i)) h
  have hconj : reindexedMatrix e A = P * A * Pᴴ := by
    ext k₁ k₂
    rw [reindexedMatrix_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single (e.symm k₂)]
    · rw [Finset.sum_eq_single (e.symm k₁)]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · intro h; exact absurd (mem_univ _) h
    · intro j _ hj
      simp [hj.symm]
    · intro h; exact absurd (mem_univ _) h
  rw [hconj]
  exact Matrix.traceNorm_isometry_conj hP A

/-- The imaginary part of the trace of a positive semidefinite matrix is zero. -/
private theorem trace_im_eq_zero_of_posSemidef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : A.trace.im = 0 := by
  have htr : 0 ≤ A.trace := hA.trace_nonneg
  exact (Complex.le_def.mp htr).2.symm

/-- Exact multiplicativity of the Schatten 1-norm under Kronecker products:
`‖A ⊗ B‖_1 = ‖A‖_1 ‖B‖_1`. -/
theorem traceNorm_kronecker {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  let P := CFC.sqrt (Aᴴ * A)
  let Q := CFC.sqrt (Bᴴ * B)
  have hA0 : 0 ≤ Aᴴ * A :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A)
  have hB0 : 0 ≤ Bᴴ * B :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self B)
  have hP0 : 0 ≤ P := CFC.sqrt_nonneg (Aᴴ * A)
  have hQ0 : 0 ≤ Q := CFC.sqrt_nonneg (Bᴴ * B)
  have hPpsd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hP0
  have hQpsd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hQ0
  have hPQ0 : 0 ≤ P ⊗ₖ Q := Matrix.nonneg_iff_posSemidef.mpr (hPpsd.kronecker hQpsd)
  have hAB0 : 0 ≤ (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self (A ⊗ₖ B))
  have hsq : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) = P ⊗ₖ Q := by
    rw [CFC.sqrt_eq_iff ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) (P ⊗ₖ Q) hAB0 hPQ0]
    rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self (Aᴴ * A) hA0,
      CFC.sqrt_mul_sqrt_self (Bᴴ * B) hB0, Matrix.conjTranspose_kronecker,
      Matrix.mul_kronecker_mul]
  rw [Matrix.traceNorm, hsq, Matrix.trace_kronecker, Complex.mul_re,
    trace_im_eq_zero_of_posSemidef hPpsd, trace_im_eq_zero_of_posSemidef hQpsd,
    mul_zero, sub_zero]
  rfl

/-- Triangle inequality for the Schatten 1-norm over finite sums. -/
theorem traceNorm_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ a ∈ s, f a).traceNorm ≤ ∑ a ∈ s, (f a).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.traceNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le (f a) (∑ b ∈ s, f b)).trans (add_le_add le_rfl ih)

/-- The trace norm of any `(i, j)` block of a block matrix `X` on `ι × α` is bounded by `‖X‖_1`. -/
theorem traceNorm_block_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    (X : Matrix (ι × α) (ι × α) ℂ) (i j : ι) :
    (Matrix.of fun a b : α ↦ X (i, a) (j, b)).traceNorm ≤ X.traceNorm := by
  let B : Matrix α α ℂ := Matrix.of fun a b ↦ X (i, a) (j, b)
  obtain ⟨U, hU, hUmax, _⟩ := Matrix.traceNorm_eq_max_re_trace B
  let σ : Equiv.Perm ι := Equiv.swap i j
  let S : Matrix (ι × α) (ι × α) ℂ :=
    Matrix.of fun p q ↦ if p.1 = σ q.1 ∧ p.2 = q.2 then 1 else 0
  let Uext : Matrix (ι × α) (ι × α) ℂ :=
    Matrix.of fun p q ↦
      if p.1 = q.1 then (if p.1 = j then U p.2 q.2 else if p.2 = q.2 then 1 else 0) else 0
  let D : Matrix (ι × α) (ι × α) ℂ :=
    Matrix.diagonal fun p ↦ if p.1 = j then (1 : ℂ) else -1
  have hS : S ∈ Matrix.unitaryGroup (ι × α) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, S, Matrix.of_apply,
      apply_ite star, star_one, star_zero, Prod.mk.injEq]
    rw [Finset.sum_eq_single (σ r₁)]
    · rw [Finset.sum_eq_single a₁]
      · simp
      · intro a _ ha
        simp [ha]
      · intro h; exact absurd (mem_univ _) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : r ≠ σ r₁ := hr
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  have hUext : Uext ∈ Matrix.unitaryGroup (ι × α) ℂ := by
    have hU' : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Uext, Matrix.of_apply,
      Prod.mk.injEq]
    by_cases h12 : r₁ = r₂
    · subst h12
      rw [Finset.sum_eq_single r₁]
      · simp only [↓reduceIte, true_and]
        by_cases hrj : r₁ = j
        · subst hrj
          simp only [↓reduceIte]
          have hentry := congrFun (congrFun hU' a₁) a₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hentry
        · simp only [hrj, ↓reduceIte, apply_ite star, star_one, star_zero]
          rw [Finset.sum_eq_single a₁]
          · simp
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (mem_univ _) h
      · intro r _ hr
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [hr]
      · intro h; exact absurd (mem_univ _) h
    · simp only [h12, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hr1 : r = r₁
      · subst hr1
        simp [h12]
      · simp [hr1]
  have hD : D ∈ Matrix.unitaryGroup (ι × α) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.diagonal_one]
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    by_cases hp : p.1 = j <;> simp [hp]
  let W₁ : Matrix (ι × α) (ι × α) ℂ := S * Uext
  let W₂ : Matrix (ι × α) (ι × α) ℂ := S * Uext * D
  have hW₁ : W₁ ∈ Matrix.unitaryGroup (ι × α) ℂ := Submonoid.mul_mem _ hS hUext
  have hW₂ : W₂ ∈ Matrix.unitaryGroup (ι × α) ℂ := Submonoid.mul_mem _ hW₁ hD
  have hW₁_entry : ∀ r₁ a₁ r₂ a₂,
      W₁ (r₁, a₁) (r₂, a₂) =
        if r₁ = σ r₂ then (if r₂ = j then U a₁ a₂ else if a₁ = a₂ then 1 else 0) else 0 := by
    intro r₁ a₁ r₂ a₂
    change (S * Uext) (r₁, a₁) (r₂, a₂) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [S, Uext, Matrix.of_apply]
    rw [Finset.sum_eq_single r₂]
    · rw [Finset.sum_eq_single a₁]
      · by_cases h : r₁ = σ r₂ <;> simp [h]
      · intro a _ ha
        simp [ha.symm]
      · intro h; exact absurd (mem_univ _) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [hr]
    · intro h; exact absurd (mem_univ _) h
  have havg : ∀ r₁ a₁ r₂ a₂,
      (2 : ℂ)⁻¹ * (W₁ᴴ (r₁, a₁) (r₂, a₂) + W₂ᴴ (r₁, a₁) (r₂, a₂)) =
        if r₁ = j ∧ r₂ = i then star (U a₂ a₁) else 0 := by
    intro r₁ a₁ r₂ a₂
    have hW2_conj : W₂ᴴ (r₁, a₁) (r₂, a₂) =
        (if r₁ = j then (1 : ℂ) else -1) * W₁ᴴ (r₁, a₁) (r₂, a₂) := by
      have h1 : W₂ᴴ = Dᴴ * W₁ᴴ := by
        simp [W₂, W₁, Matrix.conjTranspose_mul]
      rw [h1]
      simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul]
      by_cases h : r₁ = j <;> simp [h]
    rw [hW2_conj]
    by_cases hr1 : r₁ = j
    · have hσj : σ j = i := Equiv.swap_apply_right i j
      simp only [hr1, ↓reduceIte, one_mul, true_and]
      have h2 : (2 : ℂ)⁻¹ * (W₁ᴴ (j, a₁) (r₂, a₂) + W₁ᴴ (j, a₁) (r₂, a₂)) =
          W₁ᴴ (j, a₁) (r₂, a₂) := by ring
      rw [h2, Matrix.conjTranspose_apply, hW₁_entry, hσj]
      by_cases hr2 : r₂ = i
      · subst hr2; simp
      · simp [hr2]
    · simp only [hr1, ↓reduceIte, neg_mul, one_mul, add_neg_cancel, mul_zero, false_and]
  have htrace : (Uᴴ * B).trace = (2 : ℂ)⁻¹ * ((W₁ᴴ * X).trace + (W₂ᴴ * X).trace) := by
    conv_rhs =>
      rw [← Matrix.trace_add, ← Matrix.add_mul, ← smul_eq_mul, ← Matrix.trace_smul,
        ← Matrix.smul_mul]
    rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, havg, ite_mul, zero_mul]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        simp [B, Matrix.conjTranspose_apply]
      · intro r₂ _ hr2
        simp [hr2]
      · intro h; exact absurd (mem_univ _) h
    · intro r₁ _ hr1
      simp [hr1]
    · intro h; exact absurd (mem_univ _) h
  have hre : (Uᴴ * B).trace.re = (2 : ℝ)⁻¹ * ((W₁ᴴ * X).trace.re + (W₂ᴴ * X).trace.re) := by
    have h := congrArg Complex.re htrace
    have hcast : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re] at h
    exact h
  have hb1 := Matrix.re_trace_conjTranspose_mul_le_traceNorm X W₁ hW₁
  have hb2 := Matrix.re_trace_conjTranspose_mul_le_traceNorm X W₂ hW₂
  linarith [hUmax]

/-! ### Superoperators, tensor extensions, and CPTP maps -/

/-- A finite-dimensional quantum superoperator (linear map on complex matrices). -/
abbrev Superoperator (ι κ : Type*) := Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ

/-- Extract the `(a₁, a₂)`-block on `ι` of a matrix on `ι × α`. -/
def blockSliceRight {ι α : Type*} (X : Matrix (ι × α) (ι × α) ℂ) (a₁ a₂ : α) :
    Matrix ι ι ℂ :=
  Matrix.of fun i₁ i₂ ↦ X (i₁, a₁) (i₂, a₂)

@[simp] theorem blockSliceRight_apply {ι α : Type*} (X : Matrix (ι × α) (ι × α) ℂ)
    (a₁ a₂ : α) (i₁ i₂ : ι) :
    blockSliceRight X a₁ a₂ i₁ i₂ = X (i₁, a₁) (i₂, a₂) := by
  unfold blockSliceRight; rfl

theorem blockSliceRight_add {ι α : Type*} (X Y : Matrix (ι × α) (ι × α) ℂ) (a₁ a₂ : α) :
    blockSliceRight (X + Y) a₁ a₂ = blockSliceRight X a₁ a₂ + blockSliceRight Y a₁ a₂ := by
  ext i₁ i₂; simp

theorem blockSliceRight_smul {ι α : Type*} (c : ℂ) (X : Matrix (ι × α) (ι × α) ℂ) (a₁ a₂ : α) :
    blockSliceRight (c • X) a₁ a₂ = c • blockSliceRight X a₁ a₂ := by
  ext i₁ i₂; simp

/-- Extract the `(a₁, a₂)`-block on `ι` of a matrix on `α × ι`. -/
def blockSliceLeft {α ι : Type*} (X : Matrix (α × ι) (α × ι) ℂ) (a₁ a₂ : α) :
    Matrix ι ι ℂ :=
  Matrix.of fun i₁ i₂ ↦ X (a₁, i₁) (a₂, i₂)

@[simp] theorem blockSliceLeft_apply {α ι : Type*} (X : Matrix (α × ι) (α × ι) ℂ)
    (a₁ a₂ : α) (i₁ i₂ : ι) :
    blockSliceLeft X a₁ a₂ i₁ i₂ = X (a₁, i₁) (a₂, i₂) := by
  unfold blockSliceLeft; rfl

theorem blockSliceLeft_add {α ι : Type*} (X Y : Matrix (α × ι) (α × ι) ℂ) (a₁ a₂ : α) :
    blockSliceLeft (X + Y) a₁ a₂ = blockSliceLeft X a₁ a₂ + blockSliceLeft Y a₁ a₂ := by
  ext i₁ i₂; simp

theorem blockSliceLeft_smul {α ι : Type*} (c : ℂ) (X : Matrix (α × ι) (α × ι) ℂ) (a₁ a₂ : α) :
    blockSliceLeft (c • X) a₁ a₂ = c • blockSliceLeft X a₁ a₂ := by
  ext i₁ i₂; simp

/-- The tensored superoperator `Φ ⊗ id_α` acting on `Matrix (ι × α) (ι × α) ℂ`. -/
def tensorId {ι κ : Type*} (Φ : Superoperator ι κ) (α : Type*) :
    Superoperator (ι × α) (κ × α) where
  toFun X := Matrix.of fun k₁ k₂ ↦ Φ (blockSliceRight X k₁.2 k₂.2) k₁.1 k₂.1
  map_add' X Y := by
    ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
    simp [blockSliceRight_add]
  map_smul' c X := by
    ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
    simp [blockSliceRight_smul]

@[simp] theorem tensorId_apply {ι κ α : Type*} (Φ : Superoperator ι κ)
    (X : Matrix (ι × α) (ι × α) ℂ) (k₁ k₂ : κ) (a₁ a₂ : α) :
    tensorId Φ α X (k₁, a₁) (k₂, a₂) = Φ (blockSliceRight X a₁ a₂) k₁ k₂ := by
  unfold tensorId; rfl

theorem tensorId_kronecker {ι κ α : Type*} (Φ : Superoperator ι κ)
    (A : Matrix ι ι ℂ) (B : Matrix α α ℂ) :
    tensorId Φ α (A ⊗ₖ B) = Φ A ⊗ₖ B := by
  ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  have h : blockSliceRight (A ⊗ₖ B) a₁ a₂ = B a₁ a₂ • A := by
    ext i₁ i₂
    simp [Matrix.kroneckerMap_apply, mul_comm]
  rw [tensorId_apply, h, map_smul, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul, mul_comm]

theorem tensorId_zero {ι κ α : Type*} :
    tensorId (0 : Superoperator ι κ) α = 0 := by
  ext X ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  simp

theorem tensorId_add {ι κ α : Type*} (Φ Ψ : Superoperator ι κ) :
    tensorId (Φ + Ψ) α = tensorId Φ α + tensorId Ψ α := by
  ext X ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  simp

theorem tensorId_neg {ι κ α : Type*} (Φ : Superoperator ι κ) :
    tensorId (-Φ) α = -tensorId Φ α := by
  ext X ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  simp

theorem tensorId_sub {ι κ α : Type*} (Φ Ψ : Superoperator ι κ) :
    tensorId (Φ - Ψ) α = tensorId Φ α - tensorId Ψ α := by
  ext X ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  simp

theorem tensorId_comp {ι κ μ α : Type*} (Ψ : Superoperator κ μ) (Φ : Superoperator ι κ) :
    tensorId (Ψ.comp Φ) α = (tensorId Ψ α).comp (tensorId Φ α) := by
  ext X ⟨m₁, a₁⟩ ⟨m₂, a₂⟩
  have h : blockSliceRight (tensorId Φ α X) a₁ a₂ = Φ (blockSliceRight X a₁ a₂) := by
    ext k₁ k₂; simp
  simp [h]

theorem tensorId_reindexedMatrix {ι κ α β : Type*} (Φ : Superoperator ι κ)
    (e : α ≃ β) (X : Matrix (ι × α) (ι × α) ℂ) :
    tensorId Φ β (reindexedMatrix (Equiv.prodCongr (Equiv.refl ι) e) X) =
      reindexedMatrix (Equiv.prodCongr (Equiv.refl κ) e) (tensorId Φ α X) := by
  ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
  have h : blockSliceRight (reindexedMatrix (Equiv.prodCongr (Equiv.refl ι) e) X) b₁ b₂ =
      blockSliceRight X (e.symm b₁) (e.symm b₂) := by
    ext i₁ i₂; simp [reindexedMatrix_apply]
  simp [reindexedMatrix_apply, h]

/-- The tensored superoperator `id_α ⊗ Ψ` acting on `Matrix (α × ι) (α × ι) ℂ`. -/
def idTensor {ι κ : Type*} (Ψ : Superoperator ι κ) (α : Type*) :
    Superoperator (α × ι) (α × κ) where
  toFun X := Matrix.of fun p₁ p₂ ↦ Ψ (blockSliceLeft X p₁.1 p₂.1) p₁.2 p₂.2
  map_add' X Y := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    simp [blockSliceLeft_add]
  map_smul' c X := by
    ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
    simp [blockSliceLeft_smul]

@[simp] theorem idTensor_apply {ι κ α : Type*} (Ψ : Superoperator ι κ)
    (X : Matrix (α × ι) (α × ι) ℂ) (a₁ a₂ : α) (k₁ k₂ : κ) :
    idTensor Ψ α X (a₁, k₁) (a₂, k₂) = Ψ (blockSliceLeft X a₁ a₂) k₁ k₂ := by
  unfold idTensor; rfl

theorem idTensor_kronecker {ι κ α : Type*} (Ψ : Superoperator ι κ)
    (A : Matrix α α ℂ) (B : Matrix ι ι ℂ) :
    idTensor Ψ α (A ⊗ₖ B) = A ⊗ₖ Ψ B := by
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  have h : blockSliceLeft (A ⊗ₖ B) a₁ a₂ = A a₁ a₂ • B := by
    ext i₁ i₂
    simp [Matrix.kroneckerMap_apply]
  rw [idTensor_apply, h, map_smul, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]

/-- The tensor product `Φ ⊗ Ψ` of two superoperators, defined via `(Φ ⊗ id) ∘ (id ⊗ Ψ)`. -/
def tensorSuperop {ι₁ κ₁ ι₂ κ₂ : Type*}
    (Φ : Superoperator ι₁ κ₁) (Ψ : Superoperator ι₂ κ₂) :
    Superoperator (ι₁ × ι₂) (κ₁ × κ₂) :=
  (tensorId Φ κ₂).comp (idTensor Ψ ι₁)

theorem tensorSuperop_kronecker {ι₁ κ₁ ι₂ κ₂ : Type*}
    (Φ : Superoperator ι₁ κ₁) (Ψ : Superoperator ι₂ κ₂)
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    tensorSuperop Φ Ψ (A ⊗ₖ B) = Φ A ⊗ₖ Ψ B := by
  rw [tensorSuperop, LinearMap.comp_apply, idTensor_kronecker, tensorId_kronecker]

theorem tensorSuperop_add_left {ι₁ κ₁ ι₂ κ₂ : Type*}
    (Φ₁ Φ₂ : Superoperator ι₁ κ₁) (Ψ : Superoperator ι₂ κ₂) :
    tensorSuperop (Φ₁ + Φ₂) Ψ = tensorSuperop Φ₁ Ψ + tensorSuperop Φ₂ Ψ := by
  ext X ⟨k₁, k₂⟩ ⟨l₁, l₂⟩
  simp [tensorSuperop, tensorId_add]

theorem tensorSuperop_sub_left {ι₁ κ₁ ι₂ κ₂ : Type*}
    (Φ₁ Φ₂ : Superoperator ι₁ κ₁) (Ψ : Superoperator ι₂ κ₂) :
    tensorSuperop (Φ₁ - Φ₂) Ψ = tensorSuperop Φ₁ Ψ - tensorSuperop Φ₂ Ψ := by
  ext X ⟨k₁, k₂⟩ ⟨l₁, l₂⟩
  simp [tensorSuperop, tensorId_sub]

theorem tensorSuperop_add_right {ι₁ κ₁ ι₂ κ₂ : Type*}
    (Φ : Superoperator ι₁ κ₁) (Ψ₁ Ψ₂ : Superoperator ι₂ κ₂) :
    tensorSuperop Φ (Ψ₁ + Ψ₂) = tensorSuperop Φ Ψ₁ + tensorSuperop Φ Ψ₂ := by
  ext X ⟨k₁, k₂⟩ ⟨l₁, l₂⟩
  have hid : idTensor (Ψ₁ + Ψ₂) ι₁ X = idTensor Ψ₁ ι₁ X + idTensor Ψ₂ ι₁ X := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp
  simp [tensorSuperop, hid, blockSliceRight_add]

theorem tensorSuperop_sub_right {ι₁ κ₁ ι₂ κ₂ : Type*}
    (Φ : Superoperator ι₁ κ₁) (Ψ₁ Ψ₂ : Superoperator ι₂ κ₂) :
    tensorSuperop Φ (Ψ₁ - Ψ₂) = tensorSuperop Φ Ψ₁ - tensorSuperop Φ Ψ₂ := by
  ext X ⟨k₁, k₂⟩ ⟨l₁, l₂⟩
  have hid : idTensor (Ψ₁ - Ψ₂) ι₁ X = idTensor Ψ₁ ι₁ X - idTensor Ψ₂ ι₁ X := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp
  have hsub : blockSliceRight (idTensor Ψ₁ ι₁ X - idTensor Ψ₂ ι₁ X) k₂ l₂ =
      blockSliceRight (idTensor Ψ₁ ι₁ X) k₂ l₂ - blockSliceRight (idTensor Ψ₂ ι₁ X) k₂ l₂ := by
    ext i₁ i₂; simp
  simp [tensorSuperop, hid, hsub]

/-- Unitary channel `𝒰(X) = U X U†` (`main.tex:347`). -/
def unitaryChannel {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) :
    Superoperator ι ι where
  toFun X := U.val * X * U.valᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

@[simp] theorem unitaryChannel_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    unitaryChannel U X = U.val * X * U.valᴴ := by
  unfold unitaryChannel
  rfl

/-- `tensorId` of a Kraus map `X ↦ ∑ a ∈ s, K a * X * (K a)ᴴ`. -/
theorem tensorId_kraus {ι κ α β : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α]
    (Φ : Superoperator ι κ) (s : Finset β) (K : β → Matrix κ ι ℂ)
    (hΦ : ∀ X, Φ X = ∑ b ∈ s, K b * X * (K b)ᴴ)
    (X : Matrix (ι × α) (ι × α) ℂ) :
    tensorId Φ α X =
      ∑ b ∈ s, (K b ⊗ₖ (1 : Matrix α α ℂ)) * X * (K b ⊗ₖ (1 : Matrix α α ℂ))ᴴ := by
  ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  rw [tensorId_apply, hΦ, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.kroneckerMap_apply, Matrix.one_apply, blockSliceRight_apply]
  have h1 : ∀ i₁ i₂ : ι,
      ∑ r : α, (if a₁ = r then K b k₁ i₁ else 0) * X (i₁, r) (i₂, a₂) =
        K b k₁ i₁ * X (i₁, a₁) (i₂, a₂) := by
    intro i₁ i₂
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro h; exact absurd (mem_univ _) h
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single a₂]
  · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [h1 i₁ i₂]
  · intro r₂ _ hr2
    refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
    simp [hr2]
  · intro h; exact absurd (mem_univ _) h

/-- `idTensor` of a Kraus map `X ↦ ∑ b ∈ s, L b * X * (L b)ᴴ`. -/
private theorem idTensor_kraus {ι κ α β : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α]
    (Ψ : Superoperator ι κ) (s : Finset β) (L : β → Matrix κ ι ℂ)
    (hΨ : ∀ X, Ψ X = ∑ b ∈ s, L b * X * (L b)ᴴ)
    (X : Matrix (α × ι) (α × ι) ℂ) :
    idTensor Ψ α X =
      ∑ b ∈ s, ((1 : Matrix α α ℂ) ⊗ₖ L b) * X * ((1 : Matrix α α ℂ) ⊗ₖ L b)ᴴ := by
  ext ⟨a₁, k₁⟩ ⟨a₂, k₂⟩
  rw [idTensor_apply, hΨ, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.kroneckerMap_apply, Matrix.one_apply, blockSliceLeft_apply]
  rw [Finset.sum_eq_single a₂]
  · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp only [↓reduceIte, one_mul]
    rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  · intro r₂ _ hr2
    refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
    simp [hr2]
  · intro h; exact absurd (mem_univ _) h

/-- Tensor product of two unitary channels equals the unitary channel of their Kronecker product. -/
theorem tensorSuperop_unitaryChannel {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (U₁ : Matrix.unitaryGroup ι₁ ℂ) (U₂ : Matrix.unitaryGroup ι₂ ℂ) :
    tensorSuperop (unitaryChannel U₁) (unitaryChannel U₂) =
      unitaryChannel (kronUnitary U₁ U₂) := by
  ext X ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hL : tensorId (unitaryChannel U₁) ι₂ (idTensor (unitaryChannel U₂) ι₁ X) =
      (U₁.val ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) * idTensor (unitaryChannel U₂) ι₁ X *
        (U₁.val ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ))ᴴ := by
    simpa using tensorId_kraus (unitaryChannel U₁) ({()} : Finset Unit) (fun _ ↦ U₁.val)
      (fun Y ↦ by simp) (idTensor (unitaryChannel U₂) ι₁ X)
  have hR : idTensor (unitaryChannel U₂) ι₁ X =
      ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ U₂.val) * X * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ U₂.val)ᴴ := by
    simpa using idTensor_kraus (unitaryChannel U₂) ({()} : Finset Unit) (fun _ ↦ U₂.val)
      (fun Y ↦ by simp) X
  have htot : tensorSuperop (unitaryChannel U₁) (unitaryChannel U₂) X =
      unitaryChannel (kronUnitary U₁ U₂) X := by
    rw [tensorSuperop, LinearMap.comp_apply, hL, hR, unitaryChannel_apply]
    simp only [kronUnitary_val, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    have hmul1 : (U₁.val ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ U₂.val) =
        U₁.val ⊗ₖ U₂.val := by
      rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
    have hmul2 : ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ U₂.valᴴ) * (U₁.valᴴ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) =
        U₁.valᴴ ⊗ₖ U₂.valᴴ := by
      rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]
    calc (U₁.val ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) *
            (((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ U₂.val) * X * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ U₂.valᴴ)) *
            (U₁.valᴴ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ))
        = ((U₁.val ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ U₂.val)) * X *
            (((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ U₂.valᴴ) * (U₁.valᴴ ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = (U₁.val ⊗ₖ U₂.val) * X * (U₁.valᴴ ⊗ₖ U₂.valᴴ) := by rw [hmul1, hmul2]
  rw [htot]

/-- A superoperator `Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ` is completely positive and
trace-preserving (CPTP) iff `Φ ⊗ id_k` preserves positive semidefiniteness for every ancilla
dimension `k : ℕ` and `Tr[Φ(X)] = Tr[X]` for all `X`. -/
structure IsCPTP {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Superoperator ι κ) : Prop where
  completely_positive :
    ∀ (k : ℕ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ),
      X.PosSemidef → (tensorId Φ (Fin k) X).PosSemidef
  trace_preserving : ∀ X : Matrix ι ι ℂ, (Φ X).trace = X.trace

/-- Complete positivity extends to any finite ancilla index type `α`. -/
theorem IsCPTP.posSemidef_tensorId {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Finite α]
    {Φ : Superoperator ι κ} (hΦ : IsCPTP Φ)
    {X : Matrix (ι × α) (ι × α) ℂ} (hX : X.PosSemidef) :
    (tensorId Φ α X).PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hXeq : reindexedMatrix (Equiv.prodCongr (Equiv.refl ι) e) X =
      X.submatrix (Equiv.prodCongr (Equiv.refl ι) e).symm
        (Equiv.prodCongr (Equiv.refl ι) e).symm := by
    ext p q; simp [reindexedMatrix_apply]
  have hX' : (reindexedMatrix (Equiv.prodCongr (Equiv.refl ι) e) X).PosSemidef := by
    rw [hXeq]
    exact hX.submatrix _
  have hY' := hΦ.completely_positive (Fintype.card α) _ hX'
  rw [tensorId_reindexedMatrix] at hY'
  have hback : tensorId Φ α X =
      (reindexedMatrix (Equiv.prodCongr (Equiv.refl κ) e) (tensorId Φ α X)).submatrix
        (Equiv.prodCongr (Equiv.refl κ) e) (Equiv.prodCongr (Equiv.refl κ) e) := by
    ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
    simp [reindexedMatrix_apply]
  rw [hback]
  exact hY'.submatrix _

/-- A CPTP map preserves positive semidefiniteness. -/
theorem IsCPTP.posSemidef {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Φ : Superoperator ι κ} (hΦ : IsCPTP Φ) {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (Φ X).PosSemidef := by
  let eι : ι × Fin 1 ≃ ι := Equiv.prodUnique ι (Fin 1)
  let eκ : κ × Fin 1 ≃ κ := Equiv.prodUnique κ (Fin 1)
  have hX1 : (X.submatrix eι eι).PosSemidef := hX.submatrix eι
  have hY1 := hΦ.completely_positive 1 (X.submatrix eι eι) hX1
  have hEq : Φ X = (tensorId Φ (Fin 1) (X.submatrix eι eι)).submatrix eκ.symm eκ.symm := by
    ext k₁ k₂
    have hbl : blockSliceRight (X.submatrix eι eι) (0 : Fin 1) (0 : Fin 1) = X := by
      ext i₁ i₂; simp [eι]
    simp [eκ, hbl]
  rw [hEq]
  exact hY1.submatrix eκ.symm

/-- A CPTP map maps density matrices to density matrices. -/
theorem IsCPTP.isDensityMatrix {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Φ : Superoperator ι κ} (hΦ : IsCPTP Φ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Φ ρ) :=
  ⟨hΦ.posSemidef hρ.posSemidef, by rw [hΦ.trace_preserving, hρ.trace_eq_one]⟩

private theorem posSemidef_sum {ι β : Type*} (s : Finset β) (f : β → Matrix ι ι ℂ)
    (hf : ∀ b ∈ s, (f b).PosSemidef) :
    (∑ b ∈ s, f b).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (hf b (mem_insert_self b s)).add (ih fun c hc ↦ hf c (mem_insert_of_mem hc))

/-- Every Kraus-sum channel with `∑ b ∈ s, (K b)ᴴ * K b = 1` is CPTP. -/
theorem isCPTP_of_kraus {ι κ β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Superoperator ι κ) (s : Finset β) (K : β → Matrix κ ι ℂ)
    (hK : ∑ b ∈ s, (K b)ᴴ * K b = 1)
    (hΦ : ∀ X, Φ X = ∑ b ∈ s, K b * X * (K b)ᴴ) :
    IsCPTP Φ where
  completely_positive := by
    intro k X hX
    rw [tensorId_kraus Φ s K hΦ X]
    refine posSemidef_sum s _ fun b _ ↦ ?_
    exact Matrix.PosSemidef.mul_mul_conjTranspose_same hX
      (K b ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
  trace_preserving := by
    intro X
    rw [hΦ, Matrix.trace_sum]
    calc ∑ b ∈ s, (K b * X * (K b)ᴴ).trace
        = ∑ b ∈ s, ((K b)ᴴ * K b * X).trace := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = ((∑ b ∈ s, (K b)ᴴ * K b) * X).trace := by
          rw [← Matrix.trace_sum, ← Matrix.sum_mul]
      _ = X.trace := by rw [hK, one_mul]

/-- Every unitary channel is CPTP. -/
theorem isCPTP_unitaryChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    IsCPTP (unitaryChannel U) :=
  isCPTP_of_kraus (unitaryChannel U) ({()} : Finset Unit) (fun _ ↦ U.val)
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2)
    (fun X ↦ by simp)

/-- Choi–Kraus theorem: every CPTP superoperator admits a Kraus representation
`Φ(X) = ∑ a, K a * X * (K a)ᴴ` with `∑ a, (K a)ᴴ * K a = 1`. -/
theorem IsCPTP.exists_kraus {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Φ : Superoperator ι κ} (hΦ : IsCPTP Φ) :
    ∃ K : (κ × ι) → Matrix κ ι ℂ,
      (∑ a : κ × ι, (K a)ᴴ * K a = 1) ∧
        ∀ X : Matrix ι ι ℂ, Φ X = ∑ a : κ × ι, K a * X * (K a)ᴴ := by
  let A : Matrix Unit (ι × ι) ℂ := Matrix.of fun _ p ↦ if p.1 = p.2 then 1 else 0
  let Ω : Matrix (ι × ι) (ι × ι) ℂ := Aᴴ * A
  have hΩ : Ω.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hΩ_apply : ∀ i₁ i₂ j₁ j₂ : ι,
      Ω (i₁, i₂) (j₁, j₂) = if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
    intro i₁ i₂ j₁ j₂
    simp only [Ω, Matrix.mul_apply, Fintype.sum_unique, A, Matrix.conjTranspose_apply,
      Matrix.of_apply, apply_ite star, star_one, star_zero]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
  let J : Matrix (κ × ι) (κ × ι) ℂ := tensorId Φ ι Ω
  have hJ : J.PosSemidef := hΦ.posSemidef_tensorId hΩ
  have hJ_entry : ∀ k₁ k₂ i₁ i₂, J (k₁, i₁) (k₂, i₂) = Φ (Matrix.single i₁ i₂ (1 : ℂ)) k₁ k₂ := by
    intro k₁ k₂ i₁ i₂
    have hbl : blockSliceRight Ω i₁ i₂ = Matrix.single i₁ i₂ (1 : ℂ) := by
      ext r₁ r₂
      simp only [blockSliceRight_apply, hΩ_apply, Matrix.single, Matrix.of_apply]
      by_cases h1 : r₁ = i₁
      · subst h1
        by_cases h2 : r₂ = i₂
        · subst h2; simp
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    change tensorId Φ ι Ω (k₁, i₁) (k₂, i₂) = _
    rw [tensorId_apply, hbl]
  let U : Matrix (κ × ι) (κ × ι) ℂ := hJ.1.eigenvectorUnitary
  let ev : (κ × ι) → ℝ := hJ.1.eigenvalues
  have hev_nonneg : ∀ a, 0 ≤ ev a := hJ.eigenvalues_nonneg
  have hJ_spec : ∀ p q, J p q = ∑ a : κ × ι, (ev a : ℂ) * U p a * star (U q a) := by
    intro p q
    have hsp := hJ.1.spectral_theorem
    have hentry := congrFun (congrFun hsp p) q
    rw [hentry, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    change U p a * (ev a : ℂ) * star (U q a) = (ev a : ℂ) * U p a * star (U q a)
    ring
  let K : (κ × ι) → Matrix κ ι ℂ := fun a ↦
    Matrix.of fun k i ↦ (Real.sqrt (ev a) : ℂ) * U (k, i) a
  have hK_single : ∀ i₁ i₂ : ι,
      Φ (Matrix.single i₁ i₂ (1 : ℂ)) =
        ∑ a : κ × ι, K a * Matrix.single i₁ i₂ (1 : ℂ) * (K a)ᴴ := by
    intro i₁ i₂
    ext k₁ k₂
    rw [← hJ_entry k₁ k₂ i₁ i₂, hJ_spec (k₁, i₁) (k₂, i₂), Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single i₂]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
      · simp only [K, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.single_apply_same,
          mul_one, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (ev a) : ℂ) * (Real.sqrt (ev a) : ℂ)) = (ev a : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nonneg a)]
        linear_combination U (k₁, i₁) a * starRingEnd ℂ (U (k₂, i₂) a) * hsq.symm
      · intro r _ hr
        simp [Matrix.single, hr.symm]
      · intro h; exact absurd (mem_univ _) h
    · intro r _ hr
      have h0 : (K a * Matrix.single i₁ i₂ (1 : ℂ)) k₁ r = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        simp [Matrix.single, hr.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have hK_all : ∀ X : Matrix ι ι ℂ, Φ X = ∑ a : κ × ι, K a * X * (K a)ᴴ := by
    intro X
    have hX_sum : X = ∑ i₁ : ι, ∑ i₂ : ι, X i₁ i₂ • Matrix.single i₁ i₂ (1 : ℂ) := by
      ext r₁ r₂
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single r₂]
        · simp
        · intro i₂ _ h2; simp [h2]
        · intro h; exact absurd (mem_univ _) h
      · intro i₁ _ h1
        refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
        simp [h1]
      · intro h; exact absurd (mem_univ _) h
    conv_lhs => rw [hX_sum]
    conv_rhs => rw [hX_sum]
    simp_rw [map_sum, map_smul, hK_single, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    conv_lhs =>
      arg 2; ext i₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  refine ⟨K, ?_, hK_all⟩
  ext i₂ i₁
  have htr : ((∑ a : κ × ι, (K a)ᴴ * K a) * Matrix.single i₁ i₂ (1 : ℂ)).trace =
      (Matrix.single i₁ i₂ (1 : ℂ)).trace := by
    calc ((∑ a : κ × ι, (K a)ᴴ * K a) * Matrix.single i₁ i₂ (1 : ℂ)).trace
        = ∑ a : κ × ι, ((K a)ᴴ * K a * Matrix.single i₁ i₂ (1 : ℂ)).trace := by
          rw [Matrix.sum_mul, Matrix.trace_sum]
      _ = ∑ a : κ × ι, (K a * Matrix.single i₁ i₂ (1 : ℂ) * (K a)ᴴ).trace := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (Φ (Matrix.single i₁ i₂ (1 : ℂ))).trace := by rw [← Matrix.trace_sum, ← hK_single]
      _ = (Matrix.single i₁ i₂ (1 : ℂ)).trace := hΦ.trace_preserving _
  have hlhs : ((∑ a : κ × ι, (K a)ᴴ * K a) * Matrix.single i₁ i₂ (1 : ℂ)).trace =
      (∑ a : κ × ι, (K a)ᴴ * K a) i₂ i₁ := by
    rw [Matrix.trace, Finset.sum_eq_single i₂]
    · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i₁]
      · simp [Matrix.single]
      · intro r _ hr; simp [Matrix.single, hr.symm]
      · intro h; exact absurd (mem_univ _) h
    · intro r _ hr
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [Matrix.single, hr.symm]
    · intro h; exact absurd (mem_univ _) h
  have hrhs : (Matrix.single i₁ i₂ (1 : ℂ)).trace = (1 : Matrix ι ι ℂ) i₂ i₁ := by
    rw [Matrix.trace, Matrix.one_apply]
    by_cases h : i₂ = i₁
    · subst h
      rw [Finset.sum_eq_single i₂]
      · simp [Matrix.single]
      · intro r _ hr; simp [Matrix.single, hr.symm]
      · intro h; exact absurd (mem_univ _) h
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : i₁ = r
      · subst hr; simp [Matrix.single, h]
      · simp [Matrix.single, hr]
  rw [← hlhs, ← hrhs, htr]

/-- A CPTP map is a contraction in Schatten 1-norm on any ancilla-extended system. -/
theorem IsCPTP.traceNorm_tensorId_le {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α]
    {Φ : Superoperator ι κ} (hΦ : IsCPTP Φ) (X : Matrix (ι × α) (ι × α) ℂ) :
    (tensorId Φ α X).traceNorm ≤ X.traceNorm := by
  obtain ⟨K, hK, hΦK⟩ := hΦ.exists_kraus
  rw [tensorId_kraus Φ Finset.univ K hΦK X]
  refine Cslib.Quantum.traceNorm_kraus_le Finset.univ
    (fun a ↦ K a ⊗ₖ (1 : Matrix α α ℂ)) ?_ X
  have hsum : ∑ a : κ × ι, (K a ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (K a ⊗ₖ (1 : Matrix α α ℂ)) =
      (∑ a : κ × ι, (K a)ᴴ * K a) ⊗ₖ (1 : Matrix α α ℂ) := by
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, mul_one]
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hsum, hK, Matrix.one_kronecker_one]

/-- The tensor product of two CPTP maps is CPTP. -/
theorem IsCPTP.tensor {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    {Φ : Superoperator ι₁ κ₁} {Ψ : Superoperator ι₂ κ₂}
    (hΦ : IsCPTP Φ) (hΨ : IsCPTP Ψ) :
    IsCPTP (tensorSuperop Φ Ψ) := by
  obtain ⟨K, hK, hΦK⟩ := hΦ.exists_kraus
  obtain ⟨L, hL, hΨL⟩ := hΨ.exists_kraus
  refine isCPTP_of_kraus (tensorSuperop Φ Ψ) Finset.univ
    (fun p : (κ₁ × ι₁) × (κ₂ × ι₂) ↦ K p.1 ⊗ₖ L p.2) ?_ ?_
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ a : κ₁ × ι₁,
        ∑ b : κ₂ × ι₂, (K a ⊗ₖ L b)ᴴ * (K a ⊗ₖ L b) =
          ((K a)ᴴ * K a) ⊗ₖ (∑ b : κ₂ × ι₂, (L b)ᴴ * L b) := by
      intro a
      simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    simp_rw [h1, hL]
    have h2 : ∑ a : κ₁ × ι₁, ((K a)ᴴ * K a) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) =
        (∑ a : κ₁ × ι₁, (K a)ᴴ * K a) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [h2, hK, Matrix.one_kronecker_one]
  · intro X
    rw [tensorSuperop, LinearMap.comp_apply, tensorId_kraus Φ Finset.univ K hΦK,
      idTensor_kraus Ψ Finset.univ L hΨL]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    have hm1 : (K a ⊗ₖ (1 : Matrix κ₂ κ₂ ℂ)) * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ L b) = K a ⊗ₖ L b := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hm2 : ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (L b)ᴴ) * ((K a)ᴴ ⊗ₖ (1 : Matrix κ₂ κ₂ ℂ)) =
        (K a)ᴴ ⊗ₖ (L b)ᴴ := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    calc (K a ⊗ₖ (1 : Matrix κ₂ κ₂ ℂ)) *
            (((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ L b) * X * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (L b)ᴴ)) *
            ((K a)ᴴ ⊗ₖ (1 : Matrix κ₂ κ₂ ℂ))
        = ((K a ⊗ₖ (1 : Matrix κ₂ κ₂ ℂ)) * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ L b)) * X *
            (((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (L b)ᴴ) * ((K a)ᴴ ⊗ₖ (1 : Matrix κ₂ κ₂ ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = (K a ⊗ₖ L b) * X * ((K a)ᴴ ⊗ₖ (L b)ᴴ) := by rw [hm1, hm2]

/-- The composition of two CPTP maps is CPTP. -/
theorem IsCPTP.comp {ι κ μ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {Ψ : Superoperator κ μ} {Φ : Superoperator ι κ}
    (hΨ : IsCPTP Ψ) (hΦ : IsCPTP Φ) :
    IsCPTP (Ψ.comp Φ) where
  completely_positive := by
    intro k X hX
    rw [tensorId_comp, LinearMap.comp_apply]
    exact hΨ.completely_positive k _ (hΦ.completely_positive k X hX)
  trace_preserving := by
    intro X
    rw [LinearMap.comp_apply, hΨ.trace_preserving, hΦ.trace_preserving]

/-! ### The diamond norm and its exact multiplicativity -/

/-- The diamond norm `‖Φ‖_⋄ = sup_{k, ‖X‖_1 ≤ 1} ‖(Φ ⊗ id_k)(X)‖_1` (`main.tex:382`). -/
noncomputable def diamondNorm {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Superoperator ι κ) : ℝ :=
  sSup { r : ℝ | ∃ (k : ℕ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ),
    X.traceNorm ≤ 1 ∧ r = (tensorId Φ (Fin k) X).traceNorm }

/-- Universal finite upper bound on `‖(Φ ⊗ id_α)(X)‖_1` independent of the ancilla `α`. -/
private theorem traceNorm_tensorId_le_basis_sum {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α]
    (Φ : Superoperator ι κ) (X : Matrix (ι × α) (ι × α) ℂ) :
    (tensorId Φ α X).traceNorm ≤
      (∑ i : ι, ∑ j : ι, (Φ (Matrix.single i j (1 : ℂ))).traceNorm) * X.traceNorm := by
  let block : ι → ι → Matrix α α ℂ := fun i j ↦ Matrix.of fun a b ↦ X (i, a) (j, b)
  have hX_decomp : X = ∑ i : ι, ∑ j : ι, (Matrix.single i j (1 : ℂ)) ⊗ₖ block i j := by
    ext ⟨i₀, a₀⟩ ⟨j₀, b₀⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, block]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hi]
    · intro h; exact absurd (mem_univ _) h
  have hΦX : tensorId Φ α X =
      ∑ i : ι, ∑ j : ι, Φ (Matrix.single i j (1 : ℂ)) ⊗ₖ block i j := by
    conv_lhs => rw [hX_decomp]
    simp_rw [map_sum, tensorId_kronecker]
  rw [hΦX]
  calc (∑ i : ι, ∑ j : ι, Φ (Matrix.single i j (1 : ℂ)) ⊗ₖ block i j).traceNorm
      ≤ ∑ i : ι, (∑ j : ι, Φ (Matrix.single i j (1 : ℂ)) ⊗ₖ block i j).traceNorm :=
        traceNorm_sum_le _ _
    _ ≤ ∑ i : ι, ∑ j : ι, (Φ (Matrix.single i j (1 : ℂ)) ⊗ₖ block i j).traceNorm :=
        Finset.sum_le_sum fun i _ ↦ traceNorm_sum_le _ _
    _ = ∑ i : ι, ∑ j : ι, (Φ (Matrix.single i j (1 : ℂ))).traceNorm * (block i j).traceNorm := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        exact traceNorm_kronecker _ _
    _ ≤ ∑ i : ι, ∑ j : ι, (Φ (Matrix.single i j (1 : ℂ))).traceNorm * X.traceNorm :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (traceNorm_block_le X i j) (Matrix.traceNorm_nonneg _)
    _ = (∑ i : ι, ∑ j : ι, (Φ (Matrix.single i j (1 : ℂ))).traceNorm) * X.traceNorm := by
        simp_rw [← Finset.sum_mul]

private theorem diamondNormSet_nonempty {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Superoperator ι κ) :
    { r : ℝ | ∃ (k : ℕ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ),
      X.traceNorm ≤ 1 ∧ r = (tensorId Φ (Fin k) X).traceNorm }.Nonempty :=
  ⟨0, 0, 0, by simp [Matrix.traceNorm_zero], by simp [Matrix.traceNorm_zero]⟩

private theorem diamondNormSet_bddAbove {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Superoperator ι κ) :
    BddAbove { r : ℝ | ∃ (k : ℕ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ),
      X.traceNorm ≤ 1 ∧ r = (tensorId Φ (Fin k) X).traceNorm } := by
  refine ⟨∑ i : ι, ∑ j : ι, (Φ (Matrix.single i j (1 : ℂ))).traceNorm, ?_⟩
  rintro r ⟨k, X, hX, rfl⟩
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι, (Φ (Matrix.single i j (1 : ℂ))).traceNorm :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Matrix.traceNorm_nonneg _
  exact (traceNorm_tensorId_le_basis_sum Φ X).trans (by nlinarith)

theorem diamondNorm_nonneg {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Superoperator ι κ) :
    0 ≤ diamondNorm Φ := by
  apply le_csSup (diamondNormSet_bddAbove Φ)
  exact ⟨0, 0, by simp [Matrix.traceNorm_zero], by simp [Matrix.traceNorm_zero]⟩

theorem diamondNorm_le_iff {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Superoperator ι κ) {c : ℝ} :
    diamondNorm Φ ≤ c ↔
      ∀ (k : ℕ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ),
        X.traceNorm ≤ 1 → (tensorId Φ (Fin k) X).traceNorm ≤ c := by
  constructor
  · intro h k X hX
    exact (le_csSup (diamondNormSet_bddAbove Φ) ⟨k, X, hX, rfl⟩).trans h
  · intro h
    refine csSup_le (diamondNormSet_nonempty Φ) ?_
    rintro r ⟨k, X, hX, rfl⟩
    exact h k X hX

/-- For any finite ancilla type `α` and any matrix `X`, `‖(Φ ⊗ id_α)(X)‖_1 ≤ ‖Φ‖_⋄ ‖X‖_1`. -/
theorem traceNorm_tensorId_le_diamondNorm_mul {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α]
    (Φ : Superoperator ι κ) (X : Matrix (ι × α) (ι × α) ℂ) :
    (tensorId Φ α X).traceNorm ≤ diamondNorm Φ * X.traceNorm := by
  let e := Fintype.equivFin α
  let Y : Matrix (ι × Fin (Fintype.card α)) (ι × Fin (Fintype.card α)) ℂ :=
    reindexedMatrix (Equiv.prodCongr (Equiv.refl ι) e) X
  have hYnorm : Y.traceNorm = X.traceNorm := traceNorm_reindexedMatrix _ X
  have hΦYnorm : (tensorId Φ (Fin (Fintype.card α)) Y).traceNorm =
      (tensorId Φ α X).traceNorm := by
    rw [tensorId_reindexedMatrix]
    exact traceNorm_reindexedMatrix _ _
  rw [← hΦYnorm, ← hYnorm]
  by_cases h0 : Y.traceNorm = 0
  · have hY0 : Y = 0 := (Matrix.traceNorm_eq_zero_iff Y).mp h0
    simp [hY0, Matrix.traceNorm_zero]
  · have hpos : 0 < Y.traceNorm := lt_of_le_of_ne (Matrix.traceNorm_nonneg Y) (Ne.symm h0)
    let c : ℂ := ((Y.traceNorm)⁻¹ : ℝ)
    let Y' := c • Y
    have hc_norm : ‖c‖ = (Y.traceNorm)⁻¹ := by
      simp [c, le_of_lt hpos]
    have hY'norm : Y'.traceNorm ≤ 1 := by
      rw [Matrix.traceNorm_smul, hc_norm, inv_mul_cancel₀ (ne_of_gt hpos)]
    have hbound : (tensorId Φ (Fin (Fintype.card α)) Y').traceNorm ≤ diamondNorm Φ :=
      le_csSup (diamondNormSet_bddAbove Φ) ⟨Fintype.card α, Y', hY'norm, rfl⟩
    rw [map_smul, Matrix.traceNorm_smul, hc_norm] at hbound
    have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt hpos)
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul

/-- Without ancilla: `‖Φ(X)‖_1 ≤ ‖Φ‖_⋄ ‖X‖_1`. -/
theorem traceNorm_apply_le_diamondNorm_mul {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Superoperator ι κ) (X : Matrix ι ι ℂ) :
    (Φ X).traceNorm ≤ diamondNorm Φ * X.traceNorm := by
  let e : ι × Fin 1 ≃ ι := Equiv.prodUnique ι (Fin 1)
  let eκ : κ × Fin 1 ≃ κ := Equiv.prodUnique κ (Fin 1)
  have h1 : reindexedMatrix eκ (tensorId Φ (Fin 1) (reindexedMatrix e.symm X)) = Φ X := by
    ext k₁ k₂
    have hbl : blockSliceRight (reindexedMatrix e.symm X) (0 : Fin 1) (0 : Fin 1) = X := by
      ext i₁ i₂; simp [e, reindexedMatrix_apply]
    simp [eκ, reindexedMatrix_apply, hbl]
  rw [← h1, traceNorm_reindexedMatrix]
  exact (traceNorm_tensorId_le_diamondNorm_mul Φ (reindexedMatrix e.symm X)).trans_eq
    (by rw [traceNorm_reindexedMatrix])

theorem diamondNorm_add_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ Ψ : Superoperator ι κ) :
    diamondNorm (Φ + Ψ) ≤ diamondNorm Φ + diamondNorm Ψ := by
  rw [diamondNorm_le_iff]
  intro k X hX
  rw [tensorId_add, LinearMap.add_apply]
  calc (tensorId Φ (Fin k) X + tensorId Ψ (Fin k) X).traceNorm
      ≤ (tensorId Φ (Fin k) X).traceNorm + (tensorId Ψ (Fin k) X).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ ≤ diamondNorm Φ * X.traceNorm + diamondNorm Ψ * X.traceNorm :=
        add_le_add (traceNorm_tensorId_le_diamondNorm_mul Φ X)
          (traceNorm_tensorId_le_diamondNorm_mul Ψ X)
    _ ≤ diamondNorm Φ + diamondNorm Ψ := by
        nlinarith [diamondNorm_nonneg Φ, diamondNorm_nonneg Ψ]

theorem diamondNorm_neg {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Superoperator ι κ) :
    diamondNorm (-Φ) = diamondNorm Φ := by
  unfold diamondNorm
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, tensorId_neg, LinearMap.neg_apply, Matrix.traceNorm_neg]

theorem diamondNorm_sub_comm {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ Ψ : Superoperator ι κ) :
    diamondNorm (Φ - Ψ) = diamondNorm (Ψ - Φ) := by
  rw [← neg_sub Φ Ψ, diamondNorm_neg]

theorem diamondNorm_sub_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ Ψ Θ : Superoperator ι κ) :
    diamondNorm (Φ - Θ) ≤ diamondNorm (Φ - Ψ) + diamondNorm (Ψ - Θ) := by
  have h : Φ - Θ = (Φ - Ψ) + (Ψ - Θ) := by abel
  rw [h]
  exact diamondNorm_add_le _ _

theorem diamondNorm_comp_le {ι κ μ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (Ψ : Superoperator κ μ) (Φ : Superoperator ι κ) :
    diamondNorm (Ψ.comp Φ) ≤ diamondNorm Ψ * diamondNorm Φ := by
  rw [diamondNorm_le_iff]
  intro k X hX
  rw [tensorId_comp, LinearMap.comp_apply]
  calc (tensorId Ψ (Fin k) (tensorId Φ (Fin k) X)).traceNorm
      ≤ diamondNorm Ψ * (tensorId Φ (Fin k) X).traceNorm :=
        traceNorm_tensorId_le_diamondNorm_mul Ψ _
    _ ≤ diamondNorm Ψ * (diamondNorm Φ * X.traceNorm) :=
        mul_le_mul_of_nonneg_left (traceNorm_tensorId_le_diamondNorm_mul Φ X) (diamondNorm_nonneg Ψ)
    _ ≤ diamondNorm Ψ * (diamondNorm Φ * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hX (diamondNorm_nonneg Φ)) (diamondNorm_nonneg Ψ)
    _ = diamondNorm Ψ * diamondNorm Φ := by ring

/-- Every CPTP channel on a nonempty space has diamond norm equal to `1`. -/
theorem diamondNorm_eq_one_of_isCPTP {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {Φ : Superoperator ι κ} (hΦ : IsCPTP Φ) :
    diamondNorm Φ = 1 := by
  apply le_antisymm
  · rw [diamondNorm_le_iff]
    intro k X hX
    exact (hΦ.traceNorm_tensorId_le X).trans hX
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    let X : Matrix (ι × Fin 1) (ι × Fin 1) ℂ := Matrix.single (i₀, 0) (i₀, 0) (1 : ℂ)
    have hX_eq : X = Xᴴ * X := by
      ext p q
      rw [Matrix.mul_apply, Finset.sum_eq_single (i₀, 0)]
      · by_cases hp : (i₀, (0 : Fin 1)) = p <;> by_cases hq : (i₀, (0 : Fin 1)) = q <;>
          simp [X, Matrix.conjTranspose_apply, Matrix.single, hp, hq]
      · intro r _ hr
        simp [X, Matrix.conjTranspose_apply, Matrix.single, hr.symm]
      · intro h; exact absurd (mem_univ _) h
    have hX_dens : IsDensityMatrix X := by
      refine ⟨?_, ?_⟩
      · rw [hX_eq]
        exact Matrix.posSemidef_conjTranspose_mul_self X
      · rw [Matrix.trace, Finset.sum_eq_single (i₀, 0)]
        · simp [X, Matrix.single]
        · intro p _ hp; simp [X, Matrix.single, hp.symm]
        · intro h; exact absurd (mem_univ _) h
    have hX_norm : X.traceNorm = 1 := traceNorm_eq_one_of_isDensityMatrix hX_dens
    have hY_dens : IsDensityMatrix (tensorId Φ (Fin 1) X) := by
      refine ⟨hΦ.completely_positive 1 X hX_dens.posSemidef, ?_⟩
      rw [Matrix.trace, Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_one]
      have hbl : blockSliceRight X (0 : Fin 1) (0 : Fin 1) = Matrix.single i₀ i₀ (1 : ℂ) := by
        ext r₁ r₂
        simp [X, Matrix.single]
      have htr : ∑ k : κ, (tensorId Φ (Fin 1) X).diag (k, 0) =
          (Φ (Matrix.single i₀ i₀ (1 : ℂ))).trace := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.diag_apply, tensorId_apply, hbl]
      rw [htr, hΦ.trace_preserving]
      rw [Matrix.trace, Finset.sum_eq_single i₀]
      · simp [Matrix.single]
      · intro r _ hr; simp [Matrix.single, hr.symm]
      · intro h; exact absurd (mem_univ _) h
    have hY_norm : (tensorId Φ (Fin 1) X).traceNorm = 1 :=
      traceNorm_eq_one_of_isDensityMatrix hY_dens
    rw [← hY_norm]
    exact le_csSup (diamondNormSet_bddAbove Φ) ⟨1, X, hX_norm.le, rfl⟩

/-- Exact multiplicativity of the diamond norm under tensor products (`[F09]`, `main.tex:376, 385`):
`‖Φ ⊗ Ψ‖_⋄ = ‖Φ‖_⋄ ‖Ψ‖_⋄`. -/
theorem diamondNorm_tensor {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    (Φ : Superoperator ι₁ κ₁) (Ψ : Superoperator ι₂ κ₂) :
    diamondNorm (tensorSuperop Φ Ψ) = diamondNorm Φ * diamondNorm Ψ := by
  apply le_antisymm
  · rw [diamondNorm_le_iff]
    intro k X hX
    have hcomp : tensorId (tensorSuperop Φ Ψ) (Fin k) X =
        tensorId (tensorId Φ κ₂) (Fin k) (tensorId (idTensor Ψ ι₁) (Fin k) X) := by
      rw [tensorSuperop, tensorId_comp, LinearMap.comp_apply]
    rw [hcomp]
    let eL₁ : (ι₁ × κ₂) × Fin k ≃ ι₁ × (κ₂ × Fin k) := Equiv.prodAssoc ι₁ κ₂ (Fin k)
    let eL₂ : (κ₁ × κ₂) × Fin k ≃ κ₁ × (κ₂ × Fin k) := Equiv.prodAssoc κ₁ κ₂ (Fin k)
    have hL_eq : ∀ Y : Matrix ((ι₁ × κ₂) × Fin k) ((ι₁ × κ₂) × Fin k) ℂ,
        reindexedMatrix eL₂ (tensorId (tensorId Φ κ₂) (Fin k) Y) =
          tensorId Φ (κ₂ × Fin k) (reindexedMatrix eL₁ Y) := by
      intro Y
      ext ⟨k₁, ⟨k₂, a⟩⟩ ⟨l₁, ⟨l₂, b⟩⟩
      have hbl : blockSliceRight (blockSliceRight Y a b) k₂ l₂ =
          blockSliceRight (reindexedMatrix eL₁ Y) (k₂, a) (l₂, b) := by
        ext i₁ i₂; simp [eL₁, reindexedMatrix_apply]
      simp [eL₂, reindexedMatrix_apply, hbl]
    let eR₁ : (ι₁ × ι₂) × Fin k ≃ ι₂ × (ι₁ × Fin k) :=
      { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
        invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    let eR₂ : (ι₁ × κ₂) × Fin k ≃ κ₂ × (ι₁ × Fin k) :=
      { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
        invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hR_eq :
        reindexedMatrix eR₂ (tensorId (idTensor Ψ ι₁) (Fin k) X) =
          tensorId Ψ (ι₁ × Fin k) (reindexedMatrix eR₁ X) := by
      ext ⟨k₂, ⟨i₁, a⟩⟩ ⟨l₂, ⟨j₁, b⟩⟩
      have hbl : blockSliceLeft (blockSliceRight X a b) i₁ j₁ =
          blockSliceRight (reindexedMatrix eR₁ X) (i₁, a) (j₁, b) := by
        ext r₁ r₂; simp [eR₁, reindexedMatrix_apply]
      simp [eR₂, reindexedMatrix_apply, hbl]
    have hstep1 :
        (tensorId (tensorId Φ κ₂) (Fin k) (tensorId (idTensor Ψ ι₁) (Fin k) X)).traceNorm ≤
          diamondNorm Φ * (tensorId (idTensor Ψ ι₁) (Fin k) X).traceNorm := by
      rw [← traceNorm_reindexedMatrix eL₂, hL_eq]
      exact (traceNorm_tensorId_le_diamondNorm_mul Φ _).trans_eq
        (by rw [traceNorm_reindexedMatrix])
    have hstep2 :
        (tensorId (idTensor Ψ ι₁) (Fin k) X).traceNorm ≤ diamondNorm Ψ * X.traceNorm := by
      rw [← traceNorm_reindexedMatrix eR₂, hR_eq]
      exact (traceNorm_tensorId_le_diamondNorm_mul Ψ _).trans_eq
        (by rw [traceNorm_reindexedMatrix])
    calc (tensorId (tensorId Φ κ₂) (Fin k) (tensorId (idTensor Ψ ι₁) (Fin k) X)).traceNorm
        ≤ diamondNorm Φ * (tensorId (idTensor Ψ ι₁) (Fin k) X).traceNorm := hstep1
      _ ≤ diamondNorm Φ * (diamondNorm Ψ * X.traceNorm) :=
          mul_le_mul_of_nonneg_left hstep2 (diamondNorm_nonneg Φ)
      _ ≤ diamondNorm Φ * (diamondNorm Ψ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hX (diamondNorm_nonneg Ψ)) (diamondNorm_nonneg Φ)
      _ = diamondNorm Φ * diamondNorm Ψ := by ring
  · have hpair : ∀ (k₁ : ℕ) (X₁ : Matrix (ι₁ × Fin k₁) (ι₁ × Fin k₁) ℂ)
        (k₂ : ℕ) (X₂ : Matrix (ι₂ × Fin k₂) (ι₂ × Fin k₂) ℂ),
        X₁.traceNorm ≤ 1 → X₂.traceNorm ≤ 1 →
        (tensorId Φ (Fin k₁) X₁).traceNorm * (tensorId Ψ (Fin k₂) X₂).traceNorm ≤
          diamondNorm (tensorSuperop Φ Ψ) := by
      intro k₁ X₁ k₂ X₂ hX₁ hX₂
      let ef : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
      let eIn : (ι₁ × Fin k₁) × (ι₂ × Fin k₂) ≃ (ι₁ × ι₂) × Fin (k₁ * k₂) :=
        { toFun := fun p ↦ ((p.1.1, p.2.1), ef (p.1.2, p.2.2))
          invFun := fun q ↦ ((q.1.1, (ef.symm q.2).1), (q.1.2, (ef.symm q.2).2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
      let eOut : (κ₁ × Fin k₁) × (κ₂ × Fin k₂) ≃ (κ₁ × κ₂) × Fin (k₁ * k₂) :=
        { toFun := fun p ↦ ((p.1.1, p.2.1), ef (p.1.2, p.2.2))
          invFun := fun q ↦ ((q.1.1, (ef.symm q.2).1), (q.1.2, (ef.symm q.2).2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
      let X : Matrix ((ι₁ × ι₂) × Fin (k₁ * k₂)) ((ι₁ × ι₂) × Fin (k₁ * k₂)) ℂ :=
        reindexedMatrix eIn (X₁ ⊗ₖ X₂)
      have hX_norm : X.traceNorm ≤ 1 := by
        rw [traceNorm_reindexedMatrix, traceNorm_kronecker]
        nlinarith [Matrix.traceNorm_nonneg X₁, Matrix.traceNorm_nonneg X₂]
      have hact : tensorId (tensorSuperop Φ Ψ) (Fin (k₁ * k₂)) X =
          reindexedMatrix eOut (tensorId Φ (Fin k₁) X₁ ⊗ₖ tensorId Ψ (Fin k₂) X₂) := by
        ext ⟨⟨k₁', k₂'⟩, c₁⟩ ⟨⟨l₁', l₂'⟩, c₂⟩
        rw [tensorId_apply, tensorSuperop, LinearMap.comp_apply, tensorId_apply,
          reindexedMatrix_apply, Matrix.kroneckerMap_apply]
        simp only [eOut, Equiv.coe_fn_symm_mk, tensorId_apply]
        have hmat :
            blockSliceRight (idTensor Ψ ι₁ (blockSliceRight X c₁ c₂)) k₂' l₂' =
            Ψ (blockSliceRight X₂ (ef.symm c₁).2 (ef.symm c₂).2) k₂' l₂' •
              blockSliceRight X₁ (ef.symm c₁).1 (ef.symm c₂).1 := by
          ext i₁ j₁
          rw [blockSliceRight_apply, idTensor_apply, Matrix.smul_apply, smul_eq_mul,
            blockSliceRight_apply]
          have hsub :
              blockSliceLeft (blockSliceRight X c₁ c₂) i₁ j₁ =
              X₁ (i₁, (ef.symm c₁).1) (j₁, (ef.symm c₂).1) •
                blockSliceRight X₂ (ef.symm c₁).2 (ef.symm c₂).2 := by
            ext i₂ j₂
            simp [X, eIn, reindexedMatrix_apply, Matrix.kroneckerMap_apply]
          rw [hsub, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
        rw [hmat, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
      have hnorm : (tensorId (tensorSuperop Φ Ψ) (Fin (k₁ * k₂)) X).traceNorm =
          (tensorId Φ (Fin k₁) X₁).traceNorm * (tensorId Ψ (Fin k₂) X₂).traceNorm := by
        rw [hact, traceNorm_reindexedMatrix, traceNorm_kronecker]
      rw [← hnorm]
      exact le_csSup (diamondNormSet_bddAbove _) ⟨k₁ * k₂, X, hX_norm, rfl⟩
    by_cases hΨ0 : diamondNorm Ψ = 0
    · rw [hΨ0, mul_zero]
      exact diamondNorm_nonneg _
    · have h1 : ∀ (k₂ : ℕ) (X₂ : Matrix (ι₂ × Fin k₂) (ι₂ × Fin k₂) ℂ), X₂.traceNorm ≤ 1 →
          diamondNorm Φ * (tensorId Ψ (Fin k₂) X₂).traceNorm ≤
            diamondNorm (tensorSuperop Φ Ψ) := by
        intro k₂ X₂ hX₂
        by_cases hr : (tensorId Ψ (Fin k₂) X₂).traceNorm = 0
        · rw [hr, mul_zero]; exact diamondNorm_nonneg _
        · have hrpos : 0 < (tensorId Ψ (Fin k₂) X₂).traceNorm :=
            lt_of_le_of_ne (Matrix.traceNorm_nonneg _) (Ne.symm hr)
          rw [← le_div_iff₀ hrpos, diamondNorm_le_iff]
          intro k₁ X₁ hX₁
          rw [le_div_iff₀ hrpos]
          exact hpair k₁ X₁ k₂ X₂ hX₁ hX₂
      by_cases hΦ0 : diamondNorm Φ = 0
      · rw [hΦ0, zero_mul]
        exact diamondNorm_nonneg _
      · have hΦpos : 0 < diamondNorm Φ :=
          lt_of_le_of_ne (diamondNorm_nonneg Φ) (Ne.symm hΦ0)
        rw [mul_comm, ← le_div_iff₀ hΦpos, diamondNorm_le_iff]
        intro k₂ X₂ hX₂
        rw [le_div_iff₀ hΦpos, mul_comm]
        exact h1 k₂ X₂ hX₂

/-- Telescoping diamond-norm bound for tensor products of CPTP channels
(`main.tex:372-378`). -/
theorem diamondNorm_tensor_sub_le {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] [Fintype κ₂] [DecidableEq κ₂]
    {D₁ E₁ : Superoperator ι₁ κ₁} {D₂ E₂ : Superoperator ι₂ κ₂}
    (hD₁ : IsCPTP D₁) (hE₂ : IsCPTP E₂) :
    diamondNorm (tensorSuperop D₁ D₂ - tensorSuperop E₁ E₂) ≤
      diamondNorm (D₁ - E₁) + diamondNorm (D₂ - E₂) := by
  have hsplit : tensorSuperop D₁ D₂ - tensorSuperop E₁ E₂ =
      tensorSuperop (D₁ - E₁) E₂ + tensorSuperop D₁ (D₂ - E₂) := by
    rw [tensorSuperop_sub_left, tensorSuperop_sub_right]
    abel
  rw [hsplit]
  calc diamondNorm (tensorSuperop (D₁ - E₁) E₂ + tensorSuperop D₁ (D₂ - E₂))
      ≤ diamondNorm (tensorSuperop (D₁ - E₁) E₂) + diamondNorm (tensorSuperop D₁ (D₂ - E₂)) :=
        diamondNorm_add_le _ _
    _ = diamondNorm (D₁ - E₁) * diamondNorm E₂ + diamondNorm D₁ * diamondNorm (D₂ - E₂) := by
        rw [diamondNorm_tensor, diamondNorm_tensor]
    _ = diamondNorm (D₁ - E₁) + diamondNorm (D₂ - E₂) := by
        rw [diamondNorm_eq_one_of_isCPTP hE₂, diamondNorm_eq_one_of_isCPTP hD₁, mul_one, one_mul]

/-- Telescoping diamond-norm bound for channel composition (used for elementary gate errors
in Section IV, `main.tex:490-491`). -/
theorem diamondNorm_comp_sub_le {ι κ μ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype μ] [DecidableEq μ]
    {D₂ E₂ : Superoperator κ μ} {D₁ E₁ : Superoperator ι κ}
    (hD₂ : IsCPTP D₂) (hE₁ : IsCPTP E₁) :
    diamondNorm (D₂.comp D₁ - E₂.comp E₁) ≤
      diamondNorm (D₂ - E₂) + diamondNorm (D₁ - E₁) := by
  have hsplit : D₂.comp D₁ - E₂.comp E₁ =
      (D₂ - E₂).comp E₁ + D₂.comp (D₁ - E₁) := by
    ext X i j
    simp [LinearMap.sub_apply, map_sub]
  rw [hsplit]
  calc diamondNorm ((D₂ - E₂).comp E₁ + D₂.comp (D₁ - E₁))
      ≤ diamondNorm ((D₂ - E₂).comp E₁) + diamondNorm (D₂.comp (D₁ - E₁)) :=
        diamondNorm_add_le _ _
    _ ≤ diamondNorm (D₂ - E₂) * diamondNorm E₁ + diamondNorm D₂ * diamondNorm (D₁ - E₁) :=
        add_le_add (diamondNorm_comp_le _ _) (diamondNorm_comp_le _ _)
    _ = diamondNorm (D₂ - E₂) + diamondNorm (D₁ - E₁) := by
        rw [diamondNorm_eq_one_of_isCPTP hE₁, diamondNorm_eq_one_of_isCPTP hD₂, mul_one, one_mul]

/-- Composition of a list of endomorphism superoperators (applied right-to-left). -/
def composeChannels {ι : Type*} : List (Superoperator ι ι) → Superoperator ι ι
  | [] => LinearMap.id
  | Φ :: rest => Φ.comp (composeChannels rest)

/-- Composition of a list of CPTP channels is CPTP. -/
theorem isCPTP_composeChannels {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Superoperator ι ι)) (hL : ∀ Φ ∈ L, IsCPTP Φ) :
    IsCPTP (composeChannels L) := by
  induction L with
  | nil =>
    refine ⟨fun k X hX ↦ ?_, fun X ↦ rfl⟩
    have hid : tensorId (LinearMap.id : Superoperator ι ι) (Fin k) X = X := by
      ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩; rfl
    simpa [composeChannels, hid] using hX
  | cons Φ rest ih =>
    exact (hL Φ (by simp)).comp (ih (fun Ψ hΨ ↦ hL Ψ (by simp [hΨ])))

/-- Gate-by-gate diamond-norm error accumulation for a sequence of `N` noisy CPTP gates:
`‖(D₁ ∘ … ∘ D_N) - (E₁ ∘ … ∘ E_N)‖_⋄ ≤ ∑_i ‖D_i - E_i‖_⋄` (`main.tex:490-491`). -/
theorem diamondNorm_composeChannels_sub_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Ds Es : List (Superoperator ι ι)) (hlen : Ds.length = Es.length)
    (hD : ∀ Φ ∈ Ds, IsCPTP Φ) (hE : ∀ Ψ ∈ Es, IsCPTP Ψ) :
    diamondNorm (composeChannels Ds - composeChannels Es) ≤
      (List.zipWith (fun D E ↦ diamondNorm (D - E)) Ds Es).sum := by
  induction Ds generalizing Es with
  | nil =>
    cases Es with
    | nil =>
      simp [composeChannels, diamondNorm_le_iff, tensorId_zero, Matrix.traceNorm_zero]
    | cons _ _ => simp at hlen
  | cons D restD ih =>
    cases Es with
    | nil => simp at hlen
    | cons E restE =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [composeChannels, List.zipWith_cons_cons, List.sum_cons]
      have hD_head : IsCPTP D := hD D (by simp)
      have hE_tail : IsCPTP (composeChannels restE) :=
        isCPTP_composeChannels restE (fun Ψ hΨ ↦ hE Ψ (by simp [hΨ]))
      calc diamondNorm (D.comp (composeChannels restD) - E.comp (composeChannels restE))
          ≤ diamondNorm (D - E) +
              diamondNorm (composeChannels restD - composeChannels restE) :=
            diamondNorm_comp_sub_le hD_head hE_tail
        _ ≤ diamondNorm (D - E) +
              (List.zipWith (fun D' E' ↦ diamondNorm (D' - E')) restD restE).sum :=
            add_le_add le_rfl
              (ih restE hlen (fun Φ hΦ ↦ hD Φ (by simp [hΦ])) (fun Ψ hΨ ↦ hE Ψ (by simp [hΨ])))

/-! ### Eq. `(\ref{diamond})`: noisy expectation deviation bound -/

/-- For any `±1`-valued Hermitian observable `O` (`O² = 1`), the expectation difference between
two matrices `σ₁, σ₂` is bounded by their trace norm via the projective POVM `{Π_{+1}, Π_{-1}}`
(first two inequalities of Eq. `(\ref{diamond})`, using Theorem 9.1 of `[NC00]`). -/
theorem abs_re_trace_sub_mul_observable_le_traceNorm {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℂ} (hO : O.IsHermitian) (hO2 : O * O = 1)
    (σ₁ σ₂ : Matrix ι ι ℂ) :
    |((σ₁ - σ₂) * O).trace.re| ≤ (σ₁ - σ₂).traceNorm := by
  let M : POVM Bool ι := POVM.ofObservable O hO hO2
  have hOeq : O = M.effect false - M.effect true := by
    simp only [M, POVM.ofObservable_effect, Bool.cond_false, Bool.cond_true]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hdiff : ((σ₁ - σ₂) * O).trace.re =
      (M.densityProb σ₁ false - M.densityProb σ₂ false) -
        (M.densityProb σ₁ true - M.densityProb σ₂ true) := by
    rw [hOeq, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have hterm : ∀ b : Bool,
        ((σ₁ - σ₂) * M.effect b).trace.re = M.densityProb σ₁ b - M.densityProb σ₂ b := by
      intro b
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm σ₁,
        Matrix.trace_mul_comm σ₂]
      rfl
    rw [hterm false, hterm true]
  have htri : |((σ₁ - σ₂) * O).trace.re| ≤
      ∑ b : Bool, |M.densityProb σ₁ b - M.densityProb σ₂ b| := by
    rw [hdiff, Fintype.sum_bool, add_comm]
    exact abs_sub _ _
  have hnc := POVM.half_sum_abs_densityProb_sub_le_traceDistance M σ₁ σ₂
  rw [Cslib.Quantum.traceDistance] at hnc
  linarith

/-- Eq. `(\ref{diamond})` (`main.tex:360-381`):
if noisy implementations `E₁, E₂` (with `E₂` CPTP) approximate the ideal divided subcircuit
unitaries `D₁, D₂` within diamond distance `ε_d`, then for any density matrix `ρ` and any
observable `B = betaObservable i j i' j' k₁ k₂ l`, the noisy and ideal expectations differ by at
most `2 * ε_d`. -/
theorem abs_expect_beta_sub_le_two_mul_diamond {m r D : ℕ}
    (D₁ : Matrix.unitaryGroup (LeftReg m) ℂ) (D₂ : Matrix.unitaryGroup (RightReg r) ℂ)
    (E₁ : Superoperator (LeftReg m) (LeftReg m))
    (E₂ : Superoperator (RightReg r) (RightReg r))
    (hE₂ : IsCPTP E₂)
    {ε_d : ℝ}
    (hε₁ : diamondNorm (unitaryChannel D₁ - E₁) ≤ ε_d)
    (hε₂ : diamondNorm (unitaryChannel D₂ - E₂) ≤ ε_d)
    {ρ : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ}
    (hρ : IsDensityMatrix ρ)
    (i j i' j' : Fin D → Bool) (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (l : Fin 3 → Bool) :
    |(((kronUnitary D₁ D₂).val * augmentedInput ρ * (kronUnitary D₁ D₂).valᴴ) *
          betaObservable i j i' j' k₁ k₂ l).trace.re -
        ((tensorSuperop E₁ E₂ (augmentedInput ρ)) *
          betaObservable i j i' j' k₁ k₂ l).trace.re| ≤
      2 * ε_d := by
  let σ_ideal := tensorSuperop (unitaryChannel D₁) (unitaryChannel D₂) (augmentedInput ρ)
  let σ_noisy := tensorSuperop E₁ E₂ (augmentedInput ρ)
  let B := betaObservable i j i' j' k₁ k₂ l
  have hσ_ideal : σ_ideal =
      (kronUnitary D₁ D₂).val * augmentedInput ρ * (kronUnitary D₁ D₂).valᴴ := by
    simp [σ_ideal, tensorSuperop_unitaryChannel]
  rw [← hσ_ideal]
  have hsub_tr : (σ_ideal * B).trace.re - (σ_noisy * B).trace.re =
      ((σ_ideal - σ_noisy) * B).trace.re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [hsub_tr]
  have haug_norm : (augmentedInput ρ).traceNorm = 1 :=
    traceNorm_eq_one_of_isDensityMatrix (isDensityMatrix_augmentedInput hρ)
  have hdiff_op : σ_ideal - σ_noisy =
      (tensorSuperop (unitaryChannel D₁) (unitaryChannel D₂) - tensorSuperop E₁ E₂)
        (augmentedInput ρ) := rfl
  calc |((σ_ideal - σ_noisy) * B).trace.re|
      ≤ (σ_ideal - σ_noisy).traceNorm :=
        abs_re_trace_sub_mul_observable_le_traceNorm
          (betaObservable_isHermitian i j i' j' k₁ k₂ l)
          (betaObservable_mul_self i j i' j' k₁ k₂ l) σ_ideal σ_noisy
    _ ≤ diamondNorm (tensorSuperop (unitaryChannel D₁) (unitaryChannel D₂) -
            tensorSuperop E₁ E₂) * (augmentedInput ρ).traceNorm := by
        rw [hdiff_op]
        exact traceNorm_apply_le_diamondNorm_mul _ _
    _ = diamondNorm (tensorSuperop (unitaryChannel D₁) (unitaryChannel D₂) -
            tensorSuperop E₁ E₂) := by rw [haug_norm, mul_one]
    _ ≤ diamondNorm (unitaryChannel D₁ - E₁) + diamondNorm (unitaryChannel D₂ - E₂) :=
        diamondNorm_tensor_sub_le (isCPTP_unitaryChannel D₁) hE₂
    _ ≤ 2 * ε_d := by linarith

end

end Papers.arxiv_2109_14928
