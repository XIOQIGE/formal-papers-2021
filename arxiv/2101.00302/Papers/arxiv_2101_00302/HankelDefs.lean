module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Grant Fickes, "Recurrence
   Ranks and Moment Sequences", arXiv:2101.00302, https://arxiv.org/abs/2101.00302. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2101_00302.RecurrenceDefs

/-!
# Hankel Matrices, Vandermonde Decompositions, and the Moment-Rank Algorithm

This module defines finite and infinite Hankel matrices, rectangular and modified Vandermonde
matrices, non-degenerate Vandermonde decompositions, infinite positive-semidefiniteness and
Vandermonde Gramians, and the template algorithm $\textsc{mrank}(\mathcal{C})$ from Sections 2–4
of Joshua Cooper and Grant Fickes, *Recurrence Ranks and Moment Sequences* (`arXiv:2101.00302v1`),
isolated inside `Papers.arxiv_2101_00302`.

## Main declarations

* `Papers.arxiv_2101_00302.hankelMatrix`, `algHankel`, `IsFinHankel`, `infHankelMatrix`,
  `IsInfHankel`: finite and infinite Hankel matrices and symmetry/characterization lemmas.
* `Papers.arxiv_2101_00302.finVandermonde`, `modVandermonde`, `infVandermonde`,
  `HasNondegenerateFinVandermondeDecomp`, `HasNondegenerateVandermondeDecomp`: Vandermonde matrices
  and non-degenerate Vandermonde decompositions.
* `Papers.arxiv_2101_00302.IsInfPosSemidef`, `HasVandermondeGramian`,
  `HasNondegenerateVandermondeGramian`, `HasVandermondeTransposeGramian`,
  `HasNondegenerateVandermondeTransposeGramian`: positive semidefiniteness and Gramian
  representations for infinite matrices.
* `Papers.arxiv_2101_00302.initVec`, `algCoeffs`, `algPoly`, `MrankAlgPassesStep5`,
  `MrankAlgFirstStop`, `MrankAlgPassesStep6`, `MrankAlgReturns`: formalization of the template
  algorithm $\textsc{mrank}(\mathcal{C})$.

## Source correspondence

* `arXiv:2101.00302v1`, Section 2 (, ),
  Section 3 ($\textsc{mrank}(\mathcal{C})$,  parts (3), (6), (9)),
  and Section 4 ( parts (2), (4), (5), and final corollary).

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2101_00302

open scoped ComplexOrder Matrix

/-! ### 1. Finite and infinite Hankel matrices -/

section Hankel

variable {R : Type*}

/-- The `(m + 1) × (m + 1)` Hankel matrix $H_{m, t}$ with `(i, j)` entry `c (t + i + j)`. -/
def hankelMatrix (c : ℕ → R) (m t : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦ c (t + (i : ℕ) + (j : ℕ))

theorem hankelMatrix_def (c : ℕ → R) (m t : ℕ) :
    hankelMatrix c m t = Matrix.of fun i j : Fin (m + 1) ↦ c (t + (i : ℕ) + (j : ℕ)) := by rfl

@[simp, grind =]
theorem hankelMatrix_apply (c : ℕ → R) (m t : ℕ) (i j : Fin (m + 1)) :
    hankelMatrix c m t i j = c (t + (i : ℕ) + (j : ℕ)) := by rfl

@[simp]
theorem transpose_hankelMatrix (c : ℕ → R) (m t : ℕ) :
    (hankelMatrix c m t)ᵀ = hankelMatrix c m t := by
  ext i j; simp [add_assoc, add_comm (j : ℕ) (i : ℕ)]

/-- The `r × r` leading Hankel matrix $\mathbf{C}$ with `(i, j)` entry `c (i + j)`. -/
def algHankel (c : ℕ → R) (r : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ c ((i : ℕ) + (j : ℕ))

theorem algHankel_def (c : ℕ → R) (r : ℕ) :
    algHankel c r = Matrix.of fun i j : Fin r ↦ c ((i : ℕ) + (j : ℕ)) := by rfl

@[simp, grind =]
theorem algHankel_apply (c : ℕ → R) (r : ℕ) (i j : Fin r) :
    algHankel c r i j = c ((i : ℕ) + (j : ℕ)) := by rfl

@[simp]
theorem transpose_algHankel (c : ℕ → R) (r : ℕ) : (algHankel c r)ᵀ = algHankel c r := by
  ext i j; simp [add_comm]

/-- For positive dimension `m + 1`, `algHankel c (m + 1)` coincides with `hankelMatrix c m 0`. -/
theorem algHankel_succ_eq_hankelMatrix (c : ℕ → R) (m : ℕ) :
    algHankel c (m + 1) = hankelMatrix c m 0 := by ext i j; simp

/-- A finite `n × n` matrix `M` is Hankel if its entries depend only on `i + j`. -/
def IsFinHankel {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : Fin n, (i₁ : ℕ) + (j₁ : ℕ) = (i₂ : ℕ) + (j₂ : ℕ) → M i₁ j₁ = M i₂ j₂

@[grind =]
theorem isFinHankel_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    IsFinHankel M ↔
      ∀ i₁ j₁ i₂ j₂ : Fin n, (i₁ : ℕ) + (j₁ : ℕ) = (i₂ : ℕ) + (j₂ : ℕ) → M i₁ j₁ = M i₂ j₂ :=
  Iff.rfl

/-- Over a type with zero, an `n × n` matrix is Hankel iff its entries take the form `c (i + j)`. -/
theorem isFinHankel_iff_exists_seq [Zero R] {n : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    IsFinHankel M ↔ ∃ c : ℕ → R, ∀ i j : Fin n, M i j = c ((i : ℕ) + (j : ℕ)) := by
  rw [isFinHankel_iff]
  constructor
  · intro hM
    cases n with
    | zero => exact ⟨fun _ ↦ 0, fun i ↦ Fin.elim0 i⟩
    | succ m =>
      let c : ℕ → R := fun k ↦
        if hk : k ≤ m then M ⟨k, by omega⟩ ⟨0, by omega⟩
        else if hk2 : k ≤ 2 * m then M ⟨m, by omega⟩ ⟨k - m, by omega⟩ else 0
      refine ⟨c, fun i j ↦ ?_⟩
      have hi : (i : ℕ) ≤ m := Nat.le_of_lt_succ i.isLt
      have hj : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.isLt
      dsimp only [c]
      split_ifs with hij hij2
      · exact hM i j ⟨(i : ℕ) + (j : ℕ), by omega⟩ ⟨0, by omega⟩ (by simp)
      · exact hM i j ⟨m, by omega⟩ ⟨(i : ℕ) + (j : ℕ) - m, by omega⟩ (by simp; omega)
      · omega
  · rintro ⟨c, hc⟩ i₁ j₁ i₂ j₂ hij
    rw [hc i₁ j₁, hc i₂ j₂, hij]

/-- The infinite Hankel matrix $H_\infty : \mathrm{Matrix}\ \mathbb{N}\ \mathbb{N}\ R$ with `(i, j)`
entry `c (i + j)`. -/
def infHankelMatrix (c : ℕ → R) : Matrix ℕ ℕ R := Matrix.of fun i j ↦ c (i + j)

theorem infHankelMatrix_def (c : ℕ → R) :
    infHankelMatrix c = Matrix.of fun i j ↦ c (i + j) := by rfl

@[simp, grind =]
theorem infHankelMatrix_apply (c : ℕ → R) (i j : ℕ) : infHankelMatrix c i j = c (i + j) := by rfl

@[simp]
theorem transpose_infHankelMatrix (c : ℕ → R) : (infHankelMatrix c)ᵀ = infHankelMatrix c := by
  ext i j; simp [add_comm]

/-- An infinite matrix `M : Matrix ℕ ℕ R` is Hankel if its entries depend only on `i + j`. -/
def IsInfHankel (M : Matrix ℕ ℕ R) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : ℕ, i₁ + j₁ = i₂ + j₂ → M i₁ j₁ = M i₂ j₂

@[grind =]
theorem isInfHankel_iff {M : Matrix ℕ ℕ R} :
    IsInfHankel M ↔ ∀ i₁ j₁ i₂ j₂ : ℕ, i₁ + j₁ = i₂ + j₂ → M i₁ j₁ = M i₂ j₂ := Iff.rfl

/-- `M : Matrix ℕ ℕ R` is Hankel if and only if `M i j = c (i + j)` for some `c : ℕ → R`. -/
theorem isInfHankel_iff_exists_seq {M : Matrix ℕ ℕ R} :
    IsInfHankel M ↔ ∃ c : ℕ → R, ∀ i j : ℕ, M i j = c (i + j) := by
  rw [isInfHankel_iff]
  exact ⟨fun hM ↦ ⟨fun k ↦ M k 0, fun i j ↦ hM i j (i + j) 0 (by omega)⟩,
    fun ⟨c, hc⟩ i₁ j₁ i₂ j₂ hij ↦ by rw [hc i₁ j₁, hc i₂ j₂, hij]⟩

end Hankel

/-! ### 2. Vandermonde matrices and non-degenerate decompositions -/

section VandermondeMonoid

variable {R : Type*} [Monoid R]

/-- The rectangular `r × n` Vandermonde matrix with `(i, j)` entry `a i ^ j`. -/
def finVandermonde {r n : ℕ} (a : Fin r → R) : Matrix (Fin r) (Fin n) R :=
  Matrix.of fun i j ↦ a i ^ (j : ℕ)

theorem finVandermonde_def {r n : ℕ} (a : Fin r → R) :
    finVandermonde (n := n) a = Matrix.of fun (i : Fin r) (j : Fin n) ↦ a i ^ (j : ℕ) := by rfl

@[simp, grind =]
theorem finVandermonde_apply {r n : ℕ} (a : Fin r → R) (i : Fin r) (j : Fin n) :
    finVandermonde (n := n) a i j = a i ^ (j : ℕ) := by rfl

/-- The modified `r × r` Vandermonde matrix $\mathrm{VDM}'(\boldsymbol{\beta})$ with `(i, j)` entry
`β i ^ (j + 1)`. -/
def modVandermonde {r : ℕ} (β : Fin r → R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ β i ^ ((j : ℕ) + 1)

theorem modVandermonde_def {r : ℕ} (β : Fin r → R) :
    modVandermonde β = Matrix.of fun i j : Fin r ↦ β i ^ ((j : ℕ) + 1) := by rfl

@[simp, grind =]
theorem modVandermonde_apply {r : ℕ} (β : Fin r → R) (i j : Fin r) :
    modVandermonde β i j = β i ^ ((j : ℕ) + 1) := by rfl

/-- The semi-infinite `r × ℕ` Vandermonde matrix $V_{r \times \infty}$ with `(i, j)` entry
`a i ^ j`. -/
def infVandermonde {r : ℕ} (a : Fin r → R) : Matrix (Fin r) ℕ R := Matrix.of fun i j ↦ a i ^ j

theorem infVandermonde_def {r : ℕ} (a : Fin r → R) :
    infVandermonde a = Matrix.of fun (i : Fin r) (j : ℕ) ↦ a i ^ j := by rfl

@[simp, grind =]
theorem infVandermonde_apply {r : ℕ} (a : Fin r → R) (i : Fin r) (j : ℕ) :
    infVandermonde a i j = a i ^ j := by rfl

end VandermondeMonoid

section VandermondeCommRing

variable {R : Type*} [CommRing R]

/-- In the square case `n = r`, `finVandermonde a` coincides with `Matrix.vandermonde a`. -/
theorem finVandermonde_self_eq_vandermonde {r : ℕ} (a : Fin r → R) :
    finVandermonde (n := r) a = Matrix.vandermonde a := by
  ext i j; simp

/-- Factorization `modVandermonde β = Matrix.diagonal β * Matrix.vandermonde β`. -/
theorem modVandermonde_eq_diagonal_mul_vandermonde {r : ℕ} (β : Fin r → R) :
    modVandermonde β = Matrix.diagonal β * Matrix.vandermonde β := by
  ext i j; simp [Matrix.diagonal_mul, pow_succ']

/-- Determinant formula for `modVandermonde β`. -/
theorem det_modVandermonde {r : ℕ} (β : Fin r → R) :
    (modVandermonde β).det =
      (∏ i : Fin r, β i) * ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (β j - β i) := by
  rw [modVandermonde_eq_diagonal_mul_vandermonde, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_vandermonde]

end VandermondeCommRing

section VandermondeField

variable {K : Type*} [Field K]

/-- Over a field `K`, `modVandermonde β` is invertible iff all `β i` are nonzero and distinct. -/
theorem isUnit_modVandermonde_iff {r : ℕ} {β : Fin r → K} :
    IsUnit (modVandermonde β) ↔ (∀ i, β i ≠ 0) ∧ Function.Injective β := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    modVandermonde_eq_diagonal_mul_vandermonde, Matrix.det_mul, mul_ne_zero_iff,
    Matrix.det_diagonal, Finset.prod_ne_zero_iff, Matrix.det_vandermonde_ne_zero_iff]
  simp

end VandermondeField

section VandermondeDecomp

/-- Every entry of `infVandermonde a` over `ℂ` is nonzero iff each `a i` is nonzero. -/
theorem forall_infVandermonde_ne_zero_iff {r : ℕ} {a : Fin r → ℂ} :
    (∀ i j, infVandermonde a i j ≠ 0) ↔ ∀ i, a i ≠ 0 :=
  ⟨fun h i ↦ by simpa using h i 1, fun h i j ↦ pow_ne_zero j (h i)⟩

/-- `H : Matrix (Fin n) (Fin n) ℂ` has a non-degenerate Vandermonde decomposition if
`H = Vᵀ * diagonal b * V` for some `V = finVandermonde a` with all entries nonzero. -/
def HasNondegenerateFinVandermondeDecomp {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (r : ℕ) (a b : Fin r → ℂ),
    (∀ i j, finVandermonde (n := n) a i j ≠ 0) ∧
      H = (finVandermonde a)ᵀ * Matrix.diagonal b * finVandermonde a

@[grind =]
theorem hasNondegenerateFinVandermondeDecomp_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} :
    HasNondegenerateFinVandermondeDecomp H ↔
      ∃ (r : ℕ) (a b : Fin r → ℂ),
        (∀ i j, finVandermonde (n := n) a i j ≠ 0) ∧
          H = (finVandermonde a)ᵀ * Matrix.diagonal b * finVandermonde a := Iff.rfl

/-- `H : Matrix ℕ ℕ ℂ` has a non-degenerate Vandermonde decomposition if `H = Vᵀ * diagonal b * V`
for some `V = infVandermonde a` with all entries nonzero. -/
def HasNondegenerateVandermondeDecomp (H : Matrix ℕ ℕ ℂ) : Prop :=
  ∃ (r : ℕ) (a b : Fin r → ℂ),
    (∀ i j, infVandermonde a i j ≠ 0) ∧
      H = (infVandermonde a)ᵀ * Matrix.diagonal b * infVandermonde a

@[grind =]
theorem hasNondegenerateVandermondeDecomp_iff {H : Matrix ℕ ℕ ℂ} :
    HasNondegenerateVandermondeDecomp H ↔
      ∃ (r : ℕ) (a b : Fin r → ℂ),
        (∀ i j, infVandermonde a i j ≠ 0) ∧
          H = (infVandermonde a)ᵀ * Matrix.diagonal b * infVandermonde a := Iff.rfl

end VandermondeDecomp

/-! ### 3. Infinite positive semidefiniteness and Vandermonde Gramians -/

section PosSemidefAndGramian

/-- An infinite complex matrix `H : Matrix ℕ ℕ ℂ` is positive semidefinite (a positive-type kernel)
if every leading finite principal submatrix `(H.submatrix Fin.val Fin.val)` is
`Matrix.PosSemidef`. -/
def IsInfPosSemidef (H : Matrix ℕ ℕ ℂ) : Prop :=
  ∀ m : ℕ, (H.submatrix (Fin.val : Fin m → ℕ) (Fin.val : Fin m → ℕ)).PosSemidef

@[grind =]
theorem isInfPosSemidef_iff {H : Matrix ℕ ℕ ℂ} :
    IsInfPosSemidef H ↔
      ∀ m : ℕ, (H.submatrix (Fin.val : Fin m → ℕ) (Fin.val : Fin m → ℕ)).PosSemidef := Iff.rfl

/-- Diagonal entries of a positive semidefinite infinite matrix are real and nonnegative. -/
theorem IsInfPosSemidef.diag_nonneg {H : Matrix ℕ ℕ ℂ} (hH : IsInfPosSemidef H) (i : ℕ) :
    0 ≤ H i i := by
  have hsub := ((isInfPosSemidef_iff.mp hH) (i + 1)).diag_nonneg (i := ⟨i, Nat.lt_succ_self i⟩)
  simpa using hsub

/-- `H : Matrix ℕ ℕ ℂ` admits a Hermitian Vandermonde Gramian representation
`H = (infVandermonde β)ᴴ * infVandermonde β`. -/
def HasVandermondeGramian (H : Matrix ℕ ℕ ℂ) : Prop :=
  ∃ (r : ℕ) (β : Fin r → ℂ), H = (infVandermonde β)ᴴ * infVandermonde β

@[grind =]
theorem hasVandermondeGramian_iff {H : Matrix ℕ ℕ ℂ} :
    HasVandermondeGramian H ↔
      ∃ (r : ℕ) (β : Fin r → ℂ), H = (infVandermonde β)ᴴ * infVandermonde β := Iff.rfl

/-- `H : Matrix ℕ ℕ ℂ` admits a non-degenerate Hermitian Vandermonde Gramian representation
`H = (infVandermonde β)ᴴ * infVandermonde β` with all `β i ≠ 0`. -/
def HasNondegenerateVandermondeGramian (H : Matrix ℕ ℕ ℂ) : Prop :=
  ∃ (r : ℕ) (β : Fin r → ℂ), (∀ i, β i ≠ 0) ∧ H = (infVandermonde β)ᴴ * infVandermonde β

@[grind =]
theorem hasNondegenerateVandermondeGramian_iff {H : Matrix ℕ ℕ ℂ} :
    HasNondegenerateVandermondeGramian H ↔
      ∃ (r : ℕ) (β : Fin r → ℂ),
        (∀ i, β i ≠ 0) ∧ H = (infVandermonde β)ᴴ * infVandermonde β := Iff.rfl

/-- `H : Matrix ℕ ℕ ℂ` admits a transpose Vandermonde Gramian representation
`H = (infVandermonde β)ᵀ * infVandermonde β`. -/
def HasVandermondeTransposeGramian (H : Matrix ℕ ℕ ℂ) : Prop :=
  ∃ (r : ℕ) (β : Fin r → ℂ), H = (infVandermonde β)ᵀ * infVandermonde β

@[grind =]
theorem hasVandermondeTransposeGramian_iff {H : Matrix ℕ ℕ ℂ} :
    HasVandermondeTransposeGramian H ↔
      ∃ (r : ℕ) (β : Fin r → ℂ), H = (infVandermonde β)ᵀ * infVandermonde β := Iff.rfl

/-- `H : Matrix ℕ ℕ ℂ` admits a non-degenerate transpose Vandermonde Gramian representation
`H = (infVandermonde β)ᵀ * infVandermonde β` with all `β i ≠ 0`. -/
def HasNondegenerateVandermondeTransposeGramian (H : Matrix ℕ ℕ ℂ) : Prop :=
  ∃ (r : ℕ) (β : Fin r → ℂ), (∀ i, β i ≠ 0) ∧ H = (infVandermonde β)ᵀ * infVandermonde β

@[grind =]
theorem hasNondegenerateVandermondeTransposeGramian_iff {H : Matrix ℕ ℕ ℂ} :
    HasNondegenerateVandermondeTransposeGramian H ↔
      ∃ (r : ℕ) (β : Fin r → ℂ),
        (∀ i, β i ≠ 0) ∧ H = (infVandermonde β)ᵀ * infVandermonde β := Iff.rfl

end PosSemidefAndGramian

/-! ### 4. Moment-rank template algorithm $\textsc{mrank}(\mathcal{C})$ -/

section MrankAlgorithm

/-- The length-`r` contiguous block $\mathbf{c}_t = (c_t, \dots, c_{t + r - 1})$ of `c`. -/
def initVec {R : Type*} (c : ℕ → R) (r t : ℕ) : Fin r → R := fun j ↦ c (t + (j : ℕ))

theorem initVec_def {R : Type*} (c : ℕ → R) (r t : ℕ) :
    initVec c r t = fun j : Fin r ↦ c (t + (j : ℕ)) := by rfl

@[simp, grind =]
theorem initVec_apply {R : Type*} (c : ℕ → R) (r t : ℕ) (j : Fin r) :
    initVec c r t j = c (t + (j : ℕ)) := by rfl

/-- Candidate monic recurrence coefficients `Fin.snoc (-((algHankel c r)⁻¹ *ᵥ initVec c r r)) 1`
computed in Step 4 of $\textsc{mrank}(\mathcal{C})$. -/
noncomputable def algCoeffs (c : ℕ → ℂ) (r : ℕ) : Fin (r + 1) → ℂ :=
  Fin.snoc (-((algHankel c r)⁻¹ *ᵥ initVec c r r)) 1

theorem algCoeffs_def (c : ℕ → ℂ) (r : ℕ) :
    algCoeffs c r = Fin.snoc (-((algHankel c r)⁻¹ *ᵥ initVec c r r)) 1 := by rfl

@[simp, grind =]
theorem algCoeffs_last (c : ℕ → ℂ) (r : ℕ) : algCoeffs c r (Fin.last r) = 1 := by
  simp [algCoeffs_def]

@[simp, grind =]
theorem algCoeffs_castSucc (c : ℕ → ℂ) (r : ℕ) (i : Fin r) :
    algCoeffs c r i.castSucc = -(((algHankel c r)⁻¹ *ᵥ initVec c r r) i) := by
  simp [algCoeffs_def]

/-- Candidate monic characteristic polynomial `recurrenceCharPoly (algCoeffs c r)` in Step 4 of
$\textsc{mrank}(\mathcal{C})$. -/
noncomputable def algPoly (c : ℕ → ℂ) (r : ℕ) : Polynomial ℂ := recurrenceCharPoly (algCoeffs c r)

theorem algPoly_def (c : ℕ → ℂ) (r : ℕ) : algPoly c r = recurrenceCharPoly (algCoeffs c r) := by
  rfl

@[simp, grind =]
theorem natDegree_algPoly (c : ℕ → ℂ) (r : ℕ) : (algPoly c r).natDegree = r := by
  rw [algPoly_def]; exact natDegree_recurrenceCharPoly_eq_of_ne_zero (by simp)

/-- `algPoly c r` is monic of degree `r`. -/
theorem monic_algPoly (c : ℕ → ℂ) (r : ℕ) : (algPoly c r).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_algPoly, algPoly_def,
    coeff_recurrenceCharPoly_of_le _ le_rfl]
  exact algCoeffs_last c r

/-- Iteration `r ≥ 1` of $\textsc{mrank}(\mathcal{C})$ passes Steps 3 and 5. -/
def MrankAlgPassesStep5 (c : ℕ → ℂ) (r : ℕ) : Prop :=
  0 < r ∧ (algHankel c r).det ≠ 0 ∧ SatisfiesRecurrence r (algCoeffs c r) c

@[grind =]
theorem mrankAlgPassesStep5_iff {c : ℕ → ℂ} {r : ℕ} :
    MrankAlgPassesStep5 c r ↔
      0 < r ∧ (algHankel c r).det ≠ 0 ∧ SatisfiesRecurrence r (algCoeffs c r) c := Iff.rfl

/-- `r` is the first positive iteration at which $\textsc{mrank}(\mathcal{C})$ reaches Step 6. -/
def MrankAlgFirstStop (c : ℕ → ℂ) (r : ℕ) : Prop :=
  MrankAlgPassesStep5 c r ∧ ∀ r' : ℕ, 0 < r' → r' < r → ¬ MrankAlgPassesStep5 c r'

@[grind =]
theorem mrankAlgFirstStop_iff {c : ℕ → ℂ} {r : ℕ} :
    MrankAlgFirstStop c r ↔
      MrankAlgPassesStep5 c r ∧ ∀ r' : ℕ, 0 < r' → r' < r → ¬ MrankAlgPassesStep5 c r' := Iff.rfl

/-- Uniqueness of the first stopping iteration of $\textsc{mrank}(\mathcal{C})$. -/
theorem MrankAlgFirstStop.unique {c : ℕ → ℂ} {r₁ r₂ : ℕ}
    (h₁ : MrankAlgFirstStop c r₁) (h₂ : MrankAlgFirstStop c r₂) : r₁ = r₂ := by
  rw [mrankAlgFirstStop_iff] at h₁ h₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (h₂.2 r₁ h₁.1.1 hlt h₁.1).elim
  · rfl
  · exact (h₁.2 r₂ h₂.1.1 hgt h₂.1).elim

/-- $\textsc{mrank}(\mathcal{C})$ stops at `r` and passes the repeated-root check of Step 6. -/
def MrankAlgPassesStep6 (c : ℕ → ℂ) (r : ℕ) : Prop :=
  MrankAlgFirstStop c r ∧ (algPoly c r).Separable

@[grind =]
theorem mrankAlgPassesStep6_iff {c : ℕ → ℂ} {r : ℕ} :
    MrankAlgPassesStep6 c r ↔ MrankAlgFirstStop c r ∧ (algPoly c r).Separable := Iff.rfl

/-- $\textsc{mrank}(\mathcal{C})$ completes Step 7 with nonsingular `modVandermonde β`, returning
`r` and `α = initVec c r 0 ᵥ* (modVandermonde β)⁻¹` for the distinct roots `β` of `algPoly c r`. -/
def MrankAlgReturns (c : ℕ → ℂ) (r : ℕ) (α : Fin r → ℂ) : Prop :=
  MrankAlgFirstStop c r ∧ (algPoly c r).Separable ∧
    ∃ β : Fin r → ℂ, Function.Injective β ∧ (∀ i, (algPoly c r).IsRoot (β i)) ∧
      IsUnit (modVandermonde β) ∧ α = initVec c r 0 ᵥ* (modVandermonde β)⁻¹

@[grind =]
theorem mrankAlgReturns_iff {c : ℕ → ℂ} {r : ℕ} {α : Fin r → ℂ} :
    MrankAlgReturns c r α ↔
      MrankAlgFirstStop c r ∧ (algPoly c r).Separable ∧
        ∃ β : Fin r → ℂ, Function.Injective β ∧ (∀ i, (algPoly c r).IsRoot (β i)) ∧
          IsUnit (modVandermonde β) ∧ α = initVec c r 0 ᵥ* (modVandermonde β)⁻¹ := Iff.rfl

end MrankAlgorithm

end Papers.arxiv_2101_00302
