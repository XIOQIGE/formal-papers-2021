module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Narkuziyev, U. A. Rozikov,
   "Classification in chains of three-dimensional real evolution algebras", arXiv:2107.02756,
   https://arxiv.org/abs/2107.02756. Original paper copyright (c) 2021 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations for Chains of Three-Dimensional Real Evolution Algebras

Definitions and basic structural results for chains of evolution algebras (CEAs), the twelve
three-dimensional real evolution algebras `E₁` through `E₁₂` with `dim(E²) = 1` (plus the trivial
algebra `E₀`), the three CEAs `E₁^{[s,t]}`, `E₂^{[s,t]}`, `E₃^{[s,t]}`, their Chapman–Kolmogorov
identities, an explicit isomorphism criterion via basis-change matrices, the explicit isomorphism
`E₂ ≃ₙₐ[ℝ] E₃` (documenting a source discrepancy in the claim that `E₁, …, E₁₂` are pairwise
non-isomorphic), and non-isomorphism theorems separating `E₁, E₂, E₃, E₁₀, E₁₁, E₁₂` from
non-solvable algebras and from `E₀`.

## Main declarations

- **Chains of evolution algebras**: `Papers.arxiv_2107_02756.IsChainOfEvolutionAlgebras`,
  `isChainOfEvolutionAlgebras_def`, `isChainOfEvolutionAlgebras_iff`.
- **Canonical three-dimensional algebras**: `Papers.arxiv_2107_02756.matrixE0`,
  `matrixE1`, …, `matrixE12`, and `algE0`, `algE1`, …, `algE12`.
- **Isomorphism criterion & basis-change constructor**:
  `equivOfBasisChange`, `equivOfMatrixScale`, `equivOfPerm`,
  `equivE2E3`, `nonempty_equiv_E2_E3`.
- **Structural non-isomorphisms**:
  `not_equiv_E1_of_matrixConstRow`, `not_equiv_E2_of_matrixConstRow`,
  `not_equiv_E3_of_matrixConstRow`, `not_equiv_E10_of_matrixConstRow`,
  `not_equiv_E11_of_matrixConstRow`, `not_equiv_E12_of_matrixConstRow`,
  `not_equiv_E0_of_exists_nonzero`.
- **Three chains of evolution algebras**: `matrixChain1`, `algChain1`,
  `isChainOfEvolutionAlgebras_matrixChain1`, `matrixChain2`, `algChain2`,
  `isChainOfEvolutionAlgebras_matrixChain2`, `matrixChain3`, `algChain3`,
  `isChainOfEvolutionAlgebras_matrixChain3`.

## Source correspondence

- `NR-FlowAlg.tex` (`arXiv:2107.02756`, Section 1):
  - Definition 1, Eq. (1.1): `Papers.arxiv_2107_02756.IsChainOfEvolutionAlgebras`.
  - Section 1 chains `M₁^{[s,t]}`, `M₂^{[s,t]}`, `M₃^{[s,t]}`: `matrixChain1`, `matrixChain2`,
    `matrixChain3`, `algChain1`, `algChain2`, `algChain3`, and their Chapman–Kolmogorov proofs.
  - Section 1 list `E₁, …, E₁₂` (and `E₀` in Section 2.2): `matrixE0`–`matrixE12`, `algE0`–`algE12`.
  - Note on `E₂` and `E₃`: Section 1 (`NR-FlowAlg.tex`, lines 198–250) lists `E₁, …, E₁₂` as
    pairwise non-isomorphic, whereas `E₂ ≃ₙₐ[ℝ] E₃` via `(x, y, z) ↦ (-y, -x, z)`
    (`equivE2E3`, `nonempty_equiv_E2_E3`); see `README.md#formalization-notes`.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2107_02756

open EvolutionAlgebra

/-- A family of `n × n` real structure matrices `M s t` (indexed by time parameters `0 ≤ s ≤ t`)
defines a chain of evolution algebras (CEA) when it satisfies the Chapman–Kolmogorov equation
`M s t = M s τ * M τ t` for all `0 ≤ s < τ < t`. -/
def IsChainOfEvolutionAlgebras {ι : Type*} [Fintype ι]
    (M : ℝ → ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ s τ t : ℝ, 0 ≤ s → s < τ → τ < t → M s t = M s τ * M τ t

/-- Definitional unfolding of `IsChainOfEvolutionAlgebras`. -/
theorem isChainOfEvolutionAlgebras_def {ι : Type*} [Fintype ι]
    (M : ℝ → ℝ → Matrix ι ι ℝ) :
    IsChainOfEvolutionAlgebras M =
      (∀ s τ t : ℝ, 0 ≤ s → s < τ → τ < t → M s t = M s τ * M τ t) := rfl

/-- Logical characterization of `IsChainOfEvolutionAlgebras`. -/
@[simp, grind =]
theorem isChainOfEvolutionAlgebras_iff {ι : Type*} [Fintype ι]
    (M : ℝ → ℝ → Matrix ι ι ℝ) :
    IsChainOfEvolutionAlgebras M ↔
      ∀ s τ t : ℝ, 0 ≤ s → s < τ → τ < t → M s t = M s τ * M τ t := Iff.rfl

open scoped Matrix

/-! ### 1. Structure matrices and algebras `E₀, E₁, …, E₁₂` -/

/-- Structure matrix of the trivial three-dimensional evolution algebra `E₀` (zero
multiplication). -/
def matrixE0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun _ _ ↦ 0

@[simp, grind =] theorem matrixE0_apply (i j : Fin 3) : matrixE0 i j = 0 := rfl

/-- Structure matrix of `E₁`. -/
def matrixE1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 0, 1 => 1
    | 1, 0 | 1, 1 => -1
    | _, _ => 0

@[simp, grind =] theorem matrixE1_apply (i j : Fin 3) :
    matrixE1 i j = match i, j with
      | 0, 0 | 0, 1 => 1
      | 1, 0 | 1, 1 => -1
      | _, _ => 0 := rfl

/-- Structure matrix of `E₂`. -/
def matrixE2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 0, 1 => 1
    | 1, 0 | 1, 1 => -1
    | 2, 0 | 2, 1 => 1
    | _, _ => 0

@[simp, grind =] theorem matrixE2_apply (i j : Fin 3) :
    matrixE2 i j = match i, j with
      | 0, 0 | 0, 1 => 1
      | 1, 0 | 1, 1 => -1
      | 2, 0 | 2, 1 => 1
      | _, _ => 0 := rfl

/-- Structure matrix of `E₃`. -/
def matrixE3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 0, 1 => 1
    | 1, 0 | 1, 1 => -1
    | 2, 0 | 2, 1 => -1
    | _, _ => 0

@[simp, grind =] theorem matrixE3_apply (i j : Fin 3) :
    matrixE3 i j = match i, j with
      | 0, 0 | 0, 1 => 1
      | 1, 0 | 1, 1 => -1
      | 2, 0 | 2, 1 => -1
      | _, _ => 0 := rfl

/-- Structure matrix of `E₄`. -/
def matrixE4 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | _, _ => 0

@[simp, grind =] theorem matrixE4_apply (i j : Fin 3) :
    matrixE4 i j = match i, j with
      | 0, 0 => 1
      | _, _ => 0 := rfl

/-- Structure matrix of `E₅`. -/
def matrixE5 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 2, 0 => 1
    | _, _ => 0

@[simp, grind =] theorem matrixE5_apply (i j : Fin 3) :
    matrixE5 i j = match i, j with
      | 0, 0 | 2, 0 => 1
      | _, _ => 0 := rfl

/-- Structure matrix of `E₆`. -/
def matrixE6 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 2, 0 => -1
    | _, _ => 0

@[simp, grind =] theorem matrixE6_apply (i j : Fin 3) :
    matrixE6 i j = match i, j with
      | 0, 0 => 1
      | 2, 0 => -1
      | _, _ => 0 := rfl

/-- Structure matrix of `E₇`. -/
def matrixE7 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 1, 0 | 2, 0 => 1
    | _, _ => 0

@[simp, grind =] theorem matrixE7_apply (i j : Fin 3) :
    matrixE7 i j = match i, j with
      | 0, 0 | 1, 0 | 2, 0 => 1
      | _, _ => 0 := rfl

/-- Structure matrix of `E₈`. -/
def matrixE8 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 1, 0 => 1
    | 2, 0 => -1
    | _, _ => 0

@[simp, grind =] theorem matrixE8_apply (i j : Fin 3) :
    matrixE8 i j = match i, j with
      | 0, 0 | 1, 0 => 1
      | 2, 0 => -1
      | _, _ => 0 := rfl

/-- Structure matrix of `E₉`. -/
def matrixE9 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 0 | 2, 0 => -1
    | _, _ => 0

@[simp, grind =] theorem matrixE9_apply (i j : Fin 3) :
    matrixE9 i j = match i, j with
      | 0, 0 => 1
      | 1, 0 | 2, 0 => -1
      | _, _ => 0 := rfl

/-- Structure matrix of `E₁₀`. -/
def matrixE10 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 2, 0 => 1
    | _, _ => 0

@[simp, grind =] theorem matrixE10_apply (i j : Fin 3) :
    matrixE10 i j = match i, j with
      | 2, 0 => 1
      | _, _ => 0 := rfl

/-- Structure matrix of `E₁₁`. -/
def matrixE11 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 1, 0 | 2, 0 => 1
    | _, _ => 0

@[simp, grind =] theorem matrixE11_apply (i j : Fin 3) :
    matrixE11 i j = match i, j with
      | 1, 0 | 2, 0 => 1
      | _, _ => 0 := rfl

/-- Structure matrix of `E₁₂`. -/
def matrixE12 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 1, 0 => 1
    | 2, 0 => -1
    | _, _ => 0

@[simp, grind =] theorem matrixE12_apply (i j : Fin 3) :
    matrixE12 i j = match i, j with
      | 1, 0 => 1
      | 2, 0 => -1
      | _, _ => 0 := rfl

/-- The trivial three-dimensional real evolution algebra `E₀`. -/
abbrev algE0 : Type := OfMatrix matrixE0
/-- The three-dimensional real evolution algebra `E₁`. -/
abbrev algE1 : Type := OfMatrix matrixE1
/-- The three-dimensional real evolution algebra `E₂`. -/
abbrev algE2 : Type := OfMatrix matrixE2
/-- The three-dimensional real evolution algebra `E₃`. -/
abbrev algE3 : Type := OfMatrix matrixE3
/-- The three-dimensional real evolution algebra `E₄`. -/
abbrev algE4 : Type := OfMatrix matrixE4
/-- The three-dimensional real evolution algebra `E₅`. -/
abbrev algE5 : Type := OfMatrix matrixE5
/-- The three-dimensional real evolution algebra `E₆`. -/
abbrev algE6 : Type := OfMatrix matrixE6
/-- The three-dimensional real evolution algebra `E₇`. -/
abbrev algE7 : Type := OfMatrix matrixE7
/-- The three-dimensional real evolution algebra `E₈`. -/
abbrev algE8 : Type := OfMatrix matrixE8
/-- The three-dimensional real evolution algebra `E₉`. -/
abbrev algE9 : Type := OfMatrix matrixE9
/-- The three-dimensional real evolution algebra `E₁₀`. -/
abbrev algE10 : Type := OfMatrix matrixE10
/-- The three-dimensional real evolution algebra `E₁₁`. -/
abbrev algE11 : Type := OfMatrix matrixE11
/-- The three-dimensional real evolution algebra `E₁₂`. -/
abbrev algE12 : Type := OfMatrix matrixE12

/-! ### 2. Basis-change isomorphism constructor for `OfMatrix` -/

/-- A change of basis `e'_i = ∑_k P i k • e_k` with invertible matrix `P : Matrix ι ι ℝ` induces a
non-unital `ℝ`-algebra isomorphism `OfMatrix M' ≃ₙₐ[ℝ] OfMatrix M` (mapping the standard basis of
`M'` to the rows of `P`) whenever the row vectors `P i` multiply in `OfMatrix M` according to `M'`:
for all `a, b, j`, `∑ k, M k j * (P a k * P b k) = if a = b then ∑ r, M' a r * P r j else 0`. -/
noncomputable def equivOfBasisChange {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M M' : Matrix ι ι ℝ} (P : Matrix ι ι ℝ) (hP : IsUnit P.det)
    (hmul : ∀ a b j : ι,
      ∑ k : ι, M k j * (P a k * P b k) = if a = b then ∑ r : ι, M' a r * P r j else 0) :
    OfMatrix M ≃ₙₐ[ℝ] OfMatrix M' := by
  let Pinv : Matrix ι ι ℝ := P⁻¹
  have hL : Pinv * P = 1 := Matrix.nonsing_inv_mul P hP
  have hR : P * Pinv = 1 := Matrix.mul_nonsing_inv P hP
  -- Forward map `OfMatrix M' → OfMatrix M`: `y ↦ y ᵥ* P` (i.e. `∑ r, y r * P r j`).
  -- Construct `OfMatrix M' ≃ₙₐ[ℝ] OfMatrix M` and invert it to return `OfMatrix M ≃ₙₐ[ℝ] ...`.
  let e : OfMatrix M' ≃ₙₐ[ℝ] OfMatrix M :=
    { toFun := fun y j ↦ ∑ r : ι, y r * P r j
      invFun := fun x r ↦ ∑ j : ι, x j * Pinv j r
      left_inv := fun y ↦ funext fun r ↦ by
        let yf : ι → ℝ := ofMatrixEquiv M' y
        change (∑ j : ι, (∑ i : ι, yf i * P i j) * Pinv j r) = yf r
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have h : ∀ i : ι, ∑ j : ι, yf i * P i j * Pinv j r =
            yf i * ∑ j : ι, P i j * Pinv j r := fun i ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [h]
        have h' : ∀ i : ι, ∑ j : ι, P i j * Pinv j r = (1 : Matrix ι ι ℝ) i r := fun i ↦ by
          simpa [Matrix.mul_apply] using congrFun (congrFun hR i) r
        simp_rw [h', Matrix.one_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp
      right_inv := fun x ↦ funext fun j ↦ by
        let xf : ι → ℝ := ofMatrixEquiv M x
        change (∑ r : ι, (∑ i : ι, xf i * Pinv i r) * P r j) = xf j
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have h : ∀ i : ι, ∑ r : ι, xf i * Pinv i r * P r j =
            xf i * ∑ r : ι, Pinv i r * P r j := fun i ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        simp_rw [h]
        have h' : ∀ i : ι, ∑ r : ι, Pinv i r * P r j = (1 : Matrix ι ι ℝ) i j := fun i ↦ by
          simpa [Matrix.mul_apply] using congrFun (congrFun hL i) j
        simp_rw [h', Matrix.one_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp
      map_add' := fun x y ↦ funext fun j ↦ by
        change ∑ r : ι, (x r + y r) * P r j =
          (∑ r : ι, x r * P r j) + ∑ r : ι, y r * P r j
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      map_smul' := fun c x ↦ funext fun j ↦ by
        change ∑ r : ι, (c * x r) * P r j = c * ∑ r : ι, x r * P r j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      map_mul' := fun x y ↦ funext fun j ↦ by
        let xf : ι → ℝ := ofMatrixEquiv M' x
        let yf : ι → ℝ := ofMatrixEquiv M' y
        change ∑ r : ι, (∑ a : ι, M' a r * (xf a * yf a)) * P r j =
          ∑ k : ι, M k j * ((∑ a : ι, xf a * P a k) * (∑ b : ι, yf b * P b k))
        calc
          ∑ r : ι, (∑ a : ι, M' a r * (xf a * yf a)) * P r j
              = ∑ a : ι, xf a * yf a * ∑ r : ι, M' a r * P r j := by
                  simp_rw [Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun r _ ↦ by ring
          _ = ∑ a : ι, ∑ b : ι, xf a * yf b * (if a = b then ∑ r : ι, M' a r * P r j else 0) := by
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  symm
                  rw [Finset.sum_eq_single a]
                  · simp
                  · intro b _ hba
                    have hne : a ≠ b := Ne.symm hba
                    simp [hne]
                  · intro ha; exact (ha (Finset.mem_univ a)).elim
          _ = ∑ a : ι, ∑ b : ι, xf a * yf b * ∑ k : ι, M k j * (P a k * P b k) := by
                  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                  rw [hmul a b j]
          _ = ∑ k : ι, M k j * ((∑ a : ι, xf a * P a k) * (∑ b : ι, yf b * P b k)) := by
                  have h1 : ∀ a b : ι,
                      xf a * yf b * ∑ k : ι, M k j * (P a k * P b k) =
                      ∑ k : ι, xf a * yf b * (M k j * (P a k * P b k)) := fun a b ↦
                    Finset.mul_sum ..
                  simp_rw [h1]
                  calc
                    ∑ a : ι, ∑ b : ι, ∑ k : ι, xf a * yf b * (M k j * (P a k * P b k))
                        = ∑ a : ι, ∑ k : ι, ∑ b : ι, xf a * yf b * (M k j * (P a k * P b k)) :=
                            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                    _ = ∑ k : ι, ∑ a : ι, ∑ b : ι, xf a * yf b * (M k j * (P a k * P b k)) :=
                            Finset.sum_comm
                    _ = ∑ k : ι, M k j * ((∑ a : ι, xf a * P a k) * (∑ b : ι, yf b * P b k)) := by
                            refine Finset.sum_congr rfl fun k _ ↦ ?_
                            rw [Finset.sum_mul, Finset.mul_sum]
                            refine Finset.sum_congr rfl fun a _ ↦ ?_
                            rw [Finset.mul_sum, Finset.mul_sum]
                            exact Finset.sum_congr rfl fun b _ ↦ by ring }
  exact e.symm

@[simp, grind =] theorem equivOfBasisChange_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M M' : Matrix ι ι ℝ} (P : Matrix ι ι ℝ) (hP : IsUnit P.det)
    (hmul : ∀ a b j : ι,
      ∑ k : ι, M k j * (P a k * P b k) = if a = b then ∑ r : ι, M' a r * P r j else 0)
    (y : OfMatrix M') (j : ι) :
    (equivOfBasisChange P hP hmul).symm y j = ∑ r : ι, y r * P r j := rfl

@[simp, grind =] theorem equivOfBasisChange_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M M' : Matrix ι ι ℝ} (P : Matrix ι ι ℝ) (hP : IsUnit P.det)
    (hmul : ∀ a b j : ι,
      ∑ k : ι, M k j * (P a k * P b k) = if a = b then ∑ r : ι, M' a r * P r j else 0)
    (x : OfMatrix M) (r : ι) :
    equivOfBasisChange P hP hmul x r = ∑ j : ι, x j * P⁻¹ j r := rfl

/-- Reindexing an evolution algebra by a permutation `σ : Equiv.Perm (Fin 3)` gives an
isomorphism `OfMatrix M ≃ₙₐ[ℝ] OfMatrix (M.submatrix σ σ)`. -/
def equivOfPerm (M : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) :
    OfMatrix M ≃ₙₐ[ℝ] OfMatrix (M.submatrix σ σ) :=
  ofMatrixReindexEquiv M σ.symm

theorem equivOfPerm_def (M : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin 3)) :
    equivOfPerm M σ = ofMatrixReindexEquiv M σ.symm := rfl

@[simp, grind =] theorem equivOfPerm_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (σ : Equiv.Perm (Fin 3)) (x : OfMatrix M) (j : Fin 3) :
    equivOfPerm M σ x j = x (σ j) := rfl

@[simp, grind =] theorem equivOfPerm_symm_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (σ : Equiv.Perm (Fin 3)) (y : OfMatrix (M.submatrix σ σ)) (i : Fin 3) :
    (equivOfPerm M σ).symm y i = y (σ.symm i) := rfl

/-- Uniform positive or negative scalar multiplication of the structure matrix by `c ≠ 0`
preserves isomorphism class: `OfMatrix (c • M) ≃ₙₐ[ℝ] OfMatrix M` via scaling coordinates by `c`. -/
noncomputable def equivOfMatrixScale {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) :
    OfMatrix (c • M) ≃ₙₐ[ℝ] OfMatrix M where
  toFun x j := c * x j
  invFun y j := c⁻¹ * y j
  left_inv x := funext fun j ↦ by simp [hc]
  right_inv y := funext fun j ↦ by simp [hc]
  map_add' x y := funext fun j ↦ by
    change c * (x j + y j) = c * x j + c * y j; ring
  map_smul' r x := funext fun j ↦ by
    change c * (r * x j) = r * (c * x j); ring
  map_mul' x y := funext fun j ↦ by
    change c * ∑ i : ι, (c * M i j) * (x i * y i) =
      ∑ i : ι, M i j * (c * x i * (c * y i))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp, grind =] theorem equivOfMatrixScale_apply {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) (x : OfMatrix (c • M)) (j : ι) :
    equivOfMatrixScale M hc x j = c * x j := rfl

@[simp, grind =] theorem equivOfMatrixScale_symm_apply {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) (y : OfMatrix M) (j : ι) :
    (equivOfMatrixScale M hc).symm y j = c⁻¹ * y j := rfl

/-! ### 3. Explicit isomorphism `E₂ ≃ₙₐ[ℝ] E₃` (source discrepancy) -/

/-- Explicit non-unital `ℝ`-algebra isomorphism between `E₂` and `E₃` given by
`(x, y, z) ↦ (-y, -x, z)`. -/
def equivE2E3 : algE2 ≃ₙₐ[ℝ] algE3 where
  toFun x := ![-(x 1), -(x 0), x 2]
  invFun y := ![-(y 1), -(y 0), y 2]
  left_inv x := funext fun i ↦ by fin_cases i <;> simp
  right_inv y := funext fun i ↦ by fin_cases i <;> simp
  map_add' x y := funext fun i ↦ by
    change (![-((x + y) 1), -((x + y) 0), (x + y) 2] : Fin 3 → ℝ) i =
      (![-(x 1), -(x 0), x 2] : algE3) i + (![-(y 1), -(y 0), y 2] : algE3) i
    fin_cases i <;> simp [ofMatrix_add_apply] <;> ring
  map_smul' r x := funext fun i ↦ by
    change (![-((r • x) 1), -((r • x) 0), (r • x) 2] : Fin 3 → ℝ) i =
      r * (![-(x 1), -(x 0), x 2] : algE3) i
    fin_cases i <;> simp [ofMatrix_smul_apply]
  map_mul' x y := funext fun i ↦ by
    change (![-((x * y) 1), -((x * y) 0), (x * y) 2] : Fin 3 → ℝ) i =
      ∑ k : Fin 3, matrixE3 k i *
        ((![-(x 1), -(x 0), x 2] : Fin 3 → ℝ) k * (![-(y 1), -(y 0), y 2] : Fin 3 → ℝ) k)
    rw [ofMatrix_mul_apply, ofMatrix_mul_apply, ofMatrix_mul_apply]
    fin_cases i <;>
      simp [Fin.sum_univ_three, matrixE2, matrixE3] <;> ring

@[simp, grind =]
theorem equivE2E3_apply_zero (x : algE2) : equivE2E3 x 0 = -(x 1) := rfl

@[simp, grind =]
theorem equivE2E3_apply_one (x : algE2) : equivE2E3 x 1 = -(x 0) := rfl

@[simp, grind =]
theorem equivE2E3_apply_two (x : algE2) : equivE2E3 x 2 = x 2 := rfl

@[simp, grind =]
theorem equivE2E3_symm_apply_zero (y : algE3) : equivE2E3.symm y 0 = -(y 1) := rfl

@[simp, grind =]
theorem equivE2E3_symm_apply_one (y : algE3) : equivE2E3.symm y 1 = -(y 0) := rfl

@[simp, grind =]
theorem equivE2E3_symm_apply_two (y : algE3) : equivE2E3.symm y 2 = y 2 := rfl

/-- `E₂` and `E₃` are isomorphic as non-unital `ℝ`-algebras. -/
theorem nonempty_equiv_E2_E3 : Nonempty (algE2 ≃ₙₐ[ℝ] algE3) := ⟨equivE2E3⟩

/-! ### 4. Structural non-isomorphism results -/

/-- The rank-1 matrix with constant rows `(λ, λ, λ)`, `(μ, μ, μ)`, `(γ, γ, γ)`. -/
def matrixConstRow (lam mu gam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i _ ↦
    match i with
    | 0 => lam
    | 1 => mu
    | 2 => gam

@[simp, grind =] theorem matrixConstRow_apply (lam mu gam : ℝ) (i j : Fin 3) :
    matrixConstRow lam mu gam i j = match i with | 0 => lam | 1 => mu | 2 => gam := rfl

/-- Helper: in `OfMatrix (matrixConstRow lam mu gam)`, the product of two vectors is a scalar
multiple of the all-ones vector `(1, 1, 1)`. -/
theorem ofMatrix_matrixConstRow_mul_apply (lam mu gam : ℝ)
    (x y : OfMatrix (matrixConstRow lam mu gam)) (j : Fin 3) :
    (x * y) j = lam * (x 0 * y 0) + mu * (x 1 * y 1) + gam * (x 2 * y 2) := by
  rw [ofMatrix_mul_apply, Fin.sum_univ_three]
  simp [matrixConstRow]

/-- Helper: if `e : OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] A` and `e.symm v` has all three
coordinates equal to `k` while `v * v = 0`, then `k^2 * (lam + mu + gam) = 0`. -/
private theorem eq_zero_of_all_coords_eq_of_mul_self_zero {lam mu gam : ℝ}
    (hsum : lam + mu + gam ≠ 0) {x : OfMatrix (matrixConstRow lam mu gam)}
    (h01 : x 0 = x 1) (h02 : x 0 = x 2) (hx2 : x * x = 0) : x = 0 := by
  have hval : (x * x) 0 = 0 := by rw [hx2]; rfl
  rw [ofMatrix_matrixConstRow_mul_apply, ← h01, ← h02] at hval
  have hfac : x 0 ^ 2 * (lam + mu + gam) = 0 := by linarith
  have hx0 : x 0 = 0 := by
    rcases mul_eq_zero.mp hfac with hsq | hne
    · exact sq_eq_zero_iff.mp hsq
    · exact (hsum hne).elim
  funext i
  change x i = 0
  fin_cases i
  · exact hx0
  · exact h01.symm.trans hx0
  · exact h02.symm.trans hx0

/-- Helper: any algebra having an element `u` with `u * u = v`, `v ≠ 0`, and `v * v = 0` cannot be
isomorphic to `OfMatrix (matrixConstRow lam mu gam)` when `lam + mu + gam ≠ 0`. -/
private theorem not_equiv_matrixConstRow_of_nilpotent_square {lam mu gam : ℝ}
    (hsum : lam + mu + gam ≠ 0) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (u v : OfMatrix M) (hv : v ≠ 0) (hu2 : u * u = v) (hv2 : v * v = 0) :
    IsEmpty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] OfMatrix M) := by
  refine ⟨fun e ↦ ?_⟩
  let x := e.symm u
  let y := e.symm v
  have hxy : x * x = y := by
    have := congrArg e.symm hu2
    simpa [map_mul] using this
  have hy2 : y * y = 0 := by
    have := congrArg e.symm hv2
    simpa [map_mul] using this
  have h01 : y 0 = y 1 := by
    rw [← hxy, ofMatrix_matrixConstRow_mul_apply, ofMatrix_matrixConstRow_mul_apply]
  have h02 : y 0 = y 2 := by
    rw [← hxy, ofMatrix_matrixConstRow_mul_apply, ofMatrix_matrixConstRow_mul_apply]
  have hy0 : y = 0 := eq_zero_of_all_coords_eq_of_mul_self_zero hsum h01 h02 hy2
  apply hv
  calc v = e (e.symm v) := (e.apply_symm_apply v).symm
    _ = e 0 := congrArg e hy0
    _ = 0 := map_zero e

/-- When `λ + μ + γ ≠ 0`, `OfMatrix (matrixConstRow λ μ γ)` is not isomorphic to `E₁`. -/
theorem not_equiv_E1_of_matrixConstRow {lam mu gam : ℝ} (hsum : lam + mu + gam ≠ 0) :
    IsEmpty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE1) := by
  let u : algE1 := ![1, 0, 0]
  let v : algE1 := ![1, 1, 0]
  refine not_equiv_matrixConstRow_of_nilpotent_square hsum u v ?_ ?_ ?_
  · intro hv; have h0 := congrFun hv 0; norm_num [v, ofMatrix_zero_apply] at h0
  · funext j; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [u, v, matrixE1]
  · funext j; change (v * v) j = 0; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [v, matrixE1]

/-- When `λ + μ + γ ≠ 0`, `OfMatrix (matrixConstRow λ μ γ)` is not isomorphic to `E₂`. -/
theorem not_equiv_E2_of_matrixConstRow {lam mu gam : ℝ} (hsum : lam + mu + gam ≠ 0) :
    IsEmpty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE2) := by
  let u : algE2 := ![1, 0, 0]
  let v : algE2 := ![1, 1, 0]
  refine not_equiv_matrixConstRow_of_nilpotent_square hsum u v ?_ ?_ ?_
  · intro hv; have h0 := congrFun hv 0; norm_num [v, ofMatrix_zero_apply] at h0
  · funext j; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [u, v, matrixE2]
  · funext j; change (v * v) j = 0; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [v, matrixE2]

/-- When `λ + μ + γ ≠ 0`, `OfMatrix (matrixConstRow λ μ γ)` is not isomorphic to `E₃`. -/
theorem not_equiv_E3_of_matrixConstRow {lam mu gam : ℝ} (hsum : lam + mu + gam ≠ 0) :
    IsEmpty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE3) := by
  let u : algE3 := ![1, 0, 0]
  let v : algE3 := ![1, 1, 0]
  refine not_equiv_matrixConstRow_of_nilpotent_square hsum u v ?_ ?_ ?_
  · intro hv; have h0 := congrFun hv 0; norm_num [v, ofMatrix_zero_apply] at h0
  · funext j; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [u, v, matrixE3]
  · funext j; change (v * v) j = 0; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [v, matrixE3]

/-- When `λ + μ + γ ≠ 0`, `OfMatrix (matrixConstRow λ μ γ)` is not isomorphic to `E₁₀`. -/
theorem not_equiv_E10_of_matrixConstRow {lam mu gam : ℝ} (hsum : lam + mu + gam ≠ 0) :
    IsEmpty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE10) := by
  let u : algE10 := ![0, 0, 1]
  let v : algE10 := ![1, 0, 0]
  refine not_equiv_matrixConstRow_of_nilpotent_square hsum u v ?_ ?_ ?_
  · intro hv; have h0 := congrFun hv 0; norm_num [v, ofMatrix_zero_apply] at h0
  · funext j; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [u, v, matrixE10]
  · funext j; change (v * v) j = 0; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [v, matrixE10]

/-- When `λ + μ + γ ≠ 0`, `OfMatrix (matrixConstRow λ μ γ)` is not isomorphic to `E₁₁`. -/
theorem not_equiv_E11_of_matrixConstRow {lam mu gam : ℝ} (hsum : lam + mu + gam ≠ 0) :
    IsEmpty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE11) := by
  let u : algE11 := ![0, 1, 0]
  let v : algE11 := ![1, 0, 0]
  refine not_equiv_matrixConstRow_of_nilpotent_square hsum u v ?_ ?_ ?_
  · intro hv; have h0 := congrFun hv 0; norm_num [v, ofMatrix_zero_apply] at h0
  · funext j; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [u, v, matrixE11]
  · funext j; change (v * v) j = 0; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [v, matrixE11]

/-- When `λ + μ + γ ≠ 0`, `OfMatrix (matrixConstRow λ μ γ)` is not isomorphic to `E₁₂`. -/
theorem not_equiv_E12_of_matrixConstRow {lam mu gam : ℝ} (hsum : lam + mu + gam ≠ 0) :
    IsEmpty (OfMatrix (matrixConstRow lam mu gam) ≃ₙₐ[ℝ] algE12) := by
  let u : algE12 := ![0, 1, 0]
  let v : algE12 := ![1, 0, 0]
  refine not_equiv_matrixConstRow_of_nilpotent_square hsum u v ?_ ?_ ?_
  · intro hv; have h0 := congrFun hv 0; norm_num [v, ofMatrix_zero_apply] at h0
  · funext j; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [u, v, matrixE12]
  · funext j; change (v * v) j = 0; rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [v, matrixE12]

/-- The trivial algebra `E₀` is not isomorphic to any `OfMatrix M` with a nonzero entry
`M i j ≠ 0`. -/
theorem not_equiv_E0_of_exists_nonzero {M : Matrix (Fin 3) (Fin 3) ℝ} {i j : Fin 3}
    (hij : M i j ≠ 0) : IsEmpty (algE0 ≃ₙₐ[ℝ] OfMatrix M) := by
  refine ⟨fun e ↦ hij ?_⟩
  let u : OfMatrix M := stdBasis M i
  have h1 : e.symm u * e.symm u = 0 := funext fun k ↦ by
    change (e.symm u * e.symm u) k = 0
    simp [ofMatrix_mul_apply, matrixE0]
  have h2 : u * u = 0 := by
    have := congrArg e h1
    simpa [map_mul] using this
  have h3 := congrFun h2 j
  simpa [u, stdBasis_mul_self, ofMatrix_zero_apply] using h3

/-! ### 5. The three chains of evolution algebras `E₁^{[s,t]}`, `E₂^{[s,t]}`, `E₃^{[s,t]}` -/

/-- Structure matrix `M₁^{[s,t]}` of the first CEA `E₁^{[s,t]}` parameterized by functions
`h, g, f : ℝ → ℝ` with `h` nowhere zero. -/
noncomputable def matrixChain1 (h g f : ℝ → ℝ) (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  matrixConstRow
    (h t / 2 * (1 / h s + f s))
    (h t / 2 * (1 / h s - g s))
    (h t / 2 * (g s - f s))

theorem matrixChain1_def (h g f : ℝ → ℝ) (s t : ℝ) :
    matrixChain1 h g f s t =
      matrixConstRow
        (h t / 2 * (1 / h s + f s))
        (h t / 2 * (1 / h s - g s))
        (h t / 2 * (g s - f s)) := rfl

@[simp, grind =] theorem matrixChain1_apply (h g f : ℝ → ℝ) (s t : ℝ) (i j : Fin 3) :
    matrixChain1 h g f s t i j =
      match i with
      | 0 => h t / 2 * (1 / h s + f s)
      | 1 => h t / 2 * (1 / h s - g s)
      | 2 => h t / 2 * (g s - f s) := rfl

/-- The first chain of three-dimensional real evolution algebras `E₁^{[s,t]}`. -/
abbrev algChain1 (h g f : ℝ → ℝ) (s t : ℝ) : Type :=
  OfMatrix (matrixChain1 h g f s t)

/-- `matrixChain1 h g f` satisfies the Chapman–Kolmogorov equation whenever `h` is nowhere zero. -/
theorem isChainOfEvolutionAlgebras_matrixChain1 {h g f : ℝ → ℝ}
    (hh : ∀ x, 0 ≤ x → h x ≠ 0) :
    IsChainOfEvolutionAlgebras (matrixChain1 h g f) := by
  intro s τ t hs hsτ hτt
  have hhs : h s ≠ 0 := hh s hs
  have hhτ : h τ ≠ 0 := hh τ (le_of_lt (lt_of_le_of_lt hs hsτ))
  ext i j
  simp only [matrixChain1, matrixConstRow, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> field_simp [hhs, hhτ] <;> ring

/-- Structure matrix `M₂^{[s,t]}` of the second CEA `E₂^{[s,t]}` parameterized by `a > 0` and
functions `φ, ψ : ℝ → ℝ`. -/
noncomputable def matrixChain2 (a : ℝ) (φ ψ : ℝ → ℝ) (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if t < a then
    matrixConstRow ((1 + ψ s) / 2) ((1 - φ s) / 2) ((φ s - ψ s) / 2)
  else
    matrixE0

/-- For `t < a`, `matrixChain2` reduces to `matrixConstRow`. -/
@[simp, grind =] theorem matrixChain2_of_lt {a : ℝ} (φ ψ : ℝ → ℝ) {s t : ℝ} (hta : t < a) :
    matrixChain2 a φ ψ s t =
      matrixConstRow ((1 + ψ s) / 2) ((1 - φ s) / 2) ((φ s - ψ s) / 2) := by
  simp [matrixChain2, hta]

/-- For `a ≤ t`, `matrixChain2` reduces to `matrixE0`. -/
@[simp, grind =] theorem matrixChain2_of_le {a : ℝ} (φ ψ : ℝ → ℝ) {s t : ℝ} (hat : a ≤ t) :
    matrixChain2 a φ ψ s t = matrixE0 := by
  simp [matrixChain2, hat]

/-- The second chain of three-dimensional real evolution algebras `E₂^{[s,t]}`. -/
abbrev algChain2 (a : ℝ) (φ ψ : ℝ → ℝ) (s t : ℝ) : Type :=
  OfMatrix (matrixChain2 a φ ψ s t)

/-- `matrixChain2 a φ ψ` satisfies the Chapman–Kolmogorov equation. -/
theorem isChainOfEvolutionAlgebras_matrixChain2 (a : ℝ) (φ ψ : ℝ → ℝ) :
    IsChainOfEvolutionAlgebras (matrixChain2 a φ ψ) := by
  intro s τ t _ hsτ hτt
  ext i j
  by_cases hta : t < a
  · have hτa : τ < a := lt_trans hτt hta
    simp only [matrixChain2, hta, hτa, ↓reduceIte, matrixConstRow, Matrix.mul_apply,
      Matrix.of_apply, Fin.sum_univ_three]
    fin_cases i <;> ring
  · simp only [matrixChain2, hta, ↓reduceIte, matrixE0, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_three]
    by_cases hτa : τ < a <;> simp [hτa]

/-- The rank-1 matrix with rows `(α, β, γ)`, `λ (α, β, γ)`, `μ (α, β, γ)`. -/
def matrixRankOne (α β γ lam mu : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (match i with | 0 => 1 | 1 => lam | 2 => mu) *
      (match j with | 0 => α | 1 => β | 2 => γ)

@[simp, grind =] theorem matrixRankOne_apply (α β γ lam mu : ℝ) (i j : Fin 3) :
    matrixRankOne α β γ lam mu i j =
      (match i with | 0 => 1 | 1 => lam | 2 => mu) *
        (match j with | 0 => α | 1 => β | 2 => γ) := rfl

/-- Structure matrix `M₃^{[s,t]}` of the third CEA `E₃^{[s,t]}` parameterized by functions
`η, ϑ, κ, φ₁, φ₂ : ℝ → ℝ`. -/
noncomputable def matrixChain3 (η ϑ κ φ₁ φ₂ : ℝ → ℝ) (s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let θ := (η s + φ₁ s * ϑ s + φ₂ s * κ s)⁻¹
  matrixRankOne (θ * η t) (θ * ϑ t) (θ * κ t) (φ₁ s) (φ₂ s)

theorem matrixChain3_def (η ϑ κ φ₁ φ₂ : ℝ → ℝ) (s t : ℝ) :
    matrixChain3 η ϑ κ φ₁ φ₂ s t =
      let θ := (η s + φ₁ s * ϑ s + φ₂ s * κ s)⁻¹
      matrixRankOne (θ * η t) (θ * ϑ t) (θ * κ t) (φ₁ s) (φ₂ s) := rfl

@[simp, grind =] theorem matrixChain3_apply (η ϑ κ φ₁ φ₂ : ℝ → ℝ) (s t : ℝ) (i j : Fin 3) :
    matrixChain3 η ϑ κ φ₁ φ₂ s t i j =
      (match i with | 0 => 1 | 1 => φ₁ s | 2 => φ₂ s) *
        (match j with
         | 0 => (η s + φ₁ s * ϑ s + φ₂ s * κ s)⁻¹ * η t
         | 1 => (η s + φ₁ s * ϑ s + φ₂ s * κ s)⁻¹ * ϑ t
         | 2 => (η s + φ₁ s * ϑ s + φ₂ s * κ s)⁻¹ * κ t) := rfl

/-- `matrixChain3` factors as `θ(s) • matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s)`. -/
theorem matrixChain3_eq_smul (η ϑ κ φ₁ φ₂ : ℝ → ℝ) (s t : ℝ) :
    matrixChain3 η ϑ κ φ₁ φ₂ s t =
      (η s + φ₁ s * ϑ s + φ₂ s * κ s)⁻¹ •
        matrixRankOne (η t) (ϑ t) (κ t) (φ₁ s) (φ₂ s) := by
  ext i j
  simp only [matrixChain3, matrixRankOne, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> ring

/-- The third chain of three-dimensional real evolution algebras `E₃^{[s,t]}`. -/
abbrev algChain3 (η ϑ κ φ₁ φ₂ : ℝ → ℝ) (s t : ℝ) : Type :=
  OfMatrix (matrixChain3 η ϑ κ φ₁ φ₂ s t)

/-- `matrixChain3 η ϑ κ φ₁ φ₂` satisfies the Chapman–Kolmogorov equation whenever
`η(x) + φ₁(x) ϑ(x) + φ₂(x) κ(x) ≠ 0` for all `x ≥ 0`. -/
theorem isChainOfEvolutionAlgebras_matrixChain3 {η ϑ κ φ₁ φ₂ : ℝ → ℝ}
    (hdenom : ∀ x, 0 ≤ x → η x + φ₁ x * ϑ x + φ₂ x * κ x ≠ 0) :
    IsChainOfEvolutionAlgebras (matrixChain3 η ϑ κ φ₁ φ₂) := by
  intro s τ t hs hsτ hτt
  have hdτ : η τ + φ₁ τ * ϑ τ + φ₂ τ * κ τ ≠ 0 :=
    hdenom τ (le_of_lt (lt_of_le_of_lt hs hsτ))
  have hds : η s + φ₁ s * ϑ s + φ₂ s * κ s ≠ 0 := hdenom s hs
  ext i j
  simp only [matrixChain3, matrixRankOne, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> field_simp [hds, hdτ]

end Papers.arxiv_2107_02756
