module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varsha S. Kulkarni, "A Theoretical Analysis
   of the Stationarity of an Unrestricted Autoregression Process", arXiv:2108.09083,
   https://arxiv.org/abs/2108.09083. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Definitions for the Geometrically Discounted Unrestricted AR(k) Process

This module defines the core mathematical objects for the unrestricted autoregressive process of
order `k` with geometrically discounted lag coefficients introduced in
Varsha S. Kulkarni, *A Theoretical Analysis of the Stationarity of an Unrestricted Autoregression
Process* (`arXiv:2108.09083`, Sections 2–3):

- Lag coefficients `arCoeff` (`b_1 = b_2 = -β`, `b_i = -β * δ^(i - 2)` for `i > 2`) and monic
  characteristic polynomial coefficients `charPolyCoeff` (`c_0 = 1`, `c_1 = c_2 = β`,
  `c_i = β * δ^(i - 2)` for `i > 2`).
- Characteristic polynomial `arCharPoly k β δ` and Schur root-location stationarity predicates
  `IsSchurStable` and `IsARStationary`.
- Schur–Cohn block matrix `schurCohnMat`, unperturbed lower/upper block matrix
  `unperturbedBlockMat`, additive perturbation matrix `perturbationMat`, Frobenius norm
  `frobeniusRadius`, canonical eigenvector matrix `canonicalEigenvectorMat`, condition-number
  factor `eigenvectorCondFactor`, and perturbation radius `perturbationRadius`.

## Main declarations

- `Papers.arxiv_2108_09083.arCoeff`, `Papers.arxiv_2108_09083.charPolyCoeff`,
  `Papers.arxiv_2108_09083.arCharPoly`.
- `Papers.arxiv_2108_09083.IsSchurStable`, `Papers.arxiv_2108_09083.IsARStationary`.
- `Papers.arxiv_2108_09083.lowerTriOnes`, `Papers.arxiv_2108_09083.unperturbedBlockMat`,
  `Papers.arxiv_2108_09083.perturbationBlock1`, `Papers.arxiv_2108_09083.perturbationBlock2`,
  `Papers.arxiv_2108_09083.perturbationMat`, `Papers.arxiv_2108_09083.schurCohnMat`.
- `Papers.arxiv_2108_09083.frobeniusRadius`, `Papers.arxiv_2108_09083.canonicalEigenvectorMat`,
  `Papers.arxiv_2108_09083.eigenvectorCondFactor`, `Papers.arxiv_2108_09083.perturbationRadius`.

## Source correspondence

- `paper.tex`, Section 2 (Eqs. 1–2) and Section 3 (Eqs. 3–7).
-/

namespace Papers.arxiv_2108_09083

open Matrix Polynomial

@[expose] public section

/-- Lag coefficient `b_i` (`i ≥ 1`) of the geometrically discounted unrestricted AR(`k`) model
`π(t) + β π(t-1) + β π(t-2) + β δ π(t-3) + ⋯ + β δ^(k-2) π(t-k) = u(t)`:
`b_0 = 0`, `b_1 = -β`, `b_2 = -β`, and `b_i = -β * δ ^ (i - 2)` for `i ≥ 3`. -/
def arCoeff (β δ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0
  else if i ≤ 2 then -β
  else -β * δ ^ (i - 2)

theorem arCoeff_def (β δ : ℝ) :
    arCoeff β δ = fun i ↦ if i = 0 then 0 else if i ≤ 2 then -β else -β * δ ^ (i - 2) :=
  rfl

@[simp]
theorem arCoeff_zero (β δ : ℝ) : arCoeff β δ 0 = 0 := by
  simp [arCoeff]

@[simp]
theorem arCoeff_one (β δ : ℝ) : arCoeff β δ 1 = -β := by
  simp [arCoeff]

@[simp]
theorem arCoeff_two (β δ : ℝ) : arCoeff β δ 2 = -β := by
  simp [arCoeff]

@[simp]
theorem arCoeff_of_three_le (β δ : ℝ) {i : ℕ} (hi : 3 ≤ i) :
    arCoeff β δ i = -β * δ ^ (i - 2) := by
  have h0 : i ≠ 0 := by omega
  have h2 : ¬ i ≤ 2 := by omega
  simp [arCoeff, h0, h2]

/-- Coefficient `c_j` of `a^(k - j)` in the monic characteristic polynomial
`a^k + β a^(k-1) + β a^(k-2) + β δ a^(k-3) + ⋯ + β δ^(k-2)`:
`c_0 = 1`, `c_1 = c_2 = β`, and `c_j = β * δ ^ (j - 2)` for `j ≥ 3`. -/
def charPolyCoeff (β δ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1
  else if j ≤ 2 then β
  else β * δ ^ (j - 2)

theorem charPolyCoeff_def (β δ : ℝ) :
    charPolyCoeff β δ = fun j ↦ if j = 0 then 1 else if j ≤ 2 then β else β * δ ^ (j - 2) :=
  rfl

@[simp]
theorem charPolyCoeff_zero (β δ : ℝ) : charPolyCoeff β δ 0 = 1 := by
  simp [charPolyCoeff]

@[simp]
theorem charPolyCoeff_one (β δ : ℝ) : charPolyCoeff β δ 1 = β := by
  simp [charPolyCoeff]

@[simp]
theorem charPolyCoeff_two (β δ : ℝ) : charPolyCoeff β δ 2 = β := by
  simp [charPolyCoeff]

@[simp]
theorem charPolyCoeff_of_three_le (β δ : ℝ) {j : ℕ} (hj : 3 ≤ j) :
    charPolyCoeff β δ j = β * δ ^ (j - 2) := by
  have h0 : j ≠ 0 := by omega
  have h2 : ¬ j ≤ 2 := by omega
  simp [charPolyCoeff, h0, h2]

theorem charPolyCoeff_eq_neg_arCoeff (β δ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    charPolyCoeff β δ j = -arCoeff β δ j := by
  have h0 : j ≠ 0 := by omega
  by_cases h2 : j ≤ 2
  · simp [charPolyCoeff, arCoeff, h0, h2]
  · simp [charPolyCoeff, arCoeff, h0, h2]

/-- The degree-`k` monic characteristic polynomial
`P_{k,β,δ}(a) = a^k + β a^(k-1) + β a^(k-2) + β δ a^(k-3) + ⋯ + β δ^(k-2)` of the unrestricted
autoregressive process of order `k`. -/
noncomputable def arCharPoly (k : ℕ) (β δ : ℝ) : ℝ[X] :=
  ∑ r ∈ Finset.range (k + 1), monomial r (charPolyCoeff β δ (k - r))

theorem arCharPoly_def (k : ℕ) (β δ : ℝ) :
    arCharPoly k β δ = ∑ r ∈ Finset.range (k + 1), monomial r (charPolyCoeff β δ (k - r)) :=
  rfl

@[simp]
theorem arCharPoly_coeff (k : ℕ) (β δ : ℝ) (r : ℕ) :
    (arCharPoly k β δ).coeff r = if r ≤ k then charPolyCoeff β δ (k - r) else 0 := by
  rw [arCharPoly_def]
  have hsum : ∀ s : Finset ℕ, ∀ f : ℕ → ℝ[X],
      (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]
  rw [hsum]
  simp_rw [coeff_monomial]
  by_cases hr : r ≤ k
  · have hmem : r ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
    rw [ite_eq_left hr, Finset.sum_eq_single r]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro h
      exact absurd hmem h
  · rw [ite_eq_right hr]
    apply Finset.sum_eq_zero
    intro b hb
    have hbk : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hbr : b ≠ r := fun h ↦ hr (h ▸ hbk)
    simp [hbr.symm]

theorem arCharPoly_coeff_top (k : ℕ) (β δ : ℝ) :
    (arCharPoly k β δ).coeff k = 1 := by
  simp

theorem arCharPoly_ne_zero (k : ℕ) (β δ : ℝ) : arCharPoly k β δ ≠ 0 := by
  intro h0
  have h1 : (arCharPoly k β δ).coeff k = 0 := by simp [h0]
  simp at h1

theorem arCharPoly_monic (k : ℕ) (β δ : ℝ) : (arCharPoly k β δ).Monic := by
  rw [Monic, leadingCoeff]
  have hdeg : (arCharPoly k β δ).natDegree = k := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ ?_
      simp [Nat.not_le_of_gt hr]
    · exact le_natDegree_of_ne_zero (by simp)
  simp [hdeg]

/-- A real polynomial is Schur-stable when it is nonzero and every complex root lies strictly
inside the open unit disk `‖z‖ < 1`. -/
def IsSchurStable (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → ‖z‖ < 1

theorem isSchurStable_iff (p : ℝ[X]) :
    IsSchurStable p ↔ p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → ‖z‖ < 1 :=
  Iff.rfl

/-- Stationarity condition for the order-`k` unrestricted AR process with parameters `(β, δ)`:
all complex roots of its characteristic polynomial `arCharPoly k β δ` lie strictly inside the
open unit disk. -/
def IsARStationary (k : ℕ) (β δ : ℝ) : Prop :=
  IsSchurStable (arCharPoly k β δ)

theorem isARStationary_iff (k : ℕ) (β δ : ℝ) :
    IsARStationary k β δ ↔ ∀ z : ℂ, aeval z (arCharPoly k β δ) = 0 → ‖z‖ < 1 := by
  simp [IsARStationary, IsSchurStable, arCharPoly_ne_zero]

/-- The `m × m` lower-triangular matrix `L_m` with `L_m(i, j) = 1` for `j ≤ i` and `0`
otherwise. -/
def lowerTriOnes (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦ if (j : ℕ) ≤ (i : ℕ) then 1 else 0

theorem lowerTriOnes_def (m : ℕ) :
    lowerTriOnes m = Matrix.of fun (i j : Fin m) ↦ if (j : ℕ) ≤ (i : ℕ) then 1 else 0 :=
  rfl

@[simp]
theorem lowerTriOnes_apply (m : ℕ) (i j : Fin m) :
    lowerTriOnes m i j = if (j : ℕ) ≤ (i : ℕ) then 1 else 0 :=
  rfl

/-- The `2m × 2m` unperturbed block matrix `v_m = [[L_m, L_mᵀ], [L_m, L_mᵀ]]`. -/
def unperturbedBlockMat (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (lowerTriOnes m) (lowerTriOnes m)ᵀ (lowerTriOnes m) (lowerTriOnes m)ᵀ

theorem unperturbedBlockMat_def (m : ℕ) :
    unperturbedBlockMat m =
      Matrix.fromBlocks (lowerTriOnes m) (lowerTriOnes m)ᵀ (lowerTriOnes m) (lowerTriOnes m)ᵀ :=
  rfl

@[simp]
theorem unperturbedBlockMat_inl_inl (m : ℕ) (i j : Fin m) :
    unperturbedBlockMat m (Sum.inl i) (Sum.inl j) = lowerTriOnes m i j :=
  rfl

@[simp]
theorem unperturbedBlockMat_inl_inr (m : ℕ) (i j : Fin m) :
    unperturbedBlockMat m (Sum.inl i) (Sum.inr j) = lowerTriOnes m j i :=
  rfl

@[simp]
theorem unperturbedBlockMat_inr_inl (m : ℕ) (i j : Fin m) :
    unperturbedBlockMat m (Sum.inr i) (Sum.inl j) = lowerTriOnes m i j :=
  rfl

@[simp]
theorem unperturbedBlockMat_inr_inr (m : ℕ) (i j : Fin m) :
    unperturbedBlockMat m (Sum.inr i) (Sum.inr j) = lowerTriOnes m j i :=
  rfl

/-- Top-left `k × k` perturbation block `a_k^1` with `(a_k^1)_{i,j} = δ^(i - j - 2) - 1` when
`j + 3 ≤ i`, and `0` otherwise. -/
def perturbationBlock1 (k : ℕ) (δ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun (i j : Fin k) ↦
    if (j : ℕ) + 3 ≤ (i : ℕ) then δ ^ ((i : ℕ) - (j : ℕ) - 2) - 1 else 0

theorem perturbationBlock1_def (k : ℕ) (δ : ℝ) :
    perturbationBlock1 k δ =
      Matrix.of fun (i j : Fin k) ↦
        if (j : ℕ) + 3 ≤ (i : ℕ) then δ ^ ((i : ℕ) - (j : ℕ) - 2) - 1 else 0 :=
  rfl

@[simp]
theorem perturbationBlock1_apply (k : ℕ) (δ : ℝ) (i j : Fin k) :
    perturbationBlock1 k δ i j =
      if (j : ℕ) + 3 ≤ (i : ℕ) then δ ^ ((i : ℕ) - (j : ℕ) - 2) - 1 else 0 :=
  rfl

/-- Bottom-left `k × k` perturbation block `a_k^2` with
`(a_k^2)_{i,j} = δ^(k - 2 - (i - j)) - 1` when `j ≤ i` and `i - j + 3 ≤ k`, and `0` otherwise. -/
def perturbationBlock2 (k : ℕ) (δ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun (i j : Fin k) ↦
    if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) + 3 ≤ k then
      δ ^ (k - 2 - ((i : ℕ) - (j : ℕ))) - 1
    else 0

theorem perturbationBlock2_def (k : ℕ) (δ : ℝ) :
    perturbationBlock2 k δ =
      Matrix.of fun (i j : Fin k) ↦
        if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) + 3 ≤ k then
          δ ^ (k - 2 - ((i : ℕ) - (j : ℕ))) - 1
        else 0 :=
  rfl

@[simp]
theorem perturbationBlock2_apply (k : ℕ) (δ : ℝ) (i j : Fin k) :
    perturbationBlock2 k δ i j =
      if (j : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) - (j : ℕ) + 3 ≤ k then
        δ ^ (k - 2 - ((i : ℕ) - (j : ℕ))) - 1
      else 0 :=
  rfl

/-- The `2k × 2k` additive perturbation matrix `R_k = [[a_k^1, (a_k^2)ᵀ], [a_k^2, (a_k^1)ᵀ]]`. -/
def perturbationMat (k : ℕ) (δ : ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (perturbationBlock1 k δ) (perturbationBlock2 k δ)ᵀ
    (perturbationBlock2 k δ) (perturbationBlock1 k δ)ᵀ

theorem perturbationMat_def (k : ℕ) (δ : ℝ) :
    perturbationMat k δ =
      Matrix.fromBlocks (perturbationBlock1 k δ) (perturbationBlock2 k δ)ᵀ
        (perturbationBlock2 k δ) (perturbationBlock1 k δ)ᵀ :=
  rfl

@[simp]
theorem perturbationMat_inl_inl (k : ℕ) (δ : ℝ) (i j : Fin k) :
    perturbationMat k δ (Sum.inl i) (Sum.inl j) = perturbationBlock1 k δ i j :=
  rfl

@[simp]
theorem perturbationMat_inl_inr (k : ℕ) (δ : ℝ) (i j : Fin k) :
    perturbationMat k δ (Sum.inl i) (Sum.inr j) = perturbationBlock2 k δ j i :=
  rfl

@[simp]
theorem perturbationMat_inr_inl (k : ℕ) (δ : ℝ) (i j : Fin k) :
    perturbationMat k δ (Sum.inr i) (Sum.inl j) = perturbationBlock2 k δ i j :=
  rfl

@[simp]
theorem perturbationMat_inr_inr (k : ℕ) (δ : ℝ) (i j : Fin k) :
    perturbationMat k δ (Sum.inr i) (Sum.inr j) = perturbationBlock1 k δ j i :=
  rfl

/-- Lower-triangular Toeplitz block `C_k` of the Schur–Cohn matrix, with
`C_k(i, j) = charPolyCoeff β δ (i - j)` for `j ≤ i` and `0` otherwise. -/
def schurBlockC (k : ℕ) (β δ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun (i j : Fin k) ↦
    if (j : ℕ) ≤ (i : ℕ) then charPolyCoeff β δ ((i : ℕ) - (j : ℕ)) else 0

theorem schurBlockC_def (k : ℕ) (β δ : ℝ) :
    schurBlockC k β δ =
      Matrix.of fun (i j : Fin k) ↦
        if (j : ℕ) ≤ (i : ℕ) then charPolyCoeff β δ ((i : ℕ) - (j : ℕ)) else 0 :=
  rfl

@[simp]
theorem schurBlockC_apply (k : ℕ) (β δ : ℝ) (i j : Fin k) :
    schurBlockC k β δ i j =
      if (j : ℕ) ≤ (i : ℕ) then charPolyCoeff β δ ((i : ℕ) - (j : ℕ)) else 0 :=
  rfl

/-- Lower-triangular Hankel-shifted block `D_k` of the Schur–Cohn matrix, with
`D_k(i, j) = charPolyCoeff β δ (k - (i - j))` for `j ≤ i` and `0` otherwise. -/
def schurBlockD (k : ℕ) (β δ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun (i j : Fin k) ↦
    if (j : ℕ) ≤ (i : ℕ) then charPolyCoeff β δ (k - ((i : ℕ) - (j : ℕ))) else 0

theorem schurBlockD_def (k : ℕ) (β δ : ℝ) :
    schurBlockD k β δ =
      Matrix.of fun (i j : Fin k) ↦
        if (j : ℕ) ≤ (i : ℕ) then charPolyCoeff β δ (k - ((i : ℕ) - (j : ℕ))) else 0 :=
  rfl

@[simp]
theorem schurBlockD_apply (k : ℕ) (β δ : ℝ) (i j : Fin k) :
    schurBlockD k β δ i j =
      if (j : ℕ) ≤ (i : ℕ) then charPolyCoeff β δ (k - ((i : ℕ) - (j : ℕ))) else 0 :=
  rfl

/-- The `2k × 2k` Schur–Cohn matrix `A_k = [[C_k, D_kᵀ], [D_k, C_kᵀ]]` associated with the
characteristic polynomial `arCharPoly k β δ`. -/
def schurCohnMat (k : ℕ) (β δ : ℝ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (schurBlockC k β δ) (schurBlockD k β δ)ᵀ
    (schurBlockD k β δ) (schurBlockC k β δ)ᵀ

theorem schurCohnMat_def (k : ℕ) (β δ : ℝ) :
    schurCohnMat k β δ =
      Matrix.fromBlocks (schurBlockC k β δ) (schurBlockD k β δ)ᵀ
        (schurBlockD k β δ) (schurBlockC k β δ)ᵀ :=
  rfl

@[simp]
theorem schurCohnMat_inl_inl (k : ℕ) (β δ : ℝ) (i j : Fin k) :
    schurCohnMat k β δ (Sum.inl i) (Sum.inl j) = schurBlockC k β δ i j :=
  rfl

@[simp]
theorem schurCohnMat_inl_inr (k : ℕ) (β δ : ℝ) (i j : Fin k) :
    schurCohnMat k β δ (Sum.inl i) (Sum.inr j) = schurBlockD k β δ j i :=
  rfl

@[simp]
theorem schurCohnMat_inr_inl (k : ℕ) (β δ : ℝ) (i j : Fin k) :
    schurCohnMat k β δ (Sum.inr i) (Sum.inl j) = schurBlockD k β δ i j :=
  rfl

@[simp]
theorem schurCohnMat_inr_inr (k : ℕ) (β δ : ℝ) (i j : Fin k) :
    schurCohnMat k β δ (Sum.inr i) (Sum.inr j) = schurBlockC k β δ j i :=
  rfl

/-- Frobenius norm `K_k(δ) = √(∑_{i,j} R_k(δ)_{i,j}^2)` of the perturbation matrix `R_k(δ)`. -/
noncomputable def frobeniusRadius (k : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin k ⊕ Fin k, ∑ j : Fin k ⊕ Fin k, (perturbationMat k δ i j) ^ 2)

theorem frobeniusRadius_def (k : ℕ) (δ : ℝ) :
    frobeniusRadius k δ =
      Real.sqrt (∑ i : Fin k ⊕ Fin k, ∑ j : Fin k ⊕ Fin k, (perturbationMat k δ i j) ^ 2) :=
  rfl

theorem frobeniusRadius_nonneg (k : ℕ) (δ : ℝ) : 0 ≤ frobeniusRadius k δ :=
  Real.sqrt_nonneg _

/-- Exact eigenvalues of `unperturbedBlockMat m`: `m + 1` at `inl 0`, `1` at `inl (succ i)`,
and `0` at `inr j`. -/
def unperturbedEigVal (m : ℕ) : Fin m ⊕ Fin m → ℂ
  | Sum.inl i => if (i : ℕ) = 0 then (m : ℂ) + 1 else 1
  | Sum.inr _ => 0

theorem unperturbedEigVal_def (m : ℕ) :
    unperturbedEigVal m = fun
      | Sum.inl i => if (i : ℕ) = 0 then (m : ℂ) + 1 else 1
      | Sum.inr _ => 0 :=
  rfl

@[simp]
theorem unperturbedEigVal_inl_zero {m : ℕ} [NeZero m] :
    unperturbedEigVal m (Sum.inl 0) = (m : ℂ) + 1 := by
  simp [unperturbedEigVal]

@[simp]
theorem unperturbedEigVal_inl_of_ne_zero {m : ℕ} {i : Fin m} (hi : (i : ℕ) ≠ 0) :
    unperturbedEigVal m (Sum.inl i) = 1 := by
  simp [unperturbedEigVal, hi]

@[simp]
theorem unperturbedEigVal_inr (m : ℕ) (j : Fin m) :
    unperturbedEigVal m (Sum.inr j) = 0 :=
  rfl

/-- Upper-left eigenvector basis matrix `W_m` of `I_m + J_m` (`W_m(i, 0) = 1`,
`W_m(0, j) = -1` for `j ≠ 0`, `W_m(j, j) = 1` for `j ≠ 0`, `0` elsewhere). -/
def upperEigBlock (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun (i j : Fin m) ↦
    if (j : ℕ) = 0 then 1
    else if (i : ℕ) = 0 then -1
    else if i = j then 1
    else 0

/-- Upper-right shear matrix `S_m = (I_m - (m + 1)⁻¹ J_m) * L_mᵀ` used to block-diagonalize
`ζ_m⁻¹ * v_m * ζ_m`. -/
noncomputable def upperRightShear (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  (1 - ((m : ℂ) + 1)⁻¹ • Matrix.of (fun (_ _ : Fin m) ↦ (1 : ℂ))) *
    (lowerTriOnes m)ᵀ.map (algebraMap ℝ ℂ)

/-- Unitary `2m × 2m` eigenvector matrix `X_1 = (1 / √2) * [[1, 1], [1, -1]]` for `m = 1`. -/
noncomputable def unitaryEigOne (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.of fun a b ↦
    let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    match a, b with
    | Sum.inl _, Sum.inl _ => s
    | Sum.inl _, Sum.inr _ => s
    | Sum.inr _, Sum.inl _ => s
    | Sum.inr _, Sum.inr _ => -s

/-- Canonical invertible eigenvector matrix `X_m` diagonalizing `unperturbedBlockMat m` over `ℂ`.
For `m = 1` this is the unitary matrix `(1 / √2) * [[1, 1], [1, -1]]` with condition number `1`;
for `m ≠ 1` this is `[[1, 0], [1, 1]] * [[1, -S_m], [0, 1]] * [[W_m, 0], [0, 1]]`. -/
noncomputable def canonicalEigenvectorMat (m : ℕ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  if m = 1 then
    unitaryEigOne m
  else
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 1 1 *
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (-(upperRightShear m)) 0 1 *
      Matrix.fromBlocks (upperEigBlock m) 0 0 1

theorem canonicalEigenvectorMat_def (m : ℕ) :
    canonicalEigenvectorMat m =
      if m = 1 then
        unitaryEigOne m
      else
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 1 1 *
          Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (-(upperRightShear m)) 0 1 *
          Matrix.fromBlocks (upperEigBlock m) 0 0 1 :=
  rfl

/-- Condition-number factor `B_m = ‖X_m‖ * ‖X_m⁻¹‖` of the canonical eigenvector matrix `X_m`
of `unperturbedBlockMat m`. -/
noncomputable def eigenvectorCondFactor (m : ℕ) : ℝ :=
  (canonicalEigenvectorMat m).l2CondNumber

theorem eigenvectorCondFactor_def (m : ℕ) :
    eigenvectorCondFactor m = (canonicalEigenvectorMat m).l2CondNumber :=
  rfl

theorem eigenvectorCondFactor_nonneg (m : ℕ) : 0 ≤ eigenvectorCondFactor m :=
  Matrix.l2CondNumber_nonneg _

/-- Bauer–Fike perturbation radius `κ_k(δ) = K_k(δ) * B_k`. -/
noncomputable def perturbationRadius (k : ℕ) (δ : ℝ) : ℝ :=
  frobeniusRadius k δ * eigenvectorCondFactor k

theorem perturbationRadius_def (k : ℕ) (δ : ℝ) :
    perturbationRadius k δ = frobeniusRadius k δ * eigenvectorCondFactor k :=
  rfl

theorem perturbationRadius_nonneg (k : ℕ) (δ : ℝ) : 0 ≤ perturbationRadius k δ :=
  mul_nonneg (frobeniusRadius_nonneg k δ) (eigenvectorCondFactor_nonneg k)

end

end Papers.arxiv_2108_09083
